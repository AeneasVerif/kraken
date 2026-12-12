module

public import LeanQbe.T.Amd64.IselLemmasBitcnt

/-!
# Typed x64 Scalar Zero-Idiom Proofs (`Amd64.IselZeroLemmas`)

Label-cleanliness and `x64Mach.FallsTo` specification proofs for `x64MoviDeadFlags`
(`xorl %ed, %ed` with `maskAll` when `c == 0#64`, `moviI` with `maskNone` otherwise).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open LeanQbe.T
open scoped LeanQbe.T.Amd64.IselStep LeanQbe.T.BvHom

public section

theorem x64Gpr_moviDeadFlags_noLab (rd : Reg64) (c : BitVec 64) :
    ∀ l, Kraken.Directive.label l ∉ (x64MoviDeadFlags rd c).1 := by
  dsimp only [x64MoviDeadFlags]; nolab_auto

theorem fallsTo_xorl_zero (s : MachineData) (r : Reg64) :
    Directive.FallsTo (ins32 (.xor (.reg (d r)) (.reg (d r)))) s (fun s' =>
      ∃ status, s' = { s with regs := s.regs.set64 r 0#64, status }) :=
  IselStep.fallsTo_xorl_zero s r

theorem x64Gpr_moviDeadFlags_spec {h : Host} {k : Nat} {rd : Reg64} {c0 : BitVec 64}
    {s : MachineData} {post : MachineState → Prop} :
    x64Mach.FallsTo x64Gpr.condReads h k (x64MoviDeadFlags rd c0).1 (rd :: x64Scratch) []
      (x64MoviDeadFlags rd c0).2 s
      (fun s' => s'.regs.get64 rd = c0 ∧ s'.dmem = s.dmem) post := by
  dsimp only [x64MoviDeadFlags]
  split
  · rename_i hc; have hc' := beq_iff_eq.mp hc; subst hc'
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    simp only [emitClean_cons, emitClean_nil]; isel_steps
    exact ⟨⟨by simp, rfl⟩, by isel_x64_frame⟩
  · exact x64Gpr_movi_spec


/-! ## 2. `supportsScalarOp`, `x64Gpr_op_spec`, and `op_zext` -/



/-! ## 1. `supportsScalarOp` Soundness & Completeness -/

theorem none_ne_some {α : Type} {P : Prop} {x : Option α} {y : α}
    (hn : x = none) (hs : x = some y) : P := by cases (hn.symm.trans hs)

private theorem some_ne_none {α : Type} {P : Prop} {x : Option α} {y : α}
    (hs : x = some y) (hn : x = none) : P := by cases (hn.symm.trans hs)

private theorem false_ne_true_of {P : Prop} {b : Bool} (hf : b = false) (ht : b = true) : P := by
  cases (hf.symm.trans ht)

private theorem dif_neg_p {P : Prop} [inst : Decidable P] (hnp : ¬P) {α : Type}
    (t : P → α) (e : ¬P → α) : @dite α P inst t e = e hnp := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp hnp

private theorem tupDstGprs_one {t : Ty} (pd : PDst Reg64 RegMm CondCode t) :
    @tupDstGprs Reg64 RegMm CondCode [t] (pd, ()) = pd.gprs :=
  List.append_nil _

private theorem width_mem {F : Nat → Type} {β : Type} {n : Nat} (x : F n)
    (f : (w : Width) → F w.bits → Option β) {y : β} (h : withWidth n x f = some y) :
    x64BitWidths.contains n = true :=
  withWidth_elim h fun w hn _ => by subst hn; cases w <;> rfl

private theorem wide_mem {F : Nat → Type} {β : Type} {n : Nat} (x : F n)
    (f : (w : Width) → F w.bits → Option β) {y : β} (h : withWideWidth n x f = some y) :
    x64WideWidths.contains n = true :=
  withWideWidth_elim h fun w hn _ => by
    subst hn
    cases w with
    | W32 | W64 => rfl
    | W8 | W16 => cases h

theorem mem_x64BitWidths {n : Nat} (h : x64BitWidths.contains n = true) :
    n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 := by simp [x64BitWidths] at h; exact h

private theorem mem_x64WideWidths {n : Nat} (h : x64WideWidths.contains n = true) :
    n = 32 ∨ n = 64 := by simp [x64WideWidths] at h; exact h

private theorem arg1_nv {t : Ty} {ts : List Ty} {pas : Tup (PArg Reg64 RegMm CondCode) (t :: ts)}
    (h : tupArgVecs pas = []) : ∀ r, pas.1 ≠ .vec r := fun r he => by
  rcases pas with ⟨pa, as⟩; simp only at he; subst he; simp [tupArgVecs] at h

private theorem arg2_nv {t1 t2 : Ty} {ts : List Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) (t1 :: t2 :: ts)}
    (h : tupArgVecs pas = []) : ∀ r, pas.2.1 ≠ .vec r := fun r he => by
  rcases pas with ⟨pa, pb, as⟩; simp only at he; subst he; cases pa <;> simp [tupArgVecs] at h

private theorem arg3_nv {t1 t2 t3 : Ty} {ts : List Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) (t1 :: t2 :: t3 :: ts)}
    (h : tupArgVecs pas = []) : ∀ r, pas.2.2.1 ≠ .vec r := fun r he => by
  rcases pas with ⟨pa, pb, pc, as⟩; simp only at he; subst he
  cases pa <;> cases pb <;> simp [tupArgVecs] at h

local macro "no_opIns" h:ident : tactic =>
  `(tactic| exact none_ne_some (rfl : x64OpIns _ _ _ _ = none) $h)

local macro "no_sup" h:ident : tactic =>
  `(tactic| exact false_ne_true_of (rfl : x64SupportsScalarOp _ _ = false) $h)

theorem x64Op_supportsScalarOp {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    (h0 : x64Gpr.op code pas dsts vh = some (c, clob)) (u : Tup (Arg (fun _ => Unit)) sig) :
    x64Gpr.supportsScalarOp code u = true := by
  dsimp only [x64Gpr, x64Op] at h0 ⊢
  obtain ⟨ci, h, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases code
  case copy t | declassify t | neg t | not t =>
    cases t <;> first | rfl | no_opIns h |
      (rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> first
        | no_opIns h
        | ((delta x64OpIns at h; try dsimp only at h)
           first | contradiction | exact width_mem _ _ h))
  case add t | sub t | mul t | and t | or t | xor t | shl t | lshr t | ashr t | rotl t | rotr t =>
    cases t <;> first | rfl | no_opIns h |
      (rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> first
        | no_opIns h
        | ((delta x64OpIns at h; try dsimp only at h)
           first | contradiction | exact width_mem _ _ h))
  case select t =>
    cases t <;> first | no_opIns h |
      (rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> first
        | no_opIns h
        | ((delta x64OpIns at h; try dsimp only at h)
           first | contradiction | exact width_mem _ _ h))
  case bswap t =>
    cases t with
    | bits n =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
      cases pd <;> try no_opIns h
      rcases (by omega : n = 16 ∨ n = 32 ∨ n = 64 ∨ (n ≠ 16 ∧ n ≠ 32 ∧ n ≠ 64)) with
        rfl | rfl | rfl | ⟨h16, h32, h64⟩
      · rfl
      · rfl
      · rfl
      · exfalso; change opBswapIns n pa _ = _ at h
        delta opBswapIns at h; delta opBswapIns.match_1 at h
        rw [dif_neg_p h16, dif_neg_p h32, dif_neg_p h64] at h
        cases pa <;> cases h
    | _ => no_opIns h
  case clz n | cls n | ctz n | popcnt n | udiv n | sdiv n | urem n | srem n =>
    first | (rcases pas with ⟨pa, ⟨⟩⟩) | (rcases pas with ⟨pa, pb, ⟨⟩⟩)
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try no_opIns h
    (delta x64OpIns at h; try dsimp only at h); exact width_mem _ _ h
  case cmp co t m hm =>
    cases t <;> first | no_opIns h |
      (subst hm; rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
       (delta x64OpIns at h; try dsimp only at h); first | contradiction | exact width_mem _ _ h)
  case zext m n | sext m n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try no_opIns h
    delta x64OpIns at h; dsimp only at h
    first | delta opZextIns at h | delta opSextIns at h
    cases hb : x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n with
    | true => exact hb
    | false => rw [hb] at h; cases h
  case trunc m n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try no_opIns h
    delta x64OpIns opTruncIns at h; dsimp only at h
    cases hb : x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (n + 1) m with
    | true => exact hb
    | false => rw [hb] at h; cases h
  case ofBool n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try no_opIns h
    change (if x64BitWidths.contains n = true then _ else none) = _ at h
    split at h <;> first | exact ‹x64BitWidths.contains n = true› | contradiction
  case fshl n | fshr n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd <;> try no_opIns h
    (delta x64OpIns at h; try dsimp only at h); exact wide_mem _ _ h
  case addc n | subb n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    (delta x64OpIns at h; try dsimp only at h); exact wide_mem _ _ h
  case umulw n | smulw n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    (delta x64OpIns at h; try dsimp only at h); exact wide_mem _ _ h
  case bitcast t1 t2 hb =>
    cases t1 with
    | bits m =>
      cases t2 with
      | bits n =>
        rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
        cases pd <;> try no_opIns h
        change (if x64BitWidths.contains _ = true then withWidth _ _ _ else none) = _ at h
        split at h <;> try contradiction
        next hn =>
          have hm := width_mem _ _ h
          change (x64BitWidths.contains _ && x64BitWidths.contains _) = true
          rw [Bool.and_eq_true]; exact ⟨hm, hn⟩
      | _ => no_opIns h
    | _ => no_opIns h
  case prefetch _ => rfl
  all_goals no_opIns h

private theorem le_64_of_x64BitWidths {n : Nat}
    (h : x64BitWidths.contains n = true) : n ≤ 64 := by
  rcases mem_x64BitWidths h with rfl | rfl | rfl | rfl <;> decide

private theorem dst1_gpr {t : Ty} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    (hd : tupDstVecs dsts = [] ∧ (tupDstGprs dsts).length = ([t] : List Ty).length ∧
      (tupDstGprs dsts).Nodup ∧ ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) :
    ∃ rd, dsts = (.gpr rd, ()) := by
  rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with | gpr rd => exact ⟨rd, rfl⟩ | _ => cases hd.2.1

private theorem dst2_gpr {t1 t2 : Ty} {dsts : Tup (PDst Reg64 RegMm CondCode) [t1, t2]}
    (hd : tupDstVecs dsts = [] ∧ (tupDstGprs dsts).length = ([t1, t2] : List Ty).length ∧
      (tupDstGprs dsts).Nodup ∧ ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) :
    ∃ r0 r1, dsts = (.gpr r0, .gpr r1, ()) ∧ r0 ≠ r1 := by
  rcases dsts with ⟨d0, d1, ⟨⟩⟩
  cases d0 with
  | vec _ | flag _ => cases d1 <;> cases hd.2.1
  | gpr r0 =>
    cases d1 with
    | vec _ | flag _ => cases hd.2.1
    | gpr r1 =>
      have hnd : ([r0, r1] : List Reg64).Nodup := hd.2.2.1
      rw [List.nodup_cons] at hnd
      exact ⟨r0, r1, rfl, fun h => hnd.1 (h ▸ List.mem_cons_self)⟩

private theorem withWidth_isSome' {F : Nat → Type} {β : Type} {n : Nat}
    (hn : x64BitWidths.contains n = true) (x : F n) (f : (w : Width) → F w.bits → Option β)
    (hf : ∀ (w : Width) (hw : n = w.bits), (f w (hw ▸ x)).isSome = true) :
    (withWidth n x f).isSome = true := by
  rcases mem_x64BitWidths hn with rfl | rfl | rfl | rfl <;> exact hf _ rfl

private theorem withWideWidth_isSome' {F : Nat → Type} {β : Type} {n : Nat}
    (hn : x64WideWidths.contains n = true) (x : F n) (f : (w : Width) → F w.bits → Option β)
    (hf : ∀ (w : Width) (hw : n = w.bits), (f w (hw ▸ x)).isSome = true) :
    (withWideWidth n x f).isSome = true := by
  rcases mem_x64WideWidths hn with rfl | rfl <;> exact hf _ rfl

private theorem argToBitsI_isSome (w : Width) (rd : Reg64)
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} (ha : ∀ r, pa ≠ .vec r) :
    (argToBitsI w rd pa).isSome = true := by
  cases pa with | vec r => exact absurd rfl (ha r) | _ => rfl

private theorem opCopyBitsIns_isSome (w : Width) {pa : PArg Reg64 RegMm CondCode (.bits w.bits)}
    (rd : Reg64) (ha : ∀ r, pa ≠ .vec r) : (opCopyBitsIns w pa rd).isSome = true := by
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | imm _ => rfl
  | gpr rs => delta opCopyBitsIns; dsimp only; cases rs == rd <;> rfl

private theorem opBinIns_isSome (w : Width) (k : AluBinKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opBinIns w k pa pb rd .default).isSome = true := by
  cases pa <;> cases pb <;> first
    | exact absurd rfl (ha _) | exact absurd rfl (hb _)
    | ((delta opBinIns opBinLeaReg? opBinLeaImm?; dsimp only; repeat' split) <;> rfl)

private theorem opShiftIns_isSome (w : Width) (sk : ShiftKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opShiftIns w sk pa pb rd).isSome = true := by
  cases pb with
  | vec r => exact absurd rfl (hb r)
  | gpr _ =>
    cases pa with
    | vec r => exact absurd rfl (ha r)
    | imm _ | gpr _ => cases sk <;> cases w <;> rfl
  | imm cb =>
    delta opShiftIns
    cases h0 : (cb.toNat % w.bits == 0) with
    | true =>
      change Option.isSome (if (cb.toNat % w.bits == 0) = true then opCopyBitsIns w _ rd else _) =
        true
      rw [h0]; exact opCopyBitsIns_isSome w rd ha
    | false =>
      change Option.isSome (if (cb.toNat % w.bits == 0) = true then _ else _) = true
      rw [h0, ite_eq_right Bool.false_ne_true]
      cases pa with
      | vec r => exact absurd rfl (ha r)
      | imm _ => cases sk <;> cases w <;> rfl
      | gpr ra =>
        cases sk <;> cases w <;> first
          | rfl
          | (cases AddrScale.ofShift? (cb.toNat % Width.bits _) with
             | none => rfl
             | some _ =>
               change Option.isSome (if (ra != rd && ra != Reg64.rsp) = true then _ else _) = true
               cases (ra != rd && ra != Reg64.rsp) <;> rfl)

private theorem opSelectIns_isSome (w : Width) {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (hc : ∀ r, pc ≠ .vec r) (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opSelectIns w pc pa pb rd).isSome = true := by
  cases pc with
  | vec r => exact absurd rfl (hc r)
  | imm b =>
    cases b <;> first | exact opCopyBitsIns_isSome w rd ha | exact opCopyBitsIns_isSome w rd hb
  | flag _ | gpr _ =>
    cases pa <;> cases pb <;> first
      | exact absurd rfl (ha _) | exact absurd rfl (hb _)
      | ((delta opSelectIns selectFlagSeqIns; dsimp only; repeat' split) <;> rfl)

private theorem opFunnelIns_isSome (w : Width) (isRight : Bool)
    {pa pb pc : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) (hc : ∀ r, pc ≠ .vec r) :
    (opFunnelIns w isRight pa pb pc rd).isSome = true := by
  have hdst : ∀ r, (if isRight then pb else pa) ≠ .vec r := by cases isRight <;> assumption
  have hsrc : ∀ r, (if isRight then pa else pb) ≠ .vec r := by cases isRight <;> assumption
  rcases Option.isSome_iff_exists.mp (argToBitsI_isSome w .r11 hdst) with ⟨dDst, hdDst⟩
  rcases Option.isSome_iff_exists.mp (argToBitsI_isSome w .r10 hsrc) with ⟨dSrc, hdSrc⟩
  cases pc with
  | vec r => exact absurd rfl (hc r)
  | imm c =>
    dsimp only [opFunnelIns]; split
    · exact opCopyBitsIns_isSome w rd hdst
    · simp [hdDst, hdSrc]
  | gpr rc =>
    dsimp only [opFunnelIns]; rw [hdDst, hdSrc]; simp only [Option.bind_eq_bind, Option.bind_some]
    split <;> first | rfl | (split <;> rfl)

private theorem carryCoreIns_isSome (w : Width) (isComm supp : Bool)
    (mr : Reg64 → Reg64 → Instr) (mi : Reg64 → BitVec w.bits → Instr)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (carryCoreIns w isComm mr mi supp pa pb rd).isSome = true := by
  cases pa <;> cases pb <;> first
    | exact absurd rfl (ha _) | exact absurd rfl (hb _)
    | ((delta carryCoreIns; dsimp only; repeat' split) <;> rfl)

private theorem opAddcIns_isSome (w : Width)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pc : PArg Reg64 RegMm CondCode .bool}
    {r0 r1 : Reg64} (hne : r0 ≠ r1)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) (hc : ∀ r, pc ≠ .vec r) :
    (opAddcIns w pa pb pc (.gpr r0) (.gpr r1) .default).isSome = true := by
  rcases Option.isSome_iff_exists.mp (carryCoreIns_isSome w true true
    (fun d s => x64InsI w (.adc (.reg (regW w d)) (.reg (regW w s))))
    (fun d imm => x64InsI w (.adc (.reg (regW w d)) (immBitsOp w imm))) r0 ha hb) with ⟨core, hc0⟩
  cases pc with
  | vec r => exact absurd rfl (hc r)
  | imm b => cases b <;> (delta opAddcIns; dsimp only; simp [reg64_bne_true_of_ne hne.symm, hc0])
  | flag cc =>
    cases cc <;> (delta opAddcIns; dsimp only; simp [reg64_bne_true_of_ne hne.symm, hc0])
  | gpr _ => delta opAddcIns; dsimp only; simp [reg64_bne_true_of_ne hne.symm, hc0]

private theorem opSubbIns_isSome (w : Width)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pc : PArg Reg64 RegMm CondCode .bool}
    {r0 r1 : Reg64} (hne : r0 ≠ r1)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) (hc : ∀ r, pc ≠ .vec r) :
    (opSubbIns w pa pb pc (.gpr r0) (.gpr r1)).isSome = true := by
  rcases Option.isSome_iff_exists.mp (carryCoreIns_isSome w false true
    (fun d s => x64InsI w (.sbb (.reg (regW w d)) (.reg (regW w s))))
    (fun d imm => x64InsI w (.sbb (.reg (regW w d)) (immBitsOp w imm))) r0 ha hb) with ⟨core, hc0⟩
  cases pc with
  | vec r => exact absurd rfl (hc r)
  | imm b => cases b <;> (delta opSubbIns; dsimp only; simp [reg64_bne_true_of_ne hne.symm, hc0])
  | flag cc =>
    cases cc <;> (delta opSubbIns; dsimp only; simp [reg64_bne_true_of_ne hne.symm, hc0])
  | gpr _ => delta opSubbIns; dsimp only; simp [reg64_bne_true_of_ne hne.symm, hc0]

private theorem opBoolBinIns_isSome (op : Bool → Bool → Bool)
    (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    {pa pb : PArg Reg64 RegMm CondCode .bool} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opBoolBinIns op insFn pa pb (.gpr rd)).isSome = true := by
  cases pa <;> cases pb <;> first
    | exact absurd rfl (ha _) | exact absurd rfl (hb _)
    | (delta opBoolBinIns; dsimp only
       try (delta boolBinSelfIns; dsimp only)
       try (delta boolBinDstIns; dsimp only)
       try (delta boolArgTo8I; dsimp only)
       (repeat' split) <;> rfl)

private theorem opCmpIns_isSome (w : Width) (co : CmpOp)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opCmpIns w co pa pb (.gpr rd)).isSome = true := by
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | gpr _ => cases pb with | vec r => exact absurd rfl (hb r) | _ => rfl
  | imm cx => cases pb with
    | vec r => exact absurd rfl (hb r)
    | imm _ => rfl
    | gpr _ => delta opCmpIns; dsimp only; cases (w != .W64 || fitsImm32 (cx.setWidth 64)) <;> rfl

private theorem opZextIns_isSome {m n : Nat}
    (hb : (x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n) = true)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} (rd : Reg64) (ha : ∀ r, pa ≠ .vec r) :
    (opZextIns m n pa rd).isSome = true := by
  delta opZextIns; rw [hb, Bool.not_true, ite_eq_right Bool.false_ne_true]
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | imm _ => rfl
  | gpr _ =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at hb
    have hn64 := le_64_of_x64BitWidths hb.1.2
    rcases mem_x64BitWidths hb.1.1 with rfl | rfl | rfl | rfl <;> first | omega | rfl

private theorem opSextIns_isSome {m n : Nat}
    (hb : (x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n) = true)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} (rd : Reg64) (ha : ∀ r, pa ≠ .vec r) :
    (opSextIns m n pa rd).isSome = true := by
  delta opSextIns; rw [hb, Bool.not_true, ite_eq_right Bool.false_ne_true]
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | imm _ => rfl
  | gpr _ =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at hb
    have hn64 := le_64_of_x64BitWidths hb.1.2
    rcases mem_x64BitWidths hb.1.1 with rfl | rfl | rfl | rfl
    all_goals first
      | omega
      | (rcases mem_x64BitWidths hb.1.2 with rfl | rfl | rfl | rfl <;> first | omega | rfl)

private theorem opTruncIns_isSome {m n : Nat}
    (hb : (x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (n + 1) m) = true)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} (rd : Reg64) (ha : ∀ r, pa ≠ .vec r) :
    (opTruncIns m n pa rd).isSome = true := by
  delta opTruncIns; rw [hb, Bool.not_true, ite_eq_right Bool.false_ne_true]
  simp only [Bool.and_eq_true, Nat.ble_eq] at hb
  have hm64 := le_64_of_x64BitWidths hb.1.1
  rcases mem_x64BitWidths hb.1.2 with rfl | rfl | rfl | rfl <;> try omega
  all_goals cases pa with
    | vec r => exact absurd rfl (ha r) | imm _ => rfl | gpr rs => dsimp only; cases rs == rd <;> rfl

private theorem opBswapIns_isSome {n : Nat} (h : [16, 32, 64].contains n = true)
    {pa : PArg Reg64 RegMm CondCode (.bits n)} (rd : Reg64) (ha : ∀ r, pa ≠ .vec r) :
    (opBswapIns n pa rd).isSome = true := by
  have h16 : n = 16 ∨ n = 32 ∨ n = 64 := by simpa using h
  rcases h16 with rfl | rfl | rfl <;> cases pa <;> first | exact absurd rfl (ha _) | rfl

private theorem opMulwIns_isSome (w : Width) (isSigned : Bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rlo rhi : Reg64}
    (hne : rlo ≠ rhi) (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opMulwIns w isSigned pa pb (.gpr rlo) (.gpr rhi) .default).isSome = true := by
  have hne_f := reg64_beq_false_of_ne hne
  cases pa <;> cases pb <;> first
    | exact absurd rfl (ha _) | exact absurd rfl (hb _)
    | (delta opMulwIns; dsimp only; try (delta argToBitsI; dsimp only)
       rw [hne_f, ite_eq_right Bool.false_ne_true]; cases isSigned <;> rfl)

private theorem opDivIns_isSome (w : Width) (isSigned isRem : Bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    (h10 : rd ≠ .r10) (h11 : rd ≠ .r11) (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opDivIns w isSigned isRem pa pb rd).isSome = true := by
  delta opDivIns
  rw [reg64_beq_false_of_ne h10, reg64_beq_false_of_ne h11, Bool.or_self,
    ite_eq_right Bool.false_ne_true]
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | imm _ =>
    cases pb with | vec r => exact absurd rfl (hb r) | imm _ => rfl | gpr _ => cases w <;> rfl
  | gpr _ => cases w <;> cases pb <;> first | exact absurd rfl (hb _) | rfl

theorem x64SupportsScalarOp_complete {sig rs : List Ty} {code : OpCode sig rs}
    {u : Tup (Arg (fun _ => Unit)) sig}
    (hsup : x64Gpr.supportsScalarOp code u = true)
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    (hp : tupArgVecs pas = [])
    (hd : tupDstVecs dsts = [] ∧ (tupDstGprs dsts).length = rs.length ∧ (tupDstGprs dsts).Nodup ∧
      ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) :
    (x64Gpr.op code pas dsts .default).isSome = true := by
  dsimp only [x64Gpr, x64Op] at hsup ⊢
  simp only [emitCleanPair_isSome]
  cases code
  all_goals first | no_sup hsup | skip
  case copy t | declassify t =>
    have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    cases t with
    | bool =>
      cases pa with
      | vec r => exact absurd rfl (ha r)
      | imm _ | flag _ => rfl
      | gpr rs => delta x64OpIns opCopyBoolIns; dsimp only; cases rs == rd <;> rfl
    | bits n =>
      change x64BitWidths.contains n = true at hsup; (delta x64OpIns; try dsimp only)
      exact withWidth_isSome' hsup _ _ fun w hw => by subst hw; exact opCopyBitsIns_isSome w rd ha
    | _ => no_sup hsup
  case neg t =>
    cases t <;> try no_sup hsup
    rename_i n; change x64BitWidths.contains n = true at hsup; have ha := arg1_nv hp
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩; (delta x64OpIns; try dsimp only)
    exact withWidth_isSome' hsup _ _ fun w hw => by
      subst hw; cases pa with | vec r => exact absurd rfl (ha r) | _ => rfl
  case not t =>
    have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    cases t with
    | bool =>
      cases pa with
      | vec r => exact absurd rfl (ha r)
      | imm _ | flag _ => rfl
      | gpr rs => delta x64OpIns opBoolNotIns; dsimp only; cases rs == rd <;> rfl
    | bits n =>
      change x64BitWidths.contains n = true at hsup; (delta x64OpIns; try dsimp only)
      exact withWidth_isSome' hsup _ _ fun w hw => by
        subst hw; cases pa with | vec r => exact absurd rfl (ha r) | _ => rfl
    | _ => no_sup hsup
  case add t | sub t | mul t =>
    cases t <;> try no_sup hsup
    rename_i n; change x64BitWidths.contains n = true at hsup
    have ha := arg1_nv hp; have hb := arg2_nv hp
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    (delta x64OpIns; try dsimp only)
    exact withWidth_isSome' hsup _ _ fun w hw => by subst hw; exact opBinIns_isSome w _ rd ha hb
  case and t | or t | xor t =>
    have ha := arg1_nv hp; have hb := arg2_nv hp
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    cases t with
    | bool => (delta x64OpIns; try dsimp only); exact opBoolBinIns_isSome _ _ rd ha hb
    | bits n =>
      change x64BitWidths.contains n = true at hsup; (delta x64OpIns; try dsimp only)
      exact withWidth_isSome' hsup _ _ fun w hw => by subst hw; exact opBinIns_isSome w _ rd ha hb
    | _ => no_sup hsup
  case shl t | lshr t | ashr t | rotl t | rotr t =>
    cases t <;> try no_sup hsup
    rename_i n; change x64BitWidths.contains n = true at hsup
    have ha := arg1_nv hp; have hb := arg2_nv hp
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    (delta x64OpIns; try dsimp only)
    exact withWidth_isSome' hsup _ _ fun w hw => by subst hw; exact opShiftIns_isSome w _ rd ha hb
  case bswap t =>
    cases t with
    | bits n =>
      change [16, 32, 64].contains n = true at hsup; have ha := arg1_nv hp
      rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
      (delta x64OpIns; try dsimp only); exact opBswapIns_isSome hsup rd ha
    | _ => no_sup hsup
  case clz n | cls n | ctz n | popcnt n =>
    change x64BitWidths.contains n = true at hsup; have ha := arg1_nv hp
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩; (delta x64OpIns; try dsimp only)
    exact withWidth_isSome' hsup _ _ fun w hw => by
      subst hw; cases pa with | vec r => exact absurd rfl (ha r) | _ => rfl
  case cmp co t m hm =>
    cases t <;> try no_sup hsup
    rename_i n; change x64BitWidths.contains n = true at hsup; subst hm
    have ha := arg1_nv hp; have hb := arg2_nv hp
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    (delta x64OpIns; try dsimp only)
    exact withWidth_isSome' hsup _ _ fun w hw => by subst hw; exact opCmpIns_isSome w co rd ha hb
  case select t =>
    cases t <;> try no_sup hsup
    rename_i n; change x64BitWidths.contains n = true at hsup
    have hc' := arg1_nv hp; have ha := arg2_nv hp; have hb := arg3_nv hp
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    (delta x64OpIns; try dsimp only)
    exact withWidth_isSome' hsup _ _ fun w hw => by
      subst hw; exact opSelectIns_isSome w rd hc' ha hb
  case zext m n | sext m n | trunc m n =>
    have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    first | exact opZextIns_isSome hsup rd ha | exact opSextIns_isSome hsup rd ha
          | exact opTruncIns_isSome hsup rd ha
  case ofBool n =>
    change x64BitWidths.contains n = true at hsup; have ha := arg1_nv hp
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    cases pa with
    | vec r => exact absurd rfl (ha r)
    | _ => delta x64OpIns opOfBoolIns; dsimp only; rw [hsup]; rfl
  case fshl n | fshr n =>
    change x64WideWidths.contains n = true at hsup
    have ha := arg1_nv hp; have hb := arg2_nv hp; have hc' := arg3_nv hp
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    (delta x64OpIns; try dsimp only)
    exact withWideWidth_isSome' hsup _ _ fun w hw => by
      subst hw; exact opFunnelIns_isSome w _ rd ha hb hc'
  case addc n | subb n =>
    change x64WideWidths.contains n = true at hsup
    have ha := arg1_nv hp; have hb := arg2_nv hp; have hc' := arg3_nv hp
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dst2_gpr hd with ⟨r0, r1, rfl, hne⟩
    (delta x64OpIns; try dsimp only)
    exact withWideWidth_isSome' hsup _ _ fun w hw => by
      subst hw
      first | exact opAddcIns_isSome w hne ha hb hc' | exact opSubbIns_isSome w hne ha hb hc'
  case umulw n | smulw n =>
    change x64WideWidths.contains n = true at hsup; have ha := arg1_nv hp; have hb := arg2_nv hp
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst2_gpr hd with ⟨r0, r1, rfl, hne⟩
    (delta x64OpIns; try dsimp only)
    exact withWideWidth_isSome' hsup _ _ fun w hw => by
      subst hw; exact opMulwIns_isSome w _ hne ha hb
  case udiv n | sdiv n | urem n | srem n =>
    change x64BitWidths.contains n = true at hsup; have ha := arg1_nv hp; have hb := arg2_nv hp
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    have ⟨h10, h11⟩ := ne_of_not_mem_x64Scratch (hd.2.2.2 rd (.head _))
    (delta x64OpIns; try dsimp only)
    exact withWidth_isSome' hsup _ _ fun w hw => by
      subst hw; exact opDivIns_isSome w _ _ h10 h11 ha hb
  case bitcast t1 t2 hb =>
    cases t1 with
    | bits m =>
      cases t2 with
      | bits n =>
        have hmn : m = n := hb; subst hmn
        change (x64BitWidths.contains m && x64BitWidths.contains m) = true at hsup
        simp only [Bool.and_self] at hsup
        have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
        (delta x64OpIns; try dsimp only); simp only [hsup, ↓reduceIte]
        exact withWidth_isSome' hsup _ _ fun w hw => by subst hw; exact opCopyBitsIns_isSome w rd ha
      | _ => no_sup hsup
    | _ => no_sup hsup
  case prefetch _ =>
    have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨⟩
    cases pa with | vec r => exact absurd rfl (ha r) | _ => rfl

/-! ## 2. Unified `x64Gpr_op_spec` and `x64GprSpec` -/

theorem arg2_not_sc {t1 t2} {pa : PArg Reg64 RegMm CondCode t1}
    {pb : PArg Reg64 RegMm CondCode t2}
    (h : ∀ r ∈ @tupArgGprs Reg64 RegMm CondCode [t1, t2] (pa, pb, ()), r ∉ x64Scratch) :
    ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch := fun r hr => h r <|
  (List.mem_append.mp hr).elim (List.mem_append_left _)
    fun hb => List.mem_append_right _ (List.mem_append_left _ hb)

theorem arg3_not_sc {t1 t2 t3} {pa : PArg Reg64 RegMm CondCode t1}
    {pb : PArg Reg64 RegMm CondCode t2} {pc : PArg Reg64 RegMm CondCode t3}
    (h : ∀ r ∈ @tupArgGprs Reg64 RegMm CondCode [t1, t2, t3] (pa, pb, pc, ()), r ∉ x64Scratch) :
    ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch := fun r hr => h r <|
  (List.mem_append.mp hr).elim
    (fun hab => (List.mem_append.mp hab).elim (List.mem_append_left _)
      fun hb => List.mem_append_right _ (List.mem_append_left _ hb))
    fun hc => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))

theorem dst_gpr_not_sc {t} {rd : Reg64}
    (h : ∀ r ∈ @tupDstGprs Reg64 RegMm CondCode [t] (.gpr rd, ()), r ∉ x64Scratch) :
    rd ∉ x64Scratch := h rd (.head _)

private theorem dst1_not_sc {t} {rd : Reg64}
    (h : ∀ r ∈ (PDst.gpr rd : PDst Reg64 RegMm CondCode t).gprs, r ∉ x64Scratch) :
    rd ∉ x64Scratch := h rd (.head _)

theorem trel1 {R : ∀ t, PArg Reg64 RegMm CondCode t → Val t → Prop} {t}
    {pa : PArg Reg64 RegMm CondCode t} {va : Val t}
    (h : TRel R (as := [t]) (pa, ()) (va, ())) : R t pa va := by
  cases h with | cons a _ => exact a

theorem trel2 {R : ∀ t, PArg Reg64 RegMm CondCode t → Val t → Prop} {t1 t2}
    {pa : PArg Reg64 RegMm CondCode t1} {pb : PArg Reg64 RegMm CondCode t2}
    {va : Val t1} {vb : Val t2}
    (h : TRel R (as := [t1, t2]) (pa, pb, ()) (va, vb, ())) : R t1 pa va ∧ R t2 pb vb := by
  cases h with | cons a h1 => cases h1 with | cons b _ => exact ⟨a, b⟩

theorem trel3 {R : ∀ t, PArg Reg64 RegMm CondCode t → Val t → Prop} {t1 t2 t3}
    {pa : PArg Reg64 RegMm CondCode t1} {pb : PArg Reg64 RegMm CondCode t2}
    {pc : PArg Reg64 RegMm CondCode t3} {va : Val t1} {vb : Val t2} {vc : Val t3}
    (h : TRel R (as := [t1, t2, t3]) (pa, pb, pc, ()) (va, vb, vc, ())) :
    R t1 pa va ∧ R t2 pb vb ∧ R t3 pc vc := by
  cases h with
  | cons a h1 => cases h1 with | cons b h2 => cases h2 with | cons c _ => exact ⟨a, b, c⟩

private theorem nat_eq_32_of_rs {n : Nat} (h : ([.bits n] : List Ty) = [.bits 32]) : n = 32 := by
  cases h; rfl

private theorem width_W32_of_rs {w : Width}
    (h : ([.bits w.bits] : List Ty) = [.bits 32]) : w = .W32 := by
  cases w <;> first | rfl | contradiction

private def OpZPost (z32 : Bool) : {rs : List Ty} →
    Tup (PDst Reg64 RegMm CondCode) rs → Tup Val rs → MachineData → Prop
  | [t], (.gpr rd, ()), (rv, ()), s' =>
    z32 = true → ∀ h : t = .bits 32, s'.regs.get64 rd = (h ▸ rv).setWidth 64
  | _, _, _, _ => True

private abbrev OpZTarget (h : x64Mach.Host) (k : Nat) (z32 : Bool)
    {rs : List Ty} (dsts : Tup (PDst Reg64 RegMm CondCode) rs) (c : List Directive)
    (clob : FlagMask) (P : Tup Val rs → Prop) (s : MachineData) (post : MachineState → Prop) :
    Prop :=
  x64Mach.FallsTo x64Gpr.condReads h k c (tupDstGprs dsts ++ x64Scratch) [] clob s
    (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs ∧
        OpZPost z32 dsts rvs s') ∧ x64Mach.mem s' = x64Mach.mem s) post

private theorem opPostZ_bits_fallsTo {z32 : Bool} {n : Nat} {rd : Reg64} {c : List Directive}
    {clob : FlagMask} {s : MachineData} {v : BitVec n} {P : Tup Val [.bits n] → Prop}
    (hp : P (v, ()))
    (hf : z32 = false → ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPost1 (.bits n) rd v clob s) E s)
    (ht : z32 = true → Σ' hn : n = Width.W32.bits, ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPostZ true .W32 rd (hn ▸ v) clob s) E s)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    OpZTarget h k z32 (.gpr rd, ()) c clob P s post := by
  cases z32 with
  | false =>
    exact fun hinf kont => opPost1_fallsTo hp (hf rfl) hinf fun s' ⟨⟨rvs, hp', htr⟩, hm⟩ hfr =>
      kont s' ⟨⟨rvs, hp', htr, fun h' => by cases h'⟩, hm⟩ hfr
  | true =>
    rcases ht rfl with ⟨hn, hpt⟩; cases hn
    exact fun hinf kont => opPostZ_fallsTo hp hpt hinf
      fun s' ⟨⟨rv, hp', hz⟩, hm⟩ hfr =>
        kont s' ⟨⟨(rv, ()), hp', TRel.cons ((GprHolds.bits_iff .W32 _ _).2 (by
          dsimp only [x64Mach, Machine.getGpr]; rw [hz, setWidth_64_setWidth])) .nil,
          fun _ _ => hz⟩, hm⟩ hfr

private theorem opPostW_z {z32 : Bool} {w : Width} {rd : Reg64} {c : List Directive}
    {clob : FlagMask} {s : MachineData} {v : BitVec w.bits} {P : Tup Val [.bits w.bits] → Prop}
    (hp : P (v, ())) (hzrs : z32 = true → ([.bits w.bits] : List Ty) = [.bits 32])
    (hf : z32 = false → ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPost1 (.bits w.bits) rd v clob s) E s)
    (ht : z32 = true → ∀ (hw : w = .W32) [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPostZ true .W32 rd (hw ▸ v) clob s) E s)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    OpZTarget h k z32 (.gpr rd, ()) c clob P s post :=
  opPostZ_bits_fallsTo hp hf fun hz1 => by
    have hw32 := width_W32_of_rs (hzrs hz1); cases hw32; exact ⟨rfl, ht hz1 rfl⟩

private theorem opPostDst1_z_fallsTo' {z32 : Bool} {t : Ty} {pd : PDst Reg64 RegMm CondCode t}
    {c : List Directive} {clob : FlagMask} {s : MachineData} {v : Val t}
    {P : Tup Val [t] → Prop} (hp : P (v, ())) (hnz : z32 = true → t ≠ .bits 32)
    (hwp : ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPostDst1 t pd v clob s) E s)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    OpZTarget h k z32 (pd, ()) c clob P s post :=
  fun hinf kont => opPostDst1_fallsTo hp hwp hinf fun s' ⟨⟨rvs, hp', htr⟩, hm⟩ hfr => by
    refine kont s' ⟨⟨rvs, hp', htr, ?_⟩, hm⟩ hfr
    cases pd with | gpr _ => exact fun hz1 ht => absurd ht (hnz hz1) | _ => trivial

private theorem opPost2_z_fallsTo {z32 : Bool} {t1 t2 : Ty}
    {d0 : PDst Reg64 RegMm CondCode t1} {d1 : PDst Reg64 RegMm CondCode t2}
    {c : List Directive} {clob : FlagMask} {s : MachineData} {v0 : Val t1} {v1 : Val t2}
    {P : Tup Val [t1, t2] → Prop} (hp : P (v0, v1, ()))
    (hwp : ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPost2 t1 t2 d0 d1 v0 v1 clob s) E s)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    OpZTarget h k z32 (d0, d1, ()) c clob P s post :=
  fun hinf kont => opPost2_fallsTo hp hwp hinf fun s' ⟨⟨rvs, hpr, htr⟩, hm⟩ hfr =>
    kont s' ⟨⟨rvs, hpr, htr, trivial⟩, hm⟩ hfr

private theorem fallsTo_boolBin8_of {ins : Directive} {dst src : Reg64} {s0 : MachineData}
    {bvOp : BitVec 8 → BitVec 8 → BitVec 8} {bOp : Bool → Bool → Bool}
    (hf : Directive.FallsTo ins s0 (fun s' => ∃ status,
      status.zf = decide (bvOp ((s0.regs.get64 dst).setWidth 8)
        ((s0.regs.get64 src).setWidth 8) = 0#8) ∧
      s' = { s0 with regs := s0.regs.set64 dst ((s0.regs.get64 dst).replaceLow
        (bvOp ((s0.regs.get64 dst).setWidth 8) ((s0.regs.get64 src).setWidth 8))), status }))
    (hrel : ∀ a b : Bool, bvOp (BitVec.ofNat 8 a.toNat) (BitVec.ofNat 8 b.toNat) =
      BitVec.ofNat 8 (bOp a b).toNat) :
    Directive.FallsTo ins s0 (fun s' => ∃ rv status,
      (∀ a b : Bool, (s0.regs.get64 dst).setWidth 8 = BitVec.ofNat 8 a.toNat →
        (s0.regs.get64 src).setWidth 8 = BitVec.ofNat 8 b.toNat →
        rv.setWidth 8 = BitVec.ofNat 8 (bOp a b).toNat ∧
        status.zf = decide (BitVec.ofNat 8 (bOp a b).toNat = 0#8)) ∧
      s' = { s0 with regs := s0.regs.set64 dst rv, status }) := by
  intro _ _ _ _ _ hk
  exact hf _ _ _ _ fun _ ⟨st, hzf, hs⟩ => hk _ ⟨_, st, fun a b h1 h2 =>
    ⟨by rw [replaceLow_setWidth_le (by decide), h1, h2, hrel], by rw [hzf, h1, h2, hrel]⟩, hs⟩

private theorem x64Op_copyBits_z {h : x64Mach.Host} {k : Nat} {z32 : Bool}
    {n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hne : z32 = true → n = 32 → pa ≠ .gpr rd)
    (hzrs : z32 = true → ([.bits n] : List Ty) = [.bits 32])
    (hc : withWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m)) n pa
      (fun w p => opCopyBitsIns w p rd) = some (ci, clob))
    (ha : x64Mach.PArgHolds s (.bits n) pa va) (hwp : P (va, ())) :
    OpZTarget h k z32 (.gpr rd, ()) (emitClean ci) clob P s post :=
  withWidth_elim hc fun w hn hw => by
    subst hn
    exact opPostW_z hwp hzrs (fun _ {_} _ => opCopyBits_spec w hw ha) fun hz1 hw' {_} _ => by
      cases hw'; exact opCopyBits_zero32_spec (hne hz1 rfl) hw ha

private theorem x64Op_bin_z {h : x64Mach.Host} {k : Nat} {z32 : Bool}
    {n : Nat} (bk : AluBinKind) {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {vh : VariantHint} {ci : List Instr} {clob : FlagMask} {va vb : BitVec n}
    {P : Tup Val [.bits n] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hzrs : z32 = true → ([.bits n] : List Ty) = [.bits 32])
    (hc : withWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m) ×
        PArg Reg64 RegMm CondCode (.bits m)) n (pa, pb)
      (fun w (p, q) => opBinIns w bk p q rd vh) = some (ci, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s (.bits n) pa va) (hb : x64Mach.PArgHolds s (.bits n) pb vb)
    (hwp : P (bk.eval va vb, ())) :
    OpZTarget h k z32 (.gpr rd, ()) (emitClean ci) clob P s post :=
  withWidth_elim hc fun w hn hw => by
    subst hn
    exact opPostW_z hwp hzrs (fun _ {_} _ => opBin_spec w bk (vh := vh) hw hrd hargs ha hb)
      fun _ hw' {_} _ => by cases hw'; exact opBin_zero32_spec bk (vh := vh) hw hrd hargs ha hb

private theorem x64Op_boolBin_z {h : x64Mach.Host} {k : Nat} {z32 : Bool}
    (op : Bool → Bool → Bool) (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    (bvOp : BitVec 8 → BitVec 8 → BitVec 8)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {pd : PDst Reg64 RegMm CondCode .bool}
    {ci : List Instr} {clob : FlagMask} {va vb : Bool} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hcomm : ∀ a b, op a b = op b a)
    (fb : ∀ dst src s0, Directive.FallsTo (ins8 (insFn (.reg (b8 dst)) (.reg (b8 src)))) s0
      (fun s' => ∃ status, status.zf = decide (bvOp ((s0.regs.get64 dst).setWidth 8)
          ((s0.regs.get64 src).setWidth 8) = 0#8) ∧
        s' = { s0 with regs := s0.regs.set64 dst ((s0.regs.get64 dst).replaceLow
          (bvOp ((s0.regs.get64 dst).setWidth 8) ((s0.regs.get64 src).setWidth 8))), status }))
    (hrel : ∀ a b : Bool, bvOp (BitVec.ofNat 8 a.toNat) (BitVec.ofNat 8 b.toNat) =
      BitVec.ofNat 8 (op a b).toNat)
    (hc : opBoolBinIns op insFn pa pb pd = some (ci, clob))
    (hdst : ∀ r ∈ @tupDstGprs Reg64 RegMm CondCode [.bool] (pd, ()), r ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s .bool pa va) (hb : x64Mach.PArgHolds s .bool pb vb)
    (hwp : P (op va vb, ())) :
    OpZTarget h k z32 (pd, ()) (emitClean ci) clob P s post :=
  opPostDst1_z_fallsTo' hwp (fun _ hc' => by cases hc') fun {_} _ =>
    opBoolBin_spec op insFn hcomm (fun dst src s0 => fallsTo_boolBin8_of (fb dst src s0) hrel)
      hc (fun r hr => hdst r (by rw [tupDstGprs_one]; exact hr)) hargs ha hb

private theorem x64Op_shift_z {h : x64Mach.Host} {k : Nat} {z32 : Bool}
    {n : Nat} (sk : ShiftKind) {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hz : z32 = true → ∀ h32 : n = 32,
      (∀ v, h32 ▸ pb ≠ .vec v) ∧ (∀ cb, h32 ▸ pb = .imm cb → cb.toNat % 32 ≠ 0))
    (hzrs : z32 = true → ([.bits n] : List Ty) = [.bits 32])
    (hc : withWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m) ×
        PArg Reg64 RegMm CondCode (.bits m)) n (pa, pb)
      (fun w (p, q) => opShiftIns w sk p q rd) = some (ci, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s (.bits n) pa va) (hb : x64Mach.PArgHolds s (.bits n) pb vb)
    (hwp : P (sk.eval va (vb.toNat % n), ())) :
    OpZTarget h k z32 (.gpr rd, ()) (emitClean ci) clob P s post :=
  withWidth_elim hc fun w hn hw => by
    subst hn
    exact opPostW_z hwp hzrs (fun _ {_} _ => opShift_spec w sk hw hrd hargs ha hb)
      fun hz1 hw' {_} _ => by
        cases hw'; obtain ⟨hnv, himm⟩ := hz hz1 rfl
        exact opShift_zero32_spec sk (pa := pa) (pb := pb) (by
          cases pb with
          | gpr _ => exact rfl | vec v => exact hnv v rfl | imm cb => exact himm cb rfl)
          hw hrd hargs ha hb

private theorem x64Op_funnel_z {h : x64Mach.Host} {k : Nat} {z32 : Bool}
    {n : Nat} (isRight : Bool) {pa pb pc : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va vb vc : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hz : z32 = true → ∀ h32 : n = 32,
      (∀ v, h32 ▸ pc ≠ .vec v) ∧
      (∀ cb, h32 ▸ pc = .imm cb →
        cb.toNat % 32 ≠ 0 ∨ (if isRight then h32 ▸ pb else h32 ▸ pa) ≠ .gpr rd))
    (hzrs : z32 = true → ([.bits n] : List Ty) = [.bits 32])
    (hc : withWideWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m) ×
        PArg Reg64 RegMm CondCode (.bits m) × PArg Reg64 RegMm CondCode (.bits m)) n
      (pa, pb, pc) (fun w (p, q, r) => opFunnelIns w isRight p q r rd) = some (ci, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s (.bits n) pa va) (hb : x64Mach.PArgHolds s (.bits n) pb vb)
    (hc' : x64Mach.PArgHolds s (.bits n) pc vc)
    (hwp : P (if isRight then ((va ++ vb) >>> (vc.toNat % n)).extractLsb' 0 n
              else ((va ++ vb) <<< (vc.toNat % n)).extractLsb' n n, ())) :
    OpZTarget h k z32 (.gpr rd, ()) (emitClean ci) clob P s post :=
  withWideWidth_elim hc fun w hn hw => by
    subst hn
    cases w with
    | W8 | W16 => cases hc
    | W32 =>
      exact opPostW_z hwp hzrs
        (fun _ {_} _ => opFunnel_spec .W32 (.inl rfl) isRight hw hrd hargs ha hb hc')
        fun hz1 hw' {_} _ => by
          cases hw'; obtain ⟨hnv, himm⟩ := hz hz1 rfl
          exact opFunnel_zero32_spec isRight (pa := pa) (pb := pb) (pc := pc) (by
            cases pc with
            | gpr _ => trivial | vec v => exact hnv v rfl | imm cb => exact himm cb rfl)
            hw hrd hargs ha hb hc'
    | W64 =>
      exact opPostZ_bits_fallsTo hwp
        (fun _ {_} _ => opFunnel_spec .W64 (.inr rfl) isRight hw hrd hargs ha hb hc')
        fun hz1 => absurd (hzrs hz1) (by decide)

private theorem x64Op_select_z {h : x64Mach.Host} {k : Nat} {z32 : Bool} {n : Nat}
    {pc : PArg Reg64 RegMm CondCode .bool} {pa pb : PArg Reg64 RegMm CondCode (.bits n)}
    {rd : Reg64} {ci : List Instr} {clob : FlagMask} {vc : Bool} {va vb : BitVec n}
    {P : Tup Val [.bits n] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hz : z32 = true → ∀ h32 : n = 32,
      (∀ v, pc ≠ .vec v) ∧
      (∀ b0, pc = .imm b0 → (if b0 then h32 ▸ pa else h32 ▸ pb) ≠ .gpr rd) ∧
      ((∀ b0, pc ≠ .imm b0) → ¬(h32 ▸ pa = .gpr rd ∧ h32 ▸ pb = .gpr rd)))
    (hzrs : z32 = true → ([.bits n] : List Ty) = [.bits 32])
    (hc : withWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m) ×
        PArg Reg64 RegMm CondCode (.bits m))
      n (pa, pb) (fun w x => opSelectIns w pc x.1 x.2 rd) = some (ci, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pc.gprs ++ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hc' : x64Mach.PArgHolds s .bool pc vc) (ha : x64Mach.PArgHolds s (.bits n) pa va)
    (hb : x64Mach.PArgHolds s (.bits n) pb vb)
    (hwp : P (if vc then va else vb, ())) :
    OpZTarget h k z32 (.gpr rd, ()) (emitClean ci) clob P s post :=
  withWidth_elim hc fun w hn hw => by
    subst hn
    exact opPostW_z hwp hzrs (fun _ {_} _ => opSelect_spec w hw hrd hargs hc' ha hb)
      fun hz1 hw' {_} _ => by
        cases hw'; obtain ⟨hnv, himm, hboth⟩ := hz hz1 rfl
        cases pc with
        | vec v => exact absurd rfl (hnv v)
        | imm b0 => exact opSelect_zero32_spec (himm b0 rfl) hw hrd hargs hc' ha hb
        | flag _ | gpr _ =>
          exact opSelect_zero32_spec (fun _ ⟨h1, h2, h3⟩ => by
            cases h1; cases h2; cases h3; exact hboth (fun _ h => by cases h) ⟨rfl, rfl⟩)
            hw hrd hargs hc' ha hb

private theorem x64Op_ofBool_z {h : x64Mach.Host} {k : Nat} {z32 : Bool}
    {n : Nat} {pa : PArg Reg64 RegMm CondCode .bool} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va : Bool} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hzrs : z32 = true → ([.bits n] : List Ty) = [.bits 32])
    (hnw : x64BitWidths.contains n = true) (hc : opOfBoolIns pa rd = some (ci, clob))
    (ha : x64Mach.PArgHolds s .bool pa va) (hwp : P (BitVec.ofNat n va.toNat, ())) :
    OpZTarget h k z32 (.gpr rd, ()) (emitClean ci) clob P s post :=
  opPostZ_bits_fallsTo hwp
    (fun _ {_} _ => by
      rcases mem_x64BitWidths hnw with rfl | rfl | rfl | rfl <;>
        first | exact opOfBool_spec .W8 hc ha | exact opOfBool_spec .W16 hc ha
              | exact opOfBool_spec .W32 hc ha | exact opOfBool_spec .W64 hc ha)
    (fun hz1 => by
      have h32 := nat_eq_32_of_rs (hzrs hz1); subst h32
      exact ⟨rfl, fun {_} _ => opOfBool_zero32_spec hc ha⟩)

private theorem x64Op_bitcnt_z {h : x64Mach.Host} {k : Nat} {z32 : Bool}
    {n : Nat} (bk : BitcntKind) {pa : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va v : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hzrs : z32 = true → ([.bits n] : List Ty) = [.bits 32])
    (hc : withWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m)) n pa
      (fun w p => opBitcntIns w bk p rd) = some (ci, clob))
    (hrd : rd ∉ x64Scratch) (ha' : ∀ r ∈ pa.gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s (.bits n) pa va)
    (hv : ∀ (w : Width) (hn : n = w.bits), bk.eval w (hn ▸ va) = hn ▸ v)
    (hwp : P (v, ())) :
    OpZTarget h k z32 (.gpr rd, ()) (emitClean ci) clob P s post :=
  withWidth_elim hc fun w hn hw => by
    subst hn; have hveq := hv w rfl; dsimp only at hveq; rw [← hveq] at hwp
    exact opPostW_z hwp hzrs (fun _ {_} _ => opBitcnt_spec w bk hw hrd ha' ha)
      fun _ hw' {_} _ => by cases hw'; exact opBitcnt_zero32_spec bk hw ha' ha

private theorem x64Op_div_z {h : x64Mach.Host} {k : Nat} {z32 : Bool}
    {n : Nat} (isSigned isRem : Bool) {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hzrs : z32 = true → ([.bits n] : List Ty) = [.bits 32])
    (hc : withWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m) ×
        PArg Reg64 RegMm CondCode (.bits m)) n (pa, pb)
      (fun w (p, q) => opDivIns w isSigned isRem p q rd) = some (ci, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s (.bits n) pa va) (hb : x64Mach.PArgHolds s (.bits n) pb vb)
    (hcond : if isSigned then sdivDefined va vb = true else vb ≠ 0)
    (hwp : P (if isSigned then (if isRem then BitVec.srem va vb else BitVec.sdiv va vb)
              else (if isRem then va % vb else va / vb), ())) :
    OpZTarget h k z32 (.gpr rd, ()) (emitClean ci) clob P s post :=
  withWidth_elim hc fun w hn hw => by
    subst hn
    exact opPostW_z hwp hzrs (fun _ {_} _ => opDiv_spec w isSigned isRem hw hrd hargs ha hb hcond)
      fun _ hw' {_} _ => by
        cases hw'; exact opDiv_zero32_spec isSigned isRem hw hrd hargs ha hb hcond

private theorem fallsTo_prefetch (s : MachineData) (xh : PrefetchLevel) (a : AddrExpr) :
    Directive.FallsTo (ins (.prefetch xh a)) s (fun s' => s' = s) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp, Kraken.Effects.All]
  exact hk s rfl

private theorem x64Gpr_op_z {h : x64Mach.Host} {k : Nat} (z32 : Bool)
    {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hz : z32 = true → x64Gpr.zeroUpper32Op code pas dsts = true)
    (hzrs : z32 = true → rs = [.bits 32])
    (hc0 : x64Gpr.op code pas dsts vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    OpZTarget h k z32 dsts c clob P s post := by
  dsimp only [x64Gpr, x64Op] at hc0 hz
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  cases code
  all_goals first | no_opIns hc | skip
  case copy t | declassify t =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩
    cases t <;> try no_opIns hc
    · (delta x64OpIns at hc; try dsimp only at hc)
      exact opPostDst1_z_fallsTo' hwp (fun _ hc' => by cases hc') fun {_} _ => opCopyBool_spec hc ha
    · cases pd with
      | vec _ => no_opIns hc
      | gpr rd =>
        (delta x64OpIns at hc; try dsimp only at hc)
        exact x64Op_copyBits_z
          (fun hz1 h32 he => by subst h32 he; have hz' : (rd != rd) = true := hz hz1; simp at hz')
          hzrs hc ha hwp
  case add t | sub t | mul t =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩
    cases t <;> try no_opIns hc
    (cases pd <;> try no_opIns hc)
    (delta x64OpIns at hc; try dsimp only at hc); dsimp only [OpCode.wp, Ty.hasFloat, lift2] at hwp
    exact x64Op_bin_z _ hzrs hc (dst_gpr_not_sc hdst) (arg2_not_sc hargs) ha hb hwp
  case and t | or t | xor t =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩
    cases t <;> try no_opIns hc
    · (delta x64OpIns at hc; try dsimp only at hc)
      dsimp only [OpCode.wp, Ty.hasFloat, lift2] at hwp
      exact x64Op_boolBin_z _ _ _
        (by first | exact Bool.and_comm | exact Bool.or_comm | exact Bool.xor_comm)
        (fun dst src s0 => by
          first | exact fallsTo_and8 s0 dst src | exact fallsTo_or8 s0 dst src
                | exact fallsTo_xor8 s0 dst src)
        (by decide) hc hdst (arg2_not_sc hargs) ha hb hwp
    · (cases pd <;> try no_opIns hc)
      (delta x64OpIns at hc; try dsimp only at hc)
      dsimp only [OpCode.wp, Ty.hasFloat, lift2] at hwp
      exact x64Op_bin_z _ hzrs hc (dst_gpr_not_sc hdst) (arg2_not_sc hargs) ha hb hwp
  case neg t =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; cases t <;> try no_opIns hc
    (cases pd <;> try no_opIns hc); (delta x64OpIns at hc; try dsimp only at hc)
    exact withWidth_elim hc fun w hn hw => by
      subst hn; dsimp only [OpCode.wp, Ty.hasFloat, lift1] at hwp
      exact opPostW_z hwp hzrs (fun _ {_} _ => opNeg_spec w hw ha)
        fun _ hw' {_} _ => by cases hw'; exact opNeg_zero32_spec hw ha
  case not t =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; cases t <;> try no_opIns hc
    · (delta x64OpIns at hc; try dsimp only at hc)
      exact opPostDst1_z_fallsTo' hwp (fun _ hc' => by cases hc') fun {_} _ => opBoolNot_spec hc ha
    · (cases pd <;> try no_opIns hc); (delta x64OpIns at hc; try dsimp only at hc)
      exact withWidth_elim hc fun w hn hw => by
        subst hn; dsimp only [OpCode.wp, Ty.hasFloat, lift1] at hwp
        exact opPostW_z hwp hzrs (fun _ {_} _ => opNot_spec w hw ha)
          fun _ hw' {_} _ => by cases hw'; exact opNot_zero32_spec hw ha
  case shl t | lshr t | ashr t | rotl t | rotr t =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩
    cases t <;> try no_opIns hc
    (cases pd <;> try no_opIns hc)
    (delta x64OpIns at hc; try dsimp only at hc); dsimp only [OpCode.wp, Ty.hasFloat, lift2] at hwp
    exact x64Op_shift_z _ (fun hz1 h32 => by
      cases h32; have hz0 := hz hz1
      exact ⟨fun _ he => by cases he; exact Bool.false_ne_true hz0,
             fun cb he => by cases he; exact bne_iff_ne.mp hz0⟩)
      hzrs hc (dst_gpr_not_sc hdst) (arg2_not_sc hargs) ha hb hwp
  case fshl n | fshr n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    obtain ⟨ha, hb, hc'⟩ := trel3 hvs; rcases dsts with ⟨pd, ⟨⟩⟩
    (cases pd <;> try no_opIns hc); (delta x64OpIns at hc; try dsimp only at hc)
    exact x64Op_funnel_z _ (fun hz1 h32 => by
      cases h32; have hz0 := hz hz1
      refine ⟨fun _ he => by cases he; exact Bool.false_ne_true hz0, fun cb he => by
        cases he
        rcases Bool.or_eq_true_iff.mp (hz0 : (_ || _) = true) with hnz | hne
        · exact Or.inl (bne_iff_ne.mp hnz)
        · exact Or.inr fun he' => by cases he'; simp at hne⟩)
      hzrs hc (dst_gpr_not_sc hdst) (arg3_not_sc hargs) ha hb hc' hwp
  case bswap t =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; cases t <;> try no_opIns hc
    (cases pd <;> try no_opIns hc); (delta x64OpIns at hc; try dsimp only at hc)
    rename_i n _
    dsimp only [OpCode.wp, lift1] at hwp
    exact opPostZ_bits_fallsTo hwp
      (fun _ {_} _ => (@opBswap_spec _ _ n pa _ ci clob va s hc ha).2)
      (fun hz1 => by
        have h32 := nat_eq_32_of_rs (hzrs hz1); subst h32
        exact ⟨rfl, fun {_} _ => opBswap_zero32_spec hc ha⟩)
  case clz n | cls n | ctz n | popcnt n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; (cases pd <;> try no_opIns hc)
    (delta x64OpIns at hc; try dsimp only at hc); dsimp only [OpCode.wp] at hwp
    exact x64Op_bitcnt_z _ hzrs hc (dst_gpr_not_sc hdst)
      (fun r hr => hargs r (List.mem_append_left _ hr)) ha (fun _ hn => by subst hn; rfl) hwp
  case cmp co t m hm =>
    (cases t <;> try no_opIns hc); subst hm
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩
    (delta x64OpIns at hc; try dsimp only at hc); exact withWidth_elim hc fun w hn hw => by
      subst hn; dsimp only [OpCode.wp, Ty.hasFloat, liftCmp] at hwp
      exact opPostDst1_z_fallsTo' hwp (fun _ hc' => by cases hc')
        fun {_} _ => opCmp_spec w co hw (arg2_not_sc hargs) ha hb
  case select t =>
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases vs with ⟨vc, va, vb, ⟨⟩⟩
    obtain ⟨hc', ha, hb⟩ := trel3 hvs; rcases dsts with ⟨pd, ⟨⟩⟩
    cases t <;> try no_opIns hc
    cases pd with | vec _ => no_opIns hc | gpr rd =>
    (delta x64OpIns at hc; try dsimp only at hc); dsimp only [OpCode.wp, Ty.hasFloat] at hwp
    exact x64Op_select_z (fun hz1 h32 => by
      cases h32; have hz0 := hz hz1
      refine ⟨fun _ he => by cases he; exact Bool.false_ne_true hz0,
              fun b0 he h => by
                cases he
                have hz' : (match if b0 then pa else pb with
                  | .imm _ => true | .gpr rs => rs != rd | _ => false) = true := hz0
                rw [h] at hz'; simp at hz',
              fun hnot ⟨h1, h2⟩ => by
                cases pc with
                | vec _ => exact Bool.false_ne_true hz0
                | imm b0 => exact absurd rfl (hnot b0)
                | flag _ | gpr _ =>
                  cases h1; cases h2
                  have hz' : (!(rd == rd && rd == rd)) = true := hz0
                  simp at hz'⟩)
      hzrs hc (dst_gpr_not_sc hdst) (arg3_not_sc hargs) hc' ha hb hwp
  case zext m n | sext m n | trunc m n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; (cases pd <;> try no_opIns hc)
    (delta x64OpIns at hc; try dsimp only at hc); rename_i rd
    exact opPostZ_bits_fallsTo hwp
      (fun _ {_} _ => by
        first | exact (opZext_spec m n hc ha).2 | exact (opSext_spec m n hc ha).2
              | exact (opTrunc_spec m n hc ha).2)
      (fun hz1 => by
        have h32 := nat_eq_32_of_rs (hzrs hz1); subst h32; have hz0 := hz hz1
        first
        | exact ⟨rfl, fun {_} _ => opZext_zero32_spec m hc ha⟩
        | exact ⟨rfl, fun {_} _ => opSext_zero32_spec m hc ha⟩
        | (change (m == 64 && _) = true at hz0
           rcases Bool.and_eq_true_iff.mp hz0 with ⟨hm64, hz'⟩
           have hm64' : m = 64 := beq_iff_eq.mp hm64; subst hm64'
           have hne : pa ≠ .gpr rd := fun h => by subst h; simp at hz'
           exact ⟨rfl, fun {_} _ => opTrunc_zero32_spec hne hc ha⟩))
  case ofBool n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; (cases pd <;> try no_opIns hc)
    delta x64OpIns at hc; dsimp only at hc
    cases hnw : x64BitWidths.contains n with
    | false => rw [hnw] at hc; cases hc
    | true => rw [hnw] at hc; exact x64Op_ofBool_z hzrs hnw hc ha hwp
  case addc n | subb n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    obtain ⟨ha, hb, hc'⟩ := trel3 hvs; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    (delta x64OpIns at hc; try dsimp only at hc)
    exact withWideWidth_elim hc fun w hn hw => by
      subst hn; cases w <;> (first
        | cases hc
        | exact opPost2_z_fallsTo hwp fun {_} _ =>
            opAddc_spec _ (by first | exact .inl rfl | exact .inr rfl) hw
              (arg3_not_sc hargs) hdst ha hb hc'
        | exact opPost2_z_fallsTo hwp fun {_} _ =>
            opSubb_spec _ (by first | exact .inl rfl | exact .inr rfl) hw
              (arg3_not_sc hargs) hdst ha hb hc')
  case umulw n | smulw n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    (delta x64OpIns at hc; try dsimp only at hc)
    exact withWideWidth_elim hc fun w hn hw => by
      subst hn; cases w <;> (first
        | cases hc
        | exact opPost2_z_fallsTo hwp fun {_} _ =>
            opMulw_spec _ (by first | exact .inl rfl | exact .inr rfl) _ hw
              (arg2_not_sc hargs) hdst ha hb)
  case udiv n | sdiv n | urem n | srem n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩; (cases pd <;> try no_opIns hc)
    (delta x64OpIns at hc; try dsimp only at hc); dsimp only [OpCode.wp] at hwp
    exact x64Op_div_z _ _ hzrs hc (dst_gpr_not_sc hdst) (arg2_not_sc hargs) ha hb hwp.1 hwp.2
  case bitcast t1 t2 hb =>
    cases t1 with
    | bits m =>
      cases t2 with
      | bits n =>
        rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
        cases pd with
        | vec _ => no_opIns hc
        | gpr rd =>
          delta x64OpIns at hc; dsimp only at hc
          cases hnw : x64BitWidths.contains n with
          | false => rw [hnw] at hc; cases hc
          | true =>
            rw [hnw] at hc
            rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs; have hmn : m = n := hb; subst hmn
            exact x64Op_copyBits_z
              (fun hz1 h32 he => by
                subst h32 he; have hz' : (rd != rd) = true := hz hz1; simp at hz')
              hzrs hc ha (by dsimp only [OpCode.wp, toBits, ofBits, BitVec.cast] at hwp; exact hwp)
      | _ => no_opIns hc
    | _ => no_opIns hc
  case prefetch hint =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨⟩
    (delta x64OpIns at hc; try dsimp only at hc)
    cases pa with
    | vec _ => cases hc
    | gpr rs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (Directive.FallsTo.wp (fallsTo_prefetch s (x64PrefetchLevel hint)
          (atReg rs))) ?_
      rintro s' rfl
      exact ⟨⟨⟨(), hwp, .nil, trivial⟩, rfl⟩, Machine.Frame.refl _ _ _ _ _⟩
    | imm c =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ => ?_
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r11 c)) ?_
      rintro s1 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_prefetch _ (x64PrefetchLevel hint)
        (atReg .r11))) ?_
      rintro s2 rfl
      refine ⟨⟨⟨(), hwp, .nil, trivial⟩, rfl⟩,
        x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ .r11 r _
          (ne_of_not_mem_x64Scratch hr).2.symm)
          rfl (updFlags_of_status_eq rfl _)⟩

theorem x64Gpr_op_spec {h : x64Mach.Host} {k : Nat} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64Gpr.op code pas dsts vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (tupDstGprs dsts ++ x64Scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  fun hinf kont =>
    x64Gpr_op_z false (fun h => by cases h) (fun h => by cases h) hc0 hargs hdst hvs hwp hinf
      fun s' ⟨⟨rvs, hp, htr, _⟩, hm⟩ hfr => kont s' ⟨⟨rvs, hp, htr⟩, hm⟩ hfr

theorem x64Gpr_op_zero32 {h : x64Mach.Host} {k : Nat} {sig : List Ty}
    {code : OpCode sig [.bits 32]} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [.bits 32]} {rd : Reg64} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val [.bits 32] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hz : x64Gpr.zeroUpper32Op code pas dsts = true)
    (hc0 : x64Gpr.op code pas dsts vh = some (c, clob)) (hd : dsts = (.gpr rd, ()))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hrd : rd ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec 32, P (rv, ()) ∧ s'.regs.get64 rd = rv.setWidth 64) ∧
        s'.dmem = s.dmem) post := by
  subst hd
  exact fun hinf kont =>
    x64Gpr_op_z true (fun _ => hz) (fun _ => rfl) hc0 hargs
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hrd)
      hvs hwp hinf
      fun s' ⟨⟨rvs, hp, _, hzv⟩, hm⟩ hfr => by
        rcases rvs with ⟨rv, ⟨⟩⟩; dsimp only [OpZPost] at hzv
        exact kont s' ⟨⟨rv, hp, hzv rfl rfl⟩, hm⟩ hfr

private theorem aluMem_kind_eval {n : Nat} {k : AluBinKind}
    {code : OpCode [.bits n, .bits n] [.bits n]} {memRhs : Bool}
    {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    (hk : x64AluMemKind? code = some k) (hcm : (memRhs || k.isComm) = true)
    (hwp : code.wp (if memRhs then (vb, va, ()) else (va, vb, ())) P) :
    P (k.eval vb va, ()) := by
  have hk_comm : memRhs = false → k.isComm = true := by
    intro hm; subst hm; simpa using hcm
  cases code
  all_goals first
    | exact none_ne_some (rfl : x64AluMemKind? _ = none) hk
    | (cases hk; dsimp only [OpCode.wp, Ty.hasFloat, lift2] at hwp
       cases hm : memRhs <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hwp
       · first | (rw [AluBinKind.comm_eq (hk_comm hm)]; exact hwp)
               | exact absurd (hk_comm hm) (by decide)
       · exact hwp)

private theorem aluMem_close {E Z : Prop} (s : MachineData) (rd : Reg64) (st : StatusFlags)
    {w : Width} {rv' : BitVec 64} {rv : BitVec w.bits}
    (h1 : rv'.setWidth w.bits = rv) (hz : Z → rv' = rv.setWidth 64) :
    (True ∧ ∃ rv0 status,
      rv0.setWidth w.bits = rv ∧ (Z → rv0 = rv.setWidth 64) ∧
      ({ s with regs := s.regs.set64 rd rv', status := st } : MachineData) =
        { s with regs := s.regs.set64 rd rv0, status := status }) ∨ E :=
  Or.inl ⟨trivial, rv', st, h1, hz, rfl⟩

local macro "close_aluMem_z" : tactic => `(tactic|
  (refine aluMem_close _ _ _ ?_ (fun h => by cases h <;> exact BitVec.zeroExtend_eq_setWidth)
   first | exact replaceLow_setWidth_le (by decide) _ _
         | (rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide),
             BitVec.setWidth_eq]; done)
         | exact BitVec.setWidth_eq _))

private theorem wp_aluBinMem_z [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (k : AluBinKind) (hk : ¬ (k = .mul ∧ w = .W8)) (s : MachineData) (rd : Reg64)
    (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [aluBinIns w k rd (.regOrMem (.mem addr))] (fun s' =>
      ∃ rv status,
        rv.setWidth w.bits = k.eval ((s.regs.get64 rd).setWidth w.bits) va ∧
        (w = .W32 → rv = (k.eval ((s.regs.get64 rd).setWidth w.bits) va).setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := status }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases k with
  | add | sub =>
    cases w <;> simp only [aluBinIns, regW, t_step_simp, MachineData.load,
      Kraken.Effects.All_require_read_access, haddr, hi, Reg64s.set] <;>
      simp only [AluBinKind.eval, Width.bits] <;> (try rw [BitVec.add_comm]) <;> close_aluMem_z
  | and | or | xor =>
    cases w with
    | W8 | W16 =>
      simp only [aluBinIns, regW, t_step_simp, MachineData.load,
        Kraken.Effects.All_require_read_access, haddr, hi, Reg64s.set, Kraken.Effects.All]
      intro _; refine aluMem_close s rd _ ?_ (fun h => by cases h)
      exact replaceLow_setWidth_le (by decide) _ _
    | W32 =>
      simp only [aluBinIns, regW, t_step_simp, MachineData.load,
        Kraken.Effects.All_require_read_access, haddr, hi, Reg64s.set, Kraken.Effects.All]
      intro _; refine aluMem_close s rd _ ?_ fun _ => BitVec.zeroExtend_eq_setWidth
      dsimp only [AluBinKind.eval, Width.bits]
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide),
        BitVec.setWidth_eq]
    | W64 =>
      simp only [aluBinIns, regW, t_step_simp, MachineData.load,
        Kraken.Effects.All_require_read_access, haddr, hi, Reg64s.set, Kraken.Effects.All]
      intro _; refine aluMem_close s rd _ ?_ (fun h => by cases h)
      exact BitVec.setWidth_eq _
  | mul =>
    cases w with
    | W8 => exact absurd ⟨rfl, rfl⟩ hk
    | W16 | W32 | W64 =>
      simp only [aluBinIns, regW, t_step_simp, MachineData.load,
        Kraken.Effects.All_require_read_access, haddr, hi, Reg64s.set, Kraken.Effects.All]
      intro _ _ _ _; simp only [AluBinKind.eval, Width.bits]; close_aluMem_z

private theorem not_mem_of_contains_false {r : Reg64} :
    ∀ {xs : List Reg64}, xs.contains r = false → r ∉ xs
  | [], _ => List.not_mem_nil
  | y :: ys, h => fun hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp only [List.contains, List.elem, (beq_reg64_iff r r).2 rfl] at h
      cases h
    · cases he : r == y <;> simp only [List.contains, List.elem, he] at h
      · exact not_mem_of_contains_false h hm'
      · cases h

private theorem x64AluMem_z {h : x64Mach.Host} {k n : Nat} (z32 : Bool) {memRhs : Bool}
    {code : OpCode [.bits n, .bits n] [.bits n]} {a : AddrArg Reg64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64} {c : List Directive}
    {clob : FlagMask} {va vb : BitVec n} {P : Tup Val [.bits n] → Prop} {s : MachineData}
    {post : MachineState → Prop}
    (hz : z32 = true → n = 32)
    (hc0 : x64Gpr.aluMem n code memRhs a pb rd = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hrd : rd ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb)
    (hwp : code.wp (if memRhs then (vb, va, ()) else (va, vb, ())) P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec n, P (rv, ()) ∧
        GprHolds (s'.regs.get64 rd) (.bits n) rv ∧
        (z32 = true → s'.regs.get64 rd = rv.setWidth 64)) ∧ s'.dmem = s.dmem) post := by
  dsimp only [x64Gpr, x64AluMem] at hc0
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64AluMemIns at hc
  cases hva : x64AddrValid a with
  | false => rw [hva] at hc; cases hc
  | true =>
  rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  cases hk? : x64AluMemKind? code with
  | none => rw [hk?] at hc; cases hc
  | some kd =>
    rw [hk?] at hc; dsimp only at hc
    split at hc
    · cases hc
    rename_i hbad
    have hcm : (memRhs || kd.isComm) = true := by
      cases hb : (memRhs || kd.isComm)
      · exact False.elim (hbad (by simp [hb]))
      · rfl
    have hmul8 : ¬ (kd = .mul ∧ n = 8) := fun ⟨h1, h2⟩ => by
      subst h1 h2; exact hbad (by simp)
    refine withWidth_elim hc fun w hn hw => ?_
    subst hn
    have hk_ne : ¬ (kd = .mul ∧ w = .W8) := fun ⟨h1, h2⟩ => hmul8 ⟨h1, by subst h2; rfl⟩
    have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_left _ hr)
    have hres_p : P (kd.eval vb va, ()) := aluMem_kind_eval hk? hcm hwp
    have runAfterPre (preMov : List Directive) (vb' : BitVec w.bits)
        (hpre : ∀ [Host] (E : Int64 → MachineData → Prop),
          _root_.Program.wp preMov (fun s1 =>
            (s1.regs.get64 rd).setWidth w.bits = vb' ∧
            (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
            (∀ r ∈ a.regs, s1.regs.get64 r = s.regs.get64 r) ∧
            s1.dmem = s.dmem ∧ s1.zmms = s.zmms) E s)
        (hc_eq : emitClean ci =
          preMov ++ (addrToExpr a).1 ++ [aluBinIns w kd rd (.regOrMem (.mem (addrToExpr a).2.1))])
        (hcl_eq : clob = maskAll) (hvb' : vb' = vb) :
        x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) (rd :: x64Scratch) [] clob s
          (fun s' => (∃ rv : BitVec w.bits, P (rv, ()) ∧
            GprHolds (s'.regs.get64 rd) (.bits w.bits) rv ∧
            (z32 = true → s'.regs.get64 rd = rv.setWidth 64)) ∧ s'.dmem = s.dmem) post := by
      subst hvb' hcl_eq; rw [hc_eq]
      have hrd10 := (ne_of_not_mem_x64Scratch hrd).1
      refine x64_fallsTo_of_wp fun {_} _ => ?_
      rw [List.append_assoc]
      refine Program.wp.append (hpre _) ?_
      rintro s1 ⟨hrd1, hr1, hra1, hm1, hz1⟩
      refine Program.wp.append (wp_addrToExpr s1 s a ha hra1) ?_
      rintro s2 ⟨_, hr2, hm2, hz2, haddr2, _⟩
      refine Program.wp.mono (wp_aluBinMem_z w kd hk_ne s2 rd _ (a.eval s.regs.get64) va
        (fun {_} p => haddr2 s2.regs (fun _ _ => rfl) p) (hm2 ▸ hm1 ▸ hlv)) ?_
      rintro s3 ⟨rv, st, hrv, hrvz, rfl⟩
      have hrd2 : (s2.regs.get64 rd).setWidth w.bits = vb' := by rw [hr2 rd hrd10, hrd1]
      rw [hrd2] at hrv hrvz
      refine ⟨⟨⟨kd.eval vb' va, hres_p, (GprHolds.bits_iff w _ _).2 (by
          rw [Reg64s.get64_set64_same, hrv]),
          fun hz1' => by
            have hbits := hz hz1'
            have hw32 : w = .W32 := by cases w <;> simp [Width.bits] at hbits; rfl
            rw [Reg64s.get64_set64_same, hrvz hw32]⟩, hm2.trans hm1⟩,
        x64_frame_of_eq ?_ (hz2.trans hz1) (updFlags_maskAll _ _)⟩
      intro r hr; rw [List.mem_cons, not_or] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        hr2 r (ne_of_not_mem_x64Scratch hr.2).1, hr1 r hr.1]
    have runSingle (d : Directive) (vb' : BitVec w.bits) (hvb' : vb' = vb)
        (hcont : a.regs.contains rd = false)
        (hc_eq : emitClean ci =
          [d] ++ (addrToExpr a).1 ++ [aluBinIns w kd rd (.regOrMem (.mem (addrToExpr a).2.1))])
        (hcl_eq : clob = maskAll)
        (hft : ∀ [Host] (E : Int64 → MachineData → Prop), _root_.Program.wp [d] (fun s1 =>
          ∃ rv : BitVec 64, rv.setWidth w.bits = vb' ∧ s1 = { s with regs := s.regs.set64 rd rv })
          E s) :
        x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) (rd :: x64Scratch) [] clob s
          (fun s' => (∃ rv : BitVec w.bits, P (rv, ()) ∧
            GprHolds (s'.regs.get64 rd) (.bits w.bits) rv ∧
            (z32 = true → s'.regs.get64 rd = rv.setWidth 64)) ∧ s'.dmem = s.dmem) post := by
      have hno : ∀ r ∈ a.regs, r ≠ rd := fun r hr h' => by
        subst h'; exact not_mem_of_contains_false hcont hr
      refine runAfterPre [d] vb' (fun {_} _ => Program.wp.mono (hft _) ?_) hc_eq hcl_eq hvb'
      rintro s1 ⟨rv, hrv, rfl⟩
      exact ⟨by rw [Reg64s.get64_set64_same, hrv],
        fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm,
        fun r hr => Reg64s.get64_set64_of_ne _ rd r _ (hno r hr).symm, rfl, rfl⟩
    cases pb with
    | vec _ => simp at hw
    | gpr rs =>
      dsimp only at hw
      by_cases hrr : rs == rd
      · simp only [hrr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
        rcases hw with ⟨rfl, rfl⟩
        refine runAfterPre [] vb (fun _ => _root_.Program.wp_nil ⟨?_, fun _ _ => rfl,
          fun _ _ => rfl, rfl, rfl⟩)
          (by simp [emitClean_append, emitClean_cons, emitClean_nil, addrToExpr, aluBinIns]) rfl rfl
        have hrs := (beq_reg64_iff rs rd).1 hrr; subst hrs; exact hpb.2
      · simp only [hrr, Bool.false_eq_true, ↓reduceIte] at hw
        cases hcont : a.regs.contains rd with
        | true => simp [hcont] at hw
        | false =>
          simp only [hcont, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
          rcases hw with ⟨rfl, rfl⟩
          exact runSingle (movW w rd rs) vb rfl hcont
            (by simp [emitClean_append, emitClean_cons, emitClean_nil, addrToExpr, movW, aluBinIns])
            rfl fun {_} _ => Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s rd rs))
              fun _ rfl => ⟨_, by rw [setWidth_movWVal, hpb.2], rfl⟩
    | imm cb =>
      dsimp only at hw; rcases hpb with rfl
      cases hcont : a.regs.contains rd with
      | true => simp [hcont] at hw
      | false =>
        simp only [hcont, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
        rcases hw with ⟨rfl, rfl⟩
        exact runSingle (moviD rd (cb.setWidth 64)) cb rfl hcont
          (by simp [emitClean_append, emitClean_cons, emitClean_nil, addrToExpr, moviD, aluBinIns])
          rfl fun {_} _ =>
            Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (cb.setWidth 64)))
              fun _ rfl => ⟨_, setWidth_64_setWidth w cb, rfl⟩

theorem x64Gpr_aluMem_spec {h : x64Mach.Host} {k n : Nat} {memRhs : Bool}
    {code : OpCode [.bits n, .bits n] [.bits n]} {a : AddrArg Reg64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64} {c : List Directive}
    {clob : FlagMask} {va vb : BitVec n} {P : Tup Val [.bits n] → Prop} {s : MachineData}
    {post : MachineState → Prop}
    (hc0 : x64Gpr.aluMem n code memRhs a pb rd = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hrd : rd ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb)
    (hwp : code.wp (if memRhs then (vb, va, ()) else (va, vb, ())) P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec n, P (rv, ()) ∧
        GprHolds (x64Mach.getGpr s' rd) (.bits n) rv) ∧ x64Mach.mem s' = x64Mach.mem s) post :=
  fun hinf kont =>
    x64AluMem_z false (fun h => by cases h) hc0 hregs hrd hlv hpb hwp hinf
      fun s' ⟨⟨rv, hp, hg, _⟩, hm⟩ hfr => kont s' ⟨⟨rv, hp, hg⟩, hm⟩ hfr

theorem x64Gpr_aluMem_zero32 (_ : x64Gpr.zeroUpper32AluMem = true)
    {h : x64Mach.Host} {k : Nat} {memRhs : Bool}
    {code : OpCode [.bits 32, .bits 32] [.bits 32]} {a : AddrArg Reg64}
    {pb : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64} {c : List Directive}
    {clob : FlagMask} {va vb : BitVec 32} {P : Tup Val [.bits 32] → Prop} {s : MachineData}
    {post : MachineState → Prop}
    (hc0 : x64Gpr.aluMem 32 code memRhs a pb rd = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hrd : rd ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits 32) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits 32) pb vb)
    (hwp : code.wp (if memRhs then (vb, va, ()) else (va, vb, ())) P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec 32, P (rv, ()) ∧
        x64Mach.getGpr s' rd = rv.setWidth 64) ∧ x64Mach.mem s' = x64Mach.mem s) post :=
  fun hinf kont =>
    x64AluMem_z true (fun _ => rfl) hc0 hregs hrd hlv hpb hwp hinf
      fun s' ⟨⟨rv, hp, _, hz⟩, hm⟩ hfr => kont s' ⟨⟨rv, hp, hz rfl⟩, hm⟩ hfr

theorem x64Gpr_jnzMem_spec {h : x64Mach.Host} {k j : Nat} {a : AddrArg Reg64} {inv : Bool}
    {l : Sym} {c : List Directive} {clob : FlagMask} {v8 : BitVec 8} {b : Bool}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64Gpr.jnzMem a inv l = some (c, clob))
    (hinf : c.IsInfixAt (x64Mach.prog h) k) (hj : x64Mach.labelAddr h l = x64Mach.addrOf h j)
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits 8) (a.eval (x64Mach.getGpr s)) = some v8)
    (hv8 : v8 = BitVec.ofNat 8 b.toNat)
    (hk : ∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] clob →
      x64Mach.mem s' = x64Mach.mem s →
      ((if inv then !b else b) = true → x64Mach.Run h j s' post) ∧
      ((if inv then !b else b) = false → x64Mach.Run h (k + c.length) s' post)) :
    x64Mach.Run h k s post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64JnzMemIns at hc; dsimp only at hc
  have hva : x64AddrValid a = true := by
    cases hv : x64AddrValid a
    · rw [hv] at hc; cases hc
    · rfl
  simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl⟩
  let cc : CondCode := if inv then .z else .nz
  let preCmp := (addrToExpr a).1 ++ [ins8 (.cmp (.mem (addrToExpr a).2.1) (immBitsOp .W8 0#8))]
  have hc_eq : emitClean ((addrToExprIns a).1 ++
      [x64InsI .W8 (.cmp (.mem (addrToExprIns a).2.1) (immBitsOp .W8 0#8)),
       x64InsI .W64 (.jcc cc l)]) = preCmp ++ [ins (.jcc cc l)] := by
    rw [emitClean_append, emitClean_cons, emitClean_cons, emitClean_nil]
    exact (List.append_assoc _ [_] [_]).symm
  rw [hc_eq] at hinf hk
  obtain ⟨hinfPre, hinfJcc⟩ := List.IsInfixAt.append hinf
  have hwPre : _root_.Program.wp preCmp (fun s2 =>
      (∀ r, r ∉ x64Scratch → s2.regs.get64 r = s.regs.get64 r) ∧
      s2.dmem = s.dmem ∧ s2.zmms = s.zmms ∧ s2.status = subFlags v8 0#8)
      (fun _ _ => False) s := by
    refine Program.wp.append (wp_addrToExpr s s a ha fun _ _ => rfl) ?_
    rintro s1 ⟨_, hr1, hm1, hz1, haddr1, _⟩
    refine Program.wp.mono (wp_cmp_mem_imm .W8 s1 _ (a.eval s.regs.get64) v8 0#8
      (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
    rintro s2 rfl
    exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, rfl⟩
  refine Program.wp.eventually hwPre hinfPre ?_ (fun _ _ hf => hf.elim)
  rintro s2 ⟨hr2, hm2, hz2, hst2⟩
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hinfJcc) ?_
  simp only [t_step_simp]
  have hfr : x64Mach.Frame x64Gpr.condReads s s2 x64Scratch [] maskAll :=
    x64_frame_of_eq hr2 hz2 (updFlags_maskAll s s2)
  have hrun := hk s2 hfr hm2
  have hlab : Kraken.Labels.label! l = Host.addrOf j := hj
  have hlen : k + (preCmp ++ [ins (.jcc cc l)]).length = k + preCmp.length + 1 := by
    simp; omega
  have hcond : cc.interp s2.status = if inv then !b else b := by
    rw [hst2, hv8]
    cases inv <;> cases b <;> rfl
  cases hb' : (if inv then !b else b) with
  | true =>
    have hcc : cc.interp s2.status = true := hcond.trans hb'
    simp only [hcc, ↓reduceIte, Kraken.Effects.All, hlab]
    exact hrun.1 hb'
  | false =>
    have hcc : cc.interp s2.status = false := hcond.trans hb'
    simp only [hcc, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, ← hlen]
    exact hrun.2 hb'

private def rmwKindEval {n : Nat} : RmwKind → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .and, a, b => a &&& b
  | .or,  a, b => a ||| b
  | .xor, a, b => a ^^^ b

private theorem rmwOp_close {P E : Prop} (hP : P) (s : MachineData) (st : StatusFlags)
    {dm1 dm2 : Mem 64} (hdm : dm1 = dm2) :
    (P ∧ ∃ status : StatusFlags,
      ({ s with status := st, dmem := dm1 } : MachineData) =
        { s with status := status, dmem := dm2 }) ∨ E :=
  Or.inl ⟨hP, st, by cases s; rw [hdm]⟩

private theorem rmwIncDec_close {P E : Prop} (hP : P) (s : MachineData)
    {st : StatusFlags} {dm1 dm2 : Mem 64}
    (hdm : dm1 = dm2) (hst : st.cf = s.status.cf) :
    (P ∧ ∃ status : StatusFlags, status.cf = s.status.cf ∧
      ({ s with status := st, dmem := dm1 } : MachineData) =
        { s with status := status, dmem := dm2 }) ∨ E :=
  Or.inl ⟨hP, st, hst, by cases s; rw [hdm]⟩

private theorem wp_rmwMem_op_reg [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (k : RmwKind) (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64)
    (va vb : BitVec w.bits) (ry : Reg64) (hry : (s.regs.get64 ry).setWidth w.bits = vb)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    let dm' := storeMem s.dmem (.bits w.bits) addrVal (rmwKindEval k va vb)
    _root_.Program.wp [.instr (rmwMemI w k addr (.reg (regW w ry)))] (fun s' =>
      ∃ status, s' = { s with status := status, dmem := dm' }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases k with
  | add | sub =>
    cases w <;> (delta rmwMemI rmwKindEval; dsimp only) <;> simp only [regW, t_step_simp,
      MachineData.load, MachineData.store, Kraken.Effects.All_require_read_access,
      Kraken.Effects.All_require_write_access, haddr, hi, storeMem_width_eq s.dmem _] <;>
      refine rmwOp_close trivial s _ ?_ <;>
      first | (simp only [hry, BitVec.add_comm]; done) | (simp only [hry]; done)
            | (rw [← hry]; (try rw [BitVec.add_comm]); dsimp only [Width.bits]
               rw [BitVec.setWidth_eq])
  | and | or | xor =>
    cases w <;> (delta rmwMemI rmwKindEval; dsimp only) <;> simp only [regW, t_step_simp,
      MachineData.load, MachineData.store, Kraken.Effects.All_require_read_access,
      Kraken.Effects.All_require_write_access, haddr, hi, storeMem_width_eq s.dmem _,
        Kraken.Effects.All] <;>
      intro _ <;> refine rmwOp_close trivial s _ ?_ <;>
      first | (simp only [hry]; done)
            | (rw [← hry]; dsimp only [Width.bits]; rw [BitVec.setWidth_eq])

private theorem wp_rmwMem_op_imm [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (k : RmwKind) (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64)
    (va cy : BitVec w.bits)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    let dm' := storeMem s.dmem (.bits w.bits) addrVal (rmwKindEval k va cy)
    _root_.Program.wp [.instr (rmwMemI w k addr (immBitsOp w cy))] (fun s' =>
      ∃ status, s' = { s with status := status, dmem := dm' }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  have htr : (cy.signExtend 64).truncate w.bits = cy :=
    truncate_signExtend_64 (width_bits_le_64 w) cy
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases k with
  | add | sub =>
    cases w <;> (delta rmwMemI rmwKindEval; dsimp only) <;> simp only [immBitsOp, t_step_simp,
      Int64.toBitVec_ofBitVec, htr, MachineData.load, MachineData.store,
      Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access, haddr, hi,
      storeMem_width_eq s.dmem _] <;>
      (refine rmwOp_close trivial s _ ?_; first | rfl | simp only [BitVec.add_comm])
  | and | or | xor =>
    cases w <;> (delta rmwMemI rmwKindEval; dsimp only) <;> simp only [immBitsOp, t_step_simp,
      Int64.toBitVec_ofBitVec, htr, MachineData.load, MachineData.store,
      Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access, haddr, hi,
      storeMem_width_eq s.dmem _, Kraken.Effects.All] <;>
      intro _ <;> (refine rmwOp_close trivial s _ ?_; rfl)

private theorem wp_rmwMem_incDec [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (isInc : Bool) (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    let v' := if isInc then va + 1#w.bits else va - 1#w.bits
    let dm' := storeMem s.dmem (.bits w.bits) addrVal v'
    _root_.Program.wp [insW w (if isInc then .inc (.mem addr) else .dec (.mem addr))]
      (fun s' => ∃ status, status.cf = s.status.cf ∧
        s' = { s with status := status, dmem := dm' }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases isInc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    cases w <;>
    simp only [insW, t_step_simp, MachineData.load, MachineData.store,
      Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access, haddr, hi,
      storeMem_width_eq s.dmem _] <;>
    exact rmwIncDec_close trivial s rfl (by simp only [StatusFlags.from_result])

private theorem addrToExpr_maskNone (a : AddrArg Reg64) : (addrToExpr a).2.2 = maskNone := by
  cases a <;> simp only [addrToExpr, addrToExprIns] <;>
    first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem x64Gpr_rmwMem_spec {h : x64Mach.Host} {k n : Nat}
    {code : OpCode [.bits n, .bits n] [.bits n]} {a : AddrArg Reg64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec n} {P : Tup Val [.bits n] → Prop} {s : MachineData}
    {post : MachineState → Prop}
    (hc0 : x64Gpr.rmwMem n code a pb = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (_hok : storeOk (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)))
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) (hwp : code.wp (va, vb, ()) P) :
    x64Mach.FallsTo x64Gpr.condReads h k c x64Scratch [] clob s
      (fun s' => ∃ rv : BitVec n, P (rv, ()) ∧
        x64Mach.mem s' =
          storeMem (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) rv) post := by
  dsimp only [x64Gpr, x64RmwMem] at hc0
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64RmwMemIns at hc
  cases hva : x64AddrValid a with
  | false => rw [hva] at hc; cases hc
  | true =>
  rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  cases hk? : x64RmwKind? code with
  | none => rw [hk?] at hc; cases hc
  | some kd =>
    rw [hk?] at hc; dsimp only at hc
    have hp_match : P (rmwKindEval kd va vb, ()) := by
      cases code
      all_goals first | exact none_ne_some (rfl : x64RmwKind? _ = none) hk? | (cases hk?; exact hwp)
    refine withWidth_elim hc fun w hn hw => ?_
    subst hn
    have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_left _ hr)
    have runRmwTail (tail : List Directive) (cl : FlagMask) (want : BitVec w.bits)
        (hwant : P (want, ())) (hc_eq : emitClean ci = (addrToExpr a).1 ++ tail) (hcl : clob = cl)
        (htail : ∀ (s1 : MachineData),
          (∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r) → s1.dmem = s.dmem →
          ∀ (haddr1 : ∀ (regs' : Reg64s) (_ : ∀ r ∈ .r10 :: a.regs, regs'.get64 r = s1.regs.get64 r)
            [Kraken.Labels] (p : Std.Rco Int64),
            (@AddrExpr.interp _ ⟨.W64⟩ (addrToExpr a).2.1 regs' p).zeroExtend 64 =
              a.eval s.regs.get64) [Host] (E : Int64 → MachineData → Prop),
          _root_.Program.wp tail (fun s2 =>
            (∀ r, r ∉ x64Scratch → s2.regs.get64 r = s1.regs.get64 r) ∧
            s2.dmem = storeMem s1.dmem (.bits w.bits) (a.eval s.regs.get64) want ∧
            s2.zmms = s1.zmms ∧
            ∀ cc, (x64CondReads cc).disjoint cl = true →
              x64Mach.evalCond s2 cc = x64Mach.evalCond s1 cc) E s1) :
        x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) x64Scratch [] clob s
          (fun s' => ∃ rv : BitVec w.bits, P (rv, ()) ∧
            x64Mach.mem s' =
              storeMem (x64Mach.mem s) (.bits w.bits) (a.eval (x64Mach.getGpr s)) rv) post := by
      subst hcl; rw [hc_eq]
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.append (wp_addrToExpr s s a ha fun _ _ => rfl) ?_
      rintro s1 ⟨_, hr1, hm1, hz1, haddr1, hf1⟩
      refine Program.wp.mono (htail s1 hr1 hm1 haddr1 _) ?_
      rintro s2 ⟨hr2, hm2, hz2, hfc2⟩
      refine ⟨⟨_, hwant, hm2.trans (hm1 ▸ rfl)⟩, x64_frame_of_eq
        (fun r hr => (hr2 r hr).trans (hr1 r (ne_of_not_mem_x64Scratch hr).1)) (hz2.trans hz1)
        fun cc hd => (hfc2 cc hd).trans
          (hf1 cc (by rw [addrToExpr_maskNone]; exact FlagMask.disjoint_none _))⟩
    cases pb with
    | vec _ => dsimp only at hw; simp at hw
    | gpr ry =>
      dsimp only at hw; simp only [Option.some.injEq, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      have hry10 :=
        (ne_of_not_mem_x64Scratch (hregs ry (List.mem_append_right _ List.mem_cons_self))).1
      exact runRmwTail [.instr (rmwMemI w kd (addrToExpr a).2.1 (.reg (regW w ry)))] maskAll _
        hp_match (by simp [emitClean_append, emitClean_cons, emitClean_nil, addrToExpr]) rfl
        fun s1 hr1 hm1 haddr1 {_} _ =>
          Program.wp.mono (wp_rmwMem_op_reg w kd s1 _ (a.eval s.regs.get64) va vb ry
            (by rw [hr1 ry hry10, hpb.2]) (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p)
            (hm1 ▸ hlv))
            (by rintro s2 ⟨st, rfl⟩; exact ⟨fun _ _ => rfl, rfl, rfl, updFlags_maskAll _ _⟩)
    | imm cy =>
      dsimp only at hw; rcases hpb with rfl
      have go_incDec (isInc : Bool)
          (hstep : rmwKindEval kd va cy = if isInc then va + 1#w.bits else va - 1#w.bits)
          (hw' : (some ((addrToExprIns a).1 ++
              [x64InsI w (if isInc then .inc (.mem (addrToExprIns a).2.1) else
                .dec (.mem (addrToExprIns a).2.1))], maskDecInc) :
            Option (List Instr × FlagMask)) = some (ci, clob)) :
          x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) x64Scratch [] clob s
            (fun s' => ∃ rv : BitVec w.bits, P (rv, ()) ∧
              x64Mach.mem s' =
                storeMem (x64Mach.mem s) (.bits w.bits) (a.eval (x64Mach.getGpr s)) rv)
            post := by
        simp only [Option.some.injEq, Prod.mk.injEq] at hw'; rcases hw' with ⟨rfl, rfl⟩
        rw [hstep] at hp_match
        exact runRmwTail
          [insW w (if isInc then .inc (.mem (addrToExpr a).2.1) else
            .dec (.mem (addrToExpr a).2.1))]
          maskDecInc _ hp_match
          (by simp [emitClean_append, emitClean_cons, emitClean_nil, addrToExpr]; rfl)
          rfl fun s1 _ hm1 haddr1 {_} _ =>
            Program.wp.mono (wp_rmwMem_incDec w isInc s1 _ (a.eval s.regs.get64) va
              (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv))
              (by rintro s2 ⟨st, hcf, rfl⟩
                  exact ⟨fun _ _ => rfl, rfl, rfl, updFlags_maskDecInc hcf⟩)
      split at hw
      · rename_i hinc
        have hstep : rmwKindEval kd va cy = va + 1#w.bits := by
          cases kd <;> simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true,
            reduceCtorEq, false_and, or_false, false_or, true_and] at hinc
          · delta rmwKindEval; dsimp only; rw [hinc]
          · delta rmwKindEval; dsimp only; rw [hinc, BitVec.sub_eq_add_neg, BitVec.neg_neg]
        exact go_incDec true (by simp [hstep]) hw
      · split at hw
        · rename_i hdec
          have hstep : rmwKindEval kd va cy = va - 1#w.bits := by
            cases kd <;> simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true,
              reduceCtorEq, false_and, or_false, false_or, true_and] at hdec
            · delta rmwKindEval; dsimp only; rw [hdec, BitVec.sub_eq_add_neg]
            · delta rmwKindEval; dsimp only; rw [hdec]
          exact go_incDec false (by simp [hstep]) hw
        · split at hw
          · simp only [Option.some.injEq, Prod.mk.injEq] at hw; rcases hw with ⟨rfl, rfl⟩
            exact runRmwTail [.instr (rmwMemI w kd (addrToExpr a).2.1 (immBitsOp w cy))] maskAll _
              hp_match (by simp [emitClean_append, emitClean_cons, emitClean_nil, addrToExpr]) rfl
              fun s1 _ hm1 haddr1 {_} _ =>
                Program.wp.mono (wp_rmwMem_op_imm w kd s1 _ (a.eval s.regs.get64) va cy
                  (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv))
                  (by rintro s2 ⟨st, rfl⟩; exact ⟨fun _ _ => rfl, rfl, rfl, updFlags_maskAll _ _⟩)
          · simp only [Option.some.injEq, Prod.mk.injEq] at hw; rcases hw with ⟨rfl, rfl⟩
            exact runRmwTail [moviD .r11 (cy.setWidth 64),
                .instr (rmwMemI w kd (addrToExpr a).2.1 (.reg (regW w .r11)))]
              maskAll _ hp_match
              (by simp [emitClean_append, emitClean_cons, emitClean_nil, addrToExpr, moviD]) rfl
              fun s1 _ hm1 haddr1 {_} _ =>
                Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s1 .r11 (cy.setWidth 64)))
                  (by
                    rintro s2 rfl
                    have hregs11 : ∀ r ∈ .r10 :: a.regs,
                        (s1.regs.set64 .r11 (cy.setWidth 64)).get64 r = s1.regs.get64 r := by
                      intro r hr; rcases List.mem_cons.mp hr with rfl | hr
                      · exact Reg64s.get64_set64_of_ne _ .r11 .r10 _ (by decide)
                      · exact Reg64s.get64_set64_of_ne _ .r11 r _
                          (ne_of_not_mem_x64Scratch (ha r hr)).2.symm
                    have hcy11 : ((s1.regs.set64 .r11 (cy.setWidth 64)).get64 .r11).setWidth
                        w.bits = cy := by
                      rw [Reg64s.get64_set64_same, setWidth_64_setWidth]
                    refine Program.wp.mono (wp_rmwMem_op_reg w kd _ _ (a.eval s.regs.get64) va cy
                      .r11 hcy11 (fun {_} p => haddr1 _ hregs11 p) (hm1 ▸ hlv)) ?_
                    rintro s3 ⟨st, rfl⟩
                    refine ⟨fun r hr => Reg64s.get64_set64_of_ne _ .r11 r _
                      (ne_of_not_mem_x64Scratch hr).2.symm, rfl, rfl, updFlags_maskAll _ _⟩)

private theorem x64LeaArith_z {w : Nat} (z32 : Bool) (hz32 : z32 = true → w = 32)
    {h : x64Mach.Host} {k : Nat} {base? : Option Reg64} {idx : Reg64} {sc : AddrScale}
    {disp : Int64} {rd : Reg64} {c : List Directive} {clob : FlagMask}
    {vb vi : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64Gpr.leaArith w base? idx sc disp rd = some (c, clob))
    (hvb : ∀ r, base? = some r → GprHolds (x64Mach.getGpr s r) (.bits w) vb)
    (hvi : GprHolds (x64Mach.getGpr s idx) (.bits w) vi) :
    let res : BitVec w :=
      (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => GprHolds (x64Mach.getGpr s' rd) (.bits w) res ∧
        (z32 = true → x64Mach.getGpr s' rd = res.setWidth 64) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64Gpr, x64LeaArith] at hc0
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64LeaArithIns at hc
  cases hfit : fitsImm32 disp.toBitVec with
  | false => rw [hfit] at hc; cases hc
  | true =>
  rw [hfit, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  have go : ∀ (wd : Width) (hw : wd = .W32 ∨ wd = .W64), wd.bits = w →
      ∀ (b? : Option Reg64),
      (∀ r, b? = some r → GprHolds (x64Mach.getGpr s r) (.bits w) vb) →
      (match b? with
      | some rb =>
        if idx != .rsp then
          some ([x64InsI wd (.lea (regW wd rd) (atSIB rb idx sc disp))], maskNone)
        else if sc == .s1 && rb != .rsp then
          some ([x64InsI wd (.lea (regW wd rd) (atSIB idx rb .s1 disp))], maskNone)
        else none
      | none =>
        if idx != .rsp then
          some ([x64InsI wd (.lea (regW wd rd) (atIdx idx sc disp))], maskNone)
        else none) = some (ci, clob) →
      x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) (rd :: x64Scratch) [] clob s
        (fun s' => GprHolds (x64Mach.getGpr s' rd) (.bits w)
            ((if b?.isSome then vb else 0#w) + (vi <<< sc.shift) +
              disp.toBitVec.setWidth w) ∧
          (z32 = true → x64Mach.getGpr s' rd =
            ((if b?.isSome then vb else 0#w) + (vi <<< sc.shift) +
              disp.toBitVec.setWidth w).setWidth 64) ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
    rintro wd hw rfl b? hvb' hci
    have hvi' : (s.regs.get64 idx).setWidth wd.bits = vi := (GprHolds.bits_iff wd _ _).1 hvi
    have finLea : ∀ (raw want : BitVec wd.bits) (heq : raw = want) (d : Instr),
        Directive.FallsTo (.instr d) s (fun s' => ∃ rv : BitVec 64,
          rv.setWidth wd.bits = raw ∧ (wd = .W32 → rv = raw.setWidth 64) ∧
          s' = { s with regs := s.regs.set64 rd rv }) →
        x64Mach.FallsTo x64Gpr.condReads h k (emitClean [d]) (rd :: x64Scratch) [] maskNone s
          (fun s' => GprHolds (x64Mach.getGpr s' rd) (.bits wd.bits) want ∧
            (z32 = true → x64Mach.getGpr s' rd = want.setWidth 64) ∧
            x64Mach.mem s' = x64Mach.mem s) post := by
      intro raw want heq d hft; subst heq
      simp only [emitClean_cons, emitClean_nil]
      refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (Directive.FallsTo.wp hft) ?_
      rintro s' ⟨rv, hrv, hrvz, rfl⟩
      refine ⟨⟨(GprHolds.bits_iff wd _ _).2 (by rw [Reg64s.get64_set64_same, hrv]),
        fun hz => ?_, rfl⟩,
        x64_frame_of_eq (fun r hr => by
          simp only [List.mem_cons, not_or] at hr
          exact Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1)) rfl (updFlags_of_status_eq rfl _)⟩
      have hw32 : wd = .W32 := by have := hz32 hz; cases wd <;> simp [Width.bits] at this <;> rfl
      dsimp only [x64Mach, Machine.getGpr]; rw [Reg64s.get64_set64_same, hrvz hw32]
    cases b? with
    | some rb =>
      have hvbr : (s.regs.get64 rb).setWidth wd.bits = vb :=
        (GprHolds.bits_iff wd _ _).1 (hvb' rb rfl)
      dsimp only at hci
      split at hci
      · simp only [Option.some.injEq, Prod.mk.injEq] at hci; rcases hci with ⟨rfl, rfl⟩
        exact finLea _ _ (by rw [hvbr, hvi']; rfl) _
          (fallsTo_leaSIB_disp_z wd hw s rd rb idx sc disp)
      · split at hci
        · rename_i hswap
          have hsc : sc = .s1 := by simp only [Bool.and_eq_true, beq_iff_eq] at hswap; exact hswap.1
          subst hsc
          simp only [Option.some.injEq, Prod.mk.injEq] at hci; rcases hci with ⟨rfl, rfl⟩
          exact finLea _ _ (by
            simp only [AddrScale.shift, BitVec.shiftLeft_zero, hvbr, hvi',
              Option.isSome_some, ↓reduceIte]; rw [BitVec.add_comm vi vb])
            _ (fallsTo_leaSIB_disp_z wd hw s rd idx rb .s1 disp)
        · cases hci
    | none =>
      dsimp only at hci
      split at hci
      · simp only [Option.some.injEq, Prod.mk.injEq] at hci; rcases hci with ⟨rfl, rfl⟩
        exact finLea _ _ (by
          rw [hvi']
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add])
          _ (fallsTo_leaIdx_z wd hw s rd idx sc disp)
      · cases hci
  by_cases h32 : w = 32
  · subst h32; exact go .W32 (Or.inl rfl) rfl base? hvb hc
  · by_cases h64 : w = 64
    · subst h64; exact go .W64 (Or.inr rfl) rfl base? hvb hc
    · delta x64LeaArithIns.match_3 at hc; rw [dif_neg_p h32, dif_neg_p h64] at hc; cases hc

theorem x64Gpr_leaArith_spec {h : x64Mach.Host} {k w : Nat} {base? : Option Reg64} {idx : Reg64}
    {sc : AddrScale} {disp : Int64} {rd : Reg64} {c : List Directive} {clob : FlagMask}
    {vb vi : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64Gpr.leaArith w base? idx sc disp rd = some (c, clob))
    (_ : ∀ r, base? = some r → r ∉ x64Scratch) (_ : idx ∉ x64Scratch) (_ : rd ∉ x64Scratch)
    (hvb : ∀ r, base? = some r → GprHolds (x64Mach.getGpr s r) (.bits w) vb)
    (hvi : GprHolds (x64Mach.getGpr s idx) (.bits w) vi) :
    let res : BitVec w :=
      (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => GprHolds (x64Mach.getGpr s' rd) (.bits w) res ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  fun hinf kont =>
    x64LeaArith_z (w := w) false (fun h => by cases h) hc0 hvb hvi hinf
      fun s' ⟨hg, _, hm⟩ hfr => kont s' ⟨hg, hm⟩ hfr

theorem x64Gpr_leaArith_zero32 (_ : x64Gpr.zeroUpper32LeaArith = true)
    {h : x64Mach.Host} {k : Nat} {base? : Option Reg64} {idx : Reg64} {sc : AddrScale}
    {disp : Int64} {rd : Reg64} {c : List Directive} {clob : FlagMask}
    {vb vi : BitVec 32} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64Gpr.leaArith 32 base? idx sc disp rd = some (c, clob))
    (_ : ∀ r, base? = some r → r ∉ x64Scratch) (_ : idx ∉ x64Scratch) (_ : rd ∉ x64Scratch)
    (hvb : ∀ r, base? = some r → GprHolds (x64Mach.getGpr s r) (.bits 32) vb)
    (hvi : GprHolds (x64Mach.getGpr s idx) (.bits 32) vi) :
    let res : BitVec 32 :=
      (if base?.isSome then vb else 0#32) + (vi <<< sc.shift) + disp.toBitVec.setWidth 32
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => x64Mach.getGpr s' rd = res.setWidth 64 ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  fun hinf kont =>
    x64LeaArith_z (w := 32) true (fun _ => rfl) hc0 hvb hvi hinf
      fun s' ⟨_, hz, hm⟩ hfr => kont s' ⟨hz rfl, hm⟩ hfr

private theorem opBoolBinIns_clob_ne_none (op : Bool → Bool → Bool)
    (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {rd : Reg64} {c : List Instr} {clob : FlagMask}
    (hc : opBoolBinIns op insFn pa pb (.gpr rd) = some (c, clob))
    (h1 : ∀ a b, ¬ (pa = .imm a ∧ pb = .imm b)) : clob ≠ maskNone := by
  intro h; subst h
  cases pa <;> cases pb <;>
    (delta opBoolBinIns at hc; dsimp only at hc) <;>
    (try (delta boolBinSelfIns at hc; dsimp only at hc)) <;>
    (try (delta boolBinDstIns at hc; dsimp only at hc)) <;>
    (try (delta boolArgTo8I at hc; dsimp only at hc)) <;>
    first
    | exact h1 _ _ ⟨rfl, rfl⟩
    | cases hc
    | ((repeat' split at hc) <;>
        (try simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some] at hc) <;>
        (try simp only [Option.some.injEq, Prod.mk.injEq] at hc) <;>
        first | exact absurd hc.2 (by decide) | cases hc)

private theorem x64Op_boolBin_flag_spec {h : x64Mach.Host} {k : Nat}
    (op : Bool → Bool → Bool) (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    (bvOp : BitVec 8 → BitVec 8 → BitVec 8)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {rd : Reg64} {cc : CondCode}
    {ci : List Instr} {clob : FlagMask} {va vb : Bool} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hcomm : ∀ a b, op a b = op b a)
    (fb : ∀ dst src s0, Directive.FallsTo (ins8 (insFn (.reg (b8 dst)) (.reg (b8 src)))) s0
      (fun s' => ∃ status, status.zf = decide (bvOp ((s0.regs.get64 dst).setWidth 8)
          ((s0.regs.get64 src).setWidth 8) = 0#8) ∧
        s' = { s0 with regs := s0.regs.set64 dst ((s0.regs.get64 dst).replaceLow
          (bvOp ((s0.regs.get64 dst).setWidth 8) ((s0.regs.get64 src).setWidth 8))), status }))
    (hrel : ∀ a b : Bool, bvOp (BitVec.ofNat 8 a.toNat) (BitVec.ofNat 8 b.toNat) =
      BitVec.ofNat 8 (op a b).toNat)
    (hcc : cc = .nz) (hnimm : ∀ a b, ¬ (pa = .imm a ∧ pb = .imm b))
    (hc : opBoolBinIns op insFn pa pb (.gpr rd) = some (ci, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hrd : ∀ r ∈ (PDst.gpr rd : PDst Reg64 RegMm CondCode .bool).gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s .bool pa va) (hb : x64Mach.PArgHolds s .bool pb vb)
    (hwp : P (op va vb, ())) :
    x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci)
      ((PDst.gpr rd : PDst Reg64 RegMm CondCode .bool).gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ b : Bool, P (b, ()) ∧ x64Mach.PDstHolds s' .bool (.gpr rd) b ∧
          x64Mach.evalCond s' cc = b) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  subst hcc
  have hcl := opBoolBinIns_clob_ne_none op insFn hc hnimm
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (opBoolBin_flag_spec op insFn hcomm
      (fun dst src s0 => fallsTo_boolBin8_of (fb dst src s0) hrel) hc hrd hargs ha hb) ?_
  rintro s' ⟨⟨hhold, hmem, hfr⟩, hcc⟩
  refine ⟨⟨⟨op va vb, hwp, hhold, hcc hcl⟩, hmem⟩, ?_⟩
  rw [tupDstGprs_one] at hfr; exact hfr

theorem x64Gpr_op_boolFlag_spec {h : x64Mach.Host} {k : Nat} {sig : List Ty}
    {code : OpCode sig [.bool]} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {pd : PDst Reg64 RegMm CondCode .bool} {cc : CondCode} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hfl : x64Gpr.boolFlagOut? code pas pd = some cc)
    (hc0 : x64Gpr.op code pas (pd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ b : Bool, P (b, ()) ∧ x64Mach.PDstHolds s' .bool pd b ∧
          x64Mach.evalCond s' cc = b) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64Gpr, x64Op] at hc0 hfl
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  have finishBool (want : Bool) (hp : P (want, ()))
      (hwp' : ∀ [Host] (E : Int64 → MachineData → Prop),
        _root_.Program.wp (emitClean ci)
          (fun s' => OpPostDst1 .bool pd want clob s s' ∧ cc.interp s'.status = want) E s) :
      x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) (pd.gprs ++ x64Scratch) [] clob s
        (fun s' => (∃ b : Bool, P (b, ()) ∧ x64Mach.PDstHolds s' .bool pd b ∧
            x64Mach.evalCond s' cc = b) ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
    refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp' _) ?_
    rintro s' ⟨⟨hhold, hmem, hfr⟩, hcc⟩
    refine ⟨⟨⟨want, hp, hhold, hcc⟩, hmem⟩, ?_⟩
    rw [tupDstGprs_one] at hfr; exact hfr
  cases pd with
  | vec _ | flag _ => exact none_ne_some (rfl : x64BoolFlagOut code pas _ = none) hfl
  | gpr rd =>
    cases code with
    | copy =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      exact finishBool va hwp fun {_} _ => opCopyBool_boolFlag_spec hfl hc (trel1 hvs)
    | not =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      exact finishBool (!va) hwp fun {_} _ => opBoolNot_boolFlag_spec hfl hc (trel1 hvs)
    | and | or | xor =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      obtain ⟨ha, hb⟩ := trel2 hvs; dsimp only [OpCode.wp, Ty.hasFloat, lift2] at hwp
      (delta x64OpIns at hc; try dsimp only at hc)
      have hcc : cc = .nz := by
        cases pa <;> cases pb <;>
          first | exact some_ne_none hfl rfl | exact (Option.some.inj hfl).symm
      exact x64Op_boolBin_flag_spec _ _ _
        (by first | exact Bool.and_comm | exact Bool.or_comm | exact Bool.xor_comm)
        (fun dst src s0 => by
          first | exact fallsTo_and8 s0 dst src | exact fallsTo_or8 s0 dst src
                | exact fallsTo_xor8 s0 dst src)
        (by decide) hcc (fun a b ⟨ha0, hb0⟩ => by subst ha0 hb0; exact some_ne_none hfl rfl)
        hc (arg2_not_sc hargs) hdst ha hb hwp
    | _ => exact none_ne_some (rfl : x64BoolFlagOut _ pas (.gpr rd) = none) hfl

theorem x64Gpr_op_cmpFlags_spec {h : x64Mach.Host} {k : Nat} {co : CmpOp} {n : Nat}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {lhsFirst : Bool} {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hfl : x64Gpr.cmpFlagsOut? co n pa pb pd = some lhsFirst)
    (hc0 : x64Gpr.op (.cmp co (.bits n) .bool rfl) (pa, pb, ()) (pd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (_hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits n) pa va) (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => x64Mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk x64Mach x64Gpr s' (if lhsFirst then va else vb)
          (if lhsFirst then vb else va) false ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64Gpr, x64Op] at hc0 hfl
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  (delta x64OpIns at hc; try dsimp only at hc)
  refine withWidth_elim hc fun w hn hw => ?_
  subst hn
  have hargs' : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch := hargs
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (opCmp_flags_spec w co hfl hw hargs' hpa hpb) ?_
  rintro s' ⟨⟨hhold, hmem, hfr⟩, hcmp⟩
  refine ⟨⟨hhold, hcmp, hmem⟩, ?_⟩
  rw [tupDstGprs_one] at hfr; exact hfr

private theorem x64Op_bin_aluZero_fin {h : x64Mach.Host} {k : Nat} {n : Nat}
    {code : OpCode [.bits n, .bits n] [.bits n]} (bk : AluBinKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {vh : VariantHint} {ci : List Instr} {clob : FlagMask} {va vb : BitVec n}
    {P : Tup Val [.bits n] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : withWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m) ×
        PArg Reg64 RegMm CondCode (.bits m)) n (pa, pb)
      (fun w (p, q) => opBinIns w bk p q rd vh) = some (ci, clob))
    (hk : bk ≠ .mul) (eqNe : Bool) (heq : eqNe = (bk == .add || bk == .sub))
    (hcl : clob ≠ FlagMask.none)
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s (.bits n) pa va) (hb : x64Mach.PArgHolds s (.bits n) pb vb)
    (hwp : P (bk.eval va vb, ())) :
    x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci)
      ((.gpr rd : PDst Reg64 RegMm CondCode (.bits n)).gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec n, P (rv, ()) ∧ x64Mach.PDstHolds s' (.bits n) (.gpr rd) rv ∧
          (∀ rd', n = 32 → (.gpr rd : PDst Reg64 RegMm CondCode (.bits n)) = .gpr rd' →
            x64Gpr.zeroUpper32Op code (pa, pb, ()) (.gpr rd', ()) = true →
            x64Mach.getGpr s' rd' = rv.setWidth 64) ∧
          FlagCmpOk x64Mach x64Gpr s' rv 0#n eqNe) ∧ x64Mach.mem s' = x64Mach.mem s) post :=
  withWidth_elim hc fun w hn hw => by
    subst hn
    refine x64_fallsTo_of_wp fun {_} _ =>
      Program.wp.mono (opBin_aluZero_spec w bk hk eqNe heq hcl hw hrd hargs ha hb) ?_
    rintro s' ⟨⟨hhold, hmem, hfr⟩, hz32, hfc⟩
    refine ⟨⟨⟨_, hwp, hhold, fun rd' hn heq' _ => ?_, hfc⟩, hmem⟩, ?_⟩
    · cases heq'; cases w <;> simp [Width.bits] at hn; exact hz32 rfl
    · exact hfr

theorem x64Gpr_op_aluZero_spec {h : x64Mach.Host} {k : Nat} {sig : List Ty} {n : Nat}
    {code : OpCode sig [.bits n]} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {pd : PDst Reg64 RegMm CondCode (.bits n)} {eqNe : Bool} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hfl : x64Gpr.aluZeroOut? n code pd = some eqNe)
    (hcl : clob ≠ FlagMask.none)
    (hc0 : x64Gpr.op code pas (pd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec n, P (rv, ()) ∧ x64Mach.PDstHolds s' (.bits n) pd rv ∧
          (∀ rd, n = 32 → pd = .gpr rd →
            x64Gpr.zeroUpper32Op code pas (.gpr rd, ()) = true →
            x64Mach.getGpr s' rd = rv.setWidth 64) ∧
          FlagCmpOk x64Mach x64Gpr s' rv 0#n eqNe) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64Gpr, x64Op] at hc0 hfl
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  cases pd with
  | vec _ => exact none_ne_some (rfl : x64AluZeroOut n code (.vec _) = none) hfl
  | gpr rd =>
    cases code
    all_goals first | exact none_ne_some (rfl : x64AluZeroOut n _ (.gpr rd) = none) hfl | skip
    case vmovemask t =>
      cases t <;> exact none_ne_some (rfl : x64AluZeroOut _ _ (.gpr rd) = none) hfl
    case neg =>
      have heq : true = eqNe := Option.some.inj hfl
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
      (delta x64OpIns at hc; try dsimp only at hc)
      refine withWidth_elim hc fun w hn hw => ?_
      subst hn; subst heq; dsimp only [OpCode.wp, Ty.hasFloat, lift1] at hwp
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (opNeg_aluZero_spec w hcl hw ha) ?_
      rintro s' ⟨⟨hhold, hmem, hfr⟩, hz32, hfc⟩
      refine ⟨⟨⟨-va, hwp, hhold, fun rd' hn heq' _ => ?_, hfc⟩, hmem⟩, ?_⟩
      · cases heq'; cases w <;> simp [Width.bits] at hn; exact hz32 rfl
      · exact hfr
    case add | sub | and | or | xor =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      obtain ⟨ha, hb⟩ := trel2 hvs
      (delta x64OpIns at hc; try dsimp only at hc)
      dsimp only [OpCode.wp, Ty.hasFloat, lift2] at hwp
      exact x64Op_bin_aluZero_fin _ hc (by decide) eqNe (Option.some.inj hfl).symm
        hcl (dst1_not_sc hdst) (arg2_not_sc hargs) ha hb hwp

/-! ## 4. `op_zext` and Scratch-Constant-Aware (`Scr`) Specifications -/

theorem x64ZeroUpper32Op_bits32 {sig : List Ty} (code : OpCode sig [.bits 32])
    (pas : Tup (PArg Reg64 RegMm CondCode) sig) (rd : Reg64) :
    x64ZeroUpper32Op code pas (.gpr rd, ()) = x64ZeroUpper32Bits32 code pas rd := by
  delta x64ZeroUpper32Op; exact dite_eq_left rfl

private theorem x64ZeroUpper32Op_select (pc : PArg Reg64 RegMm CondCode .bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits 32)) (rd : Reg64) :
    x64ZeroUpper32Op (.select (.bits 32)) (pc, pa, pb, ()) (.gpr rd, ()) =
      (match pc with
      | .imm b => (match if b then pa else pb with
        | .imm _ => true | .gpr rs => rs != rd | _ => false)
      | .flag _ | .gpr _ => (match pa, pb with
        | .gpr ra, .gpr rb => !(ra == rb && ra == rd)
        | _, _ => true)
      | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

private theorem x64ZeroUpper32Op_shl (pa pb : PArg Reg64 RegMm CondCode (.bits 32)) (rd : Reg64) :
    x64ZeroUpper32Op (.shl (.bits 32)) (pa, pb, ()) (.gpr rd, ()) =
      (match pb with | .imm cb => cb.toNat % 32 != 0 | .gpr _ => true | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

private theorem x64ZeroUpper32Op_lshr (pa pb : PArg Reg64 RegMm CondCode (.bits 32)) (rd : Reg64) :
    x64ZeroUpper32Op (.lshr (.bits 32)) (pa, pb, ()) (.gpr rd, ()) =
      (match pb with | .imm cb => cb.toNat % 32 != 0 | .gpr _ => true | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

private theorem x64ZeroUpper32Op_ashr (pa pb : PArg Reg64 RegMm CondCode (.bits 32)) (rd : Reg64) :
    x64ZeroUpper32Op (.ashr (.bits 32)) (pa, pb, ()) (.gpr rd, ()) =
      (match pb with | .imm cb => cb.toNat % 32 != 0 | .gpr _ => true | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

theorem x64ZeroUpper32Op_rotl (pa pb : PArg Reg64 RegMm CondCode (.bits 32)) (rd : Reg64) :
    x64ZeroUpper32Op (.rotl (.bits 32)) (pa, pb, ()) (.gpr rd, ()) =
      (match pb with | .imm cb => cb.toNat % 32 != 0 | .gpr _ => true | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

theorem x64ZeroUpper32Op_rotr (pa pb : PArg Reg64 RegMm CondCode (.bits 32)) (rd : Reg64) :
    x64ZeroUpper32Op (.rotr (.bits 32)) (pa, pb, ()) (.gpr rd, ()) =
      (match pb with | .imm cb => cb.toNat % 32 != 0 | .gpr _ => true | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

theorem x64ZeroUpper32Op_copy (pa : PArg Reg64 RegMm CondCode (.bits 32)) (rd : Reg64) :
    x64ZeroUpper32Op (.copy (.bits 32)) (pa, ()) (.gpr rd, ()) =
      (match pa with | .imm _ => true | .gpr rs => rs != rd | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

private theorem x64ZeroUpper32Op_bitcast (m : Nat) (hb : (Ty.bits m).size = (Ty.bits 32).size)
    (pa : PArg Reg64 RegMm CondCode (.bits m)) (rd : Reg64) :
    x64ZeroUpper32Op (.bitcast (.bits m) (.bits 32) hb) (pa, ()) (.gpr rd, ()) =
      (m == 32 && match pa with | .imm _ => true | .gpr rs => rs != rd | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

private theorem x64ZeroUpper32Op_sext (m : Nat) (pa : PArg Reg64 RegMm CondCode (.bits m))
    (rd : Reg64) :
    x64ZeroUpper32Op (.sext m 32) (pa, ()) (.gpr rd, ()) = (m == 8 || m == 16) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

private theorem x64ZeroUpper32Op_trunc (m : Nat) (pa : PArg Reg64 RegMm CondCode (.bits m))
    (rd : Reg64) :
    x64ZeroUpper32Op (.trunc m 32) (pa, ()) (.gpr rd, ()) =
      (m == 64 && match pa with | .imm _ => true | .gpr rs => rs != rd | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

private theorem x64ZeroUpper32Op_ne_32 {sig : List Ty} {n : Nat} (h32 : n ≠ 32)
    (code : OpCode sig [.bits n]) (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n]) :
    x64ZeroUpper32Op code pas dsts = false := by
  delta x64ZeroUpper32Op; exact dite_eq_right h32

private theorem zeroUpper32Op_ret_eq {sig : List Ty} {t0 : Ty} (code : OpCode sig [t0])
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {rd : Reg64}
    (h : x64ZeroUpper32Op code pas (.gpr rd, ()) = true) : t0 = .bits 32 := by
  cases t0 with
  | bits n =>
    by_cases h32 : n = 32
    · subst h32; rfl
    · rw [x64ZeroUpper32Op_ne_32 h32] at h; cases h
  | _ => cases h

theorem x64ZeroExtOp_sext_eq {m n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits m)} {rd : Reg64}
    (h : x64Gpr.zeroExtOp (.sext m n) (pa, ()) (.gpr rd, ()) = true) :
    n = 32 ∧ (m == 8 || m == 16) = true := by
  by_cases h32 : n = 32
  · subst h32
    change (if x64ZeroUpper32Op (.sext m 32) (pa, ()) (.gpr rd,
      ()) = true then true else false) = true at h
    rw [x64ZeroUpper32Op_sext] at h
    exact ⟨rfl, by cases hm : (m == 8 || m == 16) <;> simp [hm] at h ⊢⟩
  · exfalso
    have h0 := x64ZeroUpper32Op_ne_32 h32 (.sext m n) (pa, ()) (.gpr rd, ())
    change (if x64ZeroUpper32Op (.sext m n) (pa, ()) (.gpr rd,
      ()) = true then true else false) = true at h
    rw [h0] at h; cases h

@[expose] def z32Trunc (m n : Nat) (pa : PArg Reg64 RegMm CondCode (.bits m)) (rd : Reg64) : Bool :=
  decide (n = 32) && (m == 64) && match pa with | .imm _ => true | .gpr rs => rs != rd | _ => false

theorem x64ZeroExtOp_trunc_eq {m n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits m)} {rd : Reg64}
    (h : x64Gpr.zeroExtOp (.trunc m n) (pa, ()) (.gpr rd, ()) = true) :
    n = 32 ∧ z32Trunc m n pa rd = true := by
  by_cases h32 : n = 32
  · subst h32
    change (if x64ZeroUpper32Op (.trunc m 32) (pa, ()) (.gpr rd,
      ()) = true then true else false) = true at h
    rw [x64ZeroUpper32Op_trunc] at h
    have ite_tf : ∀ b : Bool, (if b = true then true else false) = b := fun b => by cases b <;> rfl
    rw [ite_tf] at h
    refine ⟨rfl, ?_⟩
    dsimp only [z32Trunc]
    rw [show decide (32 = 32) = true from rfl, Bool.true_and]; exact h
  · exfalso
    have h0 := x64ZeroUpper32Op_ne_32 h32 (.trunc m n) (pa, ()) (.gpr rd, ())
    change (if x64ZeroUpper32Op (.trunc m n) (pa, ()) (.gpr rd,
      ()) = true then true else false) = true at h
    rw [h0] at h; cases h

theorem x64ZeroExtOp_bswap_eq {n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    (h : x64Gpr.zeroExtOp (.bswap (.bits n)) (pa, ()) (.gpr rd, ()) = true) :
    n = 32 := by
  by_cases h32 : n = 32
  · exact h32
  · exfalso
    have h0 := x64ZeroUpper32Op_ne_32 h32 (.bswap (.bits n)) (pa, ()) (.gpr rd, ())
    change (if x64ZeroUpper32Op (.bswap (.bits n)) (pa, ()) (.gpr rd,
      ()) = true then true else false) = true at h
    rw [h0] at h; cases h

@[expose] def BitcntKind.toOp (w : Width) : BitcntKind → OpCode [.bits w.bits] [.bits w.bits]
  | .clz    => .clz w.bits
  | .cls    => .cls w.bits
  | .ctz    => .ctz w.bits
  | .popcnt => .popcnt w.bits

theorem x64ZeroExtOp_bitcnt_false (w : Width) (bk : BitcntKind) (hw : w ≠ .W32)
    (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    x64Gpr.zeroExtOp (bk.toOp w) (pa, ()) (.gpr rd, ()) = false := by
  have hb : w.bits ≠ 32 := fun h32 => hw (by cases w <;> simp [Width.bits] at h32 ⊢)
  have h0 := x64ZeroUpper32Op_ne_32 hb (bk.toOp w) (pa, ()) (.gpr rd, ())
  cases bk <;>
    (change (if x64ZeroUpper32Op (BitcntKind.toOp w _) (pa, ()) (.gpr rd,
      ()) = true then true else false) = false;
     rw [h0]; rfl)

theorem x64Gpr_op_zext {h : x64Mach.Host} {k : Nat} {sig : List Ty} {t0 : Ty}
    {code : OpCode sig [t0]} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {rd : Reg64} {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {vs : Tup Val sig} {P : Tup Val [t0] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hz : x64Gpr.zeroExtOp code pas (.gpr rd, ()) = true)
    (hc0 : x64Gpr.op code pas (.gpr rd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hrd : rd ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => (∃ rv : Val t0, P (rv, ()) ∧ AbiGprHolds (x64Mach.getGpr s' rd) t0 rv) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  by_cases hzu : x64ZeroUpper32Op code pas (.gpr rd, ()) = true
  · have ht0 : t0 = .bits 32 := zeroUpper32Op_ret_eq code hzu
    subst ht0
    exact fun hinf kont => x64Gpr_op_zero32
      (show x64Gpr.zeroUpper32Op code pas (.gpr rd, ()) = true from hzu)
      hc0 rfl hargs hrd hvs hwp hinf
      fun s' ⟨⟨rv, hp, hzv⟩, hm⟩ hfr => kont s' ⟨⟨rv, hp, ⟨by decide, hzv⟩⟩, hm⟩ hfr
  · dsimp only [x64Gpr, x64Op] at hz hc0
    delta x64ZeroExtOp at hz
    rw [ite_eq_right hzu] at hz
    obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
    have wkAbi {m : Nat} (ht : t0 = .bits m) {rv : BitVec m}
        (hwp' : ∀ [Host] (E : Int64 → MachineData → Prop),
          _root_.Program.wp (emitClean ci) (fun s' =>
            AbiGprHolds (s'.regs.get64 rd) (.bits m) rv ∧ s'.dmem = s.dmem ∧
            x64Mach.Frame x64CondReads s s' [rd] [] clob) E s)
        (hp : P (ht ▸ rv, ())) :
        x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) (rd :: x64Scratch) [] clob s
          (fun s' => (∃ rv' : Val t0, P (rv', ()) ∧
              AbiGprHolds (x64Mach.getGpr s' rd) t0 rv') ∧
            x64Mach.mem s' = x64Mach.mem s) post := by
      subst ht
      refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp' _) ?_
      rintro s' ⟨hab, hmem, hfr⟩
      exact ⟨⟨⟨rv, hp, hab⟩, hmem⟩,
        hfr.weaken (fun _ hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact List.mem_cons_self)
          (fun _ hf => hf) (by simp)⟩
    cases code
    all_goals try exact absurd hz Bool.false_ne_true
    case copy | declassify =>
      have hbool : t0 = .bool := by cases t0 <;> first | rfl | exact False.elim (by cases hz)
      subst hbool
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
      (delta x64OpIns at hc; try dsimp only at hc)
      exact x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (opCopyBool_zext_spec (by
          cases pa with
          | imm _ => trivial
          | gpr r => exact fun h => Bool.false_ne_true (by simp [bne,
            (beq_reg64_iff r rd).2 h] at hz)
          | flag _ | vec _ => cases hz) hc ha) fun s' ⟨hab, hm, hfr⟩ =>
          ⟨⟨⟨va, hwp, hab⟩, hm⟩,
            hfr.weaken (fun _ hr => by
              simp only [List.mem_singleton] at hr; subst hr
              exact List.mem_cons_self)
              (fun _ hf => hf) (by simp)⟩
    case zext m n =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
      (delta x64OpIns at hc; try dsimp only at hc)
      exact wkAbi rfl (fun {_} _ => opZext_zext_spec m n hc ha) hwp
    case ofBool n =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
      have hnw : x64BitWidths.contains n = true := hz
      delta x64OpIns at hc; dsimp only at hc; rw [hnw] at hc
      exact wkAbi rfl (fun {_} _ => by
        rcases mem_x64BitWidths hnw with rfl | rfl | rfl | rfl <;>
          first | exact opOfBool_zext_spec .W8 hc ha | exact opOfBool_zext_spec .W16 hc ha
                | exact opOfBool_zext_spec .W32 hc ha | exact opOfBool_zext_spec .W64 hc ha) hwp
    case not =>
      have hbool : t0 = .bool := by cases t0 <;> first | rfl | exact False.elim (by cases hz)
      subst hbool
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
      cases pa with
      | imm a =>
        rcases ha with rfl; (delta x64OpIns at hc; try dsimp only at hc)
        exact x64_fallsTo_of_wp fun {_} _ =>
          Program.wp.mono (opBoolNot_imm_zext_spec hc) fun s' ⟨hab, hm, hfr⟩ =>
            ⟨⟨⟨!a, hwp, hab⟩, hm⟩,
              hfr.weaken (fun _ hr => by
                simp only [List.mem_singleton] at hr; subst hr
                exact List.mem_cons_self)
                (fun _ hf => hf) (by simp)⟩
      | _ => cases hz
    case and | or | xor =>
      have hbool : t0 = .bool := by cases t0 <;> first | rfl | exact False.elim (by cases hz)
      subst hbool
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      obtain ⟨ha, hb⟩ := trel2 hvs; (delta x64OpIns at hc; try dsimp only at hc)
      dsimp only [OpCode.wp, Ty.hasFloat, lift2] at hwp
      cases pa with
      | imm _ =>
        cases pb with
        | imm _ =>
          rcases ha with rfl; rcases hb with rfl
          exact x64_fallsTo_of_wp fun {_} _ =>
            Program.wp.mono (opBoolBin_imm_zext_spec _ _ hc) fun s' ⟨hab, hm, hfr⟩ =>
              ⟨⟨⟨_, hwp, hab⟩, hm⟩,
                hfr.weaken (fun _ hr => by
                  simp only [List.mem_singleton] at hr; subst hr
                  exact List.mem_cons_self)
                  (fun _ hf => hf) (by simp)⟩
        | _ => cases hz
      | _ => cases pb <;> cases hz

end

end LeanQbe.T.Amd64
