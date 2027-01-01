module

public import LeanQbe.T.Amd64.IselLemmasBitcnt

/-!
# Typed x64 Scalar Zero-Idiom Proofs (`Amd64.IselZeroLemmas`)

Label-cleanliness and `x64Mach.FallsTo` specification proofs for `x64MoviDeadFlags`
(`xorl %ed, %ed` with `maskAll` when `c == 0#64`, `moviI` with `maskNone` otherwise).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open LeanQbe.T Kraken.X64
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
  cases hc : (c0 == 0#64) with
  | false => rw [ite_eq_right Bool.false_ne_true]; exact x64Gpr_movi_spec
  | true =>
    have hc' := beq_iff_eq.mp hc; subst hc'; rw [ite_eq_left rfl]
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_xorl_zero s rd)) ?_
    rintro _ ⟨_, rfl⟩
    exact ⟨⟨Reg64s.get64_set64_same .., rfl⟩, x64_frame_of_eq (fun r hr =>
      Reg64s.get64_set64_of_ne _ rd r _ fun h => hr (h ▸ List.mem_cons_self)) rfl
      (updFlags_maskAll _ _)⟩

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
  rcases pas with ⟨pa, as⟩; dsimp only at he; subst he; cases h
private theorem arg2_nv {t1 t2 : Ty} {ts : List Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) (t1 :: t2 :: ts)}
    (h : tupArgVecs pas = []) : ∀ r, pas.2.1 ≠ .vec r := fun r he => by
  rcases pas with ⟨pa, pb, as⟩; dsimp only at he; subst he; cases pa <;> cases h
private theorem arg3_nv {t1 t2 t3 : Ty} {ts : List Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) (t1 :: t2 :: t3 :: ts)}
    (h : tupArgVecs pas = []) : ∀ r, pas.2.2.1 ≠ .vec r := fun r he => by
  rcases pas with ⟨pa, pb, pc, as⟩; dsimp only at he; subst he; cases pa <;> cases pb <;> cases h

private noncomputable def copyOpCode (isDecl : Bool) (t : Ty) : OpCode [t] [t] :=
  match isDecl with | true => .declassify t | false => .copy t
private noncomputable def aluBinOpCode (bk : AluBinKind) (n : Nat) :
    OpCode [.bits n, .bits n] [.bits n] :=
  match bk with
  | .add => .add (.bits n) | .sub => .sub (.bits n) | .mul => .mul (.bits n)
  | .and => .and (.bits n) | .or => .or (.bits n) | .xor => .xor (.bits n)
private noncomputable def boolBinOpCode (bk : Option Bool) : OpCode [.bool, .bool] [.bool] :=
  match bk with | none => .and .bool | some false => .or .bool | some true => .xor .bool
private noncomputable def shiftOpCode (sk : ShiftKind) (n : Nat) :
    OpCode [.bits n, .bits n] [.bits n] :=
  match sk with
  | .shl => .shl (.bits n) | .lshr => .lshr (.bits n) | .ashr => .ashr (.bits n)
  | .rotl => .rotl (.bits n) | .rotr => .rotr (.bits n)
private noncomputable def funnelOpCode (isRight : Bool) (n : Nat) :
    OpCode [.bits n, .bits n, .bits n] [.bits n] :=
  match isRight with | true => .fshr n | false => .fshl n
private noncomputable def bitcntOpCode (bk : BitcntKind) (n : Nat) : OpCode [.bits n] [.bits n] :=
  match bk with | .clz => .clz n | .cls => .cls n | .ctz => .ctz n | .popcnt => .popcnt n
private noncomputable def mulwOpCode (isSigned : Bool) (n : Nat) :
    OpCode [.bits n, .bits n] [.bits n, .bits n] :=
  match isSigned with | true => .smulw n | false => .umulw n
private noncomputable def divOpCode (isSigned isRem : Bool) (n : Nat) :
    OpCode [.bits n, .bits n] [.bits n] :=
  match isSigned, isRem with
  | false, false => .udiv n | true, false => .sdiv n
  | false, true => .urem n | true, true => .srem n

private inductive ScalarOpClass : {sig rs : List Ty} → OpCode sig rs → Prop
  | copyBits (isDecl : Bool) (n : Nat) : ScalarOpClass (copyOpCode isDecl (.bits n))
  | copyBool (isDecl : Bool) : ScalarOpClass (copyOpCode isDecl .bool)
  | aluBin (bk : AluBinKind) (n : Nat) : ScalarOpClass (aluBinOpCode bk n)
  | boolBin (bk : Option Bool) : ScalarOpClass (boolBinOpCode bk)
  | neg (n : Nat) : ScalarOpClass (.neg (.bits n))
  | notBits (n : Nat) : ScalarOpClass (.not (.bits n))
  | notBool : ScalarOpClass (.not .bool)
  | shift (sk : ShiftKind) (n : Nat) : ScalarOpClass (shiftOpCode sk n)
  | funnel (isRight : Bool) (n : Nat) : ScalarOpClass (funnelOpCode isRight n)
  | bswap (n : Nat) : ScalarOpClass (.bswap (.bits n))
  | bitcnt (bk : BitcntKind) (n : Nat) : ScalarOpClass (bitcntOpCode bk n)
  | cmp (co : CmpOp) (n : Nat) (m : Ty) (hm : m = .bool) : ScalarOpClass (.cmp co (.bits n) m hm)
  | select (n : Nat) : ScalarOpClass (.select (.bits n))
  | zext (m n : Nat) : ScalarOpClass (.zext m n)
  | sext (m n : Nat) : ScalarOpClass (.sext m n)
  | trunc (m n : Nat) : ScalarOpClass (.trunc m n)
  | ofBool (n : Nat) : ScalarOpClass (.ofBool n)
  | addc (n : Nat) : ScalarOpClass (.addc n)
  | subb (n : Nat) : ScalarOpClass (.subb n)
  | mulw (isSigned : Bool) (n : Nat) : ScalarOpClass (mulwOpCode isSigned n)
  | div (isSigned isRem : Bool) (n : Nat) : ScalarOpClass (divOpCode isSigned isRem n)
  | bitcast (m n : Nat) (hb : (Ty.bits m).size = (Ty.bits n).size) :
      ScalarOpClass (.bitcast (.bits m) (.bits n) hb)
  | prefetch (hint : PrefetchHint) : ScalarOpClass (.prefetch hint)
private theorem x64OpIns_scalarClass {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {p : List Instr × FlagMask}
    (h : x64OpIns code pas dsts vh = some p) : ScalarOpClass code := by
  have no : ∀ {sig' rs'} {c : OpCode sig' rs'} {a d v},
      x64OpIns c a d v = none → x64OpIns c a d v = some p → ScalarOpClass c :=
    fun h1 h2 => none_ne_some h1 h2
  cases code with
  | copy t => cases t with
    | bits n => exact .copyBits false n | bool => exact .copyBool false | _ => exact no rfl h
  | declassify t => cases t with
    | bits n => exact .copyBits true n | bool => exact .copyBool true | _ => exact no rfl h
  | add t => cases t with | bits n => exact .aluBin .add n | _ => exact no rfl h
  | sub t => cases t with | bits n => exact .aluBin .sub n | _ => exact no rfl h
  | mul t => cases t with | bits n => exact .aluBin .mul n | _ => exact no rfl h
  | and t => cases t with
    | bits n => exact .aluBin .and n | bool => exact .boolBin none | _ => exact no rfl h
  | or t => cases t with
    | bits n => exact .aluBin .or n | bool => exact .boolBin (some false) | _ => exact no rfl h
  | xor t => cases t with
    | bits n => exact .aluBin .xor n | bool => exact .boolBin (some true) | _ => exact no rfl h
  | neg t => cases t with | bits n => exact .neg n | _ => exact no rfl h
  | not t => cases t with
    | bits n => exact .notBits n | bool => exact .notBool | _ => exact no rfl h
  | shl t => cases t with | bits n => exact .shift .shl n | _ => exact no rfl h
  | lshr t => cases t with | bits n => exact .shift .lshr n | _ => exact no rfl h
  | ashr t => cases t with | bits n => exact .shift .ashr n | _ => exact no rfl h
  | rotl t => cases t with | bits n => exact .shift .rotl n | _ => exact no rfl h
  | rotr t => cases t with | bits n => exact .shift .rotr n | _ => exact no rfl h
  | fshl n => exact .funnel false n | fshr n => exact .funnel true n
  | bswap t => cases t with | bits n => exact .bswap n | _ => exact no rfl h
  | clz n => exact .bitcnt .clz n | cls n => exact .bitcnt .cls n
  | ctz n => exact .bitcnt .ctz n | popcnt n => exact .bitcnt .popcnt n
  | cmp co t m hm => cases t with | bits n => exact .cmp co n m hm | _ => exact no rfl h
  | select t => cases t with | bits n => exact .select n | _ => exact no rfl h
  | zext m n => exact .zext m n | sext m n => exact .sext m n | trunc m n => exact .trunc m n
  | ofBool n => exact .ofBool n | addc n => exact .addc n | subb n => exact .subb n
  | umulw n => exact .mulw false n | smulw n => exact .mulw true n
  | udiv n => exact .div false false n | sdiv n => exact .div true false n
  | urem n => exact .div false true n | srem n => exact .div true true n
  | bitcast t1 t2 hb => cases t1 with
    | bits m => cases t2 with | bits n => exact .bitcast m n hb | _ => exact no rfl h
    | _ => exact no rfl h
  | prefetch hint => exact .prefetch hint | _ => exact no rfl h
private theorem x64SupportsScalarOp_class {sig rs : List Ty} {code : OpCode sig rs}
    {u : Tup (Arg (fun _ => Unit)) sig}
    (h : x64SupportsScalarOp code u = true) : ScalarOpClass code := by
  have no : ∀ {sig' rs'} {c : OpCode sig' rs'} {u'},
      x64SupportsScalarOp c u' = false → x64SupportsScalarOp c u' = true → ScalarOpClass c :=
    fun h1 h2 => false_ne_true_of h1 h2
  cases code with
  | copy t => cases t with
    | bits n => exact .copyBits false n | bool => exact .copyBool false | _ => exact no rfl h
  | declassify t => cases t with
    | bits n => exact .copyBits true n | bool => exact .copyBool true | _ => exact no rfl h
  | add t => cases t with | bits n => exact .aluBin .add n | _ => exact no rfl h
  | sub t => cases t with | bits n => exact .aluBin .sub n | _ => exact no rfl h
  | mul t => cases t with | bits n => exact .aluBin .mul n | _ => exact no rfl h
  | and t => cases t with
    | bits n => exact .aluBin .and n | bool => exact .boolBin none | _ => exact no rfl h
  | or t => cases t with
    | bits n => exact .aluBin .or n | bool => exact .boolBin (some false) | _ => exact no rfl h
  | xor t => cases t with
    | bits n => exact .aluBin .xor n | bool => exact .boolBin (some true) | _ => exact no rfl h
  | neg t => cases t with | bits n => exact .neg n | _ => exact no rfl h
  | not t => cases t with
    | bits n => exact .notBits n | bool => exact .notBool | _ => exact no rfl h
  | shl t => cases t with | bits n => exact .shift .shl n | _ => exact no rfl h
  | lshr t => cases t with | bits n => exact .shift .lshr n | _ => exact no rfl h
  | ashr t => cases t with | bits n => exact .shift .ashr n | _ => exact no rfl h
  | rotl t => cases t with | bits n => exact .shift .rotl n | _ => exact no rfl h
  | rotr t => cases t with | bits n => exact .shift .rotr n | _ => exact no rfl h
  | fshl n => exact .funnel false n | fshr n => exact .funnel true n
  | bswap t => cases t with | bits n => exact .bswap n | _ => exact no rfl h
  | clz n => exact .bitcnt .clz n | cls n => exact .bitcnt .cls n
  | ctz n => exact .bitcnt .ctz n | popcnt n => exact .bitcnt .popcnt n
  | cmp co t m hm => cases t with | bits n => exact .cmp co n m hm | _ => exact no rfl h
  | select t => cases t with | bits n => exact .select n | _ => exact no rfl h
  | zext m n => exact .zext m n | sext m n => exact .sext m n | trunc m n => exact .trunc m n
  | ofBool n => exact .ofBool n | addc n => exact .addc n | subb n => exact .subb n
  | umulw n => exact .mulw false n | smulw n => exact .mulw true n
  | udiv n => exact .div false false n | sdiv n => exact .div true false n
  | urem n => exact .div false true n | srem n => exact .div true true n
  | bitcast t1 t2 hb => cases t1 with
    | bits m => cases t2 with | bits n => exact .bitcast m n hb | _ => exact no rfl h
    | _ => exact no rfl h
  | prefetch hint => exact .prefetch hint | _ => exact no rfl h
private theorem x64OpIns_copyBits (isD : Bool) (n : Nat) (pa) (rd) (vh) :
    x64OpIns (copyOpCode isD (.bits n)) (pa, ()) (.gpr rd, ()) vh =
      withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k)) n pa
        (fun w p => opCopyBitsIns w p rd) := by cases isD <;> rfl
private theorem x64OpIns_copyBits_vec (isD : Bool) (n : Nat) (pa) (v) (vh) :
    x64OpIns (copyOpCode isD (.bits n)) (pa, ()) (.vec v, ()) vh = none := by cases isD <;> rfl
private theorem x64OpIns_copyBool (isD : Bool) (pa) (pd) (vh) :
    x64OpIns (copyOpCode isD .bool) (pa, ()) (pd, ()) vh = opCopyBoolIns pa pd := by
  cases isD <;> rfl
private theorem x64OpIns_aluBin (bk : AluBinKind) (n : Nat) (pa pb) (rd) (vh) :
    x64OpIns (aluBinOpCode bk n) (pa, pb, ()) (.gpr rd, ()) vh =
      withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb)
        (fun w (p, q) => opBinIns w bk p q rd vh) := by cases bk <;> rfl
private theorem x64OpIns_aluBin_vec (bk : AluBinKind) (n : Nat) (pa pb) (v) (vh) :
    x64OpIns (aluBinOpCode bk n) (pa, pb, ()) (.vec v, ()) vh = none := by cases bk <;> rfl
private theorem x64OpIns_shift (sk : ShiftKind) (n : Nat) (pa pb) (rd) (vh) :
    x64OpIns (shiftOpCode sk n) (pa, pb, ()) (.gpr rd, ()) vh =
      withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb)
        (fun w (p, q) => opShiftIns w sk p q rd) := by cases sk <;> rfl
private theorem x64OpIns_shift_vec (sk : ShiftKind) (n : Nat) (pa pb) (v) (vh) :
    x64OpIns (shiftOpCode sk n) (pa, pb, ()) (.vec v, ()) vh = none := by cases sk <;> rfl
private theorem x64OpIns_funnel (isR : Bool) (n : Nat) (pa pb pc) (rd) (vh) :
    x64OpIns (funnelOpCode isR n) (pa, pb, pc, ()) (.gpr rd, ()) vh =
      withWideWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k) × PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb, pc)
        (fun w (p, q, r) => opFunnelIns w isR p q r rd) := by cases isR <;> rfl
private theorem x64OpIns_funnel_vec (isR : Bool) (n : Nat) (pa pb pc) (v) (vh) :
    x64OpIns (funnelOpCode isR n) (pa, pb, pc, ()) (.vec v, ()) vh = none := by cases isR <;> rfl
private theorem x64OpIns_bitcnt (bk : BitcntKind) (n : Nat) (pa) (rd) (vh) :
    x64OpIns (bitcntOpCode bk n) (pa, ()) (.gpr rd, ()) vh =
      withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k)) n pa
        (fun w p => opBitcntIns w bk p rd) := by cases bk <;> rfl
private theorem x64OpIns_bitcnt_vec (bk : BitcntKind) (n : Nat) (pa) (v) (vh) :
    x64OpIns (bitcntOpCode bk n) (pa, ()) (.vec v, ()) vh = none := by cases bk <;> rfl
private theorem x64OpIns_mulw (isS : Bool) (n : Nat) (pa pb) (d0 d1) (vh) :
    x64OpIns (mulwOpCode isS n) (pa, pb, ()) (d0, d1, ()) vh =
      withWideWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k) ×
        PDst Reg64 RegMm CondCode (.bits k) × PDst Reg64 RegMm CondCode (.bits k)) n
        (pa, pb, d0, d1) (fun w (p, q, r0, r1) => opMulwIns w isS p q r0 r1 vh) := by
  cases isS <;> rfl
private theorem x64OpIns_div (isS isR : Bool) (n : Nat) (pa pb) (rd) (vh) :
    x64OpIns (divOpCode isS isR n) (pa, pb, ()) (.gpr rd, ()) vh =
      withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb)
        (fun w (p, q) => opDivIns w isS isR p q rd) := by cases isS <;> cases isR <;> rfl
private theorem x64OpIns_div_vec (isS isR : Bool) (n : Nat) (pa pb) (v) (vh) :
    x64OpIns (divOpCode isS isR n) (pa, pb, ()) (.vec v, ()) vh = none := by
  cases isS <;> cases isR <;> rfl

theorem x64Op_supportsScalarOp {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    (h0 : x64Gpr.op code pas dsts vh = some (c, clob)) (u : Tup (Arg (fun _ => Unit)) sig) :
    x64Gpr.supportsScalarOp code u = true := by
  dsimp only [x64Gpr, x64Op] at h0 ⊢
  obtain ⟨ci, h, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases x64OpIns_scalarClass h with
  | copyBits isD n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_copyBits_vec isD n pa v vh) h
    | gpr _ => rw [x64OpIns_copyBits] at h; cases isD <;> exact width_mem _ _ h
  | copyBool isD => cases isD <;> rfl
  | aluBin bk n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_aluBin_vec bk n pa pb v vh) h
    | gpr _ => rw [x64OpIns_aluBin] at h; cases bk <;> exact width_mem _ _ h
  | boolBin bk => cases bk with | none => rfl | some b => cases b <;> rfl
  | neg n | notBits n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl h
    | gpr _ => delta x64OpIns at h; dsimp only at h; exact width_mem _ _ h
  | notBool | prefetch _ => rfl
  | shift sk n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_shift_vec sk n pa pb v vh) h
    | gpr _ => rw [x64OpIns_shift] at h; cases sk <;> exact width_mem _ _ h
  | funnel isR n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_funnel_vec isR n pa pb pc v vh) h
    | gpr _ => rw [x64OpIns_funnel] at h; cases isR <;> exact wide_mem _ _ h
  | bswap n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl h
    | gpr _ =>
      by_cases h16 : n = 16; · subst h16; rfl
      by_cases h32 : n = 32; · subst h32; rfl
      by_cases h64 : n = 64; · subst h64; rfl
      exfalso; change opBswapIns n pa _ = _ at h; delta opBswapIns opBswapIns.match_1 at h
      rw [dif_neg_p h16, dif_neg_p h32, dif_neg_p h64] at h; cases pa <;> cases h
  | bitcnt bk n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_bitcnt_vec bk n pa v vh) h
    | gpr _ => rw [x64OpIns_bitcnt] at h; cases bk <;> exact width_mem _ _ h
  | cmp _ n _ hm =>
    subst hm; rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    delta x64OpIns at h; dsimp only at h; exact width_mem _ _ h
  | select n =>
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl h
    | gpr _ => delta x64OpIns at h; dsimp only at h; exact width_mem _ _ h
  | zext m n | sext m n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl h
    | gpr _ =>
      delta x64OpIns at h; dsimp only at h; first | delta opZextIns at h | delta opSextIns at h
      cases hb : x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n <;>
        first | exact hb | (rw [hb] at h; cases h)
  | trunc m n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl h
    | gpr _ =>
      delta x64OpIns opTruncIns at h; dsimp only at h
      cases hb : x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (n + 1) m <;>
        first | exact hb | (rw [hb] at h; cases h)
  | ofBool n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl h
    | gpr _ =>
      change (if x64BitWidths.contains n = true then _ else none) = _ at h
      cases hn : x64BitWidths.contains n <;> first | exact hn | (rw [hn] at h; cases h)
  | addc n | subb n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    delta x64OpIns at h; dsimp only at h; exact wide_mem _ _ h
  | mulw isS n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    rw [x64OpIns_mulw] at h; cases isS <;> exact wide_mem _ _ h
  | div isS isR n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_div_vec isS isR n pa pb v vh) h
    | gpr _ => rw [x64OpIns_div] at h; cases isS <;> cases isR <;> exact width_mem _ _ h
  | bitcast m n hb =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl h
    | gpr _ =>
      change (if x64BitWidths.contains n = true then withWidth _ _ _ else none) = _ at h
      cases hn : x64BitWidths.contains n with
      | false => rw [hn] at h; cases h
      | true => rw [hn, ite_eq_left rfl] at h; exact Bool.and_eq_true_iff.mpr ⟨width_mem _ _ h, hn⟩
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
private theorem ite_isSome {α : Type _} (c : Bool) {a b : Option α}
    (ha : a.isSome = true) (hb : b.isSome = true) : (if c then a else b).isSome = true := by
  cases c <;> assumption
private theorem opBinIns_isSome (w : Width) (k : AluBinKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opBinIns w k pa pb rd .default).isSome = true := by
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | imm _ => cases pb with
    | vec r => exact absurd rfl (hb r) | imm _ => rfl
    | gpr _ =>
      delta opBinIns; dsimp only
      exact ite_isSome _ rfl (ite_isSome _ rfl (ite_isSome _ rfl (ite_isSome _ rfl rfl)))
  | gpr ra => cases pb with
    | vec r => exact absurd rfl (hb r) | imm _ => rfl
    | gpr rb =>
      delta opBinIns; dsimp only; refine ite_isSome _ rfl (ite_isSome _ rfl (ite_isSome _ rfl ?_))
      cases opBinLeaReg? w k ra rb rd with | some _ => rfl | none => exact ite_isSome _ rfl rfl
private theorem opShiftIns_isSome (w : Width) (sk : ShiftKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opShiftIns w sk pa pb rd).isSome = true := by
  cases pb with
  | vec r => exact absurd rfl (hb r)
  | gpr _ => cases pa with | vec r => exact absurd rfl (ha r) | _ => cases sk <;> cases w <;> rfl
  | imm cb =>
    delta opShiftIns
    cases h0 : (cb.toNat % w.bits == 0) with
    | true =>
      change Option.isSome
        (if (cb.toNat % w.bits == 0) = true then opCopyBitsIns w _ rd else _) = true
      rw [h0]; exact opCopyBitsIns_isSome w rd ha
    | false =>
      change Option.isSome (if (cb.toNat % w.bits == 0) = true then _ else _) = true
      rw [h0, ite_eq_right Bool.false_ne_true]
      cases pa with
      | vec r => exact absurd rfl (ha r) | imm _ => cases sk <;> cases w <;> rfl
      | gpr ra =>
        cases sk <;> cases w <;> first
          | rfl
          | (cases AddrScale.ofShift? (cb.toNat % Width.bits _) with
             | none => rfl
             | some _ =>
               change Option.isSome (if (ra != rd && ra != Reg64.rsp) = true then _ else _) = true
               exact ite_isSome _ rfl rfl)
private theorem selectFlagSeqIns_isSome (w : Width) (cc : CondCode)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (selectFlagSeqIns w cc pa pb rd).isSome = true := by
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | gpr _ => cases pb with
    | vec r => exact absurd rfl (hb r)
    | imm _ => delta selectFlagSeqIns; dsimp only; exact ite_isSome _ rfl rfl
    | gpr _ =>
      delta selectFlagSeqIns; dsimp only
      exact ite_isSome _ rfl (ite_isSome _ rfl (ite_isSome _ rfl rfl))
  | imm _ => cases pb with
    | vec r => exact absurd rfl (hb r)
    | gpr _ => delta selectFlagSeqIns; dsimp only; exact ite_isSome _ rfl rfl
    | imm cb =>
      delta selectFlagSeqIns; dsimp only
      refine ite_isSome _ rfl (ite_isSome _ rfl (ite_isSome _ rfl ?_))
      cases selectFlagMaskIns w cc _ cb rd <;> rfl
private theorem opSelectIns_isSome (w : Width) {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (hc : ∀ r, pc ≠ .vec r) (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opSelectIns w pc pa pb rd).isSome = true := by
  cases pc with
  | vec r => exact absurd rfl (hc r)
  | imm b =>
    cases b <;> first | exact opCopyBitsIns_isSome w rd ha | exact opCopyBitsIns_isSome w rd hb
  | flag cc => exact selectFlagSeqIns_isSome w cc rd ha hb
  | gpr rc =>
    delta opSelectIns; dsimp -zeta only; extract_lets fast?
    cases fast? with
    | some _ => rfl
    | none => rw [Option.isSome_map]; exact selectFlagSeqIns_isSome w .nz rd ha hb
private theorem opFunnelIns_isSome (w : Width) (isRight : Bool)
    {pa pb pc : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) (hc : ∀ r, pc ≠ .vec r) :
    (opFunnelIns w isRight pa pb pc rd).isSome = true := by
  have hdst : ∀ r, (if isRight then pb else pa) ≠ .vec r := by cases isRight <;> assumption
  have hsrc : ∀ r, (if isRight then pa else pb) ≠ .vec r := by cases isRight <;> assumption
  rcases Option.isSome_iff_exists.mp (argToBitsI_isSome w .r11 hdst) with ⟨_, hdDst⟩
  rcases Option.isSome_iff_exists.mp (argToBitsI_isSome w .r10 hsrc) with ⟨_, hdSrc⟩
  cases pc with
  | vec r => exact absurd rfl (hc r)
  | imm _ =>
    dsimp only [opFunnelIns]
    refine ite_isSome _ (opCopyBitsIns_isSome w rd hdst) ?_; rw [hdDst, hdSrc]; rfl
  | gpr _ =>
    dsimp only [opFunnelIns]; rw [hdDst, hdSrc]; exact ite_isSome _ rfl (ite_isSome _ rfl rfl)
private theorem carryCoreIns_isSome (w : Width) (isComm supp : Bool)
    (mr : Reg64 → Reg64 → Instr) (mi : Reg64 → BitVec w.bits → Instr)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (carryCoreIns w isComm mr mi supp pa pb rd).isSome = true := by
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | imm _ => cases pb with
    | vec r => exact absurd rfl (hb r) | imm _ => rfl
    | gpr _ => delta carryCoreIns; dsimp only; exact ite_isSome _ rfl rfl
  | gpr _ => cases pb with
    | vec r => exact absurd rfl (hb r) | imm _ => rfl
    | gpr _ =>
      delta carryCoreIns; dsimp only
      exact ite_isSome _ rfl (ite_isSome _ rfl (ite_isSome _ rfl rfl))
private theorem opAddcIns_isSome (w : Width)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pc : PArg Reg64 RegMm CondCode .bool}
    {r0 r1 : Reg64} (hne : r0 ≠ r1)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) (hc : ∀ r, pc ≠ .vec r) :
    (opAddcIns w pa pb pc (.gpr r0) (.gpr r1) .default).isSome = true := by
  rcases Option.isSome_iff_exists.mp (carryCoreIns_isSome w true true
    (fun d s => x64InsI w (.adc (.reg (regW w d)) (.reg (regW w s))))
    (fun d imm => x64InsI w (.adc (.reg (regW w d)) (immBitsOp w imm))) r0 ha hb) with ⟨_, hc0⟩
  delta opAddcIns; dsimp -zeta only; extract_lets distinctDst coutSeq jp adcFallback
  have hd : distinctDst = true := reg64_bne_true_of_ne hne.symm
  rw [hd, Bool.not_true, ite_eq_right Bool.false_ne_true]
  have hjp : ∀ sc, (jp sc).isSome = true := fun _ => by dsimp only [jp, coutSeq]; rw [hc0]; rfl
  dsimp only [adcFallback]
  cases pc with
  | vec r => exact absurd rfl (hc r) | imm b => cases b <;> exact hjp _
  | flag cc => cases cc <;> exact hjp _ | gpr _ => exact hjp _
private theorem opSubbIns_isSome (w : Width)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pc : PArg Reg64 RegMm CondCode .bool}
    {r0 r1 : Reg64} (hne : r0 ≠ r1)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) (hc : ∀ r, pc ≠ .vec r) :
    (opSubbIns w pa pb pc (.gpr r0) (.gpr r1)).isSome = true := by
  rcases Option.isSome_iff_exists.mp (carryCoreIns_isSome w false true
    (fun d s => x64InsI w (.sbb (.reg (regW w d)) (.reg (regW w s))))
    (fun d imm => x64InsI w (.sbb (.reg (regW w d)) (immBitsOp w imm))) r0 ha hb) with ⟨_, hc0⟩
  delta opSubbIns; dsimp -zeta only; extract_lets distinctDst jp
  have hd : distinctDst = true := reg64_bne_true_of_ne hne.symm
  rw [hd, Bool.not_true, ite_eq_right Bool.false_ne_true]
  have hjp : ∀ sc, (jp sc).isSome = true := fun _ => by dsimp only [jp]; rw [hc0]; rfl
  cases pc with
  | vec r => exact absurd rfl (hc r) | imm b => cases b <;> exact hjp _
  | flag cc => cases cc <;> exact hjp _ | gpr _ => exact hjp _
private theorem boolBinSelfIns_isSome (insFn : Dst .W8 → Operand .W8 → Operation .W8) (rd : Reg64)
    {p : PArg Reg64 RegMm CondCode .bool} (hp : ∀ r, p ≠ .vec r) :
    (boolBinSelfIns insFn rd p).isSome = true := by
  cases p with | vec r => exact absurd rfl (hp r) | _ => rfl
private theorem boolBinDstIns_isSome (insFn : Dst .W8 → Operand .W8 → Operation .W8) (rd : Reg64)
    {p1 p2 : PArg Reg64 RegMm CondCode .bool} (h1 : ∀ r, p1 ≠ .vec r) (h2 : ∀ r, p2 ≠ .vec r) :
    (boolBinDstIns insFn rd p1 p2).isSome = true := by
  cases p1 with
  | vec r => exact absurd rfl (h1 r)
  | _ => cases p2 with | vec r => exact absurd rfl (h2 r) | _ => rfl
private theorem opBoolBinIns_isSome (op : Bool → Bool → Bool)
    (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    {pa pb : PArg Reg64 RegMm CondCode .bool} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opBoolBinIns op insFn pa pb (.gpr rd)).isSome = true := by
  have hs := fun {p} hp => boolBinSelfIns_isSome insFn rd (p := p) hp
  have hd := fun {p1 p2} h1 h2 => boolBinDstIns_isSome insFn rd (p1 := p1) (p2 := p2) h1 h2
  delta opBoolBinIns
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | gpr _ => refine ite_isSome _ (hs hb) ?_; cases pb with
    | vec r => exact absurd rfl (hb r) | gpr _ => exact ite_isSome _ (hs ha) (hd ha hb)
    | _ => exact hd hb ha
  | imm _ => cases pb with
    | vec r => exact absurd rfl (hb r) | imm _ => rfl
    | gpr _ => exact ite_isSome _ (hs ha) (hd ha hb) | flag _ => exact hd ha hb
  | flag _ => cases pb with
    | vec r => exact absurd rfl (hb r) | gpr _ => exact ite_isSome _ (hs ha) (hd ha hb)
    | _ => exact hd ha hb
private theorem opCmpIns_isSome (w : Width) (co : CmpOp)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} (rd : Reg64)
    (ha : ∀ r, pa ≠ .vec r) (hb : ∀ r, pb ≠ .vec r) :
    (opCmpIns w co pa pb (.gpr rd)).isSome = true := by
  cases pa with
  | vec r => exact absurd rfl (ha r)
  | gpr _ => cases pb with | vec r => exact absurd rfl (hb r) | _ => rfl
  | imm cx => cases pb with
    | vec r => exact absurd rfl (hb r) | imm _ => rfl
    | gpr _ => delta opCmpIns; dsimp only; cases (w != .W64 || fitsImm32 (cx.setWidth 64)) <;> rfl
private theorem opZextIns_isSome {m n : Nat}
    (hb : (x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n) = true)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} (rd : Reg64) (ha : ∀ r, pa ≠ .vec r) :
    (opZextIns m n pa rd).isSome = true := by
  delta opZextIns; rw [hb, Bool.not_true, ite_eq_right Bool.false_ne_true]
  cases pa with
  | vec r => exact absurd rfl (ha r) | imm _ => rfl
  | gpr _ =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at hb
    rcases mem_x64BitWidths hb.1.1 with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd (Nat.le_trans hb.2 (le_64_of_x64BitWidths hb.1.2)) (by decide)
private theorem opSextIns_isSome {m n : Nat}
    (hb : (x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n) = true)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} (rd : Reg64) (ha : ∀ r, pa ≠ .vec r) :
    (opSextIns m n pa rd).isSome = true := by
  delta opSextIns; rw [hb, Bool.not_true, ite_eq_right Bool.false_ne_true]
  cases pa with
  | vec r => exact absurd rfl (ha r) | imm _ => rfl
  | gpr _ =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at hb
    rcases mem_x64BitWidths hb.1.1 with rfl | rfl | rfl | rfl <;>
      rcases mem_x64BitWidths hb.1.2 with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hb.2 (by decide)
private theorem opTruncIns_isSome {m n : Nat}
    (hb : (x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (n + 1) m) = true)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} (rd : Reg64) (ha : ∀ r, pa ≠ .vec r) :
    (opTruncIns m n pa rd).isSome = true := by
  delta opTruncIns; rw [hb, Bool.not_true, ite_eq_right Bool.false_ne_true]
  simp only [Bool.and_eq_true, Nat.ble_eq] at hb
  rcases mem_x64BitWidths hb.1.2 with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd (Nat.le_trans hb.2 (le_64_of_x64BitWidths hb.1.1)) (by decide)
    | (cases pa with | vec r => exact absurd rfl (ha r) | imm _ => rfl
                     | gpr _ => exact ite_isSome _ rfl rfl)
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
  cases x64SupportsScalarOp_class hsup with
  | copyBits isD n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩; rw [x64OpIns_copyBits]
    exact withWidth_isSome' (by cases isD <;> exact hsup) _ _ fun w hw => by
      subst hw; exact opCopyBitsIns_isSome w rd (arg1_nv hp)
  | copyBool isD =>
    have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    rw [x64OpIns_copyBool]; cases pa with
    | vec r => exact absurd rfl (ha r) | imm _ | flag _ => rfl
    | gpr _ => delta opCopyBoolIns; dsimp only; exact ite_isSome _ rfl rfl
  | aluBin bk n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩; rw [x64OpIns_aluBin]
    exact withWidth_isSome' (by cases bk <;> exact hsup) _ _ fun w hw => by
      subst hw; exact opBinIns_isSome w bk rd (arg1_nv hp) (arg2_nv hp)
  | boolBin bk =>
    have ha := arg1_nv hp; have hb := arg2_nv hp
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    cases bk with
    | none => exact opBoolBinIns_isSome _ _ rd ha hb
    | some b => cases b <;> exact opBoolBinIns_isSome _ _ rd ha hb
  | neg n | notBits n =>
    have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    delta x64OpIns; dsimp only
    exact withWidth_isSome' hsup _ _ fun w hw => by
      subst hw; cases pa with | vec r => exact absurd rfl (ha r) | _ => rfl
  | notBool =>
    have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    cases pa with
    | vec r => exact absurd rfl (ha r) | imm _ | flag _ => rfl
    | gpr _ => delta x64OpIns opBoolNotIns; dsimp only; exact ite_isSome _ rfl rfl
  | shift sk n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩; rw [x64OpIns_shift]
    exact withWidth_isSome' (by cases sk <;> exact hsup) _ _ fun w hw => by
      subst hw; exact opShiftIns_isSome w sk rd (arg1_nv hp) (arg2_nv hp)
  | funnel isR n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩; rw [x64OpIns_funnel]
    exact withWideWidth_isSome' (by cases isR <;> exact hsup) _ _ fun w hw => by
      subst hw; exact opFunnelIns_isSome w isR rd (arg1_nv hp) (arg2_nv hp) (arg3_nv hp)
  | bswap _ =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    exact opBswapIns_isSome hsup rd (arg1_nv hp)
  | bitcnt bk n =>
    have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    rw [x64OpIns_bitcnt]
    exact withWidth_isSome' (by cases bk <;> exact hsup) _ _ fun w hw => by
      subst hw; cases pa with | vec r => exact absurd rfl (ha r) | _ => rfl
  | cmp co n m hm =>
    subst hm; rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    delta x64OpIns; dsimp only
    exact withWidth_isSome' hsup _ _ fun w hw => by
      subst hw; exact opCmpIns_isSome w co rd (arg1_nv hp) (arg2_nv hp)
  | select n =>
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    delta x64OpIns; dsimp only
    exact withWidth_isSome' hsup _ _ fun w hw => by
      subst hw; exact opSelectIns_isSome w rd (arg1_nv hp) (arg2_nv hp) (arg3_nv hp)
  | zext _ _ =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    exact opZextIns_isSome hsup rd (arg1_nv hp)
  | sext _ _ =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    exact opSextIns_isSome hsup rd (arg1_nv hp)
  | trunc _ _ =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    exact opTruncIns_isSome hsup rd (arg1_nv hp)
  | ofBool n =>
    have ha := arg1_nv hp; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    cases pa with
    | vec r => exact absurd rfl (ha r)
    | _ => delta x64OpIns opOfBoolIns; dsimp only
           rw [show x64BitWidths.contains n = true from hsup]; rfl
  | addc _ =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dst2_gpr hd with ⟨r0, r1, rfl, hne⟩
    delta x64OpIns; dsimp only
    exact withWideWidth_isSome' hsup _ _ fun w hw => by
      subst hw; exact opAddcIns_isSome w hne (arg1_nv hp) (arg2_nv hp) (arg3_nv hp)
  | subb _ =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dst2_gpr hd with ⟨r0, r1, rfl, hne⟩
    delta x64OpIns; dsimp only
    exact withWideWidth_isSome' hsup _ _ fun w hw => by
      subst hw; exact opSubbIns_isSome w hne (arg1_nv hp) (arg2_nv hp) (arg3_nv hp)
  | mulw isS _ =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst2_gpr hd with ⟨r0, r1, rfl, hne⟩; rw [x64OpIns_mulw]
    exact withWideWidth_isSome' (by cases isS <;> exact hsup) _ _ fun w hw => by
      subst hw; exact opMulwIns_isSome w isS hne (arg1_nv hp) (arg2_nv hp)
  | div isS isR _ =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    have ⟨h10, h11⟩ := ne_of_not_mem_x64Scratch (hd.2.2.2 rd (.head _)); rw [x64OpIns_div]
    exact withWidth_isSome' (by cases isS <;> cases isR <;> exact hsup) _ _ fun w hw => by
      subst hw; exact opDivIns_isSome w isS isR h10 h11 (arg1_nv hp) (arg2_nv hp)
  | bitcast m n hb =>
    have hmn : m = n := hb; subst hmn
    change (x64BitWidths.contains m && x64BitWidths.contains m) = true at hsup
    rw [Bool.and_self] at hsup; rcases pas with ⟨pa, ⟨⟩⟩; rcases dst1_gpr hd with ⟨rd, rfl⟩
    delta x64OpIns; dsimp only; rw [hsup, ite_eq_left rfl]
    exact withWidth_isSome' hsup _ _ fun w hw => by
      subst hw; exact opCopyBitsIns_isSome w rd (arg1_nv hp)
  | prefetch _ =>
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

private noncomputable def OpZPost (z32 : Bool) : {rs : List Ty} →
    Tup (PDst Reg64 RegMm CondCode) rs → Tup Val rs → MachineData → Prop
  | [t], (.gpr rd, ()), (rv, ()), s' =>
    z32 = true → ∀ h : t = .bits 32, s'.regs.get64 rd = (h ▸ rv).setWidth 64
  | _, _, _, _ => True

private noncomputable def OpZTarget (h : x64Mach.Host) (k : Nat) (z32 : Bool)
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
  dsimp only [OpZTarget]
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
private theorem x64Op_copyBits_z {h : x64Mach.Host} {k n : Nat} {z32 : Bool}
    {pa : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64} {ci : List Instr} {clob : FlagMask}
    {va : BitVec n} {P : Tup Val [.bits n] → Prop} {s : MachineData} {post : MachineState → Prop}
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
private theorem x64Op_boolBin_z {h : x64Mach.Host} {k : Nat} {z32 : Bool}
    (bk : Option Bool) {pa pb : PArg Reg64 RegMm CondCode .bool}
    {pd : PDst Reg64 RegMm CondCode .bool} {ci : List Instr} {clob : FlagMask}
    {va vb : Bool} {P : Tup Val [.bool] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : ∃ vh, x64OpIns (boolBinOpCode bk) (pa, pb, ()) (pd, ()) vh = some (ci, clob))
    (hdst : ∀ r ∈ @tupDstGprs Reg64 RegMm CondCode [.bool] (pd, ()), r ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s .bool pa va) (hb : x64Mach.PArgHolds s .bool pb vb)
    (hwp : (boolBinOpCode bk).wp (va, vb, ()) P) :
    OpZTarget h k z32 (pd, ()) (emitClean ci) clob P s post := by
  rcases hc with ⟨vh, hc0⟩
  have hdst' : ∀ r ∈ pd.gprs, r ∉ x64Scratch := fun r hr =>
    hdst r (by rw [tupDstGprs_one]; exact hr)
  cases bk with
  | none =>
    exact opPostDst1_z_fallsTo' hwp (fun _ hc' => by cases hc') fun {_} _ =>
      opBoolBin_spec (· && ·) .and Bool.and_comm
        (fun d sr s0 => fallsTo_boolBin8_of (fallsTo_and8 s0 d sr) (by decide))
        hc0 hdst' hargs ha hb
  | some b =>
    cases b with
    | false =>
      exact opPostDst1_z_fallsTo' hwp (fun _ hc' => by cases hc') fun {_} _ =>
        opBoolBin_spec (· || ·) .or Bool.or_comm
          (fun d sr s0 => fallsTo_boolBin8_of (fallsTo_or8 s0 d sr) (by decide))
          hc0 hdst' hargs ha hb
    | true =>
      exact opPostDst1_z_fallsTo' hwp (fun _ hc' => by cases hc') fun {_} _ =>
        opBoolBin_spec (· ^^ ·) .xor Bool.xor_comm
          (fun d sr s0 => fallsTo_boolBin8_of (fallsTo_xor8 s0 d sr) (by decide))
          hc0 hdst' hargs ha hb
private theorem fallsTo_prefetch (s : MachineData) (xh : PrefetchLevel) (a : AddrExpr) :
    Directive.FallsTo (ins (.prefetch xh a)) s (fun s' => s' = s) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]; exact hk s rfl
private theorem wp_copyBits_eq (isD : Bool) (n : Nat) (va : BitVec n) (P : Tup Val [.bits n] → Prop)
    (h : (copyOpCode isD (.bits n)).wp (va, ()) P) : P (va, ()) := by cases isD <;> exact h
private theorem wp_copyBool_eq (isD : Bool) (va : Bool) (P : Tup Val [.bool] → Prop)
    (h : (copyOpCode isD .bool).wp (va, ()) P) : P (va, ()) := by cases isD <;> exact h
private theorem wp_aluBin_eq (bk : AluBinKind) (n : Nat) (va vb : BitVec n)
    (P : Tup Val [.bits n] → Prop)
    (h : (aluBinOpCode bk n).wp (va, vb, ()) P) : P (bk.eval va vb, ()) := by cases bk <;> exact h
private theorem wp_shift_eq (sk : ShiftKind) (n : Nat) (va vb : BitVec n)
    (P : Tup Val [.bits n] → Prop)
    (h : (shiftOpCode sk n).wp (va, vb, ()) P) : P (sk.eval va (vb.toNat % n), ()) := by
  cases sk <;> exact h
private theorem wp_funnel_eq (isR : Bool) (n : Nat) (va vb vc : BitVec n)
    (P : Tup Val [.bits n] → Prop) (h : (funnelOpCode isR n).wp (va, vb, vc, ()) P) :
    P (if isR then ((va ++ vb) >>> (vc.toNat % n)).extractLsb' 0 n
       else ((va ++ vb) <<< (vc.toNat % n)).extractLsb' n n, ()) := by cases isR <;> exact h
private theorem wp_bitcnt_eq (bk : BitcntKind) (w : Width) (va : BitVec w.bits)
    (P : Tup Val [.bits w.bits] → Prop)
    (h : (bitcntOpCode bk w.bits).wp (va, ()) P) : P (bk.eval w va, ()) := by cases bk <;> exact h
private theorem wp_div_eq (isS isR : Bool) (n : Nat) (va vb : BitVec n)
    (P : Tup Val [.bits n] → Prop) (h : (divOpCode isS isR n).wp (va, vb, ()) P) :
    (if isS then sdivDefined va vb = true else vb ≠ 0) ∧
    P (if isS then (if isR then BitVec.srem va vb else BitVec.sdiv va vb)
       else (if isR then va % vb else va / vb), ()) := by cases isS <;> cases isR <;> exact h
private theorem zu32_shift_spec (sk : ShiftKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    (h : x64ZeroUpper32Op (shiftOpCode sk 32) (pa, pb, ()) (.gpr rd, ()) = true) :
    (∀ v, pb ≠ .vec v) ∧ (∀ cb, pb = .imm cb → cb.toNat % 32 ≠ 0) := by
  delta x64ZeroUpper32Op at h; dsimp only at h
  cases pb with
  | gpr _ => exact ⟨(fun _ he => by cases he), fun _ he => by cases he⟩
  | vec _ => cases sk <;> cases h
  | imm cb =>
    have h' : (cb.toNat % 32 != 0) = true := by cases sk <;> exact h
    exact ⟨(fun _ he => by cases he), fun _ he => by cases he; exact bne_iff_ne.mp h'⟩
private theorem zu32_funnel_spec (isR : Bool)
    {pa pb pc : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    (h : x64ZeroUpper32Op (funnelOpCode isR 32) (pa, pb, pc, ()) (.gpr rd, ()) = true) :
    (∀ v, pc ≠ .vec v) ∧
    (∀ cb, pc = .imm cb → cb.toNat % 32 ≠ 0 ∨ (if isR then pb else pa) ≠ .gpr rd) := by
  delta x64ZeroUpper32Op at h; dsimp only at h
  rw [dite_eq_left rfl] at h
  cases pc with
  | gpr _ => exact ⟨(fun _ he => by cases he), fun _ he => by cases he⟩
  | vec _ => cases isR <;> cases h
  | imm cb =>
    refine ⟨(fun _ he => by cases he), fun _ he => ?_⟩
    cases he
    by_cases hnz : cb.toNat % 32 = 0
    · refine Or.inr fun he' => ?_
      cases isR with
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at he'; subst he'
        have h' : (cb.toNat % 32 != 0 || rd != rd) = true := h
        rw [hnz] at h'; simp [bne, reg64_beq_self] at h'
      | true =>
        rw [ite_eq_left rfl] at he'; subst he'
        have h' : (cb.toNat % 32 != 0 || rd != rd) = true := h
        rw [hnz] at h'; simp [bne, reg64_beq_self] at h'
    · exact Or.inl hnz
private theorem withWideWidth_elim2 {F : Nat → Type} {β : Type} {n : Nat} {x : F n}
    {f : (w : Width) → F w.bits → Option β} {y : β} (h : withWideWidth n x f = some y)
    {P : Prop} (k : ∀ (w : Width) (_ : w = .W32 ∨ w = .W64) (hn : n = w.bits),
      f w (hn ▸ x) = some y → P) : P :=
  withWideWidth_elim h fun w hn hf => by
    subst hn; cases w with
    | W8 | W16 => cases h
    | W32 => exact k .W32 (.inl rfl) rfl hf
    | W64 => exact k .W64 (.inr rfl) rfl hf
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
  cases x64OpIns_scalarClass hc with
  | copyBits isD n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_copyBits_vec isD n pa v vh) hc
    | gpr rd =>
      rw [x64OpIns_copyBits] at hc
      exact x64Op_copyBits_z (fun hz1 h32 he => by
        subst h32 he; have hz' : (rd != rd) = true := by cases isD <;> exact hz hz1
        simp at hz') hzrs hc ha (wp_copyBits_eq isD n va P hwp)
  | copyBool isD =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    rw [x64OpIns_copyBool] at hc
    exact opPostDst1_z_fallsTo' (wp_copyBool_eq isD va P hwp) (fun _ hc' => by cases hc')
      fun {_} _ => opCopyBool_spec hc (trel1 hvs)
  | aluBin bk n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_aluBin_vec bk n pa pb v vh) hc
    | gpr rd =>
      rw [x64OpIns_aluBin] at hc
      exact withWidth_elim hc fun w hn hw => by
        subst hn
        exact opPostW_z (wp_aluBin_eq bk w.bits va vb P hwp) hzrs
          (fun _ {_} _ => opBin_spec w bk (vh := vh) hw (dst_gpr_not_sc hdst) (arg2_not_sc hargs)
            ha hb)
          fun _ hw' {_} _ => by
            cases hw'; exact opBin_zero32_spec bk (vh := vh) hw (dst_gpr_not_sc hdst)
              (arg2_not_sc hargs) ha hb
  | boolBin bk =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩
    exact x64Op_boolBin_z bk ⟨vh, hc⟩ hdst (arg2_not_sc hargs) ha hb hwp
  | neg n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl hc
    | gpr _ =>
      delta x64OpIns at hc; dsimp only at hc
      exact withWidth_elim hc fun w hn hw => by
        subst hn; exact opPostW_z hwp hzrs (fun _ {_} _ => opNeg_spec w hw (trel1 hvs))
          fun _ hw' {_} _ => by cases hw'; exact opNeg_zero32_spec hw (trel1 hvs)
  | notBits n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl hc
    | gpr _ =>
      delta x64OpIns at hc; dsimp only at hc
      exact withWidth_elim hc fun w hn hw => by
        subst hn; exact opPostW_z hwp hzrs (fun _ {_} _ => opNot_spec w hw (trel1 hvs))
          fun _ hw' {_} _ => by cases hw'; exact opNot_zero32_spec hw (trel1 hvs)
  | notBool =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    exact opPostDst1_z_fallsTo' hwp (fun _ hc' => by cases hc')
      fun {_} _ => opBoolNot_spec hc (trel1 hvs)
  | shift sk n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_shift_vec sk n pa pb v vh) hc
    | gpr rd =>
      rw [x64OpIns_shift] at hc
      exact withWidth_elim hc fun w hn hw => by
        subst hn
        exact opPostW_z (wp_shift_eq sk w.bits va vb P hwp) hzrs
          (fun _ {_} _ => opShift_spec w sk hw (dst_gpr_not_sc hdst) (arg2_not_sc hargs) ha hb)
          fun hz1 hw' {_} _ => by
            cases hw'; obtain ⟨hnv, himm⟩ := zu32_shift_spec sk (hz hz1)
            exact opShift_zero32_spec sk (pa := pa) (pb := pb) (by
              cases pb with | gpr _ => rfl | vec v => exact hnv v rfl | imm cb => exact himm cb rfl)
              hw (dst_gpr_not_sc hdst) (arg2_not_sc hargs) ha hb
  | funnel isR n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    obtain ⟨ha, hb, hc'⟩ := trel3 hvs; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_funnel_vec isR n pa pb pc v vh) hc
    | gpr rd =>
      rw [x64OpIns_funnel] at hc
      exact withWideWidth_elim2 hc fun w hw hn hf => by
        subst hn
        exact opPostW_z (wp_funnel_eq isR w.bits va vb vc P hwp) hzrs
          (fun _ {_} _ => opFunnel_spec w hw isR hf (dst_gpr_not_sc hdst) (arg3_not_sc hargs)
            ha hb hc')
          fun hz1 hw' {_} _ => by
            cases hw'; obtain ⟨hnv, himm⟩ := zu32_funnel_spec isR (hz hz1)
            exact opFunnel_zero32_spec isR (pa := pa) (pb := pb) (pc := pc) (by
              cases pc with
              | gpr _ => trivial | vec v => exact hnv v rfl | imm cb => exact himm cb rfl)
              hf (dst_gpr_not_sc hdst) (arg3_not_sc hargs) ha hb hc'
  | bswap n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl hc
    | gpr rd =>
      dsimp only [OpCode.wp, lift1] at hwp
      exact opPostZ_bits_fallsTo hwp
        (fun _ {_} _ => (@opBswap_spec _ _ n pa _ ci clob va s hc ha).2) fun hz1 => by
          have h32 := nat_eq_32_of_rs (hzrs hz1); subst h32
          exact ⟨rfl, fun {_} _ => opBswap_zero32_spec hc ha⟩
  | bitcnt bk n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_bitcnt_vec bk n pa v vh) hc
    | gpr rd =>
      rw [x64OpIns_bitcnt] at hc
      exact withWidth_elim hc fun w hn hw => by
        subst hn
        exact opPostW_z (wp_bitcnt_eq bk w va P hwp) hzrs
          (fun _ {_} _ => opBitcnt_spec w bk hw (dst_gpr_not_sc hdst)
            (fun r hr => hargs r (List.mem_append_left _ hr)) ha)
          fun _ hw' {_} _ => by
            cases hw'
            exact opBitcnt_zero32_spec bk hw (fun r hr => hargs r (List.mem_append_left _ hr)) ha
  | cmp co n m hm =>
    subst hm; rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩
    delta x64OpIns at hc; dsimp only at hc
    exact withWidth_elim hc fun w hn hw => by
      subst hn; dsimp only [OpCode.wp, Ty.hasFloat, liftCmp] at hwp
      exact opPostDst1_z_fallsTo' hwp (fun _ hc' => by cases hc')
        fun {_} _ => opCmp_spec w co hw (arg2_not_sc hargs) ha hb
  | select n =>
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases vs with ⟨vc, va, vb, ⟨⟩⟩
    obtain ⟨hc', ha, hb⟩ := trel3 hvs; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl hc
    | gpr rd =>
      delta x64OpIns at hc; dsimp only at hc; dsimp only [OpCode.wp, Ty.hasFloat] at hwp
      exact withWidth_elim hc fun w hn hw => by
        subst hn
        exact opPostW_z hwp hzrs
          (fun _ {_} _ => opSelect_spec w hw (dst_gpr_not_sc hdst) (arg3_not_sc hargs) hc' ha hb)
          fun hz1 hw' {_} _ => by
            cases hw'; have hz0 := hz hz1
            cases pc with
            | vec _ => cases hz0
            | imm b0 =>
              have hne : (if b0 then pa else pb) ≠ .gpr rd := fun h => by
                have hz' : (match if b0 then pa else pb with
                  | .imm _ => true | .gpr rs => rs != rd | _ => false) = true := hz0
                rw [h] at hz'; simp at hz'
              exact opSelect_zero32_spec hne hw (dst_gpr_not_sc hdst) (arg3_not_sc hargs) hc' ha hb
            | flag _ | gpr _ =>
              exact opSelect_zero32_spec (fun _ ⟨h1, h2, h3⟩ => by
                cases h1; cases h2; cases h3
                have hz' : (!(rd == rd && rd == rd)) = true := hz0; simp at hz')
                hw (dst_gpr_not_sc hdst) (arg3_not_sc hargs) hc' ha hb
  | zext m n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl hc
    | gpr _ =>
      exact opPostZ_bits_fallsTo hwp (fun _ {_} _ => (opZext_spec m n hc ha).2) fun hz1 => by
        have h32 := nat_eq_32_of_rs (hzrs hz1); subst h32
        exact ⟨rfl, fun {_} _ => opZext_zero32_spec m hc ha⟩
  | sext m n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl hc
    | gpr _ =>
      exact opPostZ_bits_fallsTo hwp (fun _ {_} _ => (opSext_spec m n hc ha).2) fun hz1 => by
        have h32 := nat_eq_32_of_rs (hzrs hz1); subst h32
        exact ⟨rfl, fun {_} _ => opSext_zero32_spec m hc ha⟩
  | trunc m n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl hc
    | gpr rd =>
      exact opPostZ_bits_fallsTo hwp (fun _ {_} _ => (opTrunc_spec m n hc ha).2) fun hz1 => by
        have h32 := nat_eq_32_of_rs (hzrs hz1); subst h32; have hz0 := hz hz1
        change (m == 64 && _) = true at hz0
        rcases Bool.and_eq_true_iff.mp hz0 with ⟨hm64, hz'⟩
        have hm64' : m = 64 := beq_iff_eq.mp hm64; subst hm64'
        exact ⟨rfl, fun {_} _ => opTrunc_zero32_spec (fun h => by subst h; simp at hz') hc ha⟩
  | ofBool n =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl hc
    | gpr _ =>
      delta x64OpIns at hc; dsimp only at hc
      cases hnw : x64BitWidths.contains n with
      | false => rw [hnw] at hc; cases hc
      | true =>
        rw [hnw] at hc; have ha := trel1 hvs
        exact opPostZ_bits_fallsTo hwp (fun _ {_} _ => by
          rcases mem_x64BitWidths hnw with rfl | rfl | rfl | rfl <;>
            first | exact opOfBool_spec .W8 hc ha | exact opOfBool_spec .W16 hc ha
                  | exact opOfBool_spec .W32 hc ha | exact opOfBool_spec .W64 hc ha)
          fun hz1 => by
            have h32 := nat_eq_32_of_rs (hzrs hz1); subst h32
            exact ⟨rfl, fun {_} _ => opOfBool_zero32_spec hc ha⟩
  | addc n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    obtain ⟨ha, hb, hc'⟩ := trel3 hvs; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    delta x64OpIns at hc; dsimp only at hc
    exact withWideWidth_elim2 hc fun w hw hn hf => by
      subst hn; exact opPost2_z_fallsTo hwp fun {_} _ =>
        opAddc_spec w hw hf (arg3_not_sc hargs) hdst ha hb hc'
  | subb n =>
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    obtain ⟨ha, hb, hc'⟩ := trel3 hvs; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    delta x64OpIns at hc; dsimp only at hc
    exact withWideWidth_elim2 hc fun w hw hn hf => by
      subst hn; exact opPost2_z_fallsTo hwp fun {_} _ =>
        opSubb_spec w hw hf (arg3_not_sc hargs) hdst ha hb hc'
  | mulw isS n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    rw [x64OpIns_mulw] at hc
    exact withWideWidth_elim2 hc fun w hw hn hf => by
      subst hn
      have hwp' : P (va * vb, if isS then (BitVec.ofInt (w.bits + w.bits)
          (va.toInt * vb.toInt)).extractLsb' w.bits w.bits
        else BitVec.ofNat w.bits (va.toNat * vb.toNat / 2 ^ w.bits), ()) := by
        cases isS <;> exact hwp
      exact opPost2_z_fallsTo hwp' fun {_} _ =>
        opMulw_spec w hw isS hf (arg2_not_sc hargs) hdst ha hb
  | div isS isR n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec v => exact none_ne_some (x64OpIns_div_vec isS isR n pa pb v vh) hc
    | gpr _ =>
      rw [x64OpIns_div] at hc; obtain ⟨hcond, hwp'⟩ := wp_div_eq isS isR n va vb P hwp
      exact withWidth_elim hc fun w hn hw => by
        subst hn
        exact opPostW_z hwp' hzrs
          (fun _ {_} _ => opDiv_spec w isS isR hw (dst_gpr_not_sc hdst) (arg2_not_sc hargs)
            ha hb hcond)
          fun _ hw' {_} _ => by
            cases hw'; exact opDiv_zero32_spec isS isR hw (dst_gpr_not_sc hdst)
              (arg2_not_sc hargs) ha hb hcond
  | bitcast m n hb =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; cases pd with
    | vec _ => exact none_ne_some rfl hc
    | gpr rd =>
      delta x64OpIns at hc; dsimp only at hc
      cases hnw : x64BitWidths.contains n with
      | false => rw [hnw] at hc; cases hc
      | true =>
        rw [hnw, ite_eq_left rfl] at hc; rcases vs with ⟨va, ⟨⟩⟩
        have hmn : m = n := hb; subst hmn
        exact x64Op_copyBits_z (fun hz1 h32 he => by
            subst h32 he; have hz' : (rd != rd) = true := hz hz1; simp at hz')
          hzrs hc (trel1 hvs)
          (by dsimp only [OpCode.wp, toBits, ofBits, BitVec.cast] at hwp; exact hwp)
  | prefetch hint =>
    dsimp only [OpZTarget]; rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨⟩
    delta x64OpIns at hc; dsimp only at hc
    cases pa with
    | vec _ => cases hc
    | gpr rs =>
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (Directive.FallsTo.wp
        (fallsTo_prefetch s (x64PrefetchLevel hint) (atReg rs))) fun _ hr => hr ▸
        ⟨⟨⟨(), hwp, .nil, trivial⟩, rfl⟩, Machine.Frame.refl _ _ _ _ _⟩
    | imm c =>
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ => ?_; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r11 c)) ?_; rintro _ rfl
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_prefetch _ (x64PrefetchLevel hint)
        (atReg .r11))) fun _ hr => hr ▸ ⟨⟨⟨(), hwp, .nil, trivial⟩, rfl⟩,
        x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ .r11 r _
          (ne_of_not_mem_x64Scratch hr).2.symm) rfl (updFlags_of_status_eq rfl _)⟩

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
  have fin (h : code.wp (if memRhs then (vb, va, ()) else (va, vb, ())) P)
      (h1 : P (if memRhs then k.eval vb va else k.eval va vb, ())) :
      P (k.eval vb va, ()) := by
    cases hm : memRhs with
    | true => rw [hm, ite_eq_left rfl] at h1; exact h1
    | false =>
      rw [hm, ite_eq_right Bool.false_ne_true] at h1
      rw [hm, Bool.false_or] at hcm
      rw [AluBinKind.comm_eq hcm]; exact h1
  cases code with
  | add | sub | mul | and | or | xor =>
    cases hk; refine fin hwp ?_; cases memRhs <;> exact hwp
  | _ => exact none_ne_some rfl hk
private theorem aluMem_close {E Z : Prop} (s : MachineData) (rd : Reg64) (st : StatusFlags)
    {w : Width} {rv' : BitVec 64} {rv : BitVec w.bits}
    (h1 : rv'.setWidth w.bits = rv) (hz : Z → rv' = rv.setWidth 64) :
    (True ∧ ∃ rv0 status,
      rv0.setWidth w.bits = rv ∧ (Z → rv0 = rv.setWidth 64) ∧
      ({ s with regs := s.regs.set64 rd rv', status := st } : MachineData) =
        { s with regs := s.regs.set64 rd rv0, status := status }) ∨ E :=
  Or.inl ⟨trivial, rv', st, h1, hz, rfl⟩
private theorem reg64s_set_b8 (rg : Reg64s) (r : Reg64) (v : BitVec 8) :
    rg.set (b8 r) v = rg.set64 r ((rg.get64 r).replaceLow v) := rfl
private theorem reg64s_set_h16 (rg : Reg64s) (r : Reg64) (v : BitVec 16) :
    rg.set (h16 r) v = rg.set64 r ((rg.get64 r).replaceLow v) := rfl
private theorem reg64s_set_d (rg : Reg64s) (r : Reg64) (v : BitVec 32) :
    rg.set (d r) v = rg.set64 r (v.zeroExtend 64) := rfl
private theorem reg64s_set_q (rg : Reg64s) (r : Reg64) (v : BitVec 64) :
    rg.set (q r) v = rg.set64 r v := rfl
private theorem load_All_of_loadInt_z (s : MachineData) (addr : BitVec 64) (w : Width)
    {i : Int} (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) :
    (s.load addr w ret).All post ↔ (ret (.ofInt w.bits i) s).All post := by
  unfold Mem.loadInt at h
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at h; cases h
  | some bs =>
    rw [hb, Option.map_some, Option.some.injEq] at h; subst h
    simp [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes,
      Kraken.Effects.All_require_read_access, hb]

private theorem store_All_of_loadInt_z (s : MachineData) (st : StatusFlags) (addr : BitVec 64)
    {w : Width} (v : w.type) {i : Int} (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (ret : MachineData → Effects) (post : MachineState → Prop) :
    (({ s with status := st } : MachineData).store addr v ret).All post ↔
      (ret { s with status := st, dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  unfold Mem.loadInt at h
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at h; cases h
  | some bs =>
    simp [MachineData.store, MachineData.storeBytes, Kraken.Effects.storeBytes,
      Kraken.Effects.All_require_write_access, Int.toBytes_length, hb, Mem.storeInt]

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
  have closeW : ∀ (w' : Width) (st : StatusFlags) (rv : BitVec w'.bits) (Z E' : Prop),
      (w' = .W8 ∨ w' = .W16) → ¬Z →
      (True ∧ ∃ rv0 status, rv0.setWidth w'.bits = rv ∧ (Z → rv0 = rv.setWidth 64) ∧
        ({ s with regs := s.regs.set64 rd ((s.regs.get64 rd).replaceLow rv), status := st } :
          MachineData) = { s with regs := s.regs.set64 rd rv0, status := status }) ∨ E' :=
    fun w' st rv _ _ hw hZ =>
      aluMem_close s rd st (replaceLow_setWidth_le (hw.elim (· ▸ by decide) (· ▸ by decide)) _ _)
        fun h => absurd h hZ
  cases k with
  | add | sub | and | or | xor =>
    cases w <;> (
      dsimp only [aluBinIns, aluBinI, x64InsI, insW]; dsimp only [regW, AluBinKind.eval, Width.bits]
      simp only [t_step_simp, haddr]
      rw [load_All_of_loadInt_z (h := hi)]
      simp only [t_step_simp, reg64s_set_b8, reg64s_set_h16]
      try rw [BitVec.add_comm]
      try intro _)
    · exact closeW .W8 _ _ _ _ (.inl rfl) (by decide)
    · exact closeW .W16 _ _ _ _ (.inr rfl) (by decide)
    · exact aluMem_close (w := .W32) s rd _
        (by rw [BitVec.zeroExtend_eq_setWidth, setWidth_64_setWidth .W32])
        fun _ => BitVec.zeroExtend_eq_setWidth
    · rw [BitVec.setWidth_eq]
      exact aluMem_close (w := .W64) s rd _ (BitVec.setWidth_eq _) fun h => by cases h
  | mul =>
    cases w with
    | W8 => exact absurd ⟨rfl, rfl⟩ hk
    | W16 | W32 | W64 =>
      dsimp only [aluBinIns, aluBinI, x64InsI, insW]; dsimp only [regW, AluBinKind.eval, Width.bits]
      simp only [t_step_simp, haddr]
      rw [load_All_of_loadInt_z (h := hi)]
      simp only [t_step_simp, reg64s_set_h16]; intro _ _ _ _
      first
      | exact closeW .W16 _ _ _ _ (.inr rfl) (by decide)
      | exact aluMem_close (w := .W32) s rd _
          (by rw [BitVec.zeroExtend_eq_setWidth, setWidth_64_setWidth .W32])
          fun _ => BitVec.zeroExtend_eq_setWidth
      | (rw [BitVec.setWidth_eq]
         exact aluMem_close (w := .W64) s rd _ (BitVec.setWidth_eq _) fun h => by cases h)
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
  dsimp only [x64Gpr, x64AluMem] at hc0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64AluMemIns at hc
  cases hva : x64AddrValid a with | false => rw [hva] at hc; cases hc | true =>
  rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  cases hk? : x64AluMemKind? code with | none => rw [hk?] at hc; cases hc | some kd =>
    rw [hk?] at hc; dsimp only at hc
    cases hbad : (!(memRhs || kd.isComm) || (kd == .mul && n == 8)) with
    | true => rw [hbad, ite_eq_left rfl] at hc; cases hc | false =>
    rw [hbad, ite_eq_right Bool.false_ne_true] at hc
    obtain ⟨hbad1, hbad2⟩ := Bool.or_eq_false_iff.mp hbad
    have hcm : (memRhs || kd.isComm) = true := by
      cases h : (memRhs || kd.isComm) with | true => rfl | false => rw [h] at hbad1; cases hbad1
    have hmul8 : ¬ (kd = .mul ∧ n = 8) := fun ⟨h1, h2⟩ => by subst h1 h2; cases hbad2
    refine withWidth_elim hc fun w hn hw => ?_; subst hn
    have hk_ne : ¬ (kd = .mul ∧ w = .W8) := fun ⟨h1, h2⟩ => hmul8 ⟨h1, by subst h2; rfl⟩
    have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_left _ hr)
    have hres_p : P (kd.eval vb va, ()) := aluMem_kind_eval hk? hcm hwp
    have runAfterPre (preMov : List Directive) (vb' : BitVec w.bits)
        (hpre : ∀ [Host] (E : Int64 → MachineData → Prop),
          _root_.Program.wp preMov (fun s1 => (s1.regs.get64 rd).setWidth w.bits = vb' ∧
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
      subst hvb' hcl_eq; rw [hc_eq]; have hrd10 := (ne_of_not_mem_x64Scratch hrd).1
      refine x64_fallsTo_of_wp fun {_} _ => ?_; rw [List.append_assoc]
      refine Program.wp.append (hpre _) fun s1 ⟨hrd1, hr1, hra1, hm1, hz1⟩ =>
        Program.wp.append (wp_addrToExpr s1 s a ha hra1) fun s2 ⟨_, hr2, hm2, hz2, haddr2, _⟩ =>
        Program.wp.mono (wp_aluBinMem_z w kd hk_ne s2 rd _ (a.eval s.regs.get64) va
          (fun {_} p => haddr2 s2.regs (fun _ _ => rfl) p) (hm2 ▸ hm1 ▸ hlv)) ?_
      rintro _ ⟨rv, _, hrv, hrvz, rfl⟩
      have hrd2 : (s2.regs.get64 rd).setWidth w.bits = vb' := by rw [hr2 rd hrd10, hrd1]
      rw [hrd2] at hrv hrvz
      refine ⟨⟨⟨kd.eval vb' va, hres_p,
        (GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv]),
        fun hz1' => by
          have hb := hz hz1'; have hw32 : w = .W32 := by cases w <;> simp [Width.bits] at hb; rfl
          rw [Reg64s.get64_set64_same, hrvz hw32]⟩, hm2.trans hm1⟩,
        x64_frame_of_eq (fun r hr => by
          rw [List.mem_cons, not_or] at hr
          rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
            hr2 r (ne_of_not_mem_x64Scratch hr.2).1, hr1 r hr.1])
          (hz2.trans hz1) (updFlags_maskAll _ _)⟩
    have runSingle (d : Directive) (vb' : BitVec w.bits) (hvb' : vb' = vb)
        (hcont : a.regs.contains rd = false)
        (hc_eq : emitClean ci =
          [d] ++ (addrToExpr a).1 ++ [aluBinIns w kd rd (.regOrMem (.mem (addrToExpr a).2.1))])
        (hcl_eq : clob = maskAll)
        (hft : ∀ [Host] (E : Int64 → MachineData → Prop), _root_.Program.wp [d] (fun s1 =>
          ∃ rv : BitVec 64, rv.setWidth w.bits = vb' ∧ s1 = { s with regs := s.regs.set64 rd rv })
          E s) : _ :=
      runAfterPre [d] vb' (fun {_} _ => Program.wp.mono (hft _) fun _ ⟨_, hrv, hr⟩ => hr ▸
        ⟨by rw [Reg64s.get64_set64_same, hrv],
         fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm,
         fun r hr => Reg64s.get64_set64_of_ne _ rd r _
           (fun h' => not_mem_of_contains_false hcont (h' ▸ hr)), rfl, rfl⟩) hc_eq hcl_eq hvb'
    cases pb with
    | vec _ => cases hw
    | gpr rs =>
      dsimp only at hw; by_cases hrr : rs == rd
      · simp only [hrr, ↓reduceIte] at hw; rcases Prod.mk.inj (Option.some.inj hw) with ⟨rfl, rfl⟩
        refine runAfterPre [] vb (fun _ => _root_.Program.wp_nil ⟨?_, fun _ _ => rfl,
          fun _ _ => rfl, rfl, rfl⟩)
          (by rw [List.nil_append, emitClean_append, emitClean_cons, emitClean_nil]; rfl) rfl rfl
        have := (beq_reg64_iff rs rd).1 hrr; subst rs; exact hpb.2
      · simp only [hrr, Bool.false_eq_true, ↓reduceIte] at hw
        cases hcont : a.regs.contains rd with
        | true => rw [hcont, ite_eq_left rfl] at hw; cases hw
        | false =>
          rw [hcont, ite_eq_right Bool.false_ne_true] at hw
          rcases Prod.mk.inj (Option.some.inj hw) with ⟨rfl, rfl⟩
          exact runSingle (movW w rd rs) vb rfl hcont
            (by rw [emitClean_append, emitClean_append, emitClean_cons, emitClean_cons,
              emitClean_nil]; rfl)
            rfl fun {_} _ => Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s rd rs))
              fun _ rfl => ⟨_, by rw [setWidth_movWVal, hpb.2], rfl⟩
    | imm cb =>
      dsimp only at hw; rcases hpb with rfl
      cases hcont : a.regs.contains rd with
      | true => rw [hcont, ite_eq_left rfl] at hw; cases hw
      | false =>
        rw [hcont, ite_eq_right Bool.false_ne_true] at hw
        rcases Prod.mk.inj (Option.some.inj hw) with ⟨rfl, rfl⟩
        exact runSingle (moviD rd (cb.setWidth 64)) cb rfl hcont
          (by rw [emitClean_append, emitClean_append, emitClean_cons, emitClean_cons,
            emitClean_nil]; rfl)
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
  letI := h; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64JnzMemIns at hc; dsimp only at hc
  cases hv : x64AddrValid a with | false => rw [hv] at hc; cases hc | true =>
  rw [hv, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
  let cc : CondCode := if inv then .z else .nz
  let preCmp := (addrToExpr a).1 ++ [ins8 (.cmp (.mem (addrToExpr a).2.1) (immBitsOp .W8 0#8))]
  have hc_eq : emitClean ((addrToExprIns a).1 ++
      [x64InsI .W8 (.cmp (.mem (addrToExprIns a).2.1) (immBitsOp .W8 0#8)),
       x64InsI .W64 (.jcc cc l)]) = preCmp ++ [ins (.jcc cc l)] := by
    rw [emitClean_append, emitClean_cons, emitClean_cons, emitClean_nil]
    exact (List.append_assoc _ [_] [_]).symm
  rw [hc_eq] at hinf hk; obtain ⟨hinfPre, hinfJcc⟩ := List.IsInfixAt.append hinf
  have hwPre : _root_.Program.wp preCmp (fun s2 =>
      (∀ r, r ∉ x64Scratch → s2.regs.get64 r = s.regs.get64 r) ∧
      s2.dmem = s.dmem ∧ s2.zmms = s.zmms ∧ s2.status = subFlags v8 0#8) (fun _ _ => False) s :=
    Program.wp.append (wp_addrToExpr s s a ha fun _ _ => rfl) fun s1 ⟨_, hr1, hm1, hz1, ha1, _⟩ =>
      Program.wp.mono (wp_cmp_mem_imm .W8 s1 _ (a.eval s.regs.get64) v8 0#8
        (fun {_} p => ha1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) fun _ hr => hr ▸
        ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, rfl⟩
  refine Program.wp.eventually hwPre hinfPre ?_ (fun _ _ hf => hf.elim)
  rintro s2 ⟨hr2, hm2, hz2, hst2⟩
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hinfJcc) ?_
  simp only [t_step_simp]
  have hrun := hk s2 (x64_frame_of_eq hr2 hz2 (updFlags_maskAll s s2)) hm2
  have hlab : Kraken.Labels.label! l = Host.addrOf j := hj
  have hlen : k + (preCmp ++ [ins (.jcc cc l)]).length = k + preCmp.length + 1 := by
    rw [List.length_append, List.length_singleton, Nat.add_assoc]
  have hcond : cc.interp s2.status = if inv then !b else b := by
    rw [hst2, hv8]; cases inv <;> cases b <;> rfl
  cases hb' : (if inv then !b else b) with
  | true => simp only [hcond.trans hb', ↓reduceIte, hlab]; exact hrun.1 hb'
  | false => simp only [hcond.trans hb', Bool.false_eq_true, ↓reduceIte, ← hlen]; exact hrun.2 hb'

private noncomputable def rmwKindEval {n : Nat} : RmwKind → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b | .sub, a, b => a - b
  | .and, a, b => a &&& b | .or, a, b => a ||| b | .xor, a, b => a ^^^ b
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
  cases k <;> cases w <;> (
    dsimp only [rmwMemI, rmwKindEval, regW]
    simp only [t_step_simp, haddr]
    rw [load_All_of_loadInt_z (h := hi)]
    simp only [t_step_simp, haddr]
    try intro _
    rw [store_All_of_loadInt_z (h := hi)]
    simp only [t_step_simp, storeMem_width_eq s.dmem _]
    refine rmwOp_close trivial s _ ?_
    first | (simp only [hry, BitVec.add_comm]; done) | (simp only [hry]; done)
          | (rw [← hry]; (try rw [BitVec.add_comm])
             dsimp only [Width.bits]; rw [BitVec.setWidth_eq]))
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
  cases k <;> cases w <;> (
    dsimp only [rmwMemI, rmwKindEval, immBitsOp]
    simp only [t_step_simp, Int64.toBitVec_ofBitVec, htr, haddr]
    rw [load_All_of_loadInt_z (h := hi)]
    simp only [t_step_simp, haddr]
    try intro _
    rw [store_All_of_loadInt_z (h := hi)]
    simp only [t_step_simp, storeMem_width_eq s.dmem _]
    refine rmwOp_close trivial s _ ?_; first | rfl | rw [BitVec.add_comm])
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
  cases isInc <;> (
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases w <;> (
      dsimp only [insW]
      simp only [t_step_simp, haddr]
      rw [load_All_of_loadInt_z (h := hi)]
      simp only [t_step_simp, haddr]
      rw [store_All_of_loadInt_z (h := hi)]
      simp only [t_step_simp, storeMem_width_eq s.dmem _]
      exact rmwIncDec_close trivial s rfl (by simp only [StatusFlags.from_result])))
private theorem addrToExpr_maskNone (a : AddrArg Reg64) : (addrToExpr a).2.2 = maskNone := by
  cases a with
  | imm _ => rfl
  | baseDisp _ off =>
    dsimp only [addrToExpr, addrToExprIns]
    cases (off == 0) <;> first | rfl | (cases fitsImm32 off.toBitVec <;> rfl)
  | baseIdxDisp _ _ _ off =>
    dsimp only [addrToExpr, addrToExprIns]; cases fitsImm32 off.toBitVec <;> rfl
private theorem rmwKindEval_inc {n : Nat} {kd : RmwKind} {va cy : BitVec n}
    (h : ((kd == .add && cy == 1#n) || (kd == .sub && cy == -1#n)) = true) :
    rmwKindEval kd va cy = va + 1#n := by
  cases kd with
  | add => rw [show cy = 1#n by simpa [Bool.and_eq_true, beq_iff_eq] using h]; rfl
  | sub =>
    rw [show cy = -1#n by simpa [Bool.and_eq_true, beq_iff_eq] using h]
    dsimp only [rmwKindEval]; rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]
  | and | or | xor => cases h
private theorem rmwKindEval_dec {n : Nat} {kd : RmwKind} {va cy : BitVec n}
    (h : ((kd == .sub && cy == 1#n) || (kd == .add && cy == -1#n)) = true) :
    rmwKindEval kd va cy = va - 1#n := by
  cases kd with
  | add =>
    rw [show cy = -1#n by simpa [Bool.and_eq_true, beq_iff_eq] using h]
    dsimp only [rmwKindEval]; rw [BitVec.sub_eq_add_neg]
  | sub => rw [show cy = 1#n by simpa [Bool.and_eq_true, beq_iff_eq] using h]; rfl
  | and | or | xor => cases h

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
  dsimp only [x64Gpr, x64RmwMem] at hc0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64RmwMemIns at hc
  cases hva : x64AddrValid a with | false => rw [hva] at hc; cases hc | true =>
  rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  cases hk? : x64RmwKind? code with | none => rw [hk?] at hc; cases hc | some kd =>
    rw [hk?] at hc; dsimp only at hc
    have hp_match : P (rmwKindEval kd va vb, ()) := by
      cases code with
      | add | sub | and | or | xor => cases hk?; exact hwp
      | _ => exact none_ne_some rfl hk?
    refine withWidth_elim hc fun w hn hw => ?_; subst hn
    have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_left _ hr)
    have runRmwTail (tail : List Directive) (cl : FlagMask) (want : BitVec w.bits)
        (hwant : P (want, ())) (hc_eq : emitClean ci = (addrToExpr a).1 ++ tail) (hcl : clob = cl)
        (htail : ∀ (s1 : MachineData),
          (∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r) → s1.dmem = s.dmem →
          ∀ (ha1 : ∀ (regs' : Reg64s) (_ : ∀ r ∈ .r10 :: a.regs, regs'.get64 r = s1.regs.get64 r)
            [Kraken.Labels] (p : Std.Rco Int64),
            (@AddrExpr.interp _ ⟨.W64⟩ (addrToExpr a).2.1 regs' p).zeroExtend 64 =
              a.eval s.regs.get64) [Host] (E : Int64 → MachineData → Prop),
          _root_.Program.wp tail (fun s2 =>
            (∀ r, r ∉ x64Scratch → s2.regs.get64 r = s1.regs.get64 r) ∧
            s2.dmem = storeMem s1.dmem (.bits w.bits) (a.eval s.regs.get64) want ∧
            s2.zmms = s1.zmms ∧ ∀ cc, (x64CondReads cc).disjoint cl = true →
              x64Mach.evalCond s2 cc = x64Mach.evalCond s1 cc) E s1) :
        x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) x64Scratch [] clob s
          (fun s' => ∃ rv : BitVec w.bits, P (rv, ()) ∧ x64Mach.mem s' =
            storeMem (x64Mach.mem s) (.bits w.bits) (a.eval (x64Mach.getGpr s)) rv) post := by
      subst hcl; rw [hc_eq]
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.append (wp_addrToExpr s s a ha fun _ _ => rfl)
          fun s1 ⟨_, hr1, hm1, hz1, ha1, hf1⟩ =>
        Program.wp.mono (htail s1 hr1 hm1 ha1 _) fun _ ⟨hr2, hm2, hz2, hfc2⟩ =>
          ⟨⟨_, hwant, hm2.trans (hm1 ▸ rfl)⟩, x64_frame_of_eq
            (fun r hr => (hr2 r hr).trans (hr1 r (ne_of_not_mem_x64Scratch hr).1)) (hz2.trans hz1)
            fun cc hd => (hfc2 cc hd).trans
              (hf1 cc (by rw [addrToExpr_maskNone]; exact FlagMask.disjoint_none _))⟩
    cases pb with
    | vec _ => cases hw
    | gpr ry =>
      dsimp only at hw; rcases Prod.mk.inj (Option.some.inj hw) with ⟨rfl, rfl⟩
      have hry10 :=
        (ne_of_not_mem_x64Scratch (hregs ry (List.mem_append_right _ List.mem_cons_self))).1
      exact runRmwTail [.instr (rmwMemI w kd (addrToExpr a).2.1 (.reg (regW w ry)))] maskAll _
        hp_match (by rw [emitClean_append, emitClean_cons, emitClean_nil]; rfl) rfl
        fun s1 hr1 hm1 ha1 {_} _ =>
          Program.wp.mono (wp_rmwMem_op_reg w kd s1 _ (a.eval s.regs.get64) va vb ry
            (by rw [hr1 ry hry10, hpb.2]) (fun {_} p => ha1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv))
            fun _ ⟨_, hr⟩ => hr ▸ ⟨fun _ _ => rfl, rfl, rfl, updFlags_maskAll _ _⟩
    | imm cy =>
      dsimp only at hw; rcases hpb with rfl
      have go_incDec (isInc : Bool)
          (hstep : rmwKindEval kd va cy = if isInc then va + 1#w.bits else va - 1#w.bits)
          (hw' : (some ((addrToExprIns a).1 ++ [x64InsI w (if isInc then
              .inc (.mem (addrToExprIns a).2.1) else .dec (.mem (addrToExprIns a).2.1))],
            maskDecInc) : Option (List Instr × FlagMask)) = some (ci, clob)) :
          x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) x64Scratch [] clob s
            (fun s' => ∃ rv : BitVec w.bits, P (rv, ()) ∧ x64Mach.mem s' =
              storeMem (x64Mach.mem s) (.bits w.bits) (a.eval (x64Mach.getGpr s)) rv) post := by
        rcases Prod.mk.inj (Option.some.inj hw') with ⟨rfl, rfl⟩; rw [hstep] at hp_match
        exact runRmwTail [insW w (if isInc then .inc (.mem (addrToExpr a).2.1) else
            .dec (.mem (addrToExpr a).2.1))] maskDecInc _ hp_match
          (by rw [emitClean_append, emitClean_cons, emitClean_nil]; cases isInc <;> rfl) rfl
          fun s1 _ hm1 ha1 {_} _ =>
            Program.wp.mono (wp_rmwMem_incDec w isInc s1 _ (a.eval s.regs.get64) va
              (fun {_} p => ha1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv))
              fun _ ⟨_, hcf, hr⟩ => hr ▸ ⟨fun _ _ => rfl, rfl, rfl, updFlags_maskDecInc hcf⟩
      by_cases hinc : ((kd == .add && cy == 1#w.bits) || (kd == .sub && cy == -1#w.bits)) = true
      · rw [hinc, ite_eq_left rfl] at hw; exact go_incDec true (rmwKindEval_inc hinc) hw
      rw [Bool.eq_false_iff.mpr hinc, ite_eq_right Bool.false_ne_true] at hw
      by_cases hdec : ((kd == .sub && cy == 1#w.bits) || (kd == .add && cy == -1#w.bits)) = true
      · rw [hdec, ite_eq_left rfl] at hw; exact go_incDec false (rmwKindEval_dec hdec) hw
      rw [Bool.eq_false_iff.mpr hdec, ite_eq_right Bool.false_ne_true] at hw
      by_cases him : (w != .W64 || fitsImm32 (cy.setWidth 64)) = true
      · rw [him, ite_eq_left rfl] at hw; rcases Prod.mk.inj (Option.some.inj hw) with ⟨rfl, rfl⟩
        exact runRmwTail [.instr (rmwMemI w kd (addrToExpr a).2.1 (immBitsOp w cy))] maskAll _
          hp_match (by rw [emitClean_append, emitClean_cons, emitClean_nil]; rfl) rfl
          fun s1 _ hm1 ha1 {_} _ =>
            Program.wp.mono (wp_rmwMem_op_imm w kd s1 _ (a.eval s.regs.get64) va cy
              (fun {_} p => ha1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv))
              fun _ ⟨_, hr⟩ => hr ▸ ⟨fun _ _ => rfl, rfl, rfl, updFlags_maskAll _ _⟩
      rw [Bool.eq_false_iff.mpr him, ite_eq_right Bool.false_ne_true] at hw
      rcases Prod.mk.inj (Option.some.inj hw) with ⟨rfl, rfl⟩
      exact runRmwTail [moviD .r11 (cy.setWidth 64),
          .instr (rmwMemI w kd (addrToExpr a).2.1 (.reg (regW w .r11)))] maskAll _ hp_match
        (by rw [emitClean_append, emitClean_cons, emitClean_cons, emitClean_nil]; rfl) rfl
        fun s1 _ hm1 ha1 {_} _ =>
          Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s1 .r11 (cy.setWidth 64)))
            fun _ hr => hr ▸ Program.wp.mono
              (wp_rmwMem_op_reg w kd _ _ (a.eval s.regs.get64) va cy .r11
                (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
                (fun {_} p => ha1 _ (fun r hr => (List.mem_cons.mp hr).elim
                  (fun e => e ▸ Reg64s.get64_set64_of_ne _ .r11 .r10 _ (by decide))
                  (fun h' => Reg64s.get64_set64_of_ne _ .r11 r _
                    (ne_of_not_mem_x64Scratch (ha r h')).2.symm)) p) (hm1 ▸ hlv))
              fun _ ⟨_, hr'⟩ => hr' ▸ ⟨fun r hr => Reg64s.get64_set64_of_ne _ .r11 r _
                (ne_of_not_mem_x64Scratch hr).2.symm, rfl, rfl, updFlags_maskAll _ _⟩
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
  dsimp only [x64Gpr, x64LeaArith] at hc0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64LeaArithIns at hc
  cases hfit : fitsImm32 disp.toBitVec with | false => rw [hfit] at hc; cases hc | true =>
  rw [hfit, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  have go : ∀ (wd : Width) (hw : wd = .W32 ∨ wd = .W64), wd.bits = w → ∀ (b? : Option Reg64),
      (∀ r, b? = some r → GprHolds (x64Mach.getGpr s r) (.bits w) vb) →
      (match b? with
      | some rb =>
        if idx != .rsp then some ([x64InsI wd (.lea (regW wd rd) (atSIB rb idx sc disp))], maskNone)
        else if sc == .s1 && rb != .rsp then
          some ([x64InsI wd (.lea (regW wd rd) (atSIB idx rb .s1 disp))], maskNone)
        else none
      | none =>
        if idx != .rsp then some ([x64InsI wd (.lea (regW wd rd) (atIdx idx sc disp))], maskNone)
        else none) = some (ci, clob) →
      x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) (rd :: x64Scratch) [] clob s
        (fun s' => GprHolds (x64Mach.getGpr s' rd) (.bits w)
            ((if b?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w) ∧
          (z32 = true → x64Mach.getGpr s' rd =
            ((if b?.isSome then vb else 0#w) + (vi <<< sc.shift) +
              disp.toBitVec.setWidth w).setWidth 64) ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
    rintro wd hw rfl b? hvb' hci
    have hvi' : (s.regs.get64 idx).setWidth wd.bits = vi := (GprHolds.bits_iff wd _ _).1 hvi
    have finLea : ∀ (raw want : BitVec wd.bits) (_ : raw = want) (d : Instr),
        Directive.FallsTo (.instr d) s (fun s' => ∃ rv : BitVec 64, rv.setWidth wd.bits = raw ∧
          (wd = .W32 → rv = raw.setWidth 64) ∧ s' = { s with regs := s.regs.set64 rd rv }) →
        x64Mach.FallsTo x64Gpr.condReads h k (emitClean [d]) (rd :: x64Scratch) [] maskNone s
          (fun s' => GprHolds (x64Mach.getGpr s' rd) (.bits wd.bits) want ∧
            (z32 = true → x64Mach.getGpr s' rd = want.setWidth 64) ∧ x64Mach.mem s' = x64Mach.mem s)
          post := fun raw want heq d hft => by
      subst heq; simp only [emitClean_cons, emitClean_nil]
      refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (Directive.FallsTo.wp hft) ?_
      rintro _ ⟨rv, hrv, hrvz, rfl⟩
      refine ⟨⟨(GprHolds.bits_iff wd _ _).2 (by rw [Reg64s.get64_set64_same, hrv]), fun hz => by
          have ht := hz32 hz; have hw32 : wd = .W32 := by cases wd <;> simp [Width.bits] at ht; rfl
          dsimp only [x64Mach, Machine.getGpr]; rw [Reg64s.get64_set64_same, hrvz hw32], rfl⟩,
        x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
          fun h => hr (h ▸ List.mem_cons_self)) rfl (updFlags_of_status_eq rfl _)⟩
    cases b? with
    | some rb =>
      have hvbr : (s.regs.get64 rb).setWidth wd.bits = vb :=
        (GprHolds.bits_iff wd _ _).1 (hvb' rb rfl)
      dsimp only at hci
      by_cases hrsp : (idx != .rsp) = true
      · rw [hrsp, ite_eq_left rfl] at hci; rcases Prod.mk.inj (Option.some.inj hci) with ⟨rfl, rfl⟩
        exact finLea _ _ (by rw [hvbr, hvi']; rfl) _
          (fallsTo_leaSIB_disp_z wd hw s rd rb idx sc disp)
      rw [Bool.eq_false_iff.mpr hrsp, ite_eq_right Bool.false_ne_true] at hci
      cases hswap : (sc == .s1 && rb != .rsp) with
      | false => rw [hswap, ite_eq_right Bool.false_ne_true] at hci; cases hci
      | true =>
        rw [hswap, ite_eq_left rfl] at hci
        have hsc : sc = .s1 := by
          have := (Bool.and_eq_true_iff.mp hswap).1; cases sc with | s1 => rfl | _ => cases this
        subst hsc; rcases Prod.mk.inj (Option.some.inj hci) with ⟨rfl, rfl⟩
        exact finLea _ _ (by simp only [AddrScale.shift, BitVec.shiftLeft_zero, hvbr, hvi',
          Option.isSome_some, ↓reduceIte]; rw [BitVec.add_comm vi vb]) _
          (fallsTo_leaSIB_disp_z wd hw s rd idx rb .s1 disp)
    | none =>
      dsimp only at hci
      cases hrsp : (idx != .rsp) with
      | false => rw [hrsp, ite_eq_right Bool.false_ne_true] at hci; cases hci
      | true =>
        rw [hrsp, ite_eq_left rfl] at hci; rcases Prod.mk.inj (Option.some.inj hci) with ⟨rfl, rfl⟩
        exact finLea _ _
          (by rw [hvi']; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            BitVec.zero_add]) _ (fallsTo_leaIdx_z wd hw s rd idx sc disp)
  by_cases h32 : w = 32; · subst h32; exact go .W32 (.inl rfl) rfl base? hvb hc
  by_cases h64 : w = 64; · subst h64; exact go .W64 (.inr rfl) rfl base? hvb hc
  delta x64LeaArithIns.match_3 at hc; rw [dif_neg_p h32, dif_neg_p h64] at hc; cases hc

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
private theorem boolBinSelfIns_clob_ne_none (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    (rd : Reg64) {p : PArg Reg64 RegMm CondCode .bool} {c : List Instr} {clob : FlagMask}
    (hc : boolBinSelfIns insFn rd p = some (c, clob)) : clob ≠ maskNone := by
  cases p <;> (delta boolBinSelfIns at hc; try delta boolArgTo8I at hc; dsimp only at hc) <;>
    first | (cases hc; done) | (rcases Prod.mk.inj (Option.some.inj hc) with ⟨_, rfl⟩; decide)
private theorem boolBinDstIns_clob_ne_none (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    (rd : Reg64) {p1 p2 : PArg Reg64 RegMm CondCode .bool} {c : List Instr} {clob : FlagMask}
    (hc : boolBinDstIns insFn rd p1 p2 = some (c, clob)) : clob ≠ maskNone := by
  cases p1 <;> cases p2 <;>
    (delta boolBinDstIns at hc; try delta boolArgTo8I at hc; dsimp only at hc) <;>
    first | (cases hc; done) | (rcases Prod.mk.inj (Option.some.inj hc) with ⟨_, rfl⟩; decide)
private theorem opBoolBinIns_clob_ne_none (op : Bool → Bool → Bool)
    (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {rd : Reg64} {c : List Instr} {clob : FlagMask}
    (hc : opBoolBinIns op insFn pa pb (.gpr rd) = some (c, clob))
    (h1 : ∀ a b, ¬ (pa = .imm a ∧ pb = .imm b)) : clob ≠ maskNone := by
  have hrb : ∀ (rb : Reg64) (p1 p2 : PArg Reg64 RegMm CondCode .bool),
      (if rb == rd then boolBinSelfIns insFn rd p1 else boolBinDstIns insFn rd p1 p2) =
        some (c, clob) → clob ≠ maskNone := fun rb p1 p2 h => by
    cases h' : (rb == rd) <;> simp only [h', Bool.false_eq_true, ↓reduceIte] at h
    · exact boolBinDstIns_clob_ne_none insFn rd h
    · exact boolBinSelfIns_clob_ne_none insFn rd h
  cases pa with
  | vec _ | flag _ =>
    cases pb with
    | gpr rb => delta opBoolBinIns at hc; dsimp only at hc; exact hrb rb _ _ hc
    | _ => delta opBoolBinIns at hc; dsimp only at hc; exact boolBinDstIns_clob_ne_none insFn rd hc
  | imm a =>
    cases pb with
    | imm b => exact absurd ⟨rfl, rfl⟩ (h1 a b)
    | gpr rb => delta opBoolBinIns at hc; dsimp only at hc; exact hrb rb _ _ hc
    | _ => delta opBoolBinIns at hc; dsimp only at hc; exact boolBinDstIns_clob_ne_none insFn rd hc
  | gpr ra =>
    delta opBoolBinIns at hc; dsimp only at hc
    cases hra : (ra == rd) with
    | true => rw [hra, ite_eq_left rfl] at hc; exact boolBinSelfIns_clob_ne_none insFn rd hc
    | false =>
      rw [hra, ite_eq_right Bool.false_ne_true] at hc
      cases pb with
      | gpr rb => dsimp only at hc; exact hrb rb _ _ hc
      | _ => dsimp only at hc; exact boolBinDstIns_clob_ne_none insFn rd hc
private theorem x64Gpr_op_boolFlag_bin {h : x64Mach.Host} {k : Nat} (bk : Option Bool)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {rd : Reg64} {cc : CondCode} {vh : VariantHint}
    {ci : List Instr} {clob : FlagMask} {va vb : Bool} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hfl : x64BoolFlagOut (boolBinOpCode bk) (pa, pb, ()) (.gpr rd) = some cc)
    (hc : x64OpIns (boolBinOpCode bk) (pa, pb, ()) (.gpr rd, ()) vh = some (ci, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hdst : ∀ r ∈ (PDst.gpr rd : PDst Reg64 RegMm CondCode .bool).gprs, r ∉ x64Scratch)
    (ha : x64Mach.PArgHolds s .bool pa va) (hb : x64Mach.PArgHolds s .bool pb vb)
    (hwp : (boolBinOpCode bk).wp (va, vb, ()) P) :
    x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci)
      ((PDst.gpr rd : PDst Reg64 RegMm CondCode .bool).gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ b : Bool, P (b, ()) ∧ x64Mach.PDstHolds s' .bool (.gpr rd) b ∧
          x64Mach.evalCond s' cc = b) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  have hcc : cc = .nz := by
    cases bk with
    | none =>
      cases pa <;> cases pb <;>
        first | exact some_ne_none hfl rfl | exact (Option.some.inj hfl).symm
    | some b => cases b <;> cases pa <;> cases pb <;>
        first | exact some_ne_none hfl rfl | exact (Option.some.inj hfl).symm
  have hnimm : ∀ a b, ¬ (pa = .imm a ∧ pb = .imm b) := fun a b ⟨ha0, hb0⟩ => by
    subst ha0 hb0
    cases bk with
    | none => exact some_ne_none hfl rfl
    | some b0 => cases b0 <;> exact some_ne_none hfl rfl
  subst hcc
  have fin (op : Bool → Bool → Bool) (insFn : Dst .W8 → Operand .W8 → Operation .W8)
      (bvOp : BitVec 8 → BitVec 8 → BitVec 8) (hcomm : ∀ a b, op a b = op b a)
      (fb : ∀ dst src s0, Directive.FallsTo (ins8 (insFn (.reg (b8 dst)) (.reg (b8 src)))) s0
        (fun s' => ∃ status, status.zf = decide (bvOp ((s0.regs.get64 dst).setWidth 8)
            ((s0.regs.get64 src).setWidth 8) = 0#8) ∧
          s' = { s0 with regs := s0.regs.set64 dst ((s0.regs.get64 dst).replaceLow
            (bvOp ((s0.regs.get64 dst).setWidth 8) ((s0.regs.get64 src).setWidth 8))), status }))
      (hrel : ∀ a b : Bool, bvOp (BitVec.ofNat 8 a.toNat) (BitVec.ofNat 8 b.toNat) =
        BitVec.ofNat 8 (op a b).toNat)
      (hc' : opBoolBinIns op insFn pa pb (.gpr rd) = some (ci, clob)) (hp : P (op va vb, ())) :
      x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci)
        ((PDst.gpr rd : PDst Reg64 RegMm CondCode .bool).gprs ++ x64Scratch) [] clob s
        (fun s' => (∃ b : Bool, P (b, ()) ∧ x64Mach.PDstHolds s' .bool (.gpr rd) b ∧
            x64Mach.evalCond s' .nz = b) ∧ x64Mach.mem s' = x64Mach.mem s) post :=
    x64_fallsTo_of_wp fun {_} _ =>
      Program.wp.mono (opBoolBin_flag_spec op insFn hcomm
        (fun dst src s0 => fallsTo_boolBin8_of (fb dst src s0) hrel) hc' hdst hargs ha hb)
        fun _ ⟨⟨hhold, hmem, hfr⟩, hcc⟩ =>
          ⟨⟨⟨op va vb, hp, hhold, hcc (opBoolBinIns_clob_ne_none op insFn hc' hnimm)⟩, hmem⟩,
            by rw [tupDstGprs_one] at hfr; exact hfr⟩
  cases bk with
  | none => exact fin _ _ _ Bool.and_comm (fun d sr s0 => fallsTo_and8 s0 d sr) (by decide) hc hwp
  | some b =>
    cases b with
    | false => exact fin _ _ _ Bool.or_comm (fun d sr s0 => fallsTo_or8 s0 d sr) (by decide) hc hwp
    | true => exact fin _ _ _ Bool.xor_comm (fun d sr s0 => fallsTo_xor8 s0 d sr) (by decide) hc hwp
private theorem finishBoolFlag {h : x64Mach.Host} {k : Nat}
    {pd : PDst Reg64 RegMm CondCode .bool} {cc : CondCode} {ci : List Instr} {clob : FlagMask}
    {P : Tup Val [.bool] → Prop} {s : MachineData} {post : MachineState → Prop}
    (want : Bool) (hp : P (want, ()))
    (hwp' : ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp (emitClean ci)
        (fun s' => OpPostDst1 .bool pd want clob s s' ∧ cc.interp s'.status = want) E s) :
    x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ b : Bool, P (b, ()) ∧ x64Mach.PDstHolds s' .bool pd b ∧
          x64Mach.evalCond s' cc = b) ∧ x64Mach.mem s' = x64Mach.mem s) post :=
  x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp' _) fun _ ⟨⟨hhold, hmem, hfr⟩, hcc⟩ =>
    ⟨⟨⟨want, hp, hhold, hcc⟩, hmem⟩, by rw [tupDstGprs_one] at hfr; exact hfr⟩

private inductive BoolFlagClass : {sig : List Ty} → OpCode sig [.bool] → Prop
  | copy : BoolFlagClass (.copy .bool)
  | not : BoolFlagClass (.not .bool)
  | boolBin (bk : Option Bool) : BoolFlagClass (boolBinOpCode bk)
private theorem x64BoolFlagOut_class {sig : List Ty} {code : OpCode sig [.bool]}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {rd : Reg64} {vh : VariantHint}
    {ci : List Instr} {clob : FlagMask} {cc : CondCode}
    (hc : x64OpIns code pas (.gpr rd, ()) vh = some (ci, clob))
    (hfl : x64BoolFlagOut code pas (.gpr rd) = some cc) : BoolFlagClass code := by
  cases x64OpIns_scalarClass hc with
  | copyBool isD => cases isD with | false => exact .copy | true => exact none_ne_some rfl hfl
  | notBool => exact .not
  | boolBin bk => exact .boolBin bk
  | cmp _ _ _ _ => exact none_ne_some rfl hfl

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
  dsimp only [x64Gpr, x64Op] at hc0 hfl; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  cases pd with
  | vec _ | flag _ => exact none_ne_some (rfl : x64BoolFlagOut code pas _ = none) hfl
  | gpr rd =>
    cases x64BoolFlagOut_class hc hfl with
    | copy =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      exact finishBoolFlag va hwp fun {_} _ => opCopyBool_boolFlag_spec hfl hc (trel1 hvs)
    | not =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      exact finishBoolFlag (!va) hwp fun {_} _ => opBoolNot_boolFlag_spec hfl hc (trel1 hvs)
    | boolBin bk =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩; obtain ⟨ha, hb⟩ := trel2 hvs
      exact x64Gpr_op_boolFlag_bin bk hfl hc (arg2_not_sc hargs) hdst ha hb hwp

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
  dsimp only [x64Gpr, x64Op] at hc0 hfl; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64OpIns at hc; dsimp only at hc
  exact withWidth_elim hc fun w hn hw => by
    subst hn
    exact x64_fallsTo_of_wp fun {_} _ =>
      Program.wp.mono (opCmp_flags_spec w co hfl hw hargs hpa hpb)
        fun _ ⟨⟨hhold, hmem, hfr⟩, hcmp⟩ =>
          ⟨⟨hhold, hcmp, hmem⟩, by rw [tupDstGprs_one] at hfr; exact hfr⟩

private inductive AluZeroClass (n : Nat) : {sig : List Ty} → OpCode sig [.bits n] → Prop
  | neg : AluZeroClass n (.neg (.bits n))
  | aluBin (bk : AluBinKind) (hne : bk ≠ .mul) : AluZeroClass n (aluBinOpCode bk n)
private theorem x64AluZeroOut_class {sig : List Ty} {n : Nat} {code : OpCode sig [.bits n]}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {rd : Reg64} {vh : VariantHint}
    {ci : List Instr} {clob : FlagMask} {eqNe : Bool}
    (hc : x64OpIns code pas (.gpr rd, ()) vh = some (ci, clob))
    (hfl : x64AluZeroOut n code (.gpr rd) = some eqNe) : AluZeroClass n code := by
  cases x64OpIns_scalarClass hc with
  | neg _ => exact .neg
  | aluBin bk _ =>
    cases bk with | mul => exact none_ne_some rfl hfl | _ => exact .aluBin _ (by decide)
  | copyBits isD _ => cases isD <;> exact none_ne_some rfl hfl
  | shift sk _ => cases sk <;> exact none_ne_some rfl hfl
  | funnel isR _ => cases isR <;> exact none_ne_some rfl hfl
  | bitcnt bk _ => cases bk <;> exact none_ne_some rfl hfl
  | div isS isR _ => cases isS <;> cases isR <;> exact none_ne_some rfl hfl
  | cmp _ _ _ hm => cases hm
  | notBits _ | bswap _ | select _ | zext _ _ | sext _ _ | trunc _ _ | ofBool _
  | bitcast _ _ _ => exact none_ne_some rfl hfl

theorem x64Gpr_op_aluZero_spec {h : x64Mach.Host} {k : Nat} {sig : List Ty} {n : Nat}
    {code : OpCode sig [.bits n]} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {pd : PDst Reg64 RegMm CondCode (.bits n)} {eqNe : Bool} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hfl : x64Gpr.aluZeroOut? n code pd = some eqNe) (hcl : clob ≠ FlagMask.none)
    (hc0 : x64Gpr.op code pas (pd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec n, P (rv, ()) ∧ x64Mach.PDstHolds s' (.bits n) pd rv ∧
          (∀ rd, n = 32 → pd = .gpr rd → x64Gpr.zeroUpper32Op code pas (.gpr rd, ()) = true →
            x64Mach.getGpr s' rd = rv.setWidth 64) ∧
          FlagCmpOk x64Mach x64Gpr s' rv 0#n eqNe) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64Gpr, x64Op] at hc0 hfl; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  cases pd with
  | vec _ => exact none_ne_some (rfl : x64AluZeroOut n code (.vec _) = none) hfl
  | gpr rd =>
    cases x64AluZeroOut_class hc hfl with
    | neg =>
      have heq : true = eqNe := Option.some.inj hfl
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; delta x64OpIns at hc; dsimp only at hc
      refine withWidth_elim hc fun w hn hw => ?_; subst hn heq
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (opNeg_aluZero_spec w hcl hw (trel1 hvs))
          fun _ ⟨⟨hhold, hmem, hfr⟩, hz32, hfc⟩ =>
          ⟨⟨⟨-va, hwp, hhold,
            (fun _ hn heq' _ => by cases heq'; cases w <;> first | exact hz32 rfl | cases hn),
            hfc⟩, hmem⟩, hfr⟩
    | aluBin bk hne =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩; obtain ⟨ha, hb⟩ := trel2 hvs
      rw [x64OpIns_aluBin] at hc
      have heq : eqNe = (bk == .add || bk == .sub) := by
        cases bk with | mul => exact absurd rfl hne | _ => exact (Option.some.inj hfl).symm
      refine withWidth_elim hc fun w hn hw => ?_; subst hn
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (opBin_aluZero_spec w bk hne eqNe heq hcl hw (dst1_not_sc hdst)
          (arg2_not_sc hargs) ha hb) fun _ ⟨⟨hhold, hmem, hfr⟩, hz32, hfc⟩ =>
          ⟨⟨⟨_, wp_aluBin_eq bk w.bits va vb P hwp, hhold,
            (fun _ hn heq' _ => by cases heq'; cases w <;> first | exact hz32 rfl | cases hn),
            hfc⟩, hmem⟩, hfr⟩

/-! ## 4. `op_zext` and Scratch-Constant-Aware (`Scr`) Specifications -/

theorem x64ZeroUpper32Op_bits32 {sig : List Ty} (code : OpCode sig [.bits 32])
    (pas : Tup (PArg Reg64 RegMm CondCode) sig) (rd : Reg64) :
    x64ZeroUpper32Op code pas (.gpr rd, ()) = x64ZeroUpper32Bits32 code pas rd := by
  delta x64ZeroUpper32Op; exact dite_eq_left rfl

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
private theorem x64ZeroUpper32Op_ne_32 {sig : List Ty} {n : Nat} (h32 : n ≠ 32)
    (code : OpCode sig [.bits n]) (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n]) :
    x64ZeroUpper32Op code pas dsts = false := by delta x64ZeroUpper32Op; exact dite_eq_right h32
private theorem zeroUpper32Op_ret_eq {sig : List Ty} {t0 : Ty} (code : OpCode sig [t0])
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {rd : Reg64}
    (h : x64ZeroUpper32Op code pas (.gpr rd, ()) = true) : t0 = .bits 32 := by
  cases t0 with
  | bits n => by_cases h32 : n = 32; · subst h32; rfl
              · rw [x64ZeroUpper32Op_ne_32 h32] at h; cases h
  | _ => cases h

theorem x64ZeroExtOp_sext_eq {m n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits m)} {rd : Reg64}
    (h : x64Gpr.zeroExtOp (.sext m n) (pa, ()) (.gpr rd, ()) = true) :
    n = 32 ∧ (m == 8 || m == 16) = true := by
  dsimp only [x64Gpr] at h; delta x64ZeroExtOp at h
  by_cases h32 : n = 32
  · subst h32
    rw [x64ZeroUpper32Op_bits32,
      show x64ZeroUpper32Bits32 (.sext m 32) (pa, ()) rd = (m == 8 || m == 16) from rfl] at h
    exact ⟨rfl, by cases hm : (m == 8 || m == 16) <;> first | rfl | (rw [hm] at h; cases h)⟩
  · rw [x64ZeroUpper32Op_ne_32 h32] at h; cases h

@[expose] def z32Trunc (m n : Nat) (pa : PArg Reg64 RegMm CondCode (.bits m)) (rd : Reg64) : Bool :=
  decide (n = 32) && (m == 64) && match pa with | .imm _ => true | .gpr rs => rs != rd | _ => false

theorem x64ZeroExtOp_trunc_eq {m n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits m)} {rd : Reg64}
    (h : x64Gpr.zeroExtOp (.trunc m n) (pa, ()) (.gpr rd, ()) = true) :
    n = 32 ∧ z32Trunc m n pa rd = true := by
  dsimp only [x64Gpr] at h; delta x64ZeroExtOp at h
  by_cases h32 : n = 32
  · subst h32
    rw [x64ZeroUpper32Op_bits32,
      show x64ZeroUpper32Bits32 (.trunc m 32) (pa, ()) rd = z32Trunc m 32 pa rd from rfl] at h
    exact ⟨rfl, by cases hz : z32Trunc m 32 pa rd <;> first | rfl | (rw [hz] at h; cases h)⟩
  · rw [x64ZeroUpper32Op_ne_32 h32] at h; cases h

theorem x64ZeroExtOp_bswap_eq {n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    (h : x64Gpr.zeroExtOp (.bswap (.bits n)) (pa, ()) (.gpr rd, ()) = true) : n = 32 := by
  by_cases h32 : n = 32
  · exact h32
  · dsimp only [x64Gpr] at h; delta x64ZeroExtOp at h; rw [x64ZeroUpper32Op_ne_32 h32] at h; cases h

@[expose] def BitcntKind.toOp (w : Width) : BitcntKind → OpCode [.bits w.bits] [.bits w.bits]
  | .clz => .clz w.bits | .cls => .cls w.bits | .ctz => .ctz w.bits | .popcnt => .popcnt w.bits

theorem x64ZeroExtOp_bitcnt_false (w : Width) (bk : BitcntKind) (hw : w ≠ .W32)
    (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    x64Gpr.zeroExtOp (bk.toOp w) (pa, ()) (.gpr rd, ()) = false := by
  have hb : w.bits ≠ 32 := fun h32 => hw (by cases w <;> simp [Width.bits] at h32 ⊢)
  have h0 := x64ZeroUpper32Op_ne_32 hb (bk.toOp w) (pa, ()) (.gpr rd, ())
  cases bk <;>
    (change (if x64ZeroUpper32Op (BitcntKind.toOp w _) (pa, ()) (.gpr rd, ()) = true
      then true else false) = false; rw [h0]; rfl)
private theorem zext_copyBool_ne (isD : Bool) (pa : PArg Reg64 RegMm CondCode .bool) (rd : Reg64) :
    x64ZeroExtOp (copyOpCode isD .bool) (pa, ()) (.gpr rd, ()) = true →
    match pa with | .imm _ => True | .gpr r => r ≠ rd | _ => False := by
  intro hz
  have hzu : x64ZeroUpper32Op (copyOpCode isD .bool) (pa, ()) (.gpr rd, ()) = false := by
    cases isD <;> rfl
  delta x64ZeroExtOp at hz; rw [hzu, ite_eq_right Bool.false_ne_true] at hz
  cases pa with
  | imm _ => trivial
  | gpr r => exact (bne_reg64_iff r rd).1 (by cases isD <;> exact hz)
  | flag _ | vec _ => cases isD <;> cases hz
private theorem x64Gpr_op_zext_wkAbi {h : x64Mach.Host} {k : Nat} {t0 : Ty} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {P : Tup Val [t0] → Prop} {s : MachineData}
    {post : MachineState → Prop} {rv : Val t0}
    (hwp' : ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp (emitClean ci) (fun s' =>
        AbiGprHolds (s'.regs.get64 rd) t0 rv ∧ s'.dmem = s.dmem ∧
        x64Mach.Frame x64CondReads s s' [rd] [] clob) E s)
    (hp : P (rv, ())) :
    x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) (rd :: x64Scratch) [] clob s
      (fun s' => (∃ rv' : Val t0, P (rv', ()) ∧ AbiGprHolds (x64Mach.getGpr s' rd) t0 rv') ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp' _) ?_
  rintro s' ⟨hab, hmem, hfr⟩
  exact ⟨⟨⟨rv, hp, hab⟩, hmem⟩,
    hfr.weaken (fun _ hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self)
      (fun _ hf => hf) (by simp)⟩

private inductive ZeroExtNon32Class : {sig : List Ty} → {t0 : Ty} → OpCode sig [t0] → Prop
  | copyBool (isD : Bool) : ZeroExtNon32Class (copyOpCode isD .bool)
  | zext (m n : Nat) : ZeroExtNon32Class (.zext m n)
  | ofBool (n : Nat) : ZeroExtNon32Class (.ofBool n)
  | notBool : ZeroExtNon32Class (.not .bool)
  | boolBin (bk : Option Bool) : ZeroExtNon32Class (boolBinOpCode bk)
private theorem x64ZeroExt_non32_class {sig : List Ty} {t0 : Ty} {code : OpCode sig [t0]}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {rd : Reg64} {vh : VariantHint}
    {ci : List Instr} {clob : FlagMask}
    (hzu : x64ZeroUpper32Op code pas (.gpr rd, ()) ≠ true)
    (hc : x64OpIns code pas (.gpr rd, ()) vh = some (ci, clob))
    (hz : x64ZeroExtOp code pas (.gpr rd, ()) = true) : ZeroExtNon32Class code := by
  delta x64ZeroExtOp at hz; rw [ite_eq_right hzu] at hz
  cases x64OpIns_scalarClass hc with
  | copyBool isD => exact .copyBool isD
  | zext m n => exact .zext m n
  | ofBool n => exact .ofBool n
  | notBool => exact .notBool
  | boolBin bk => exact .boolBin bk
  | copyBits isD _ => cases isD <;> cases hz
  | aluBin bk _ => cases bk <;> cases hz
  | shift sk _ => cases sk <;> cases hz
  | funnel isR _ => cases isR <;> cases hz
  | bitcnt bk _ => cases bk <;> cases hz
  | div isS isR _ => cases isS <;> cases isR <;> cases hz
  | neg _ | notBits _ | bswap _ | cmp _ _ _ _ | select _ | sext _ _ | trunc _ _
  | bitcast _ _ _ => cases hz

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
  · have ht0 : t0 = .bits 32 := zeroUpper32Op_ret_eq code hzu; subst ht0
    exact fun hinf kont => x64Gpr_op_zero32
      (show x64Gpr.zeroUpper32Op code pas (.gpr rd, ()) = true from hzu)
      hc0 rfl hargs hrd hvs hwp hinf
      fun s' ⟨⟨rv, hp, hzv⟩, hm⟩ hfr => kont s' ⟨⟨rv, hp, ⟨by decide, hzv⟩⟩, hm⟩ hfr
  · dsimp only [x64Gpr, x64Op] at hz hc0
    obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
    cases x64ZeroExt_non32_class hzu hc hz with
    | copyBool isD =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rw [x64OpIns_copyBool] at hc
      exact x64Gpr_op_zext_wkAbi
        (fun {_} _ => opCopyBool_zext_spec (zext_copyBool_ne isD pa rd hz) hc (trel1 hvs))
        (wp_copyBool_eq isD va P hwp)
    | zext m n =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      exact x64Gpr_op_zext_wkAbi (fun {_} _ => opZext_zext_spec m n hc (trel1 hvs)) hwp
    | ofBool n =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
      delta x64ZeroExtOp at hz; rw [ite_eq_right hzu] at hz
      have hnw : x64BitWidths.contains n = true := hz
      delta x64OpIns at hc; dsimp only at hc; rw [hnw] at hc
      exact x64Gpr_op_zext_wkAbi (fun {_} _ => by
        rcases mem_x64BitWidths hnw with rfl | rfl | rfl | rfl <;>
          first | exact opOfBool_zext_spec .W8 hc ha | exact opOfBool_zext_spec .W16 hc ha
                | exact opOfBool_zext_spec .W32 hc ha | exact opOfBool_zext_spec .W64 hc ha) hwp
    | notBool =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      delta x64ZeroExtOp at hz; rw [ite_eq_right hzu] at hz
      cases pa with
      | imm _ =>
        rcases trel1 hvs with rfl; delta x64OpIns at hc; dsimp only at hc
        exact x64Gpr_op_zext_wkAbi (fun {_} _ => opBoolNot_imm_zext_spec hc) hwp
      | _ => cases hz
    | boolBin bk =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩; obtain ⟨ha, hb⟩ := trel2 hvs
      delta x64ZeroExtOp at hz; rw [ite_eq_right hzu] at hz
      have himm : x64HasAllImm (sig := [.bool, .bool]) (pa, pb, ()) = true := by
        cases bk with | none => exact hz | some b => cases b <;> exact hz
      cases pa with
      | imm _ =>
        cases pb with
        | imm _ =>
          rcases ha with rfl; rcases hb with rfl
          cases bk with
          | none =>
            delta boolBinOpCode x64OpIns at hc; dsimp only at hc
            exact x64Gpr_op_zext_wkAbi (fun {_} _ => opBoolBin_imm_zext_spec _ _ hc) hwp
          | some b =>
            cases b <;> (
              delta boolBinOpCode x64OpIns at hc; dsimp only at hc
              exact x64Gpr_op_zext_wkAbi (fun {_} _ => opBoolBin_imm_zext_spec _ _ hc) hwp)
        | _ => cases himm
      | _ => cases himm

end

end LeanQbe.T.Amd64
