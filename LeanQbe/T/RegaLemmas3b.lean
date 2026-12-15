module

public import LeanQbe.T.RegaLemmas3e
import LeanQbe.T.RegaProofKit

/-!
# `RegaLemmas` Part 3b: `lowerOpBody_ok` and `lowerOp_ok`

Re-exports `LeanQbe.T.RegaLemmas3e` and proves `subGprZFact?_elim`, `lowerOpBody_subZext_ok`,
`lowerOpBody_fin`, `lowerOpBody_branches_elim`, `lowerOpBody_ok`, and `lowerOp_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

private theorem none_ne_some {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) : P :=
  nomatch h

private theorem isNone_ne_some {α : Type} {o : Option α} {x : α} {P : Prop}
    (h1 : o.isNone = true) (h2 : o = some x) : P := by
  rw [h2] at h1; cases h1

private theorem scrAddrOk_none {T : Target} {gs : List T.Reg} {s : T.mach.MData} :
    ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr gs none) s :=
  trivial

private theorem trel1_var_inv {G : VCtx} {t : Ty} {a₁ : Tup (Arg Val) [t]} {x : Nat}
    (h : TRel (ArgRel G) a₁ (.var x, ())) : ∃ v : Val t, a₁ = (.var v, ()) ∧ ⟨t, v, x⟩ ∈ G := by
  rcases a₁ with ⟨a, ⟨⟩⟩
  cases h with | cons ha _ => cases ha with | var hm => exact ⟨_, rfl, hm⟩

private theorem trel_cons_inv {α β : Ty → Type} {R : ∀ t, α t → β t → Prop} {t : Ty} {ts : List Ty}
    {a : α t} {as : Tup α ts} {b : β t} {bs : Tup β ts}
    (h : TRel R (as := t :: ts) (a, as) (b, bs)) : R t a b ∧ TRel R as bs := by
  cases h with | cons h1 h2 => exact ⟨h1, h2⟩

private theorem trel2_inv {α β : Ty → Type} {R : ∀ t, α t → β t → Prop} {t₁ t₂ : Ty}
    {a₁ : α t₁} {a₂ : α t₂} {b₁ : β t₁} {b₂ : β t₂}
    (h : TRel R (as := [t₁, t₂]) (a₁, a₂, ()) (b₁, b₂, ())) : R t₁ a₁ b₁ ∧ R t₂ a₂ b₂ :=
  let p := trel_cons_inv (ts := [t₂]) h; ⟨p.1, (trel_cons_inv (ts := []) p.2).1⟩

private theorem trel3_inv {α β : Ty → Type} {R : ∀ t, α t → β t → Prop} {t₁ t₂ t₃ : Ty}
    {a₁ : α t₁} {a₂ : α t₂} {a₃ : α t₃} {b₁ : β t₁} {b₂ : β t₂} {b₃ : β t₃}
    (h : TRel R (as := [t₁, t₂, t₃]) (a₁, a₂, a₃, ()) (b₁, b₂, b₃, ())) :
    R t₁ a₁ b₁ ∧ R t₂ a₂ b₂ ∧ R t₃ a₃ b₃ :=
  let p := trel_cons_inv (ts := [t₂, t₃]) h
  let q := trel_cons_inv (ts := [t₃]) p.2
  ⟨p.1, q.1, (trel_cons_inv (ts := []) q.2).1⟩

private def OpKont (T : Target) (host : T.mach.Host) (post : T.mach.State → Prop)
    (hints : T.Hints) (s₀ : T.mach.MData) (ra : T.mach.Addr) (n : Nat) (Rf : Mem 64 → Prop)
    (zl : Bool) (G : VCtx) (nv k : Nat) (st' : SymState T.toIsa) (c : List T.Directive)
    (σ : List (BitVec 64)) (m : Mem 64) {ts : List Ty} (P : Tup Val ts → Prop) : Prop :=
  ∀ (rvs : Tup Val ts) s', P rvs →
    Agree T (Tup.zip rvs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s' σ →
    MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st'.memDefs →
    Inv T hints s₀ ra n Rf m s' σ zl → T.mach.Run host (k + c.length) s' post

/-- $O(1)$-copy 18-way `<|>` eliminator: avoids quadratic tail duplication across 9-tuple arms. -/
private theorem orElse18_elim {α : Type} {Q : Prop}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : Option α} {v : α}
    (h : (a1 <|> a2 <|> a3 <|> a4 <|> a5 <|> a6 <|> a7 <|> a8 <|> a9 <|>
          a10 <|> a11 <|> a12 <|> a13 <|> a14 <|> a15 <|> a16 <|> a17 <|> a18) = some v)
    (k1 : a1 = some v → Q) (k2 : a2 = some v → Q) (k3 : a3 = some v → Q)
    (k4 : a4 = some v → Q) (k5 : a5 = some v → Q) (k6 : a6 = some v → Q)
    (k7 : a7 = some v → Q) (k8 : a8 = some v → Q) (k9 : a9 = some v → Q)
    (k10 : a10 = some v → Q) (k11 : a11 = some v → Q) (k12 : a12 = some v → Q)
    (k13 : a13 = some v → Q) (k14 : a14 = some v → Q) (k15 : a15 = some v → Q)
    (k16 : a16 = some v → Q) (k17 : a17 = some v → Q) (k18 : a18 = some v → Q) : Q :=
  (orElse_eq_some h).elim k1 fun h => (orElse_eq_some h).elim k2 fun h =>
  (orElse_eq_some h).elim k3 fun h => (orElse_eq_some h).elim k4 fun h =>
  (orElse_eq_some h).elim k5 fun h => (orElse_eq_some h).elim k6 fun h =>
  (orElse_eq_some h).elim k7 fun h => (orElse_eq_some h).elim k8 fun h =>
  (orElse_eq_some h).elim k9 fun h => (orElse_eq_some h).elim k10 fun h =>
  (orElse_eq_some h).elim k11 fun h => (orElse_eq_some h).elim k12 fun h =>
  (orElse_eq_some h).elim k13 fun h => (orElse_eq_some h).elim k14 fun h =>
  (orElse_eq_some h).elim k15 fun h => (orElse_eq_some h).elim k16 fun h =>
  (orElse_eq_some h).elim k17 k18

private def optInsert {α : Type} (nv : Nat) (t : Trie α) : Option α → Trie α
  | some x => t.insert nv x | none => t

private def optCons {α : Type} (xs : List α) : Option α → List α
  | some x => x :: xs | none => xs

private abbrev OpPickTail (I : Isa) :=
  FlagMask × Bool × Bool × Bool × Option FlagFact × Option I.Cond ×
    List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)

private def extraBoolRegs {I : Isa} (nv : Nat) (ts : List Ty) (ex : Option I.Cond)
    (base : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) :
    List (SymArg × RegLoc I.Reg I.VReg I.Cond) :=
  match ts, ex with
  | [.bool], some cc => (.var nv, .flag cc) :: base
  | _, _ => base

private theorem extraBoolRegs_other {I : Isa} {nv : Nat} {ts : List Ty} {ex : Option I.Cond}
    {base : List (SymArg × RegLoc I.Reg I.VReg I.Cond)} (h : ts ≠ [.bool] ∨ ex = none) :
    extraBoolRegs nv ts ex base = base := by
  rcases ts with _ | ⟨t0, _ | _⟩
  · rfl
  · cases t0 <;> try rfl
    cases ex with | none => rfl | some _ => exact absurd rfl (h.resolve_right fun h' => by cases h')
  · cases t0 <;> rfl

private def lowerOpBodyRvw (I : Isa) (nv : Nat) (st : SymState I) {ts : List Ty}
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) (clob : FlagMask) (isVec isZ z32 : Bool) :
    List (SymArg × RegLoc I.Reg I.VReg I.Cond) × Trie SlotWidth × List I.Reg :=
  let killed := killRegs I (tupDstGprs dsts ++ I.frame.scratch)
    (if isVec then tupDstVecs dsts ++ I.vec.vecScratch else []) clob st.regs
  let zExt := killZeroExt (tupDstGprs dsts ++ I.frame.scratch) st.zeroExt32
  match ts, dsts with
  | [t0], (.gpr rd, ()) =>
    if isZ || z32 then
      ((SymArg.var nv, RegLoc.gprZ rd) :: killed, st.vecWidths,
        if z32 && tyEq t0 (.bits 32) then rd :: zExt else zExt)
    else
      ((bindDsts I dsts nv (killed, st.vecWidths)).1,
        (bindDsts I dsts nv (killed, st.vecWidths)).2, zExt)
  | _, _ =>
    ((bindDsts I dsts nv (killed, st.vecWidths)).1,
      (bindDsts I dsts nv (killed, st.vecWidths)).2, zExt)

private def lowerOpBodyPost (I : Isa) (nv : Nat) (st : SymState I)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts)
    (clob : FlagMask) (isVec isZ z32 : Bool) (flagsPost : Option FlagFact)
    (extraBool? : Option I.Cond) (scrOut : List (I.Reg × BitVec 64))
    (saOut : Option (ScrAddr I.Reg)) : SymState I :=
  let rvw := lowerOpBodyRvw I nv st dsts clob isVec isZ z32
  { regs := extraBoolRegs nv ts extraBool? rvw.1, slots := st.slots
    defs := match recordDefC I.gpr.addrCse st.defs code args with
      | some df => st.defs.insert nv df | none => st.defs
    vecWidths := rvw.2.1, memDefs := st.memDefs, zeroExt32 := rvw.2.2, flags := flagsPost
    scrConsts := scrOut, scrAddr := killScrAddr (tupDstGprs dsts) saOut, subZext := st.subZext }

private def LowerOpBodyPost2 (I : Isa) (nv : Nat) (st st' : SymState I)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) (r : OpPickTail I) : Prop :=
  st' = lowerOpBodyPost I nv st code args dsts
    r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2

private def lowerOpBodyPickK (I : Isa) (nv : Nat) (st : SymState I) (vh : VariantHint)
    {sigN ts : List Ty} (codeN : OpCode sigN ts) (argsN : Tup (Arg VNat) sigN)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) (pas : Tup (PArg I.Reg I.VReg I.Cond) sigN) :
    Option (List I.Directive × OpPickTail I) :=
  let vop : Option (List I.Directive × OpPickTail I) :=
    (I.vec.vop codeN pas dsts vh).map fun p =>
      (p.1, p.2, true, false, false, killFlags I p.2 st.flags, none, [], none)
  if (tupDstVecs dsts).isEmpty && (tupArgVecs pas).isEmpty then
    ((lowerOpAddrScr I st vh codeN pas dsts).map fun p =>
      let flEx := cmpOpFlags? I st codeN argsN pas dsts nv p.2.1
      let isZ := zeroExtOpEff I codeN pas dsts
      (p.1, p.2.1, false, isZ, opProducesZ32 I codeN pas dsts,
        flEx.1, flEx.2, p.2.2.1, p.2.2.2)) <|>
    vop
  else vop

private abbrev CarryPost (I : Isa) (nv : Nat) (st : SymState I) (vh : VariantHint)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) (clob : FlagMask)
    (rl0 rl1 : RegLoc I.Reg I.VReg I.Cond) (z32? : Option I.Reg) : SymState I :=
  { st with
    regs := (.var (nv + 1), rl1) :: (.var nv, rl0) ::
      killRegs I (tupDstGprs dsts ++ I.frame.scratch) [] clob st.regs
    defs := optInsert nv st.defs (recordDefC I.gpr.addrCse st.defs code args)
    zeroExt32 := optCons (killZeroExt (tupDstGprs dsts ++ I.frame.scratch) st.zeroExt32) z32?
    flags := killFlags I clob st.flags, scrConsts := [], scrAddr := none
    subZext := optInsert nv st.subZext (subGprZFact? I st vh code args dsts) }

private def lowerOpBodyPick (I : Isa) (h : I.Hints) (nv ip : Nat) (st1 : SymState I)
    {ts : List Ty} (op opN : Op VNat ts) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × OpPickTail I) :=
  let vh := h.variant.getD ip .default
  let df? := recordDefC I.gpr.addrCse st1.defs op.code op.args
  let kf cl := killFlags I cl st1.flags
  let m0 (o : Option (List I.Directive × FlagMask)) : Option (List I.Directive × OpPickTail I) :=
    o.map fun p => (p.1, p.2, false, false, false, kf p.2, none, [], none)
  let mz (o : Option (List I.Directive × FlagMask × Bool)) :
      Option (List I.Directive × OpPickTail I) :=
    o.map fun p => (p.1, p.2.1, false, p.2.2, p.2.2, kf p.2.1, none, [], none)
  let mF (o : Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg))) :
      Option (List I.Directive × OpPickTail I) :=
    o.map fun p =>
      (p.1, p.2.1, false, p.2.2.2.2.1, false, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2)
  mF (tryReuseFlagCmp I st1 op.code op.args dsts <|>
      tryReuseFlagCmp I st1 opN.code opN.args dsts) <|>
  mF (tryFuseCmp I st1 vh opN.code opN.args dsts) <|>
  ((tryLoadSext I st1 vh opN.code opN.args dsts).map fun p =>
    (p.1, p.2.1, false, false, false, kf p.2.1, none, p.2.2.1, p.2.2.2)) <|>
  ((tryLoadTrunc I st1 vh opN.code opN.args dsts).map fun p =>
    (p.1, p.2.1, false, p.2.2.1, p.2.2.2.1, kf p.2.1, none, p.2.2.2.2.1, p.2.2.2.2.2)) <|>
  ((tryLeaArith I st1 opN.code opN.args dsts).map fun p =>
    (p.1, p.2.1, false, p.2.2.1, p.2.2.1, kf p.2.1, none, [], p.2.2.2)) <|>
  mz (tryMoviZero I h ip st1 opN.code opN.args dsts) <|>
  mz (trySelectNeg I st1 opN.code opN.args dsts) <|>
  ((trySelectBitMask I st1 opN.code opN.args dsts).map fun p =>
    (p.1, p.2.1, false, p.2.2.1, p.2.2.1, kf p.2.1, none, p.2.2.2, none)) <|>
  m0 (tryAddCarry I st1 opN.code opN.args dsts) <|>
  mz (tryMulAdd I st1 opN.code opN.args dsts) <|>
  ((tryMoveZextOp? I st1 opN.code opN.args dsts).map fun p =>
    (p.1, p.2.1, false, p.2.2.1, p.2.2.2, kf p.2.1, none, [], none)) <|>
  mz (tryAluMemVar I st1 opN.code opN.args dsts) <|>
  ((tryFuseVecFma I st1 vh opN.code opN.args dsts).map fun p =>
    (p.1, p.2, true, false, false, kf p.2, none, [], none)) <|>
  pickPArgsCode I st1 (tupDstFlags dsts) opN.code 0 opN.args
    (lowerOpBodyPickK I nv st1 vh opN.code opN.args dsts) <|>
  m0 (tryRematDirect I st1 df? dsts) <|>
  m0 (tryRematCmpEqImm I st1 vh opN.code opN.args dsts) <|>
  m0 (tryRematAdd64SameDst I st1 opN.code opN.args dsts) <|>
  ((trySlotOp I h st1 opN.code opN.args dsts).map fun p =>
    (p.1, p.2.1, false, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, [], none))

private abbrev mainPost (I : Isa) (nv : Nat) (st : SymState I) (vh : VariantHint)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) (r : OpPickTail I) : SymState I :=
  { lowerOpBodyPost I nv st code args dsts r.1 r.2.1 r.2.2.1 r.2.2.2.1
      r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2 with
    subZext := optInsert nv st.subZext (subGprZFact? I st vh code args dsts) }

private theorem lowerOpBody_split {I : Isa} {h : I.Hints} {nv ip : Nat}
    {st st' : SymState I} {ts : List Ty} {op : Op VNat ts}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {Q : Prop}
    (hl : lowerOpBody I h nv ip st op dsts = some (c, st'))
    (kElide : ∀ rd isZ addZ32,
      elideRegOp? I st (decide (h.variant.getD ip .default = .noFlags)) op.code op.args dsts =
        some (rd, isZ, addZ32) → c = [] →
      st' = { st with
        regs := match (generalizing := false) ts with
          | [_] => (.var nv, if isZ then RegLoc.gprZ rd else .gpr rd) :: st.regs | _ => st.regs
        defs := match recordDefC I.gpr.addrCse st.defs op.code op.args with
          | some df => st.defs.insert nv df | none => st.defs
        zeroExt32 := if addZ32 && !st.zeroExt32.contains rd then rd :: st.zeroExt32
                     else st.zeroExt32 } → Q)
    (kCarry : ∀ clob rl0 rl1 z32?,
      tryCarryOpZ? I st (h.variant.getD ip .default) op.code op.args dsts =
        some (c, clob, rl0, rl1, z32?) →
      st' = CarryPost I nv st (h.variant.getD ip .default) op.code op.args dsts clob rl0 rl1 z32? →
      Q)
    (kMain : ∀ res : List I.Directive × OpPickTail I,
      lowerOpBodyPick I h nv ip st op (normCmpOp (I := I) op dsts) dsts = some res → res.1 = c →
      st' = mainPost I nv st (h.variant.getD ip .default) op.code op.args dsts res.2 → Q) :
    Q := by
  change (match elideRegOp? I st (decide (h.variant.getD ip .default = .noFlags))
        op.code op.args dsts with
      | some (rd, isZ, addZ32) => _
      | none => match tryCarryOpZ? I st (h.variant.getD ip .default) op.code op.args dsts with
        | some (c0, clob, rl0, rl1, z32?) => _
        | none => (lowerOpBodyPick I h nv ip st op (normCmpOp (I := I) op dsts) dsts).map _) =
    some (c, st') at hl
  revert hl
  cases hel : elideRegOp? I st (decide (h.variant.getD ip .default = .noFlags))
      op.code op.args dsts with
  | some p =>
    clear kCarry kMain; intro hl; cases hl
    refine kElide p.1 p.2.1 p.2.2 hel rfl ?_; clear hel kElide
    rcases ts with _ | ⟨_, _ | _⟩ <;> rfl
  | none =>
    clear kElide
    cases hcz : tryCarryOpZ? I st (h.variant.getD ip .default) op.code op.args dsts with
    | some p =>
      clear kMain; intro hl; cases hl
      refine kCarry p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hcz ?_; clear hcz kCarry; congr 1
      · cases recordDefC I.gpr.addrCse st.defs op.code op.args <;> rfl
      · cases p.2.2.2.2 <;> rfl
      · cases subGprZFact? I st (h.variant.getD ip .default) op.code op.args dsts <;> rfl
    | none =>
      clear kCarry; intro hl; obtain ⟨res, hpick, hmap⟩ := Option.map_eq_some_iff.mp hl; clear hl
      cases hmap
      refine kMain res hpick rfl ?_
      clear hpick kMain; dsimp only [lowerOpBodyPost]; congr 1
      cases subGprZFact? I st (h.variant.getD ip .default) op.code op.args dsts <;> rfl

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

private theorem rega3b_subGprZ_isNone {I : Isa} {st : SymState I} {vh : VariantHint}
    {sig ts : List Ty} (code : OpCode sig ts) :
    Nat.beq (opTag code) 3 = false → ∀ (args : Tup (Arg VNat) sig) dsts,
      (subGprZFact? I st vh code args dsts).isNone = true := by
  delta subGprZFact?
  cases I.gpr.widenZextCmp with
  | false => intro _ _ _; rfl
  | true => induction code <;> intro h _ _ <;> first | exact Bool.noConfusion h | rfl

private theorem rega3b_op_isNone {I : Isa} {st : SymState I} {vh : VariantHint}
    {sig ts : List Ty} (code : OpCode sig ts) :
    (opTagIn maskCarry (opTag code) = false → ∀ (args : Tup (Arg VNat) sig) dsts,
      (tryCarryOpZ? I st vh code args dsts).isNone = true) ∧
    (opTagIn maskVecMem (opTag code) = false → ∀ (args : Tup (Arg VNat) sig) dsts,
      (tryFuseVecFma I st vh code args dsts).isNone = true) := by
  induction code <;> refine ⟨fun h _ _ => ?_, fun h _ _ => ?_⟩ <;>
    first | exact Bool.noConfusion h | rfl

private theorem subGprZFact?_elim {I : Isa} {st : SymState I} {vh : VariantHint}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {mc : Nat × BitVec 64}
    {M : ∀ {sig ts : List Ty}, OpCode sig ts → Tup (Arg VNat) sig →
      Tup (PDst I.Reg I.VReg I.Cond) ts → Prop}
    (hsf : subGprZFact? I st vh code args dsts = some mc)
    (k : ∀ (mw x : Nat) (ci : BitVec mw) (rd rx : I.Reg),
      I.gpr.widenZextCmp = true → (mw = 8 ∨ mw = 16) → ci.toNat < 4096 →
      I.gpr.prefersRegImm (.sub (.bits mw)) 1 mw (BitVec.setWidth 64 ci) = false →
      tryGpr I st.regs (.var x) some = some rx →
      holdsVarGprZ I st.regs x rx = true →
      (I.gpr.aluZeroOut? mw (.sub (.bits mw)) (.gpr rd)).isNone = true →
      (lowerOpAddrScr I st vh (.sub (.bits mw)) (.gpr rx, .imm ci, ()) (.gpr rd, ())).isSome =
        true →
      zeroExtOpEff I (.sub (.bits mw)) (.gpr rx, .imm ci, ()) (.gpr rd, ()) = false →
      (mw, BitVec.setWidth 64 ci) = mc →
      subGprZFact? I st vh (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) = some mc →
      M (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ())) : M code args dsts := by
  cases code using OpCode.cases_sub with
  | other _ hne => exact isNone_ne_some (rega3b_subGprZ_isNone _ hne args dsts) hsf
  | sub ty =>
    have hsf0 := hsf; delta subGprZFact? at hsf
    obtain ⟨hwiz, hsf1⟩ := ite_not_none_eq hsf; clear hsf
    cases ty <;> try (cases hsf1; done)
    rename_i mw; rcases args with ⟨a0, b0, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a0 <;> try (dsimp only at hsf1; cases hsf1; done)
    cases b0 <;> try (dsimp only at hsf1; cases hsf1; done)
    cases d0 <;> try (dsimp only at hsf1; cases hsf1; done)
    rename_i x ci rd; dsimp only at hsf1; obtain ⟨hgd, hsf2⟩ := ite_else_none_eq hsf1; clear hsf1
    revert hsf2
    cases htr : tryGpr I st.regs (.var x) some with
    | none => exact none_ne_some
    | some rx =>
      intro hsf2; dsimp only at hsf2; obtain ⟨hgd2, hmc⟩ := ite_some_eq hsf2
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq,
        Bool.not_eq_true'] at hgd
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgd2
      exact k mw x ci rd rx hwiz hgd.1.1 hgd.1.2 hgd.2 htr
        hgd2.1.1.1 hgd2.1.1.2 hgd2.1.2 hgd2.2 hmc hsf0

private theorem lowerOpBody_subZext_agree {G : VCtx} {nv mw x : Nat}
    {st : SymState T.toIsa} {s s' : T.mach.MData} {σ : List (BitVec 64)}
    {vx ci : BitVec mw} {rd : T.Reg} {cl0 : FlagMask}
    {scr0 : List (T.Reg × BitVec 64)} {sa0 : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hm816 : mw = 8 ∨ mw = 16)
    (hdefOk : DefOk (⟨.bits mw, vx - ci, nv⟩ :: G) nv (.binVarImm mw .sub x (ci.setWidth 64)))
    (hrd_eq : (T.mach.getGpr s' rd).setWidth 32 = vx.setWidth 32 - ci.setWidth 32)
    (hscr : ScrOk T.mach T.frame.scratch scr0 s')
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] sa0) s')
    (hfr : T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] cl0) :
    Agree T (⟨.bits mw, vx - ci, nv⟩ :: G) (nv + 1)
      { regs := (.var nv, .gpr rd) :: killRegs T.toIsa (rd :: T.frame.scratch) [] cl0 st.regs
        slots := st.slots
        defs := st.defs.insert nv (.binVarImm mw .sub x (ci.setWidth 64))
        vecWidths := st.vecWidths, memDefs := st.memDefs
        zeroExt32 := killZeroExt (rd :: T.frame.scratch) st.zeroExt32
        flags := killFlags T.toIsa cl0 st.flags, scrConsts := scr0
        scrAddr := killScrAddr [rd] sa0
        subZext := st.subZext.insert nv (mw, ci.setWidth 64) } s' σ := by
  have hmw32 : mw ≤ 32 := by rcases hm816 with rfl | rfl <;> decide
  have hmw64 : mw ≤ 64 := Nat.le_trans hmw32 (by decide)
  have hrd_holds : GprHolds (T.mach.getGpr s' rd) (.bits mw) (vx - ci) := by
    refine ⟨hmw64, ?_⟩
    rw [← BitVec.setWidth_setWidth_of_le (T.mach.getGpr s' rd) hmw32, hrd_eq]
    have h2le : 2 ^ mw ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hmw32
    have hpow : 2 ^ 32 - 2 ^ mw = 2 ^ mw * (2 ^ (32 - mw) - 1) := by
      rcases hm816 with rfl | rfl <;> rfl
    have hsub : 2 ^ mw * (2 ^ (32 - mw) - 1) + (2 ^ mw - ci.toNat + vx.toNat) =
        2 ^ 32 - ci.toNat + vx.toNat := by
      rw [← hpow, ← Nat.add_assoc, ← Nat.add_sub_assoc (Nat.le_of_lt ci.isLt),
        Nat.sub_add_cancel h2le]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le vx.isLt h2le),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ci.isLt h2le),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hmw32), ← hsub, Nat.mul_add_mod, BitVec.toNat_sub]
  have hszLt : ∀ y m c1, st.subZext.find? y = some (m, c1) → y < nv :=
    fun _ _ _ hsf => (hA.subZext_ok _ _ _ hsf).1
  have hA3 := (((hA.killWithScr hfr scr0 (killScrAddr [rd] sa0) hscr hsa).bindNonVec
      (t := .bits mw) (vx - ci) id).pushRegFresh (rl := .gpr rd)
      (fun _ _ hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hrd_holds)
      (Nat.lt_succ_self nv) hszLt).insertDef hdefOk (Nat.lt_succ_self nv)
      fun _ _ _ hsf => Nat.ne_of_lt (hszLt _ _ _ hsf)
  refine { hA3 with subZext_ok := fun y m1 c1 hsf => ?_ }
  refine Trie.find?_insert_elim hsf (fun hyn hmc => ?_) fun hyn hsf' => ?_
  · subst hyn; cases hmc
    have htrunc : (ci.setWidth 64).truncate mw = ci :=
      (BitVec.setWidth_setWidth_of_le ci hmw64).trans (BitVec.setWidth_eq ci)
    have hnotSc : symArgScopeOk y (.var y) = false :=
      Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl y (Nat.blt_eq.mp h)
    refine ⟨Nat.lt_succ_self _, hm816, fun b disp hd => ?_, vx,
      ⟨fun _ _ hm' => by cases mem_cons_top hA.ctx_lt hm'; rfl,
       fun _ hm' => by cases mem_cons_top hA.ctx_lt hm'; rw [htrunc]⟩,
      fun p hp he => ?_, fun i sas hsi hmem => ?_,
      fun i sas hsi ⟨z, hmem⟩ => ?_⟩
    · dsimp only at hd; rw [Trie.find?_insert_self] at hd; cases hd
    · rcases List.mem_cons.mp hp with rfl | hp'
      · refine ⟨fun r hr => ?_, fun _ hc => by cases hc⟩
        rcases hr with hr | hr <;> cases hr; rw [htrunc]; exact hrd_eq
      · have h1 := he ▸ (hA.kill hfr).regs_lt p hp'; rw [hnotSc] at h1; cases h1
    · have h1 := hA.slots_lt i (.gpr sas) hsi (.var y) hmem; rw [hnotSc] at h1; cases h1
    · have h1 := hA.slots_lt i (.gprZ sas) hsi (.var y) (List.mem_map.mpr ⟨(_, z), hmem, rfl⟩)
      rw [hnotSc] at h1; cases h1
  · exact hA3.subZext_ok y m1 c1 hsf'

private theorem orElse18_at14 {α : Type}
    {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 : Option α} {r : α}
    (h1 : o1 = none) (h2 : o2 = none) (h3 : o3 = none) (h4 : o4 = none) (h5 : o5 = none)
    (h6 : o6 = none) (h7 : o7 = none) (h8 : o8 = none) (h9 : o9 = none) (h10 : o10 = none)
    (h11 : o11 = none) (h12 : o12 = none) (h13 : o13 = none) (h14 : o14 = some r) :
    (o1 <|> o2 <|> o3 <|> o4 <|> o5 <|> o6 <|> o7 <|> o8 <|> o9 <|>
      o10 <|> o11 <|> o12 <|> o13 <|> o14 <|> o15 <|> o16 <|> o17 <|> o18) = some r := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14; rfl

private theorem subZext_pick_none {I : Isa} {hints : I.Hints} {ip mw x : Nat}
    {ci : BitVec mw} {rd : I.Reg} {st : SymState I} (hm816 : mw = 8 ∨ mw = 16) :
    let args : Tup (Arg VNat) [.bits mw, .bits mw] := (.var x, .imm ci, ())
    let pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits mw] := (.gpr rd, ())
    Nat.beq mw 32 = false ∧
    tryReuseFlagCmp I st (.sub (.bits mw)) args pd = none ∧
    tryLeaArith I st (.sub (.bits mw)) args pd = none ∧
    tryMoviZero I hints ip st (.sub (.bits mw)) args pd = none ∧
    trySelectNeg I st (.sub (.bits mw)) args pd = none ∧
    trySelectBitMask I st (.sub (.bits mw)) args pd = none ∧
    tryAddCarry I st (.sub (.bits mw)) args pd = none ∧
    tryMulAdd I st (.sub (.bits mw)) args pd = none ∧
    tryAluMemVar I st (.sub (.bits mw)) args pd = none ∧
    recordDefC I.gpr.addrCse st.defs (.sub (.bits mw)) args =
      some (.binVarImm mw .sub x (ci.setWidth 64)) := by
  have hre : tryReuseFlagCmp I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) = none := by
    delta tryReuseFlagCmp; rcases st.flags with _ | ⟨_, _, _, _⟩ <;> rfl
  have htmz : tryMoviZero I hints ip st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) =
      none := by
    delta tryMoviZero
    cases !flagsDeadAt I hints (some ip) st <;>
      first | rfl | rcases I.gpr.moviDeadFlags? with _ | _ <;> rfl
  have htsn : trySelectNeg I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) = none := by
    delta trySelectNeg trySelectExt
    rcases I.gpr.selectNeg? with _ | _ <;> rcases I.gpr.selectExt? with _ | _ <;> rfl
  have htsbm : trySelectBitMask I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) =
      none := by
    have h1 : trySelectBitMaskSbfx I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) =
        none := by delta trySelectBitMaskSbfx; rcases I.gpr.bitfield? with _ | _ <;> rfl
    delta trySelectBitMask; rw [h1]; change (if I.gpr.moviDeadFlags?.isNone then _ else _) = none
    cases I.gpr.moviDeadFlags?.isNone <;> first | rfl | rcases I.gpr.opScr? with _ | _ <;> rfl
  refine ⟨by rcases hm816 with rfl | rfl <;> rfl, hre, ?_, htmz, htsn, htsbm, ?_,
    by rcases hm816 with rfl | rfl <;> rfl, by rcases hm816 with rfl | rfl <;> rfl, ?_⟩
  · rcases hm816 with rfl | rfl <;> rcases hbf : I.gpr.bitfield? with _ | _ <;>
      (delta tryLeaArith tryBitfieldArith; rw [hbf]; rfl)
  · rcases hm816 with rfl | rfl <;> (delta tryAddCarry; cases I.gpr.moviDeadFlags?.isNone <;> rfl)
  · rcases hm816 with rfl | rfl <;> (delta recordDefC; cases I.gpr.addrCse <;> rfl)

private theorem lowerOpBody_subZext_eq {I : Isa} {hints : I.Hints} {nv ip mw x : Nat}
    {ci : BitVec mw} {rd rx : I.Reg} {st st' : SymState I} {c c0 : List I.Directive}
    {cl0 : FlagMask} {scr0 : List (I.Reg × BitVec 64)} {sa0 : Option (ScrAddr I.Reg)}
    {res : List I.Directive × OpPickTail I} (hm816 : mw = 8 ∨ mw = 16)
    (hpref : I.gpr.prefersRegImm (.sub (.bits mw)) 1 mw (BitVec.setWidth 64 ci) = false)
    (htg : tryGpr I st.regs (.var x) some = some rx)
    (halo : (I.gpr.aluZeroOut? mw (.sub (.bits mw)) (.gpr rd)).isNone = true)
    (hlo : lowerOpAddrScr I st (hints.variant.getD ip .default) (.sub (.bits mw))
      (.gpr rx, .imm ci, ()) (.gpr rd, ()) = some (c0, cl0, scr0, sa0))
    (hnotz : zeroExtOpEff I (.sub (.bits mw)) (.gpr rx, .imm ci, ()) (.gpr rd, ()) = false)
    (hsf0 : subGprZFact? I st (hints.variant.getD ip .default) (.sub (.bits mw))
      (.var x, .imm ci, ()) (.gpr rd, ()) = some (mw, BitVec.setWidth 64 ci))
    (hpick : lowerOpBodyPick I hints nv ip st ⟨.sub (.bits mw), (.var x, .imm ci, ())⟩
      (normCmpOp (I := I) ⟨.sub (.bits mw), (.var x, .imm ci, ())⟩ (.gpr rd, ())) (.gpr rd, ()) =
      some res)
    (hc1 : res.1 = c)
    (hst' : st' = mainPost I nv st (hints.variant.getD ip .default) (.sub (.bits mw))
      (.var x, .imm ci, ()) (.gpr rd, ()) res.2) :
    c = c0 ∧ st' =
      { regs := (.var nv, .gpr rd) :: killRegs I (rd :: I.frame.scratch) [] cl0 st.regs
        slots := st.slots
        defs := st.defs.insert nv (.binVarImm mw .sub x (ci.setWidth 64))
        vecWidths := st.vecWidths, memDefs := st.memDefs
        zeroExt32 := killZeroExt (rd :: I.frame.scratch) st.zeroExt32
        flags := killFlags I cl0 st.flags, scrConsts := scr0
        scrAddr := killScrAddr [rd] sa0
        subZext := st.subZext.insert nv (mw, ci.setWidth 64) } := by
  obtain ⟨hmw_ne32, hreF, hleaF, htmzF, htsnF, htsbmF, htacF, htmaF, htamF, hdfEq⟩ :=
    subZext_pick_none (hints := hints) (ip := ip) (x := x) (ci := ci) (rd := rd) (st := st) hm816
  have hcmpF : cmpOpFlags? I st (.sub (.bits mw)) (.var x, .imm ci, ())
      (.gpr rx, .imm ci, ()) (.gpr rd, ()) nv cl0 = (killFlags I cl0 st.flags, none) := by
    change (if Nat.ble mw 64 && !(cl0 == FlagMask.none) then
        match I.gpr.aluZeroOut? mw (.sub (.bits mw)) (.gpr rd) with
        | some eqNe => some (.cmp mw (.var nv) (.immBits mw 0#64) eqNe)
        | none => killFlags I cl0 st.flags
      else killFlags I cl0 st.flags, none) = _
    rw [Option.isNone_iff_eq_none.mp halo]
    cases (Nat.ble mw 64 && !(cl0 == FlagMask.none)) <;> rfl
  have hpickEq : pickPArgsCode I st (tupDstFlags (ts := [.bits mw]) (.gpr rd, ()))
      (.sub (.bits mw)) 0 (.var x, .imm ci, ())
      (lowerOpBodyPickK I nv st (hints.variant.getD ip .default) (.sub (.bits mw))
        (.var x, .imm ci, ()) (.gpr rd, ())) =
      some (c0, cl0, false, false, false, killFlags I cl0 st.flags, none, scr0, sa0) := by
    have hopzF : opProducesZ32 I (.sub (.bits mw)) (.gpr rx, .imm ci, ()) (.gpr rd, ()) =
        false := by delta opProducesZ32; dsimp only; rw [hmw_ne32]; rfl
    have hbf : ∀ (b : Bool) {α : Type} (x y : α),
        (if ((b && false) = true) then x else y) = y := fun b _ _ _ => by cases b <;> rfl
    have hFeq : lowerOpBodyPickK I nv st (hints.variant.getD ip .default) (.sub (.bits mw))
        (.var x, .imm ci, ()) (.gpr rd, ()) (.gpr rx, .imm ci, ()) =
        some (c0, cl0, false, false, false, killFlags I cl0 st.flags, none, scr0, sa0) := by
      dsimp only [lowerOpBodyPickK]
      rw [show ((tupDstVecs (ts := [.bits mw]) (.gpr rd, ())).isEmpty &&
          (tupArgVecs (ts := [.bits mw, .bits mw]) (.gpr rx, .imm ci, ())).isEmpty) = true from rfl,
        show ∀ {α : Type} (a b : α), (if (true = true) then a else b) = a from fun _ _ => rfl, hlo]
      change some (c0, cl0, false, zeroExtOpEff I (.sub (.bits mw)) (.gpr rx, .imm ci, ())
        (.gpr rd, ()), opProducesZ32 I (.sub (.bits mw)) (.gpr rx, .imm ci, ()) (.gpr rd, ()),
        (cmpOpFlags? I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rx, .imm ci, ())
          (.gpr rd, ()) nv cl0).1,
        (cmpOpFlags? I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rx, .imm ci, ())
          (.gpr rd, ()) nv cl0).2, scr0, sa0) = _
      rw [hcmpF, hnotz, hopzF]
    dsimp only [pickPArgsCode, tryArgPref]; simp only [show (0 + 1) = 1 from rfl, hpref]
    rw [tryGpr_some_eq htg (by rw [hbf, hFeq]; rfl), hbf, hFeq]; rfl
  have h14 := hpick.symm.trans (by
    delta lowerOpBodyPick; exact orElse18_at14 (h14 := hpickEq)
      (by rw [show normCmpOp (I := I) ⟨.sub (.bits mw), (.var x, .imm ci, ())⟩ (.gpr rd, ()) =
        ⟨.sub (.bits mw), (.var x, .imm ci, ())⟩ from rfl, hreF]; rfl) rfl rfl rfl
      (congrArg (Option.map _) hleaF) (congrArg (Option.map _) htmzF)
      (congrArg (Option.map _) htsnF) (congrArg (Option.map _) htsbmF)
      (congrArg (Option.map _) htacF) (congrArg (Option.map _) htmaF)
      rfl (congrArg (Option.map _) htamF) rfl)
  cases h14; subst hc1; refine ⟨rfl, ?_⟩
  rw [hst']; dsimp only [mainPost, lowerOpBodyPost, lowerOpBodyRvw, extraBoolRegs, optInsert]
  rw [hsf0, hdfEq]; rfl

private theorem lowerOpAddrScr_sub_zext32 {G : VCtx} {nv k mw : Nat} {vh : VariantHint}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {vx ci : BitVec mw}
    {rx rd : T.Reg} {c : List T.Directive} {cl0 : FlagMask}
    {scr0 : List (T.Reg × BitVec 64)} {sa0 : Option (ScrAddr T.Reg)}
    (hwiz : T.gpr.widenZextCmp = true) (hm816 : mw = 8 ∨ mw = 16) (hci4 : ci.toNat < 4096)
    (hrx_ns : rx ∉ T.frame.scratch) (hrd_ns : rd ∉ T.frame.scratch)
    (hupF : usePlainOp T.toIsa (.sub (.bits mw)) (.gpr rx, .imm ci, ()) (.gpr rd, ()) = false)
    (hlo : lowerOpAddrScr T.toIsa st vh (.sub (.bits mw))
      (.gpr rx, .imm ci, ()) (.gpr rd, ()) = some (c, cl0, scr0, sa0))
    (hA : Agree T G nv st s σ) (hgx : GprHolds (T.mach.getGpr s rx) (.bits mw) vx)
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (finish : ∀ s', (T.mach.getGpr s' rd).setWidth 32 =
      (T.mach.getGpr s rx).setWidth 32 - ci.setWidth 32 →
      T.mach.mem s' = T.mach.mem s → ScrOk T.mach T.frame.scratch scr0 s' →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] sa0) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] cl0 →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  delta lowerOpAddrScr at hlo; rw [hupF] at hlo; simp only [Bool.false_eq_true, ↓reduceIte] at hlo
  revert hlo
  cases hfnA : T.gpr.opAddrScr? with
  | some fnA =>
    intro hlo; exact T.gprSpecExt.opAddrScr_sub_zext32 hwiz hfnA hm816 hci4 hrx_ns hrd_ns hlo
      hA.scrConsts_ok hA.scrAddr_ok hgx hc fun s' hres hfr =>
      finish s' hres.1 hres.2.1 hres.2.2.1 hres.2.2.2 hfr
  | none =>
    cases hfn : T.gpr.opScr? with
    | some fn =>
      intro hlo; obtain ⟨⟨c', cl', s'⟩, hl', heq⟩ := Option.map_eq_some_iff.mp hlo
      clear hlo; cases heq
      exact T.gprSpecExt.opScr_sub_zext32 hwiz hfn hm816 hci4 hrx_ns hrd_ns hl'
        hA.scrConsts_ok hgx hc fun s' h hfr => finish s' h.1 h.2.1 h.2.2 scrAddrOk_none hfr
    | none =>
      intro hlo; obtain ⟨⟨c', cl'⟩, hop0, heq⟩ := Option.map_eq_some_iff.mp hlo
      clear hlo; cases heq
      exact T.gprSpecExt.op_sub_zext32 hwiz hm816 hci4 hrx_ns hrd_ns hop0 hgx hc
        fun s' h hfr => finish s' h.1 h.2 (scrOk_nil _ _ _) scrAddrOk_none hfr

private theorem lowerOpBody_subZext_ok {zl : Bool}
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv ip : Nat}
    {st st' : SymState T.toIsa} {c : List T.Directive} {k : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {ts : List Ty} {op₁ : Op Val ts} {op : Op VNat ts}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {mc : Nat × BitVec 64}
    {res : List T.Directive × OpPickTail T.toIsa}
    (hop : OpRel G op₁ op) (hdg : ∀ r ∈ tupDstGprs dsts, isAllocGpr T.toIsa hints.saved r = true)
    (hsf : subGprZFact? T.toIsa st (hints.variant.getD ip .default) op.code op.args dsts = some mc)
    (hpick : lowerOpBodyPick T.toIsa hints nv ip st op (normCmpOp (I := T.toIsa) op dsts) dsts =
      some res)
    (hc1 : res.1 = c)
    (hst' : st' = mainPost T.toIsa nv st (hints.variant.getD ip .default)
      op.code op.args dsts res.2)
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    {P : Tup Val ts → Prop} (hwp : op₁.wp P)
    (kont : OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P) :
    T.mach.Run host k s post := by
  cases hop with
  | mk code hargs =>
  rename_i sig args₁ args; dsimp only at hsf hpick hst'
  revert args₁ hargs hdg hpick hst' P hwp kont; refine subGprZFact?_elim
    (M := fun {sig ts} code args dsts =>
      (∀ r ∈ tupDstGprs dsts, isAllocGpr T.toIsa hints.saved r = true) →
      ∀ {P : Tup Val ts → Prop}, OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P →
        ∀ {args₁ : Tup (Arg Val) sig},
          TRel (ArgRel G) args₁ args → Op.wp ⟨code, args₁⟩ P →
          lowerOpBodyPick T.toIsa hints nv ip st ⟨code, args⟩
            (normCmpOp (I := T.toIsa) ⟨code, args⟩ dsts) dsts = some res →
          st' = mainPost T.toIsa nv st (hints.variant.getD ip .default) code args dsts res.2 →
          T.mach.Run host k s post) hsf
    (fun mw x ci rd rx hwiz hm816 hci4 hpref htg hhz halo hloSome hnotz hmc hsf0
      hdg {P} kont {args₁} hargs hwp hpick hst' => ?_)
  clear hsf; subst hmc
  have hrda : isAllocGpr T.toIsa hints.saved rd = true := hdg rd (List.mem_singleton_self _)
  have hrd_ns : rd ∉ T.frame.scratch := not_scratch_of_isAllocGpr hsv hrda
  obtain ⟨⟨c0, cl0, scr0, sa0⟩, hlo⟩ := Option.isSome_iff_exists.mp hloSome
  obtain ⟨rx', hrx_eq, hrx_ns, hgx_sym⟩ := tryGpr_ok hA htg; cases hrx_eq
  rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; obtain ⟨ha₁, hb₁⟩ := trel2_inv hargs
  cases ha₁ with | var hmx => cases hb₁ with | imm =>
  rename_i vx; have hgx : GprHolds (T.mach.getGpr s rx) (.bits mw) vx := hgx_sym _ _ hmx
  have hrxZ : (T.mach.getGpr s rx).setWidth 32 = vx.setWidth 32 := by
    rw [((holdsVarGprZ_ok hA hhz).2 (.bits mw) vx hmx).2,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  have hupF : usePlainOp T.toIsa (.sub (.bits mw)) (.gpr rx, .imm ci, ()) (.gpr rd, ()) =
      false := by
    delta usePlainOp; dsimp only; rw [Option.isNone_iff_eq_none.mp halo]
    dsimp only [Option.isSome]; simp only [Bool.and_false]
  obtain ⟨rfl, rfl⟩ := lowerOpBody_subZext_eq hm816 hpref htg halo hlo hnotz hsf0 hpick hc1 hst'
  clear hsf0 hpref htg hhz halo hloSome hnotz hpick hc1 hst' hargs hdg
  have hwpP : P (vx - ci, ()) := hwp
  have hMgrow : MemDefsOk (⟨.bits mw, vx - ci, nv⟩ :: G) m (nv + 1) st.memDefs :=
    hM.grow (Nat.le_add_right _ 1)
      (fun p hp => (List.mem_cons.mp hp).elim
        (fun h => .inr (by cases h; exact Nat.le_refl _)) .inl)
      (fun _ h => List.mem_cons_of_mem _ h)
  have hdefOk : DefOk (⟨.bits mw, vx - ci, nv⟩ :: G) nv
      (.binVarImm mw .sub x (ci.setWidth 64)) := by
    have hmw64 : mw ≤ 64 := by rcases hm816 with rfl | rfl <;> decide
    refine ⟨hmw64, fun v hv => ?_⟩; cases mem_cons_top hA.ctx_lt hv
    exact ⟨vx, List.mem_cons_of_mem _ hmx, by
      rw [BitVec.setWidth_setWidth_of_le _ hmw64, BitVec.setWidth_eq]; rfl⟩
  exact lowerOpAddrScr_sub_zext32 hwiz hm816 hci4 hrx_ns hrd_ns hupF hlo hA hgx hc
    fun s' hrd32 hm hscr hsa hfr =>
      kont (vx - ci, ()) s' hwpP
        (lowerOpBody_subZext_agree hA hm816 hdefOk (hrd32.trans (by rw [hrxZ])) hscr hsa hfr)
        hMgrow (hI.keep hm (keep_of_frame (gs := [rd]) hfr.1 fun r hr =>
          (List.mem_singleton.mp hr) ▸ hrda))

private theorem bindDsts_mem {I : Isa} :
    ∀ {ts : List Ty} (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) (nv : Nat)
      (regs : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (vw : Trie SlotWidth)
      (p : SymArg × RegLoc I.Reg I.VReg I.Cond),
    p ∈ (bindDsts I dsts nv (regs, vw)).1 → p ∈ regs ∨ ∃ z, nv ≤ z ∧ p.1 = .var z := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _ hp; exact Or.inl hp
  | cons _ _ ih =>
    intro dsts nv regs vw p hp; rcases dsts with ⟨d, ds⟩
    have step : ∀ (rl : RegLoc I.Reg I.VReg I.Cond) (vw' : Trie SlotWidth),
        p ∈ (bindDsts I ds (nv + 1) ((.var nv, rl) :: regs, vw')).1 →
        p ∈ regs ∨ ∃ z, nv ≤ z ∧ p.1 = .var z := fun rl vw' h => by
      rcases ih ds (nv + 1) ((.var nv, rl) :: regs) vw' p h with hc | ⟨z, hz, hp1⟩
      · rcases List.mem_cons.mp hc with rfl | hr
        · exact Or.inr ⟨nv, Nat.le_refl _, rfl⟩
        · exact Or.inl hr
      · exact Or.inr ⟨z, Nat.le_of_succ_le hz, hp1⟩
    cases d <;> exact step _ _ hp

private theorem lowerOpBody_defs_ok {G : VCtx} {nv : Nat} {defs : Trie DefFact}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {rvs : Tup Val ts}
    {addrCse : Bool} (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d)
    (hdefs_lt : ∀ x d, defs.find? x = some d → x < nv)
    (hdef : ∀ df, recordDefC addrCse defs code args = some df →
      0 < ts.length ∧ DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df)
    {x : Nat} {d : DefFact}
    (hx : Trie.find? (match recordDefC addrCse defs code args with
        | some df => defs.insert nv df | none => defs) x = some d) :
    DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) x d ∧ x < nv + ts.length := by
  have hgrow : defs.find? x = some d →
      DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) x d ∧ x < nv + ts.length := fun h =>
    ⟨DefOk.grow (fun p hp => (zip_levels_mem hp).imp id (·.1))
      (fun _ hp => List.mem_append_right _ hp) (hdefs_lt x d h) (hdefs x d h),
      Nat.lt_of_lt_of_le (hdefs_lt x d h) (Nat.le_add_right _ _)⟩
  revert hx
  cases hrec : recordDefC addrCse defs code args with
  | none => exact hgrow
  | some df =>
    intro hx; dsimp only at hx
    by_cases hxn : x = nv
    · subst hxn; rw [Trie.find?_insert_self] at hx; cases hx
      exact ⟨(hdef _ hrec).2, Nat.lt_add_of_pos_right (hdef _ hrec).1⟩
    · rw [Trie.find?_insert_ne _ _ hxn] at hx; exact hgrow hx

private theorem lowerOpBody_rvw_ok {G G' : VCtx} {nv : Nat} {st : SymState T.toIsa}
    {s s' : T.mach.MData} {σ : List (BitVec 64)} {ts : List Ty}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {rvs : Tup Val ts}
    {clob : FlagMask} {isVec isZ : Bool} (hA : Agree T G nv st s σ)
    (hfr : T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch)
      (if isVec then tupDstVecs dsts ++ T.vec.vecScratch else []) clob)
    (hGtop : ∀ t v x, ⟨t, v, x⟩ ∈ G' → nv ≤ x → ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) : VCtx))
    (hdh : TRel (T.mach.PDstHolds s') dsts rvs)
    (hiz : isZ = true → ∀ {t0} {ht : ts = [t0]} {rd},
      @Eq (Tup (PDst T.Reg T.VReg T.Cond) ts) dsts (ht ▸ (.gpr rd, ())) →
      AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1)
    {killed : List (SymArg × RegLoc T.Reg T.VReg T.Cond)}
    (hkEq : killed = killRegs T.toIsa (tupDstGprs dsts ++ T.frame.scratch)
      (if isVec then tupDstVecs dsts ++ T.vec.vecScratch else []) clob st.regs)
    (hkOk : ∀ p ∈ killed, RegLocOk T.mach G' s' p.1 p.2 ∧ symArgScopeOk (nv + ts.length) p.1 = true)
    (hr1 : ∀ p ∈ (bindDsts T.toIsa dsts nv (killed, st.vecWidths)).1,
      RegLocOk T.mach G' s' p.1 p.2 ∧ symArgScopeOk (nv + ts.length) p.1 = true) :
    let rvw := lowerOpBodyRvw T.toIsa nv st dsts clob isVec isZ false
    (∀ p ∈ rvw.1, RegLocOk T.mach G' s' p.1 p.2 ∧ symArgScopeOk (nv + ts.length) p.1 = true) ∧
    rvw.2.1 = (bindDsts T.toIsa dsts nv (killed, st.vecWidths)).2 ∧
    (∀ r ∈ rvw.2.2, T.mach.getGpr s' r = ((T.mach.getGpr s' r).setWidth 32).setWidth 64) ∧
    (∀ p ∈ rvw.1, p ∈ killed ∨ symArgScopeOk nv p.1 = false) := by
  subst hkEq; have hzk0 : ∀ r ∈ killZeroExt (tupDstGprs dsts ++ T.frame.scratch) st.zeroExt32,
      T.mach.getGpr s' r = ((T.mach.getGpr s' r).setWidth 32).setWidth 64 :=
    fun r hr => zeroExt32_frame hA hfr r hr
  have hsubBind : ∀ p ∈ (bindDsts T.toIsa dsts nv
        (killRegs T.toIsa (tupDstGprs dsts ++ T.frame.scratch)
          (if isVec then tupDstVecs dsts ++ T.vec.vecScratch else []) clob st.regs,
          st.vecWidths)).1,
      p ∈ killRegs T.toIsa (tupDstGprs dsts ++ T.frame.scratch)
          (if isVec then tupDstVecs dsts ++ T.vec.vecScratch else []) clob st.regs ∨
        symArgScopeOk nv p.1 = false := fun p hp =>
    (bindDsts_mem dsts nv _ st.vecWidths p hp).imp id fun h => h.elim fun z hz =>
      Bool.eq_false_iff.mpr fun hb => by
        rw [hz.2] at hb; exact Nat.not_lt.mpr hz.1 (Nat.blt_eq.mp hb)
  rcases ts with _ | ⟨t0, _ | _⟩ <;> try exact ⟨hr1, rfl, hzk0, hsubBind⟩
  rcases dsts with ⟨d0, ⟨⟩⟩
  cases d0 with
  | flag _ | vec _ => exact ⟨hr1, rfl, hzk0, hsubBind⟩
  | gpr rd =>
    cases hiz_b : isZ
    · dsimp only [lowerOpBodyRvw]; exact ⟨hr1, rfl, hzk0, hsubBind⟩
    · dsimp only [lowerOpBodyRvw]
      simp only [Bool.true_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun p hp => ?_, rfl, hzk0, fun p hp => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · rcases rvs with ⟨rv, ⟨⟩⟩
          refine ⟨⟨fun t' v' hm' => ?_, fun t' v' hm' => ?_⟩,
            Nat.blt_eq.mpr (Nat.lt_succ_self nv)⟩
          · cases List.mem_singleton.mp (hGtop t' v' nv hm' (Nat.le_refl _))
            exact (trel_cons_inv (ts := []) hdh).1
          · cases List.mem_singleton.mp (hGtop t' v' nv hm' (Nat.le_refl _))
            exact hiz hiz_b (ht := rfl) rfl
        · exact hkOk p hp'
      · rcases List.mem_cons.mp hp with rfl | hpK
        · exact Or.inr (Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl nv (Nat.blt_eq.mp h))
        · exact Or.inl hpK

private theorem lowerOpBody_extraBool_ok {G' : VCtx} {nv : Nat} {s' : T.mach.MData} {ts : List Ty}
    {rvs : Tup Val ts} {extraBool? : Option T.Cond}
    {base killed : List (SymArg × RegLoc T.Reg T.VReg T.Cond)}
    (hGtop : ∀ t v x, ⟨t, v, x⟩ ∈ G' → nv ≤ x → ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) : VCtx))
    (hex : ∀ cc, extraBool? = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
      rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)
    (hb1 : ∀ p ∈ base, RegLocOk T.mach G' s' p.1 p.2 ∧ symArgScopeOk (nv + ts.length) p.1 = true)
    (hb2 : ∀ p ∈ base, p ∈ killed ∨ symArgScopeOk nv p.1 = false) :
    (∀ p ∈ extraBoolRegs nv ts extraBool? base,
      RegLocOk T.mach G' s' p.1 p.2 ∧ symArgScopeOk (nv + ts.length) p.1 = true) ∧
    (∀ p ∈ extraBoolRegs nv ts extraBool? base, p ∈ killed ∨ symArgScopeOk nv p.1 = false) := by
  cases hex_eq : extraBool? with
  | none => rw [extraBoolRegs_other (Or.inr rfl)]; exact ⟨hb1, hb2⟩
  | some cc =>
    by_cases hts : ts = [.bool]
    · subst hts; obtain ⟨_, b, rfl, heval⟩ := hex cc hex_eq
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · refine ⟨fun t' v' hm' => ?_, Nat.blt_eq.mpr (Nat.lt_succ_self nv)⟩
          cases List.mem_singleton.mp (hGtop t' v' nv hm' (Nat.le_refl _)); exact heval.symm
        · exact hb1 p hp'
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inr (Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl nv (Nat.blt_eq.mp h))
        · exact hb2 p hp'
    · rw [extraBoolRegs_other (Or.inl hts)]; exact ⟨hb1, hb2⟩

private theorem lowerOpBody_fin_agree {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
    {s s' : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty} {code : OpCode sig ts}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {rvs : Tup Val ts}
    {clob : FlagMask} {isVec isZ : Bool} {flagsPost : Option FlagFact}
    {extraBool? : Option T.Cond} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)} (hA : Agree T G nv st s σ) (hdo : DstsOk T.toIsa dsts)
    (hGtop : ∀ t v x, ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) ++ G : VCtx) → nv ≤ x →
      ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) : VCtx))
    (hdef : ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
      0 < ts.length ∧ DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df)
    (hdh : TRel (T.mach.PDstHolds s') dsts rvs)
    (hiz : isZ = true → ∀ {t0} {ht : ts = [t0]} {rd},
      @Eq (Tup (PDst T.Reg T.VReg T.Cond) ts) dsts (ht ▸ (.gpr rd, ())) →
      AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1)
    (hex : ∀ cc, extraBool? = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
      rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)
    (hflOk : FlagFactOk T (Tup.zip rvs (Tup.levels ts nv) ++ G) s' flagsPost)
    (hflLt : FlagFactScope (nv + ts.length) flagsPost)
    (hscr : ScrOk T.mach T.frame.scratch scrOut s')
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
      (killScrAddr (tupDstGprs dsts) saOut) s')
    (hfr : T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch)
      (if isVec then tupDstVecs dsts ++ T.vec.vecScratch else []) clob) :
    Agree T (Tup.zip rvs (Tup.levels ts nv) ++ G) (nv + ts.length)
      (lowerOpBodyPost T.toIsa nv st code args dsts clob isVec isZ false flagsPost
        extraBool? scrOut saOut) s' σ := by
  have hK := hA.kill hfr
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bindDsts_ok dsts rvs nv _ st.vecWidths hdh hdo hGtop
  have hA1 := hK.extend (G' := Tup.zip rvs (Tup.levels ts nv) ++ G) (nv' := nv + ts.length)
    (Nat.le_add_right _ _)
    (fun p hp => (zip_levels_mem hp).imp id (·.1))
    (fun p hp => (zip_levels_mem hp).elim (fun h => Nat.lt_of_lt_of_le (hA.ctx_lt p h)
      (Nat.le_add_right _ _)) (·.2))
    (fun p hp => List.mem_append_right _ hp)
    (ctx_uniq_zip hA.ctx_lt hA.ctx_uniq ts rvs nv (Nat.le_refl _)) hb2
    (fun x w hx hle => (hb3 x w hx hle).resolve_left fun h =>
      absurd (hA.vw_lt x w h) (Nat.not_lt.mpr hle))
    (fun p hp hle hn => hb4 p.1 p.2.1 p.2.2 hp hle hn)
  have hregsBase := lowerOpBody_rvw_ok hA hfr hGtop hdh hiz rfl
    (fun p hp => ⟨hA1.regs p hp, hA1.regs_lt p hp⟩)
    (fun p hp => (hb1 p hp).elim (fun hp => ⟨hA1.regs p hp, hA1.regs_lt p hp⟩) id)
  have hregFinal := lowerOpBody_extraBool_ok hGtop hex hregsBase.1 hregsBase.2.2.2
  have hsubOk : SubZextOk T (Tup.zip rvs (Tup.levels ts nv) ++ G) (nv + ts.length)
      (lowerOpBodyPost T.toIsa nv st code args dsts clob isVec isZ false flagsPost
        extraBool? scrOut saOut) s' σ := by
    intro y m1 c1 hsf; have hynv : y < nv := (hA.subZext_ok y m1 c1 hsf).1
    obtain ⟨hy', hm', hnd, vx, hG, hR, hSg, hSz⟩ := hA1.subZext_ok y m1 c1 hsf
    refine ⟨hy', hm', fun b d => ?_, vx, hG, fun p hp he => ?_, hSg, hSz⟩
    · dsimp only [lowerOpBodyPost]
      cases recordDefC T.toIsa.gpr.addrCse st.defs code args with
      | none => exact hnd b d
      | some _ => rw [Trie.find?_insert_ne _ _ (Nat.ne_of_lt hynv)]; exact hnd b d
    · rcases hregFinal.2 p hp with hpK | hpS
      · exact hR p hpK he
      · have h1 : symArgScopeOk nv p.1 = true := he ▸ Nat.blt_eq.mpr hynv; rw [h1] at hpS; cases hpS
  dsimp only [lowerOpBodyPost]
  exact ⟨hA1.ctx_lt, hA1.ctx_uniq, fun p hp => (hregFinal.1 p hp).1, hA1.slots,
    fun x d hx => (lowerOpBody_defs_ok hA.defs hA.defs_lt hdef hx).1,
    hregsBase.2.1 ▸ hA1.vw, fun p hp => (hregFinal.1 p hp).2, hA1.slots_lt,
    fun x d hx => (lowerOpBody_defs_ok hA.defs hA.defs_lt hdef hx).2,
    hregsBase.2.1 ▸ hA1.vw_lt, hregsBase.2.1 ▸ hA1.vt,
    hregsBase.2.2.1, hflOk, hflLt, hscr, hsa, hsubOk⟩

private theorem lowerOpBody_fin {zl : Bool} {G : VCtx} {nv : Nat} {st st' : SymState T.toIsa}
    {c : List T.Directive} {k : Nat} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {clob : FlagMask} {isVec isZ z32 : Bool} {flagsPost : Option FlagFact}
    {extraBool? : Option T.Cond} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)} {P : Tup Val ts → Prop}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hMgrow : ∀ rvs : Tup Val ts,
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st.memDefs)
    (hdg : ∀ r ∈ tupDstGprs dsts, isAllocGpr T.toIsa hints.saved r = true)
    (hdo : DstsOk T.toIsa dsts)
    (hGtop : ∀ {rvs : Tup Val ts} t v x,
      ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) ++ G : VCtx) → nv ≤ x →
      ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) : VCtx))
    (hst' : st' = lowerOpBodyPost T.toIsa nv st code args dsts clob isVec isZ z32 flagsPost
      extraBool? scrOut saOut)
    (kont : OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P) :
    z32 = false → ∀ s' (vC : List T.VReg),
      (∃ rvs, (P rvs ∧ ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
        0 < ts.length ∧ DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df) ∧
        TRel (T.mach.PDstHolds s') dsts rvs ∧
        (isZ = true → ∀ {t0} {ht : ts = [t0]} {rd},
          @Eq (Tup (PDst T.Reg T.VReg T.Cond) ts) dsts (ht ▸ (.gpr rd, ())) →
          AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
        (∀ cc, extraBool? = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
          rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b) ∧
        FlagFactOk T (Tup.zip rvs (Tup.levels ts nv) ++ G) s' flagsPost ∧
        FlagFactScope (nv + ts.length) flagsPost) →
      T.mach.mem s' = T.mach.mem s → ScrOk T.mach T.frame.scratch scrOut s' →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr (tupDstGprs dsts) saOut) s' →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) vC clob →
      vC = (if isVec then tupDstVecs dsts ++ T.vec.vecScratch else []) →
      T.mach.Run host (k + c.length) s' post := by
  rintro rfl s' vC ⟨rvs, ⟨hP, hdef⟩, hdh, hiz, hex, hflOk, hflLt⟩ hm hscr hsa hfr rfl
  subst hst'; exact kont rvs s' hP
    (lowerOpBody_fin_agree hA hdo hGtop hdef hdh hiz hex hflOk hflLt hscr hsa hfr)
    (hMgrow rvs) (hI.keep hm (keep_of_frame hfr.1 hdg))

private theorem map_post_c {I : Isa} {α β : Type} {Q : Prop} {c : List I.Directive}
    {o : Option (List I.Directive × α)} {f : List I.Directive × α → List I.Directive × β}
    {res : List I.Directive × β} {P : β → Prop}
    (hm : o.map f = some res) (h1 : res.1 = c) (hp : P res.2) (hf1 : ∀ p, (f p).1 = p.1)
    (hk : ∀ a : α, P (f (c, a)).2 → o = some (c, a) → Q) : Q := by
  obtain ⟨⟨c0, a⟩, hx, he⟩ := Option.map_eq_some_iff.mp hm
  have hc0 : c0 = c := (hf1 (c0, a)).symm.trans ((congrArg Prod.fst he).trans h1)
  subst hc0; subst he; exact hk a hp hx

private abbrev opPost0 (I : Isa) (nv : Nat) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts)
    (clob : FlagMask) : SymState I :=
  lowerOpBodyPost I nv st code args dsts clob false false false
    (killFlags I clob st.flags) none [] none

private abbrev opPostZ (I : Isa) (nv : Nat) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts)
    (clob : FlagMask) (z32 : Bool) : SymState I :=
  lowerOpBodyPost I nv st code args dsts clob false z32 z32
    (killFlags I clob st.flags) none [] none

private theorem lowerOpBody_branches_elim {I : Isa} {h : I.Hints} {nv ip : Nat}
    {st st' : SymState I} {ts : List Ty} {op opN : Op VNat ts}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {Q : Prop}
    {res : List I.Directive × OpPickTail I}
    (hOpN : normCmpOp (I := I) op dsts = opN)
    (hpick : lowerOpBodyPick I h nv ip st op (normCmpOp (I := I) op dsts) dsts = some res)
    (hc1 : res.1 = c) (hp2 : LowerOpBodyPost2 I nv st st' op.code op.args dsts res.2) :
    (∀ clob fl ex isZ scr sa,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob false isZ false fl ex scr sa →
      (tryReuseFlagCmp I st op.code op.args dsts = some (c, clob, fl, ex, isZ, scr, sa) ∨
        tryReuseFlagCmp I st opN.code opN.args dsts = some (c, clob, fl, ex, isZ, scr, sa)) → Q) →
    (∀ clob fl ex isZ scr sa,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob false isZ false fl ex scr sa →
      tryFuseCmp I st (h.variant.getD ip .default) opN.code opN.args dsts =
        some (c, clob, fl, ex, isZ, scr, sa) → Q) →
    (∀ clob scr sa,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob false false false
        (killFlags I clob st.flags) none scr sa →
      tryLoadSext I st (h.variant.getD ip .default) opN.code opN.args dsts =
        some (c, clob, scr, sa) → Q) →
    (∀ clob isZ z32 scr sa,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob false isZ z32
        (killFlags I clob st.flags) none scr sa →
      tryLoadTrunc I st (h.variant.getD ip .default) opN.code opN.args dsts =
        some (c, clob, isZ, z32, scr, sa) → Q) →
    (∀ clob z32 sa,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob false z32 z32
        (killFlags I clob st.flags) none [] sa →
      tryLeaArith I st opN.code opN.args dsts = some (c, clob, z32, sa) → Q) →
    (∀ clob z32, st' = opPostZ I nv st op.code op.args dsts clob z32 →
      tryMoviZero I h ip st opN.code opN.args dsts = some (c, clob, z32) → Q) →
    (∀ clob z32, st' = opPostZ I nv st op.code op.args dsts clob z32 →
      trySelectNeg I st opN.code opN.args dsts = some (c, clob, z32) → Q) →
    (∀ clob z32 scr,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob false z32 z32
        (killFlags I clob st.flags) none scr none →
      trySelectBitMask I st opN.code opN.args dsts = some (c, clob, z32, scr) → Q) →
    (∀ clob, st' = opPost0 I nv st op.code op.args dsts clob →
      tryAddCarry I st opN.code opN.args dsts = some (c, clob) → Q) →
    (∀ clob z32, st' = opPostZ I nv st op.code op.args dsts clob z32 →
      tryMulAdd I st opN.code opN.args dsts = some (c, clob, z32) → Q) →
    (∀ clob isZ z32,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob false isZ z32
        (killFlags I clob st.flags) none [] none →
      tryMoveZextOp? I st opN.code opN.args dsts = some (c, clob, isZ, z32) → Q) →
    (∀ clob z32, st' = opPostZ I nv st op.code op.args dsts clob z32 →
      tryAluMemVar I st opN.code opN.args dsts = some (c, clob, z32) → Q) →
    (∀ clob,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob true false false
        (killFlags I clob st.flags) none [] none →
      tryFuseVecFma I st (h.variant.getD ip .default) opN.code opN.args dsts = some (c, clob) → Q) →
    (∀ clob isVec isZ z32 fl ex scr sa,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob isVec isZ z32 fl ex scr sa →
      pickPArgsCode I st (tupDstFlags dsts) opN.code 0 opN.args
        (lowerOpBodyPickK I nv st (h.variant.getD ip .default) opN.code opN.args dsts) =
        some (c, clob, isVec, isZ, z32, fl, ex, scr, sa) → Q) →
    (∀ clob, st' = opPost0 I nv st op.code op.args dsts clob →
      tryRematDirect I st (recordDefC I.gpr.addrCse st.defs op.code op.args) dsts =
        some (c, clob) → Q) →
    (∀ clob, st' = opPost0 I nv st op.code op.args dsts clob →
      tryRematCmpEqImm I st (h.variant.getD ip .default) opN.code opN.args dsts =
        some (c, clob) → Q) →
    (∀ clob, st' = opPost0 I nv st op.code op.args dsts clob →
      tryRematAdd64SameDst I st opN.code opN.args dsts = some (c, clob) → Q) →
    (∀ clob isZ z32 fl ex,
      st' = lowerOpBodyPost I nv st op.code op.args dsts clob false isZ z32 fl ex [] none →
      trySlotOp I h st opN.code opN.args dsts = some (c, clob, isZ, z32, fl, ex) → Q) → Q := by
  rw [hOpN] at hpick; clear hOpN; delta lowerOpBodyPick at hpick
  intro kReuse kFuse kLoadSext kLoadTrunc kLea kZero kSelNeg kSelBm kAddCarry kMulAdd
    kMoveZext kAluMem kVecFma kPick kRemD kRemC kRemA kSlot
  exact orElse18_elim hpick
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a hst hr =>
      kReuse a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 hst (orElse_eq_some hr))
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a hst hr =>
      kFuse a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 hst hr)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a => kLoadSext a.1 a.2.1 a.2.2)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a =>
      kLoadTrunc a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a => kLea a.1 a.2.1 a.2.2)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a => kZero a.1 a.2)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a => kSelNeg a.1 a.2)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a => kSelBm a.1 a.2.1 a.2.2)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) kAddCarry)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a => kMulAdd a.1 a.2)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a => kMoveZext a.1 a.2.1 a.2.2)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a => kAluMem a.1 a.2)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) kVecFma)
    (fun hm => kPick res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2.1
      res.2.2.2.2.2.2.1 res.2.2.2.2.2.2.2.1 res.2.2.2.2.2.2.2.2 hp2 (by rw [← hc1]; exact hm))
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) kRemD)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) kRemC)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) kRemA)
    (fun hm => map_post_c hm hc1 hp2 (fun _ => rfl) fun a =>
      kSlot a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)

private def CarryKont (T : Target) (host : T.mach.Host) (post : T.mach.State → Prop)
    (hints : T.Hints) (s₀ : T.mach.MData) (ra : T.mach.Addr) (n : Nat) (Rf : Mem 64 → Prop)
    (zl : Bool) (G : VCtx) (nv n0 k : Nat) (st : SymState T.toIsa) (c : List T.Directive)
    (clob : FlagMask) (rl0 rl1 : RegLoc T.Reg T.VReg T.Cond) (z32? : Option T.Reg)
    (σ : List (BitVec 64)) (m : Mem 64) (d0 : PDst T.Reg T.VReg T.Cond (.bits n0))
    (d1 : PDst T.Reg T.VReg T.Cond .bool) (P : Tup Val [.bits n0, .bool] → Prop) : Prop :=
  ∀ (rvs : Tup Val [.bits n0, .bool]) s', P rvs →
    let G' : VCtx := ⟨.bits n0, rvs.1, nv⟩ :: ⟨.bool, rvs.2.1, nv + 1⟩ :: G
    let gClob := tupDstGprs (ts := [.bits n0, .bool]) (d0, d1, ()) ++ T.frame.scratch
    Agree T G' (nv + 2)
      { st with
        regs := (.var (nv + 1), rl1) :: (.var nv, rl0) :: killRegs T.toIsa gClob [] clob st.regs,
        zeroExt32 := match z32? with
          | some r => r :: killZeroExt gClob st.zeroExt32
          | none => killZeroExt gClob st.zeroExt32,
        flags := killFlags T.toIsa clob st.flags, scrConsts := [], scrAddr := none } s' σ →
    MemDefsOk G' m (nv + 2) st.memDefs →
    Inv T hints s₀ ra n Rf m s' σ zl → T.mach.Run host (k + c.length) s' post

private theorem carryDstRegLoc?_ok {G' : VCtx} {s' : T.mach.MData} {az : Bool} {t : Ty}
    {d : PDst T.Reg T.VReg T.Cond t} {rv : Val t} {rl : RegLoc T.Reg T.VReg T.Cond} {x : Nat}
    (hcd : carryDstRegLoc? az d = some rl)
    (huniq : ∀ t' v', ⟨t', v', x⟩ ∈ G' → (⟨t', v'⟩ : Sigma Val) = ⟨t, rv⟩)
    (hdH : if az then T.mach.PDstHoldsZ s' t d rv else T.mach.PDstHolds s' t d rv) :
    RegLocOk T.mach G' s' (.var x) rl := by
  cases d with
  | vec _ => cases hcd
  | flag cc => cases hcd; intro t' v' hm'; cases huniq t' v' hm'; cases az <;> exact hdH.symm
  | gpr r =>
    cases hcd; cases az with
    | false => intro t' v' hm'; cases huniq t' v' hm'; exact hdH
    | true =>
      exact ⟨fun t' v' hm' => by cases huniq t' v' hm'; exact AbiGprHolds.toGprHolds hdH,
        fun t' v' hm' => by cases huniq t' v' hm'; exact hdH⟩

private theorem carryOpZGo_finish {zl : Bool} {G : VCtx} {nv n0 k : Nat}
    {st : SymState T.toIsa} {c0 : List T.Directive} {cl0 : FlagMask}
    {rl0 rl1 : RegLoc T.Reg T.VReg T.Cond} {z32? : Option T.Reg}
    {s s' : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {rd : T.Reg} {d1 : PDst T.Reg T.VReg T.Cond .bool} {allZ : Bool}
    {P : Tup Val [.bits n0, .bool] → Prop} {rv0 : BitVec n0} {rv1 : Bool}
    (hdg : ∀ r ∈ tupDstGprs (ts := [.bits n0, .bool]) (.gpr rd, d1, ()),
      isAllocGpr T.toIsa hints.saved r = true)
    (hrl0 : carryDstRegLoc? allZ (.gpr rd : PDst T.Reg T.VReg T.Cond (.bits n0)) = some rl0)
    (hrl1 : carryDstRegLoc? allZ d1 = some rl1)
    (hz32Eq : (if allZ && Nat.beq n0 32 then some rd else none) = z32?)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl) (hP : P (rv0, rv1, ()))
    (hdh : if allZ then TRel (T.mach.PDstHoldsZ s') (as := [.bits n0, .bool])
        (.gpr rd, d1, ()) (rv0, rv1, ())
      else TRel (T.mach.PDstHolds s') (as := [.bits n0, .bool])
        (.gpr rd, d1, ()) (rv0, rv1, ()))
    (hm : T.mach.mem s' = T.mach.mem s)
    (hfr : T.mach.Frame T.gpr.condReads s s'
      (tupDstGprs (ts := [.bits n0, .bool]) (.gpr rd, d1, ()) ++ T.frame.scratch) [] cl0)
    (kont : CarryKont T host post hints s₀ ra n Rf zl G nv n0 k st c0 cl0 rl0 rl1 z32? σ m
      (.gpr rd) d1 P) :
    T.mach.Run host (k + c0.length) s' post := by
  let G' : VCtx := ⟨.bits n0, rv0, nv⟩ :: ⟨.bool, rv1, nv + 1⟩ :: G
  have hsubG : ∀ p ∈ G, p ∈ G' := fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
  have hK := hA.kill hfr
  have hA1 := hK.extend (G' := G') (nv' := nv + 2) (vw' := st.vecWidths) (Nat.le_add_right _ _)
    (fun p hp => (zip_levels_mem (ts := [.bits n0, .bool]) (rvs := (rv0, rv1, ())) hp).imp id (·.1))
    (fun p hp => (zip_levels_mem (ts := [.bits n0, .bool]) (rvs := (rv0, rv1, ())) hp).elim
      (fun h => Nat.lt_of_lt_of_le (hA.ctx_lt p h) (Nat.le_add_right _ _)) (·.2))
    hsubG
    (ctx_uniq_zip hA.ctx_lt hA.ctx_uniq [.bits n0, .bool] (rv0, rv1, ()) nv (Nat.le_refl _))
    (fun _ _ => rfl)
    (fun y w hy hle => absurd (hA.vw_lt y w hy) (Nat.not_lt.mpr hle))
    (fun p hp hle _ => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact id
      rcases List.mem_cons.mp hp with rfl | hp
      · exact id
      · exact absurd (hA.ctx_lt p hp) (Nat.not_lt.mpr hle))
  have hu0 : ∀ t' v', ⟨t', v', nv⟩ ∈ G' → (⟨t', v'⟩ : Sigma Val) = ⟨.bits n0, rv0⟩ := by
    intro t' v' hm'; rcases List.mem_cons.mp hm' with h1 | hm'
    · cases h1; rfl
    rcases List.mem_cons.mp hm' with h2 | hmG
    · exfalso; exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg (·.2.2) h2)
    · exact absurd (hA.ctx_lt _ hmG) (Nat.lt_irrefl _)
  have hu1 : ∀ t' v', ⟨t', v', nv + 1⟩ ∈ G' → (⟨t', v'⟩ : Sigma Val) = ⟨.bool, rv1⟩ := by
    intro t' v' hm'; rcases List.mem_cons.mp hm' with h1 | hm'
    · exfalso; exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg (·.2.2) h1).symm
    rcases List.mem_cons.mp hm' with h2 | hmG
    · cases h2; rfl
    · exact absurd (hA.ctx_lt _ hmG) (Nat.not_lt.mpr (Nat.le_succ _))
  obtain ⟨hdh0, hdh1⟩ :
      (if allZ then T.mach.PDstHoldsZ s' (.bits n0) (.gpr rd) rv0
        else T.mach.PDstHolds s' (.bits n0) (.gpr rd) rv0) ∧
      (if allZ then T.mach.PDstHoldsZ s' .bool d1 rv1
        else T.mach.PDstHolds s' .bool d1 rv1) := by
    cases allZ <;> exact trel2_inv hdh
  let zExt :=
    killZeroExt (tupDstGprs (ts := [.bits n0, .bool]) (.gpr rd, d1, ()) ++ T.frame.scratch)
      st.zeroExt32
  have hzExt1_ok : ∀ r ∈ (match z32? with | some r => r :: zExt | none => zExt),
      T.mach.getGpr s' r = ((T.mach.getGpr s' r).setWidth 32).setWidth 64 := by
    intro r hr
    cases hc32 : (allZ && Nat.beq n0 32) <;>
      simp only [hc32, Bool.false_eq_true, ↓reduceIte] at hz32Eq <;> subst hz32Eq
    · exact zeroExt32_frame hA hfr r hr
    · rcases List.mem_cons.mp hr with rfl | hr'
      · obtain ⟨haz, hn32⟩ := Bool.and_eq_true_iff.mp hc32
        obtain rfl : n0 = 32 := Nat.beq_eq.mp hn32; simp only [haz, ↓reduceIte] at hdh0
        rw [hdh0.2, setWidth_32_64_val]
      · exact zeroExt32_frame hA hfr r hr'
  have hflPair : FlagFactOk T G' s' (killFlags T.toIsa cl0 st.flags) ∧
      FlagFactScope (nv + 2) (killFlags T.toIsa cl0 st.flags) :=
    ⟨(hA.flags_ok.kill hfr).tr hsubG
      (fun p hp => (zip_levels_mem (ts := [.bits n0, .bool]) (rvs := (rv0, rv1, ())) hp).imp
        id (·.1)) hA.flags_lt.kill, hA.flags_lt.kill.mono (Nat.le_add_right _ _)⟩
  have hMgrow : MemDefsOk G' m (nv + 2) st.memDefs :=
    hM.grow (Nat.le_add_right _ _)
      (fun p hp => (zip_levels_mem (ts := [.bits n0, .bool]) (rvs := (rv0, rv1, ())) hp).imp
        id (·.1)) hsubG
  have hszLt : ∀ y m1 c1, st.subZext.find? y = some (m1, c1) → y < nv :=
    fun _ _ _ hsf => (hA.subZext_ok _ _ _ hsf).1
  have hA2 := ((hA1.pushRegFresh (rl := rl0) (carryDstRegLoc?_ok hrl0 hu0 hdh0)
      (Nat.lt_add_of_pos_right (by decide)) hszLt).pushRegZFresh (rl := rl1)
    (match z32? with | some r => r :: zExt | none => zExt) (carryDstRegLoc?_ok hrl1 hu1 hdh1)
    (Nat.lt_succ_self _) hzExt1_ok (fun y m1 c1 hsf =>
      Nat.lt_succ_of_lt (hszLt y m1 c1 hsf))).withFlags
    (killFlags T.toIsa cl0 st.flags) hflPair.1 hflPair.2
  exact kont (rv0, rv1, ()) s' hP hA2 hMgrow (hI.keep hm (keep_of_frame hfr.1 hdg))

private theorem parg_holdsZ_of_false {f : T.Reg → Bool} {s : T.mach.MData} {t : Ty}
    {p : PArg T.Reg T.VReg T.Cond t} {v : Val t} (hnr : ∀ r ∈ p.gprs, f r = false)
    (hp : T.mach.PArgHolds s t p v) : T.mach.PArgHoldsZ f s t p v := by
  cases p with
  | gpr r => dsimp only [Machine.PArgHoldsZ]; rw [hnr r (List.mem_singleton_self _)]; exact hp
  | vec _ | flag _ | imm _ => exact hp

private theorem parg_holdsZ_ne {rc : T.Reg} {s : T.mach.MData} {t : Ty}
    {p : PArg T.Reg T.VReg T.Cond t} {v : Val t} (hnc : p.gprs.contains rc = false)
    (hp : T.mach.PArgHolds s t p v) : T.mach.PArgHoldsZ (· == rc) s t p v :=
  parg_holdsZ_of_false (fun r hr => by
    cases p with
    | gpr r' =>
      cases List.mem_singleton.mp hr
      exact Bool.eq_false_iff.mpr fun he => by
        obtain rfl := beq_iff_eq.mp he; simp [PArg.gprs] at hnc
    | vec _ | flag _ | imm _ => cases hr) hp

private theorem carryOpZGo_holdsZ {G : VCtx} {nv n0 : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)}
    {a₁ b₁ : Arg Val (.bits n0)} {c₁ : Arg Val .bool} {cin : Arg VNat .bool}
    {pa pb : PArg T.Reg T.VReg T.Cond (.bits n0)} {pcin : PArg T.Reg T.VReg T.Cond .bool}
    {isZ : T.Reg → Bool} (hA : Agree T G nv st s σ) (hcin : ArgRel G .bool c₁ cin)
    (hpa : T.mach.PArgHolds s (.bits n0) pa a₁.val) (hpb : T.mach.PArgHolds s (.bits n0) pb b₁.val)
    (hpcin : T.mach.PArgHolds s .bool pcin c₁.val)
    (hisZ : (isZ = fun _ => false) ∨
      ∃ xc rc, cin = .var xc ∧ pcin = .gpr rc ∧ isZ = (· == rc) ∧
        holdsVarGprZ T.toIsa st.regs xc rc = true ∧
        pa.gprs.contains rc = false ∧ pb.gprs.contains rc = false) :
    TRel (T.mach.PArgHoldsZ isZ s) (as := [.bits n0, .bits n0, .bool])
      (pa, pb, pcin, ()) (vals (ts := [.bits n0, .bits n0, .bool]) (a₁, b₁, c₁, ())) := by
  rcases hisZ with rfl | ⟨xc, rc, rfl, rfl, rfl, hhz, hnpa, hnpb⟩
  · exact .cons (parg_holdsZ_of_false (fun _ _ => rfl) hpa)
      (.cons (parg_holdsZ_of_false (fun _ _ => rfl) hpb)
        (.cons (parg_holdsZ_of_false (fun _ _ => rfl) hpcin) .nil))
  · cases hcin with
    | @var vc _ hmxc =>
    have hcinZ : T.mach.PArgHoldsZ (· == rc) s .bool (.gpr rc) vc := by
      change if (rc == rc) = true then _ else _
      simp only [beq_self_eq_true, ↓reduceIte]; exact (holdsVarGprZ_ok hA hhz).2 .bool vc hmxc
    exact .cons (parg_holdsZ_ne hnpa hpa) (.cons (parg_holdsZ_ne hnpb hpb) (.cons hcinZ .nil))

private theorem carryOpZGo_isZ_cases {I : Isa} {st : SymState I} {n0 : Nat}
    (cin : Arg VNat .bool) (pa pb : PArg I.Reg I.VReg I.Cond (.bits n0))
    (pcin : PArg I.Reg I.VReg I.Cond .bool) :
    let zCin? : Option I.Reg := Arg.casesOn cin
      (fun xc => PArg.casesOn (motive := fun _ _ => Option I.Reg) pcin
        (fun rc =>
          if holdsVarGprZ I st.regs xc rc && !(pa.gprs.contains rc) && !(pb.gprs.contains rc) then
            some rc else none)
        (fun _ => none) (fun _ => none) (fun _ => none))
      (fun _ => none)
    let f : I.Reg → Bool := Option.casesOn zCin? (fun _ => false) fun rc => (· == rc)
    (f = fun _ => false) ∨
      ∃ xc rc, cin = .var xc ∧ pcin = .gpr rc ∧ f = (· == rc) ∧
        holdsVarGprZ I st.regs xc rc = true ∧
        pa.gprs.contains rc = false ∧ pb.gprs.contains rc = false := by
  cases cin with
  | imm _ => exact Or.inl rfl
  | var xc =>
    cases pcin with
    | vec _ | flag _ | imm _ => exact Or.inl rfl
    | gpr rc =>
      dsimp only
      cases hcond : (holdsVarGprZ I st.regs xc rc &&
          !(pa.gprs.contains rc) && !(pb.gprs.contains rc))
      · exact Or.inl rfl
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact Or.inr ⟨xc, rc, rfl, rfl, rfl, hcond.1.1, hcond.1.2, hcond.2⟩

private theorem opt_map_carry {α₁ α₂ α₃ α₄ α₅ : Type} {o : Option (α₁ × α₂)}
    {b₃ : α₃} {b₄ : α₄} {b₅ : α₅} {a₁ : α₁} {a₂ : α₂} {a₃ : α₃} {a₄ : α₄} {a₅ : α₅} {P : Prop}
    (h : o.map (fun (c, cl) => (c, cl, b₃, b₄, b₅)) = some (a₁, a₂, a₃, a₄, a₅))
    (k : o = some (a₁, a₂) → b₃ = a₃ → b₄ = a₄ → b₅ = a₅ → P) : P := by
  cases o with | none => cases h | some p => cases h; exact k rfl rfl rfl rfl

private theorem carryOpZGo_ok {zl : Bool}
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv ip n0 : Nat}
    {st : SymState T.toIsa} {c : List T.Directive} {clob : FlagMask}
    {rl0 rl1 : RegLoc T.Reg T.VReg T.Cond} {z32? : Option T.Reg}
    {k : Nat} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {code' : OpCode [.bits n0, .bits n0, .bool] [.bits n0, .bool]}
    {a₁ b₁ : Arg Val (.bits n0)} {c₁ : Arg Val .bool}
    {a b : Arg VNat (.bits n0)} {cin : Arg VNat .bool}
    {d0 : PDst T.Reg T.VReg T.Cond (.bits n0)} {d1 : PDst T.Reg T.VReg T.Cond .bool}
    (hargs : TRel (ArgRel G) (as := [.bits n0, .bits n0, .bool]) (a₁, b₁, c₁, ()) (a, b, cin, ()))
    (hdg : ∀ r ∈ tupDstGprs (ts := [.bits n0, .bool]) (d0, d1, ()),
      isAllocGpr T.toIsa hints.saved r = true)
    (hcz : carryOpZGo T.toIsa st (hints.variant.getD ip .default) n0 code' a b cin d0 d1 =
      some (c, clob, rl0, rl1, z32?))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    {P : Tup Val [.bits n0, .bool] → Prop}
    (hwp : code'.wp (vals (ts := [.bits n0, .bits n0, .bool]) (a₁, b₁, c₁, ())) P)
    (kont : CarryKont T host post hints s₀ ra n Rf zl G nv n0 k st c clob rl0 rl1 z32? σ m
      d0 d1 P) :
    T.mach.Run host k s post := by
  have hdg' : ∀ r ∈ tupDstGprs (ts := [.bits n0, .bool]) (d0, d1, ()), r ∉ T.frame.scratch :=
    fun r hr => not_scratch_of_isAllocGpr hsv (hdg r hr)
  delta carryOpZGo at hcz; obtain ⟨opZFn, hfn, hcz0⟩ := Option.bind_eq_some_iff.mp hcz; clear hcz
  obtain ⟨pas, hk0, hpg, _, hph⟩ := pickPArgsCode_ok hA code' hargs hcz0; clear hcz0
  rcases pas with ⟨pa, pb, pcin, ⟨⟩⟩; dsimp only at hk0
  obtain ⟨_, hk⟩ := ite_none_eq hk0; clear hk0
  obtain ⟨rl0', hrl0, hk⟩ := Option.bind_eq_some_iff.mp hk
  cases d0 with
  | vec _ => cases hrl0
  | gpr rd =>
  obtain ⟨rl1', hrl1, hk⟩ := Option.bind_eq_some_iff.mp hk
  refine opt_map_carry hk fun hopZ0 hr0 hr1 hz32Eq => ?_; clear hk
  rw [hr0] at hrl0; rw [hr1] at hrl1; clear hr0 hr1
  obtain ⟨_, _, hcin⟩ := trel3_inv hargs; clear hargs
  obtain ⟨hpa, hpb, hpcin⟩ := trel3_inv hph; clear hph
  have hisZ := carryOpZGo_isZ_cases (st := st) cin pa pb pcin
  have hphZ := carryOpZGo_holdsZ hA hcin hpa hpb hpcin hisZ; clear hcin hpa hpb hpcin hisZ
  cases haz : T.gpr.zeroExtOpZ code'
      ((pa, pb, pcin, ()) : Tup (PArg T.Reg T.VReg T.Cond) [.bits n0, .bits n0, .bool])
      ((.gpr rd, d1, ()) : Tup (PDst T.Reg T.VReg T.Cond) [.bits n0, .bool])
  · rw [haz] at hrl0 hrl1 hz32Eq
    refine T.gprSpec.opZ_spec hfn hopZ0 hpg hdg' hphZ hwp hc fun s' hres hfr => ?_
    rcases hres with ⟨⟨⟨rv0, rv1, ⟨⟩⟩, hP, hdh⟩, hm⟩
    exact carryOpZGo_finish (allZ := false) hdg hrl0 hrl1 hz32Eq hA hM hI hP hdh hm hfr kont
  · rw [haz] at hrl0 hrl1 hz32Eq
    refine T.gprSpec.opZ_zext haz hfn hopZ0 hpg hdg' hphZ hwp hc fun s' hres hfr => ?_
    rcases hres with ⟨⟨⟨rv0, rv1, ⟨⟩⟩, hP, hdh⟩, hm⟩
    exact carryOpZGo_finish (allZ := true) hdg hrl0 hrl1 hz32Eq hA hM hI hP hdh hm hfr kont

private theorem tryCarryOpZ?_ok {zl : Bool}
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv ip : Nat}
    {st st' : SymState T.toIsa} {c : List T.Directive} {k : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {ts : List Ty} {op₁ : Op Val ts} {op : Op VNat ts}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {clob : FlagMask}
    {rl0 rl1 : RegLoc T.Reg T.VReg T.Cond} {z32? : Option T.Reg}
    (hop : OpRel G op₁ op) (hdg : ∀ r ∈ tupDstGprs dsts, isAllocGpr T.toIsa hints.saved r = true)
    (hcz : tryCarryOpZ? T.toIsa st (hints.variant.getD ip .default) op.code op.args dsts =
      some (c, clob, rl0, rl1, z32?))
    (hst' : st' = CarryPost T.toIsa nv st (hints.variant.getD ip .default)
      op.code op.args dsts clob rl0 rl1 z32?)
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl) {P : Tup Val ts → Prop} (hwp : op₁.wp P)
    (kont : OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P) :
    T.mach.Run host k s post := by
  cases hop with
  | mk code hargs =>
    have step : ∀ {wn : Nat} {code' : OpCode [.bits wn, .bits wn, .bool] [.bits wn, .bool]}
        {args₁ : Tup (Arg Val) [.bits wn, .bits wn, .bool]}
        {args : Tup (Arg VNat) [.bits wn, .bits wn, .bool]}
        {dsts' : Tup (PDst T.Reg T.VReg T.Cond) [.bits wn, .bool]}
        {P' : Tup Val [.bits wn, .bool] → Prop},
        TRel (ArgRel G) args₁ args →
        (∀ r ∈ tupDstGprs dsts', isAllocGpr T.toIsa hints.saved r = true) →
        subGprZFact? T.toIsa st (hints.variant.getD ip .default) code' args dsts' = none →
        recordDefC T.toIsa.gpr.addrCse st.defs code' args = none →
        st' = CarryPost T.toIsa nv st (hints.variant.getD ip .default)
          code' args dsts' clob rl0 rl1 z32? →
        carryOpZGo T.toIsa st (hints.variant.getD ip .default) wn code'
          args.1 args.2.1 args.2.2.1 dsts'.1 dsts'.2.1 = some (c, clob, rl0, rl1, z32?) →
        code'.wp (vals args₁) P' →
        OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P' →
        T.mach.Run host k s post := by
      intro wn code' args₁ args dsts' P' ha' hd' hsf0 hrd0 hst0 hcz' hwp' k'
      dsimp only [CarryPost] at hst0; rw [hsf0, hrd0] at hst0; subst hst0
      rcases args₁ with ⟨a₁, b₁, c₁, ⟨⟩⟩; rcases args with ⟨a, b, cin, ⟨⟩⟩
      rcases dsts' with ⟨d0, d1, ⟨⟩⟩; exact carryOpZGo_ok hsv ha' hd' hcz' hc hA hM hI hwp'
        fun rvs s' hP hA' hM' hI' => k' rvs s' hP (by cases z32? <;> exact hA') hM' hI'
    cases code using OpCode.cases_carry with
    | other _ hne => exact isNone_ne_some ((rega3b_op_isNone _).1 hne _ dsts) hcz
    | addc wn =>
      exact step hargs hdg (by delta subGprZFact?; cases !T.gpr.widenZextCmp <;> rfl)
        (by delta recordDefC; cases T.toIsa.gpr.addrCse <;> rfl) hst' hcz hwp kont
    | subb wn =>
      exact step hargs hdg (by delta subGprZFact?; cases !T.gpr.widenZextCmp <;> rfl)
        (by delta recordDefC; cases T.toIsa.gpr.addrCse <;> rfl) hst' hcz hwp kont

private theorem lowerOpBody_finZ32 {zl : Bool} {G : VCtx} {nv k : Nat} {m : Mem 64}
    {st st' : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {c : List T.Directive} {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {clob : FlagMask} {isZ : Bool} {flagsPost : Option FlagFact} {extraBool? : Option T.Cond}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hMgrow : ∀ rvs : Tup Val ts,
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st.memDefs)
    (hdg : ∀ r ∈ tupDstGprs dsts, isAllocGpr T.toIsa hints.saved r = true)
    (hst' : st' = lowerOpBodyPost T.toIsa nv st code args dsts
      clob false isZ true flagsPost extraBool? scrOut saOut)
    (kont : OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P)
    {rd : T.Reg} (ht : ts = [.bits 32]) (hd : dsts = ht ▸ (.gpr rd, ()))
    (s' : T.mach.MData) (rv : BitVec 32) (hP : P (ht ▸ (rv, ())))
    (hdef : ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
      0 < ts.length ∧ DefOk (Tup.zip (ht ▸ (rv, ())) (Tup.levels ts nv) ++ G) nv df)
    (hrd_eq : T.mach.getGpr s' rd = rv.setWidth 64)
    (hfo : FlagFactOk T (Tup.zip (ht ▸ (rv, ())) (Tup.levels ts nv) ++ G) s' flagsPost)
    (hfl : FlagFactScope (nv + ts.length) flagsPost) (hm : T.mach.mem s' = T.mach.mem s)
    (hscr : ScrOk T.mach T.frame.scratch scrOut s')
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] saOut) s')
    (hfr : T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob) :
    T.mach.Run host (k + c.length) s' post := by
  subst ht; dsimp only at hd; subst hd
  have hrda : isAllocGpr T.toIsa hints.saved rd = true := hdg rd (List.mem_singleton_self _)
  refine lowerOp_z32_finish hA hI (hMgrow (rv, ())) hdef hfo hfl hP hrd_eq hm hfr hrda hscr hsa
    fun rvs s'' hP'' hA'' hM'' hI'' => ?_
  refine kont rvs s'' hP'' ?_ (by rw [hst']; exact hM'') hI''
  rw [hst']; dsimp only [lowerOpBodyPost, lowerOpBodyRvw, extraBoolRegs]; rw [Bool.or_true]
  exact hA''

private def VecFmaKont (T : Target) (host : T.mach.Host) (post : T.mach.State → Prop)
    (k : Nat) (s : T.mach.MData) {ts : List Ty} (dsts : Tup (PDst T.Reg T.VReg T.Cond) ts)
    (Q : Tup Val ts → Prop) (c : List T.Directive) (clob : FlagMask) : Prop :=
  ∀ s' (rvs : Tup Val ts), Q rvs → TRel (T.mach.PDstHolds s') dsts rvs →
    T.mach.mem s' = T.mach.mem s →
    T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch)
      (tupDstVecs dsts ++ T.vec.vecScratch) clob →
    T.mach.Run host (k + c.length) s' post

private theorem parg_vecs_ok {t : Ty} {pa : PArg T.Reg T.VReg T.Cond t}
    (h : ∀ v, pa = .vec v → v ∉ T.vec.vecScratch) :
    ∀ vr ∈ pa.vecs, vr ∉ T.vec.vecScratch := fun vr hvr => by
  cases pa with
  | vec v => exact List.mem_singleton.mp hvr ▸ h v rfl
  | gpr _ | flag _ | imm _ => cases hvr

private theorem dite_eq_some {α : Type} {p : Prop} [Decidable p] {f : p → Option α} {x : α}
    (h : (if hp : p then f hp else none) = some x) : ∃ hp : p, f hp = some x := by
  by_cases hp : p
  · rw [dite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [dite_eq_right hp] at h; cases h

private theorem tryFuseVecFma_ok {zl : Bool} {G : VCtx} {nv k : Nat} {vh : VariantHint}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {sig ts : List Ty} {codeN : OpCode sig ts} {args₁N : Tup (Arg Val) sig}
    {argsN : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {Q : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hargsN : TRel (ArgRel G) args₁N argsN)
    (hdv : ∀ v ∈ tupDstVecs dsts, isAllocVec T.toIsa v = true)
    (hwpN : codeN.wp (vals args₁N) Q) (hc : c.IsInfixAt (T.mach.prog host) k)
    (hvf : tryFuseVecFma T.toIsa st vh codeN argsN dsts = some (c, clob))
    (kont : VecFmaKont T host post k s dsts Q c clob) :
    T.mach.Run host k s post := by
  cases codeN using OpCode.cases_vecMem with
  | other _ hne => exact isNone_ne_some ((rega3b_op_isNone _).2 hne argsN dsts) hvf
  | ffma t0 =>
    dsimp only [tryFuseVecFma] at hvf
    rcases argsN with ⟨aN, bN, cN, ⟨⟩⟩; rcases args₁N with ⟨a₁, b₁, c₁, ⟨⟩⟩
    rcases dsts with ⟨d0, ⟨⟩⟩
    cases bN with | imm _ => exact none_ne_some hvf | var xb =>
    cases d0 with | gpr _ | flag _ => exact none_ne_some hvf | vec vd =>
    dsimp only at hvf; revert hvf
    cases hfn : T.toIsa.vec.vffmaMem? with
    | none => exact none_ne_some
    | some fn =>
    cases hm : st.memDefs.find? xb with
    | none => exact none_ne_some
    | some p =>
    rcases p with ⟨tb, addrArg⟩; intro hvf; obtain ⟨rfl, hvf⟩ := dite_eq_some hvf
    obtain ⟨haRel, hbRel, hcRel⟩ := trel3_inv hargsN; clear hargsN
    obtain ⟨pa, h1, hpaG0, hpaV0, hpaH⟩ := tryArg_ok hA haRel hvf; clear hvf
    obtain ⟨pc, h2, hpcG0, hpcV0, hpcH⟩ := tryArg_ok hA hcRel h1; clear h1
    cases hbRel with
    | var hmem =>
    rename_i v₁; obtain ⟨addr₁, haRel1, hload1⟩ := (hM xb tb addrArg hm).2 v₁ hmem
    obtain ⟨addrB, h3, haddrG, haddrEv⟩ := tryAddr_ok hA haRel1 h2; clear h2
    have hloadS : loadVal (T.mach.mem s) tb (addrB.eval (T.mach.getGpr s)) = some v₁ :=
      haddrEv ▸ loadVal_frame hI.2.2.2.1 hload1
    have hvdNs : vd ∉ T.vec.vecScratch :=
      not_vecScratch_of_isAllocVec (hdv vd (List.mem_singleton_self _))
    have hpaV : ∀ vr ∈ pa.vecs ++ pc.vecs, vr ∉ T.vec.vecScratch := fun vr hvr =>
      (List.mem_append.mp hvr).elim (parg_vecs_ok hpaV0 vr) (parg_vecs_ok hpcV0 vr)
    have hpaG : ∀ r ∈ pa.gprs ++ pc.gprs, r ∉ T.frame.scratch := fun r hr =>
      (List.mem_append.mp hr).elim (hpaG0 r) (hpcG0 r)
    exact T.vecSpec.vffmaMem_spec hfn h3 haddrG hpaG hvdNs hpaV hpaH hloadS hpcH hwpN hc
      fun s' h hfr => h.1.elim fun rvs hr => kont s' rvs hr.1 (.cons hr.2 .nil) h.2 hfr
  | vfcvt sTy dTy =>
    dsimp only [tryFuseVecFma] at hvf
    rcases argsN with ⟨aN, ⟨⟩⟩; rcases args₁N with ⟨a₁, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases aN with | imm _ => exact none_ne_some hvf | var x =>
    cases d0 with | gpr _ | flag _ => exact none_ne_some hvf | vec vd =>
    dsimp only at hvf; revert hvf
    cases hfn : T.toIsa.vec.vfcvtMem? with
    | none => exact none_ne_some
    | some fn =>
    cases hm : st.memDefs.find? x with
    | none => exact none_ne_some
    | some p =>
    rcases p with ⟨tx, addrArg⟩; intro hvf; obtain ⟨rfl, hvf⟩ := dite_eq_some hvf
    obtain ⟨v₁, heq1, hmem⟩ := trel1_var_inv hargsN; cases heq1; clear hargsN
    obtain ⟨addr₁, haRel1, hload1⟩ := (hM x tx addrArg hm).2 v₁ hmem
    obtain ⟨addr, h1, haddrG, haddrEv⟩ := tryAddr_ok hA haRel1 hvf; clear hvf
    have hloadS : loadVal (T.mach.mem s) tx (addr.eval (T.mach.getGpr s)) = some v₁ :=
      haddrEv ▸ loadVal_frame hI.2.2.2.1 hload1
    have hvdNs : vd ∉ T.vec.vecScratch :=
      not_vecScratch_of_isAllocVec (hdv vd (List.mem_singleton_self _))
    exact T.vecSpec.vfcvtMem_spec hfn h1 haddrG hvdNs hloadS hwpN hc fun s' h hfr =>
      h.1.elim fun rvs hr => kont s' rvs hr.1 (.cons hr.2 .nil) h.2 hfr

private theorem tup_eq_singleton {t : Ty} {ts : List Ty} (ht : ts = [t]) (rvs : Tup Val ts) :
    ht ▸ ((ht ▸ rvs).1, ()) = rvs := by
  subst ht; rcases rvs with ⟨v, ⟨⟩⟩; rfl

private theorem tupDstGprs_gpr {I : Isa} {t : Ty} {ts : List Ty}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {rd : I.Reg}
    (ht : ts = [t]) (hd : dsts = ht ▸ (.gpr rd, ())) : tupDstGprs dsts = [rd] := by
  subst ht; subst hd; rfl

private theorem lowerOpBodyPost_pick_agree {G : VCtx} {nv : Nat} {st st' : SymState T.toIsa}
    {s' : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty} {code : OpCode sig ts}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {clob : FlagMask} {isVec isZ z32 : Bool} {fl : Option FlagFact} {ex : Option T.Cond}
    {scr : List (T.Reg × BitVec 64)} {sa : Option (ScrAddr T.Reg)}
    (hst' : st' = lowerOpBodyPost T.toIsa nv st code args dsts clob isVec isZ z32 fl ex scr sa)
    (hA' : Agree T G (nv + ts.length)
      (let killed := killRegs T.toIsa (tupDstGprs dsts ++ T.frame.scratch)
          (if isVec then tupDstVecs dsts ++ T.vec.vecScratch else []) clob st.regs
       let zExt := killZeroExt (tupDstGprs dsts ++ T.frame.scratch) st.zeroExt32
       let (regsBase, vw1, zExt1) :=
         match (generalizing := false) ts, dsts with
         | [t0], (.gpr rd, ()) =>
           if isZ || z32 then
             ((SymArg.var nv, RegLoc.gprZ rd) :: killed, st.vecWidths,
               if z32 && tyEq t0 (.bits 32) then rd :: zExt else zExt)
           else
             ((bindDsts T.toIsa dsts nv (killed, st.vecWidths)).1,
               (bindDsts T.toIsa dsts nv (killed, st.vecWidths)).2, zExt)
         | _, _ =>
           ((bindDsts T.toIsa dsts nv (killed, st.vecWidths)).1,
             (bindDsts T.toIsa dsts nv (killed, st.vecWidths)).2, zExt)
       { st with
         regs := match (generalizing := false) ts, ex with
           | [.bool], some cc => (SymArg.var nv, RegLoc.flag cc) :: regsBase
           | _, _ => regsBase
         defs := match recordDefC T.toIsa.gpr.addrCse st.defs code args with
           | some df => st.defs.insert nv df | none => st.defs
         vecWidths := vw1, zeroExt32 := zExt1, flags := fl, scrConsts := scr,
         scrAddr := killScrAddr (tupDstGprs dsts) sa }) s' σ) :
    Agree T G (nv + ts.length) st' s' σ := by
  rw [hst']; dsimp only [lowerOpBodyPost]
  have hcong : ∀ {a b : List (SymArg × RegLoc T.Reg T.VReg T.Cond) × Trie SlotWidth × List T.Reg}
      {f1 f2 : List (SymArg × RegLoc T.Reg T.VReg T.Cond) →
        List (SymArg × RegLoc T.Reg T.VReg T.Cond)} {d1 d2 : Trie DefFact},
      Agree T G (nv + ts.length)
        { st with regs := f1 a.1, defs := d1, vecWidths := a.2.1, zeroExt32 := a.2.2,
                  flags := fl, scrConsts := scr, scrAddr := killScrAddr (tupDstGprs dsts) sa }
        s' σ →
      a = b → (∀ x, f1 x = f2 x) → d1 = d2 →
      Agree T G (nv + ts.length)
        { st with regs := f2 b.1, defs := d2, vecWidths := b.2.1, zeroExt32 := b.2.2,
                  flags := fl, scrConsts := scr, scrAddr := killScrAddr (tupDstGprs dsts) sa }
        s' σ := by
    rintro _ _ _ _ _ _ h rfl hf rfl; rw [← hf]; exact h
  refine hcong (f1 := fun regsBase => match (generalizing := false) ts, ex with
      | [.bool], some cc => (SymArg.var nv, RegLoc.flag cc) :: regsBase | _, _ => regsBase)
    (f2 := extraBoolRegs nv ts ex) hA' ?_ ?_ ?_
  · clear hA' hst' hcong; dsimp only [lowerOpBodyRvw]
    rcases ts with _ | ⟨t0, _ | _⟩ <;> try rfl
    rcases dsts with ⟨d0, ⟨⟩⟩; cases d0 <;> rfl
  · clear hA' hst' hcong; intro _; dsimp only [extraBoolRegs]
    rcases ts with _ | ⟨t0, _ | _⟩ <;> cases ex <;> first | rfl | (cases t0 <;> rfl)
  · clear hA' hst' hcong; cases recordDefC T.gpr.addrCse st.defs code args <;> rfl

private theorem lowerOpBody_finZ32_ex {zl : Bool} {G : VCtx} {nv k : Nat} {m : Mem 64}
    {st st' : SymState T.toIsa} {s s' : T.mach.MData} {σ : List (BitVec 64)}
    {c : List T.Directive} {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {clob : FlagMask} {isZ z32 : Bool} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)} {rvs : Tup Val ts}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hMgrow : ∀ rvs : Tup Val ts,
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st.memDefs)
    (hdg : ∀ r ∈ tupDstGprs dsts, isAllocGpr T.toIsa hints.saved r = true) (hz : z32 = true)
    (hst' : st' = lowerOpBodyPost T.toIsa nv st code args dsts clob false isZ z32
      (killFlags T.toIsa clob st.flags) none scrOut saOut)
    (kont : OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P)
    (hP : P rvs ∧ ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
      0 < ts.length ∧ DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df)
    (hzu : ∃ (ht : ts = [.bits 32]) (rd : T.Reg),
      dsts = ht ▸ (.gpr rd, ()) ∧ T.mach.getGpr s' rd = (ht ▸ rvs).1.setWidth 64)
    (hm : T.mach.mem s' = T.mach.mem s) (hscr : ScrOk T.mach T.frame.scratch scrOut s')
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
      (killScrAddr (tupDstGprs dsts) saOut) s')
    (hfr : T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob) :
    T.mach.Run host (k + c.length) s' post := by
  obtain ⟨ht32, rd', hdr', hrd_eq⟩ := hzu; have hrv := tup_eq_singleton ht32 rvs
  rw [tupDstGprs_gpr ht32 hdr'] at hsa hfr
  have hfk : FlagFactOk T (Tup.zip (ht32 ▸ ((ht32 ▸ rvs).1, ())) (Tup.levels ts nv) ++ G) s'
      (killFlags T.toIsa clob st.flags) ∧
      FlagFactScope (nv + ts.length) (killFlags T.toIsa clob st.flags) := by
    rw [hrv]
    exact ⟨(hA.flags_ok.kill hfr).tr (fun _ hp => List.mem_append_right _ hp)
      (fun p hp => (zip_levels_mem hp).imp id (·.1)) hA.flags_lt.kill,
      hA.flags_lt.kill.mono (Nat.le_add_right _ _)⟩
  exact lowerOpBody_finZ32 hA hI hMgrow hdg (hz ▸ hst') kont ht32 hdr' s' (ht32 ▸ rvs).1
    (hrv.symm ▸ hP.1) (hrv.symm ▸ hP.2) hrd_eq hfk.1 hfk.2 hm hscr hsa hfr

private theorem lowerOpBody_ok {zl : Bool}
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv ip : Nat}
    {st st' : SymState T.toIsa} {c : List T.Directive} {k : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {ts : List Ty} {op₁ : Op Val ts} {op : Op VNat ts}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    (hop : OpRel G op₁ op) (hdg : ∀ r ∈ tupDstGprs dsts, isAllocGpr T.toIsa hints.saved r = true)
    (hdv : ∀ v ∈ tupDstVecs dsts, isAllocVec T.toIsa v = true) (hdo : DstsOk T.toIsa dsts)
    (hl : lowerOpBody T.toIsa hints nv ip st op dsts = some (c, st'))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl) {P : Tup Val ts → Prop} (hwp : op₁.wp P)
    (kont : OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P) :
    T.mach.Run host k s post := by
  cases hop with
  | mk code hargs =>
  rename_i sig args₁ args; have hMgrow : ∀ rvs : Tup Val ts,
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st.memDefs := fun rvs =>
    hM.grow (Nat.le_add_right _ _)
      (fun p hp => (zip_levels_mem hp).imp id (·.1))
      (fun _ h => List.mem_append_right _ h)
  have hdg' : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch :=
    fun r hr => not_scratch_of_isAllocGpr hsv (hdg r hr)
  have hwp' : code.wp (vals args₁) (fun rvs => P rvs ∧
      ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
        0 < ts.length ∧ DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df) := by
    cases hd : recordDefC T.toIsa.gpr.addrCse st.defs code args with
    | none => exact OpCode.wp_mono code _ (fun _ hp => ⟨hp, fun _ h => by cases h⟩) hwp
    | some df =>
      exact OpCode.wp_mono code _ (fun r hp => ⟨hp.1, fun _ he => by cases he; exact hp.2⟩)
        (wp_recordDefC hA.defs hargs hA.ctx_lt hwp hd)
  have hGtop : ∀ {rvs : Tup Val ts} t v x,
      ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) ++ G : VCtx) → nv ≤ x →
      ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) : VCtx) := fun {rvs} t v x hm hx =>
    (List.mem_append.mp hm).elim id fun hm => absurd hx (Nat.not_le_of_lt (hA.ctx_lt _ hm))
  refine lowerOpBody_split hl
    (fun rd isZ addZ32 hel hc0 hst0 => by
      subst hc0; subst hst0
      rcases ts with _ | ⟨t0, _ | _⟩ <;>
        exact elideRegOp?_ok (code := code) hA hM hI hargs hwp hel
          fun rvs hP hA' hM' hI' => kont rvs s hP hA' hM' hI')
    (fun clob rl0 rl1 z32? hcz hst0 =>
      tryCarryOpZ?_ok hsv (OpRel.mk code hargs) hdg hcz hst0 hc hA hM hI hwp kont)
    fun res hpick hc1 hst0 => ?_
  cases hsf : subGprZFact? T.toIsa st (hints.variant.getD ip .default) code args dsts with
  | some mc =>
    exact lowerOpBody_subZext_ok hsv (OpRel.mk code hargs) hdg hsf hpick hc1 hst0 hc hA hM hI
      hwp kont
  | none =>
  dsimp only [mainPost] at hst0; rw [hsf] at hst0
  obtain ⟨op₁N, hopN, hwpN_fn⟩ := normCmpOp_ok (T := T) hargs dsts; have hwpN := hwpN_fn _ hwp'
  generalize hOpN : normCmpOp (I := T.toIsa) { code := code, args := args } dsts = opN
  rw [hOpN] at hopN; cases hopN with
  | mk codeN hargsN =>
  rename_i sigN args₁N argsN; have hflTr : ∀ rvs {s'} {fl : Option FlagFact},
      FlagFactOk T G s' fl → FlagFactScope nv fl →
      FlagFactOk T (Tup.zip rvs (Tup.levels ts nv) ++ G) s' fl ∧
      FlagFactScope (nv + ts.length) fl := fun rvs _ _ hfo hfl =>
    ⟨hfo.tr (fun _ hp => List.mem_append_right _ hp)
      (fun p hp => (zip_levels_mem hp).imp id (·.1)) hfl, hfl.mono (Nat.le_add_right _ _)⟩
  have hflKill : ∀ rvs {s' gC vC clob},
      T.mach.Frame T.gpr.condReads s s' gC vC clob →
      FlagFactOk T (Tup.zip rvs (Tup.levels ts nv) ++ G) s' (killFlags T.toIsa clob st.flags) ∧
      FlagFactScope (nv + ts.length) (killFlags T.toIsa clob st.flags) := fun rvs {_ _ _ _} hfr =>
    hflTr rvs (hA.flags_ok.kill hfr) hA.flags_lt.kill
  have finNoZ : ∀ {clob z32}, z32 = false →
      st' = lowerOpBodyPost T.toIsa nv st code args dsts clob false z32 z32
        (killFlags T.toIsa clob st.flags) none [] none →
      ∀ s', (∃ rvs, (P rvs ∧ ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
          0 < ts.length ∧ DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df) ∧
          TRel (T.mach.PDstHolds s') dsts rvs) →
        T.mach.mem s' = T.mach.mem s →
        T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
        T.mach.Run host (k + c.length) s' post := fun hz hst' s' hres hm hfr =>
    hres.elim fun rvs hr =>
      lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
        ⟨rvs, hr.1, hr.2, (fun h => by cases hz.symm.trans h), (fun _ h => by cases h),
          (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm (scrOk_nil _ _ _) scrAddrOk_none hfr rfl
  have finFlags : ∀ {clob fl ex isZ scr sa},
      st' = lowerOpBodyPost T.toIsa nv st code args dsts clob false isZ false fl ex scr sa →
      ∀ s',
        ((∃ rvs, (P rvs ∧ ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
            0 < ts.length ∧ DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df) ∧
          TRel (T.mach.PDstHolds s') dsts rvs ∧
          (isZ = true → ∀ {t0} {ht : ts = [t0]} {rd},
            @Eq (Tup (PDst T.Reg T.VReg T.Cond) ts) dsts (ht ▸ (.gpr rd, ())) →
            AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ cc, ex = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
            rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)) ∧
        FlagFactOk T G s' fl ∧ FlagFactScope nv fl ∧ T.mach.mem s' = T.mach.mem s ∧
        ScrOk T.mach T.frame.scratch scr s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr (tupDstGprs dsts) sa) s') →
        T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
        T.mach.Run host (k + c.length) s' post := fun hst' s' hres hfr =>
    hres.1.elim fun rvs hr =>
      lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont rfl s' []
        ⟨rvs, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
          (hflTr rvs hres.2.1 hres.2.2.1).1, (hflTr rvs hres.2.1 hres.2.2.1).2⟩
        hres.2.2.2.1 hres.2.2.2.2.1 hres.2.2.2.2.2 hfr rfl
  have finZ : ∀ {clob isZ z32},
      st' = lowerOpBodyPost T.toIsa nv st code args dsts clob false isZ z32
        (killFlags T.toIsa clob st.flags) none [] none →
      z32 = true → ∀ {rd} (ht : ts = [.bits 32]), dsts = ht ▸ (.gpr rd, ()) →
      ∀ s' (rv : BitVec 32),
        (P (ht ▸ (rv, ())) ∧ ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
          0 < ts.length ∧ DefOk (Tup.zip (ht ▸ (rv, ())) (Tup.levels ts nv) ++ G) nv df) →
        T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
        T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
        T.mach.Run host (k + c.length) s' post := fun hst' hz _ ht hd s' rv hPd hrd hm hfr =>
    lowerOpBody_finZ32 hA hI hMgrow hdg (hz ▸ hst') kont ht hd s' rv hPd.1 hPd.2 hrd
      (hflKill (ht ▸ (rv, ())) hfr).1 (hflKill (ht ▸ (rv, ())) hfr).2 hm (scrOk_nil _ _ _)
      scrAddrOk_none hfr
  refine lowerOpBody_branches_elim hOpN hpick hc1 hst0
    (fun _ _ _ _ _ _ hst' hr => ?_) (fun _ _ _ _ _ _ hst' hfc => ?_)
    (fun _ _ _ hst' hls => ?_) (fun _ _ z32 _ _ hst' hlt' => ?_)
    (fun _ _ _ hst' htl => ?_) (fun _ _ hst' htz => ?_) (fun _ _ hst' hsn => ?_)
    (fun _ z32 _ hst' hsb => ?_) (fun _ hst' hac' => ?_) (fun _ _ hst' hma => ?_)
    (fun _ _ _ hst' hmz' => ?_) (fun _ _ hst' ham => ?_) (fun _ hst' hvf => ?_)
    (fun _ _ _ _ _ _ _ _ hst' hpick' => ?_) (fun _ hst' hrd => ?_) (fun _ hst' hrc => ?_)
    (fun _ hst' hra => ?_) (fun _ _ _ _ _ hst' hsl => ?_)
  · rcases hr with hr1 | hr2
    · exact tryReuseFlagCmp_ok hA hargs hdg' hwp' hr1 hc (finFlags hst')
    · exact tryReuseFlagCmp_ok hA hargsN hdg' hwpN hr2 hc (finFlags hst')
  · exact tryFuseCmp_ok hA hI hM hargsN hdg' hwpN hfc hc (finFlags hst')
  · exact tryLoadSext_ok hA hI hM hargsN hdg' hwpN hls hc fun s' hres hfr =>
      hres.1.elim fun rvs hr =>
        lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont rfl s' []
          ⟨rvs, hr.1, hr.2, (fun h => by cases h), (fun _ h => by cases h),
            (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hres.2.1 hres.2.2.1 hres.2.2.2 hfr rfl
  · refine tryLoadTrunc_ok hA hI hM hargsN hdg' hwpN hlt' hc fun s' hres hfr => ?_
    rcases hres with ⟨⟨rvs, hP, hdh, hiz, hzu⟩, hm, hscr, hsa⟩
    cases hz : z32 with
    | true => exact lowerOpBody_finZ32_ex hA hI hMgrow hdg hz hst' kont hP (hzu hz) hm hscr hsa hfr
    | false =>
      exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
        ⟨rvs, hP, hdh,
          (fun hiz_t {t0} {ht} {rd} hdr => by
            obtain ⟨t0', ht', rd', hdr', hab⟩ := hiz hiz_t
            cases ht; cases ht'; dsimp only at hdr hdr'
            cases hdr.symm.trans hdr'; exact hab),
          (fun _ h => by cases h), (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm hscr hsa hfr rfl
  · exact tryLeaArith_ok hA hI hargsN hdg' hwpN hc htl
      (fun hz s' hres hm hsa hfr => hres.elim fun rvs hr =>
        lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
          ⟨rvs, hr.1, hr.2, (fun h => by cases hz.symm.trans h), (fun _ h => by cases h),
            (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm (scrOk_nil _ _ _) hsa hfr rfl)
      (fun hz {rd} ht hd s' rv hPd hrd_eq hm hsa hfr =>
        lowerOpBody_finZ32 hA hI hMgrow hdg (hz ▸ hst') kont ht hd s' rv hPd.1 hPd.2 hrd_eq
          (hflKill (ht ▸ (rv, ())) hfr).1 (hflKill (ht ▸ (rv, ())) hfr).2 hm
          (scrOk_nil _ _ _) hsa hfr)
  · exact tryMoviZero_ok hargsN hwpN hc htz (fun hz => finNoZ hz hst') (finZ hst')
  · exact trySelectNeg_ok hA hargsN hdg' hwpN hc hsn (fun hz => finNoZ hz hst') (finZ hst')
  · refine trySelectBitMask_ok hA hargsN hdg' hwpN hsb hc fun s' hres hfr => ?_
    rcases hres with ⟨⟨rvs, hP, hdh, hz32⟩, hm, hscr⟩
    cases hz : z32 with
    | false =>
      exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
        ⟨rvs, hP, hdh, (fun h => by cases hz.symm.trans h), (fun _ h => by cases h),
          (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm hscr scrAddrOk_none hfr rfl
    | true =>
      exact lowerOpBody_finZ32_ex hA hI hMgrow hdg hz hst' kont hP (hz32 hz) hm hscr
        scrAddrOk_none hfr
  · exact tryAddCarry_ok hA hargsN hdg' hwpN hac' hc fun s' h hfr => finNoZ rfl hst' s' h.1 h.2 hfr
  · exact tryMulAdd_ok hA hargsN hdg' hwpN hc hma (fun hz => finNoZ hz hst') (finZ hst')
  · exact tryMoveZextOp?_ok hA hargsN hwpN hc hmz'
      (fun hz s' hres hm hfr => hres.elim fun rvs hr =>
        lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
          ⟨rvs, hr.1, hr.2.1, hr.2.2, (fun _ h => by cases h),
            (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm (scrOk_nil _ _ _) scrAddrOk_none hfr rfl)
      (finZ hst')
  · exact tryAluMemVar_ok hA hI hM hargsN hdg' hwpN hc ham (fun hz => finNoZ hz hst') (finZ hst')
  · exact tryFuseVecFma_ok hA hI hM hargsN hdv hwpN hc hvf fun s' rvs hP hdh hmem' hfr =>
      lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont rfl s'
        (tupDstVecs dsts ++ T.vec.vecScratch)
        ⟨rvs, hP, hdh, (fun h => by cases h), (fun _ h => by cases h),
          (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hmem' (scrOk_nil _ _ _) scrAddrOk_none hfr rfl
  · exact lowerOpBody_pickPArgs_ok hsv (hdef := fun _ =>
        match recordDefC T.toIsa.gpr.addrCse st.defs code args with
        | some df => st.defs.insert nv df | none => st.defs)
      (fun rvs hPd _ _ hx => lowerOpBody_defs_ok hA.defs hA.defs_lt hPd.2 hx)
      (fun _ y hy => by
        cases recordDefC T.toIsa.gpr.addrCse st.defs code args with
        | none => rfl | some _ => exact Trie.find?_insert_ne _ _ (Nat.ne_of_lt hy))
      hMgrow hA hI hargsN hwpN hdg hdv hc hpick'
      (lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont)
      fun rvs s' hPd hA' hM' hI' =>
        kont rvs s' hPd.1 (lowerOpBodyPost_pick_agree hst' hA') (by rw [hst']; exact hM') hI'
  · exact tryRematDirect_ok hA hargs hdg' hwp' hc hrd fun s' h hfr => finNoZ rfl hst' s' h.1 h.2 hfr
  · exact tryRematCmpEqImm_ok hA hargsN hdg' hwpN hc hrc fun s' h hfr =>
      finNoZ rfl hst' s' h.1 h.2 hfr
  · exact tryRematAdd64SameDst_ok hA hargsN hdg' hwpN hc hra fun s' h hfr =>
      finNoZ rfl hst' s' h.1 h.2 hfr
  · exact trySlotOp_ok hA hI hargsN hdg' hwpN hc hsl
      (fun hz s' hres hfo hfl hm hfr => hres.elim fun rvs hr =>
        lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
          ⟨rvs, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, (hflTr rvs hfo hfl).1, (hflTr rvs hfo hfl).2⟩
          hm (scrOk_nil _ _ _) scrAddrOk_none hfr rfl)
      (fun hz {rd} ht hd s' rv hres hrd_eq hfo hfl hm hfr =>
        lowerOpBody_finZ32 hA hI hMgrow hdg (hz ▸ hst') kont ht hd s' rv hres.1 hres.2 hrd_eq
          (hflTr (ht ▸ (rv, ())) hfo hfl).1 (hflTr (ht ▸ (rv, ())) hfo hfl).2 hm (scrOk_nil _ _ _)
          scrAddrOk_none hfr)

private theorem lowerOp_tryBody_ok {zl : Bool}
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv ip k : Nat}
    {st st' : SymState T.toIsa} {c : List T.Directive} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {ts : List Ty} {op₁ : Op Val ts} {op : Op VNat ts}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    (hop : OpRel G op₁ op) (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl) (hwp : op₁.wp P)
    (hdg : ∀ r ∈ tupDstGprs dsts, isAllocGpr T.toIsa hints.saved r = true)
    (hdv : ∀ v ∈ tupDstVecs dsts, isAllocVec T.toIsa v = true) (hdo : DstsOk T.toIsa dsts)
    (htry : (lowerOpBody T.toIsa hints nv ip st op dsts <|>
      (findMissingRematArg T.toIsa st op.args).bind fun (x, _, disp, rb) =>
        (rematTempCands T.toIsa hints.saved st dsts ++
          extraRematCands T.toIsa hints nv ts).findSome? fun tmp =>
          (rematAddImm64 T.toIsa rb tmp disp).bind fun cPre =>
            let clob := tmp :: T.frame.scratch
            let stTmp := { st with
              regs := (.var x, .gpr tmp) :: killRegs T.toIsa clob [] FlagMask.none st.regs
              zeroExt32 := killZeroExt clob st.zeroExt32
              scrConsts := []
              scrAddr := none }
            (lowerOpBody T.toIsa hints nv ip stTmp op dsts).map fun (cOp, st2) =>
              (cPre ++ cOp, st2)) = some (c, st'))
    (kont : OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P) :
    T.mach.Run host k s post := by
  rcases orElse_eq_some htry with hbody | hrem
  · exact lowerOpBody_ok hsv hop hdg hdv hdo hbody hc hA hM hI hwp kont
  · obtain ⟨⟨x, base, disp, rb⟩, hmiss, hrem⟩ := Option.bind_eq_some_iff.mp hrem
    obtain ⟨hdef, hrb⟩ := findMissingRematArg_ok hmiss
    obtain ⟨tmp, htmp_mem, hrem⟩ := List.exists_of_findSome?_eq_some hrem
    obtain ⟨cPre, hcPre, hrem⟩ := Option.bind_eq_some_iff.mp hrem
    obtain ⟨⟨cOp, st2⟩, hbody, heq⟩ := Option.map_eq_some_iff.mp hrem
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    have htmp_alloc : isAllocGpr T.toIsa hints.saved tmp = true :=
      (List.mem_append.mp htmp_mem).elim (rematTempCands_isAllocGpr hdg)
        extraRematCands_isAllocGpr
    have hc' := hc.append
    exact rematAddImm64_ok hA hI htmp_alloc hdef hrb hcPre hc'.1 fun s1 hA1 hI1 =>
      lowerOpBody_ok hsv hop hdg hdv hdo hbody hc'.2 hA1 hM hI1 hwp fun rvs s2 hP hA2 hM2 hI2 =>
        by simpa [List.length_append, Nat.add_assoc] using kont rvs s2 hP hA2 hM2 hI2

private theorem lowerOp_elide_push {zl : Bool} {G : VCtx} {nv k : Nat} {st st' : SymState T.toIsa}
    {c : List T.Directive} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {ts : List Ty} {P : Tup Val ts → Prop}
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (kont : OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P)
    (t0 : Ty) (hrs : ts = [t0]) (hnp : ¬IsVecBankTy t0) (rvs : Tup Val ts) (df : DefFact)
    (hc0 : c = []) (hst : st' = { st with defs := st.defs.insert nv df })
    (hP : P rvs) (hdef : DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df) :
    T.mach.Run host k s post := by
  subst hrs; subst hc0; subst hst; rcases rvs with ⟨rv, ⟨⟩⟩; exact kont (rv, ()) s hP
    ((hA.bindNonVec rv hnp).insertDef hdef (Nat.lt_succ_self _)
      fun _ _ _ hsf => Nat.ne_of_lt (hA.subZext_ok _ _ _ hsf).1)
    (hM.grow (Nat.le_add_right _ 1)
      (fun p hp => (List.mem_cons.mp hp).elim
        (fun h => .inr (by cases h; exact Nat.le_refl _)) .inl)
      (fun _ h => List.mem_cons_of_mem _ h)) hI

public theorem lowerOp_ok {zl : Bool} (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp))
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv ip : Nat}
    {st st' : SymState T.toIsa} {c : List T.Directive} {k : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {ts : List Ty} {op₁ : Op Val ts} {op : Op VNat ts}
    {deferFuse : Bool} {mulHiOk : Bool}
    (hop : OpRel G op₁ op) (hl : lowerOp T.toIsa hints nv ip st op deferFuse mulHiOk = some (c,
      st'))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl) {P : Tup Val ts → Prop} (hwp : op₁.wp P)
    (kont : ∀ (rvs : Tup Val ts) s', P rvs →
      Agree T (Tup.zip rvs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s' σ →
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st'.memDefs →
      Inv T hints s₀ ra n Rf m s' σ zl → T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have _hspE := hspE; change OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P at kont
  delta lowerOp at hl
  cases hdf : deferFuse with
  | true =>
    simp only [hdf, ↓reduceIte] at hl
    cases hop with
    | mk code hargs =>
    rcases orElse_eq_some hl with hrb_m | hrd_m
    · obtain ⟨df, hrb, rfl, rfl⟩ := Option.map_eq_some_iff.mp hrb_m
      obtain ⟨hrs, rvs, hP, hdef⟩ := recordBoolDef_ok hA.defs hargs hA.ctx_lt hwp hrb
      exact lowerOp_elide_push hA hM hI kont .bool hrs id rvs df rfl rfl hP hdef
    · obtain ⟨df, hd, rfl, rfl⟩ := Option.map_eq_some_iff.mp hrd_m
      obtain ⟨w, hrs, rvs, hP, hdef⟩ := recordDefC_elide_ok hA.defs hargs hA.ctx_lt hwp hd
      exact lowerOp_elide_push hA hM hI kont (.bits w) hrs id rvs df rfl rfl hP hdef
  | false =>
  simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hl
  cases hel : hints.elide.getD ip false with
  | true =>
    simp only [hel, ↓reduceIte] at hl
    cases hop with
    | mk code hargs =>
    rename_i sig args₁ args; rcases orElse_eq_some hl with hl | hl
    · revert hl
      cases hd : recordDefC T.toIsa.gpr.addrCse st.defs code args with
      | none => exact none_ne_some
      | some df =>
        intro hl; cases hl
        obtain ⟨w, hrs, rvs, hP, hdef⟩ := recordDefC_elide_ok hA.defs hargs hA.ctx_lt hwp hd
        exact lowerOp_elide_push hA hM hI kont (.bits w) hrs id rvs df rfl rfl hP hdef
    · revert hl
      cases hv : recordDefVec T.toIsa code args with
      | none => exact none_ne_some
      | some wc =>
        rcases wc with ⟨w, c512⟩; intro hl; cases hl
        obtain ⟨a, b, hrs, rvs, hw, hP, hdef⟩ := recordDefVec_elide_ok hargs hA.ctx_lt hwp hv
        subst hrs; rcases rvs with ⟨rv, ⟨⟩⟩
        have hA1 := (hA.bindIns rv hw).insertDef hdef (Nat.lt_succ_self _)
          fun _ _ _ hsf => Nat.ne_of_lt (hA.subZext_ok _ _ _ hsf).1
        exact kont (rv, ()) s hP hA1
          (hM.grow (Nat.le_add_right _ 1)
            (fun p hp => (List.mem_cons.mp hp).elim
              (fun h => .inr (by cases h; exact Nat.le_refl _)) .inl)
            (fun _ h => List.mem_cons_of_mem _ h)) hI
  | false =>
  simp only [hel, Bool.false_eq_true, ↓reduceIte] at hl; rcases orElse_eq_some hl with hmul0 | hl
  · obtain ⟨_, hmul⟩ := ite_else_none_eq hmul0
    cases hop with
    | mk code hargs =>
    obtain ⟨⟨c0, cl0, dhi⟩, hm, he⟩ := Option.map_eq_some_iff.mp hmul
    cases he
    exact tryMulHi_ok hsv hA hM hI hargs hwp hm hc kont
  rcases orElse_eq_some hl with hflag | hres
  · obtain ⟨dsts, hdst, htry⟩ := Option.bind_eq_some_iff.mp hflag
    obtain ⟨hdg, hdv, hdo⟩ := flagOnlyCmpDst?_spec hdst
    exact lowerOp_tryBody_ok hsv hop hc hA hM hI hwp hdg hdv hdo htry kont
  · obtain ⟨dsts, hdst, htry⟩ := Option.bind_eq_some_iff.mp hres
    obtain ⟨hdg, hdv, hdo⟩ := resolveDsts_spec hdst
    exact lowerOp_tryBody_ok hsv hop hc hA hM hI hwp hdg hdv hdo htry kont

end Lemmas

end Rega
end LeanQbe.T
