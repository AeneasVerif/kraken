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
    ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr gs none) s := by
  simp [killScrAddr, ScrAddrOk]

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
    cases ex with | none => rfl | some _ => exact absurd rfl (h.resolve_right fun h' => nomatch h')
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
  if (tupDstVecs dsts).isEmpty && (tupArgVecs pas).isEmpty then
    ((lowerOpAddrScr I st vh codeN pas dsts).map fun (c, cl, scr, sa) =>
      let (fl, ex) := cmpOpFlags? I st codeN argsN pas dsts nv cl
      let isZ := zeroExtOpEff I codeN pas dsts
      (c, cl, false, isZ, opProducesZ32 I codeN pas dsts, fl, ex, scr, sa)) <|>
    ((I.vec.vop codeN pas dsts vh).map fun (c, cl) =>
      (c, cl, true, false, false, killFlags I cl st.flags, none, [], none))
  else (I.vec.vop codeN pas dsts vh).map fun (c, cl) =>
    (c, cl, true, false, false, killFlags I cl st.flags, none, [], none)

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
    o.map fun (c, cl) => (c, cl, false, false, false, kf cl, none, [], none)
  let mz (o : Option (List I.Directive × FlagMask × Bool)) :
      Option (List I.Directive × OpPickTail I) :=
    o.map fun (c, cl, z32) => (c, cl, false, z32, z32, kf cl, none, [], none)
  let mF (o : Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg))) :
      Option (List I.Directive × OpPickTail I) :=
    o.map fun (c, cl, fl, ex, isZ, scr, sa) => (c, cl, false, isZ, false, fl, ex, scr, sa)
  mF (tryReuseFlagCmp I st1 op.code op.args dsts <|>
      tryReuseFlagCmp I st1 opN.code opN.args dsts) <|>
  mF (tryFuseCmp I st1 vh opN.code opN.args dsts) <|>
  ((tryLoadSext I st1 vh opN.code opN.args dsts).map fun (c, cl, scr, sa) =>
    (c, cl, false, false, false, kf cl, none, scr, sa)) <|>
  ((tryLoadTrunc I st1 vh opN.code opN.args dsts).map fun (c, cl, isZ, z32, scr, sa) =>
    (c, cl, false, isZ, z32, kf cl, none, scr, sa)) <|>
  ((tryLeaArith I st1 opN.code opN.args dsts).map fun (c, cl, z32, sa) =>
    (c, cl, false, z32, z32, kf cl, none, [], sa)) <|>
  mz (tryMoviZero I h ip st1 opN.code opN.args dsts) <|>
  mz (trySelectNeg I st1 opN.code opN.args dsts) <|>
  ((trySelectBitMask I st1 opN.code opN.args dsts).map fun (c, cl, z32, scr) =>
    (c, cl, false, z32, z32, kf cl, none, scr, none)) <|>
  m0 (tryAddCarry I st1 opN.code opN.args dsts) <|>
  mz (tryMulAdd I st1 opN.code opN.args dsts) <|>
  ((tryMoveZextOp? I st1 opN.code opN.args dsts).map fun (c, cl, isZ, z32) =>
    (c, cl, false, isZ, z32, kf cl, none, [], none)) <|>
  mz (tryAluMemVar I st1 opN.code opN.args dsts) <|>
  ((tryFuseVecFma I st1 vh opN.code opN.args dsts).map fun (c, cl) =>
    (c, cl, true, false, false, kf cl, none, [], none)) <|>
  pickPArgsCode I st1 (tupDstFlags dsts) opN.code 0 opN.args
    (lowerOpBodyPickK I nv st1 vh opN.code opN.args dsts) <|>
  m0 (tryRematDirect I st1 df? dsts) <|>
  m0 (tryRematCmpEqImm I st1 vh opN.code opN.args dsts) <|>
  m0 (tryRematAdd64SameDst I st1 opN.code opN.args dsts) <|>
  ((trySlotOp I h st1 opN.code opN.args dsts).map fun (c, cl, isZ, z32, fl, ex) =>
    (c, cl, false, isZ, z32, fl, ex, [], none))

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
  split at hl
  · rename_i rd isZ addZ32 hel; clear kCarry kMain; cases hl
    refine kElide rd isZ addZ32 hel rfl ?_; clear hel kElide; rcases ts with _ | ⟨_, _ | _⟩ <;> rfl
  · clear kElide; split at hl
    · rename_i c' clob rl0 rl1 z32? hcz; clear kMain; cases hl
      refine kCarry clob rl0 rl1 z32? hcz ?_; clear hcz kCarry; congr 1
      · cases recordDefC I.gpr.addrCse st.defs op.code op.args <;> rfl
      · cases z32? <;> rfl
      · cases subGprZFact? I st (h.variant.getD ip .default) op.code op.args dsts <;> rfl
    · clear kCarry
      obtain ⟨res, hpick, hmap⟩ := Option.map_eq_some_iff.mp hl; clear hl
      rcases res with ⟨c0, clob, isVec, isZ, z32, fl, ex, scr, sa⟩
      dsimp only at hmap; cases hmap
      refine kMain (c, clob, isVec, isZ, z32, fl, ex, scr, sa) hpick rfl ?_
      clear hpick kMain; dsimp only [lowerOpBodyPost]; congr 1
      cases subGprZFact? I st (h.variant.getD ip .default) op.code op.args dsts <;> rfl

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

private theorem rega3b_op_isNone {I : Isa} {st : SymState I} {vh : VariantHint}
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    (Nat.beq (opTag code) 3 = false → (subGprZFact? I st vh code args dsts).isNone = true) ∧
    (opTagIn maskCarry (opTag code) = false → (tryCarryOpZ? I st vh code args dsts).isNone = true) ∧
    (opTagIn maskVecMem (opTag code) = false →
      (tryFuseVecFma I st vh code args dsts).isNone = true) := by
  cases code <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first | exact Bool.noConfusion h | rfl
          | (delta subGprZFact?; cases I.gpr.widenZextCmp <;> rfl)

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
  | other _ hne => exact isNone_ne_some ((rega3b_op_isNone _ args dsts).1 hne) hsf
  | sub ty =>
    have hsf0 := hsf; delta subGprZFact? at hsf
    obtain ⟨hwiz, hsf1⟩ := ite_not_none_eq hsf; clear hsf
    cases ty <;> try (cases hsf1; done)
    rename_i mw; rcases args with ⟨a0, b0, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a0 <;> try (dsimp only at hsf1; cases hsf1; done)
    cases b0 <;> try (dsimp only at hsf1; cases hsf1; done)
    cases d0 <;> try (dsimp only at hsf1; cases hsf1; done)
    rename_i x ci rd; dsimp only at hsf1
    obtain ⟨hgd, hsf2⟩ := ite_else_none_eq hsf1; clear hsf1
    cases htr : tryGpr I st.regs (.var x) some with
    | none => rw [htr] at hsf2; cases hsf2
    | some rx =>
      rw [htr] at hsf2; dsimp only at hsf2; obtain ⟨hgd2, hmc⟩ := ite_some_eq hsf2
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
      · refine ⟨fun r hr => ?_, fun _ hc => nomatch hc⟩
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

private theorem lowerOpBody_subZext_eq {I : Isa} {hints : I.Hints} {nv ip mw x : Nat}
    {ci : BitVec mw} {rd rx : I.Reg} {st st' : SymState I} {c c0 : List I.Directive}
    {cl0 : FlagMask} {scr0 : List (I.Reg × BitVec 64)} {sa0 : Option (ScrAddr I.Reg)}
    {res : List I.Directive × OpPickTail I}
    (hm816 : mw = 8 ∨ mw = 16)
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
  have hmw_ne32 : Nat.beq mw 32 = false := by rcases hm816 with rfl | rfl <;> decide
  have hreF : tryReuseFlagCmp I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) =
      none := by delta tryReuseFlagCmp; rcases st.flags with _ | ⟨w, l, r, e⟩ <;> rfl
  have hleaF : tryLeaArith I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) = none := by
    rcases hm816 with rfl | rfl <;> rcases hbf : I.gpr.bitfield? with _ | fn <;>
      (delta tryLeaArith tryBitfieldArith; rw [hbf]; rfl)
  have hnone_or : ∀ {α : Type} (y : Option α), (none <|> y) = y := fun _ => rfl
  have hsome_or : ∀ {α : Type} (a : α) (y : Option α), (some a <|> y) = some a := fun _ _ => rfl
  have hcmpF : cmpOpFlags? I st (.sub (.bits mw)) (.var x, .imm ci, ())
      (.gpr rx, .imm ci, ()) (.gpr rd, ()) nv cl0 = (killFlags I cl0 st.flags, none) := by
    change (if Nat.ble mw 64 && !(cl0 == FlagMask.none) then
        match I.gpr.aluZeroOut? mw (.sub (.bits mw)) (.gpr rd) with
        | some eqNe => some (.cmp mw (.var nv) (.immBits mw 0#64) eqNe)
        | none => killFlags I cl0 st.flags
      else killFlags I cl0 st.flags, none) = _
    rw [Option.isNone_iff_eq_none.mp halo]
    cases (Nat.ble mw 64 && !(cl0 == FlagMask.none)) <;> rfl
  let pd : Tup (PDst I.Reg I.VReg I.Cond) [Ty.bits mw] := (.gpr rd, ())
  have hpickEq : pickPArgsCode I st (tupDstFlags pd) (.sub (.bits mw)) 0 (.var x, .imm ci, ())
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
      rw [show ((tupDstVecs pd).isEmpty && (tupArgVecs (ts := [.bits mw, .bits mw])
        (.gpr rx, .imm ci, ())).isEmpty) = true from rfl,
        show ∀ {α : Type} (a b : α), (if (true = true) then a else b) = a from fun _ _ => rfl, hlo]
      dsimp only [Option.map]; rw [hsome_or, hcmpF, hnotz, hopzF]
    dsimp only [pickPArgsCode, tryArgPref]; simp only [show (0 + 1) = 1 from rfl, hpref]
    rw [tryGpr_some_eq htg (by rw [hbf, hFeq, hsome_or]; rfl), hbf, hFeq, hsome_or]
  have htmzF : tryMoviZero I hints ip st (.sub (.bits mw)) (.var x, .imm ci, ())
      (.gpr rd, ()) = none := by
    delta tryMoviZero
    cases !flagsDeadAt I hints (some ip) st <;>
      first | rfl | rcases I.gpr.moviDeadFlags? with _ | fn <;> rfl
  have htsnF : trySelectNeg I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) = none := by
    delta trySelectNeg trySelectExt
    rcases I.gpr.selectNeg? with _ | fn <;> rcases I.gpr.selectExt? with _ | fn2 <;> rfl
  have htsbmF : trySelectBitMask I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) =
      none := by
    have hsbfx : trySelectBitMaskSbfx I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) =
        none := by delta trySelectBitMaskSbfx; rcases I.gpr.bitfield? with _ | fn <;> rfl
    delta trySelectBitMask; rw [hsbfx, hnone_or]
    cases I.gpr.moviDeadFlags?.isNone <;>
      first | rfl | rcases I.gpr.opScr? with _ | fn <;> rfl
  have htacF : tryAddCarry I st (.sub (.bits mw)) (.var x, .imm ci, ()) (.gpr rd, ()) = none := by
    rcases hm816 with rfl | rfl <;> (delta tryAddCarry; cases I.gpr.moviDeadFlags?.isNone <;> rfl)
  have h14 := hpick.symm.trans (by
    delta lowerOpBodyPick
    exact orElse18_at14 (h14 := hpickEq)
      (by rw [show normCmpOp (I := I) ⟨.sub (.bits mw), (.var x, .imm ci, ())⟩ (.gpr rd, ()) =
        ⟨.sub (.bits mw), (.var x, .imm ci, ())⟩ from rfl, hreF]; rfl) rfl rfl rfl
      (congrArg (Option.map _) hleaF) (congrArg (Option.map _) htmzF)
      (congrArg (Option.map _) htsnF) (congrArg (Option.map _) htsbmF)
      (congrArg (Option.map _) htacF) (by rcases hm816 with rfl | rfl <;> rfl)
      rfl (by rcases hm816 with rfl | rfl <;> rfl) rfl)
  cases h14; subst hc1; refine ⟨rfl, ?_⟩
  rw [hst']; dsimp only [mainPost, lowerOpBodyPost, lowerOpBodyRvw, extraBoolRegs]; rw [hsf0]
  have hdfEq : recordDefC I.gpr.addrCse st.defs (.sub (.bits mw)) (.var x, .imm ci, ()) =
      some (.binVarImm mw .sub x (ci.setWidth 64)) := by
    rcases hm816 with rfl | rfl <;> (delta recordDefC; cases I.gpr.addrCse <;> rfl)
  dsimp only [optInsert]; rw [hdfEq]
  dsimp only [tupDstGprs, tupFlatMap, PDst.gprs, tupDstVecs, PDst.vecs, bindDsts]
  simp only [List.append_nil, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl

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
  revert args₁ hargs hdg hpick hst' P hwp kont
  refine subGprZFact?_elim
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
  rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
  rcases hargs with _ | ⟨ha₁, _ | ⟨hb₁, _⟩⟩
  cases ha₁ with | var hmx => cases hb₁ with | imm =>
  rename_i vx
  have hgx : GprHolds (T.mach.getGpr s rx) (.bits mw) vx := hgx_sym _ _ hmx
  have hrxZ : (T.mach.getGpr s rx).setWidth 32 = vx.setWidth 32 := by
    rw [((holdsVarGprZ_ok hA hhz).2 (.bits mw) vx hmx).2,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  have hupF : usePlainOp T.toIsa (.sub (.bits mw)) (.gpr rx, .imm ci, ()) (.gpr rd, ()) =
      false := by
    delta usePlainOp; dsimp only; rw [Option.isNone_iff_eq_none.mp halo]
    dsimp only [Option.isSome]; simp only [Bool.and_false]
  obtain ⟨rfl, rfl⟩ := lowerOpBody_subZext_eq hm816 hpref htg halo hlo hnotz hsf0 hpick hc1 hst'
  clear hsf0 hpref htg hhz halo hloSome hnotz hpick hc1 hst'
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
  have finish : ∀ s', (T.mach.getGpr s' rd).setWidth 32 =
      (T.mach.getGpr s rx).setWidth 32 - ci.setWidth 32 →
      T.mach.mem s' = T.mach.mem s → ScrOk T.mach T.frame.scratch scr0 s' →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] sa0) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] cl0 →
      T.mach.Run host (k + c.length) s' post := fun s' hrd32 hm hscr hsa hfr =>
    kont (vx - ci, ()) s' hwpP
      (lowerOpBody_subZext_agree hA hm816 hdefOk (hrd32.trans (by rw [hrxZ])) hscr hsa hfr)
      hMgrow (hI.keep hm (keep_of_frame (gs := [rd]) hfr.1 fun r hr =>
        (List.mem_singleton.mp hr) ▸ hrda))
  delta lowerOpAddrScr at hlo; dsimp only at hlo
  rw [hupF] at hlo; simp only [Bool.false_eq_true, ↓reduceIte] at hlo
  cases hfnA : T.gpr.opAddrScr? with
  | some fnA =>
    rw [hfnA] at hlo; dsimp only at hlo
    exact T.gprSpecExt.opAddrScr_sub_zext32 hwiz hfnA hm816 hci4 hrx_ns hrd_ns hlo
      hA.scrConsts_ok hA.scrAddr_ok hgx hc fun s' hres hfr =>
      finish s' hres.1 hres.2.1 hres.2.2.1 hres.2.2.2 hfr
  | none =>
    rw [hfnA] at hlo; dsimp only at hlo
    cases hfn : T.gpr.opScr? with
    | some fn =>
      rw [hfn] at hlo; dsimp only at hlo
      obtain ⟨⟨c', cl', s'⟩, hl', heq⟩ := Option.map_eq_some_iff.mp hlo
      clear hlo; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      exact T.gprSpecExt.opScr_sub_zext32 hwiz hfn hm816 hci4 hrx_ns hrd_ns hl'
        hA.scrConsts_ok hgx hc fun s' h hfr => finish s' h.1 h.2.1 h.2.2 scrAddrOk_none hfr
    | none =>
      rw [hfn] at hlo; dsimp only at hlo
      obtain ⟨⟨c', cl'⟩, hop0, heq⟩ := Option.map_eq_some_iff.mp hlo
      clear hlo; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      exact T.gprSpecExt.op_sub_zext32 hwiz hm816 hci4 hrx_ns hrd_ns hop0 hgx hc
        fun s' h hfr => finish s' h.1 h.2 (scrOk_nil _ _ _) scrAddrOk_none hfr

private theorem bindDsts_mem {I : Isa} :
    ∀ {ts : List Ty} (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) (nv : Nat)
      (regs : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (vw : Trie SlotWidth)
      (p : SymArg × RegLoc I.Reg I.VReg I.Cond),
    p ∈ (bindDsts I dsts nv (regs, vw)).1 → p ∈ regs ∨ ∃ z, nv ≤ z ∧ p.1 = .var z
  | [], _, _, _, _, _, hp => Or.inl hp
  | _ :: _, (d, ds), nv, regs, vw, p, hp => by
    have step : ∀ (rl : RegLoc I.Reg I.VReg I.Cond) (vw' : Trie SlotWidth),
        p ∈ (bindDsts I ds (nv + 1) ((.var nv, rl) :: regs, vw')).1 →
        p ∈ regs ∨ ∃ z, nv ≤ z ∧ p.1 = .var z := fun rl vw' h => by
      rcases bindDsts_mem ds (nv + 1) ((.var nv, rl) :: regs) vw' p h with hc | ⟨z, hz, hp1⟩
      · rcases List.mem_cons.mp hc with rfl | hr
        · exact Or.inr ⟨nv, Nat.le_refl _, rfl⟩
        · exact Or.inl hr
      · exact Or.inr ⟨z, Nat.le_of_succ_le hz, hp1⟩
    cases d <;> exact step _ _ hp

private theorem lowerOpBody_fin_agree {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
    {s s' : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty} {code : OpCode sig ts}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {rvs : Tup Val ts}
    {clob : FlagMask} {isVec isZ : Bool} {flagsPost : Option FlagFact}
    {extraBool? : Option T.Cond} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hdo : DstsOk T.toIsa dsts)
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
  let G' : VCtx := Tup.zip rvs (Tup.levels ts nv) ++ G
  have hK := hA.kill hfr
  let killed := killRegs T.toIsa (tupDstGprs dsts ++ T.frame.scratch)
    (if isVec then tupDstVecs dsts ++ T.vec.vecScratch else []) clob st.regs
  let zExt := killZeroExt (tupDstGprs dsts ++ T.frame.scratch) st.zeroExt32
  let rvw := lowerOpBodyRvw T.toIsa nv st dsts clob isVec isZ false
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bindDsts_ok dsts rvs nv killed st.vecWidths hdh hdo hGtop
  have hnone : ∀ x, nv ≤ x → st.vecWidths.find? x = none := fun x hx =>
    Option.eq_none_iff_forall_ne_some.mpr fun w h => absurd (hA.vw_lt _ _ h) (Nat.not_lt.mpr hx)
  have hA1 := hK.extend (G' := G') (nv' := nv + ts.length) (Nat.le_add_right _ _)
    (fun p hp => (zip_levels_mem hp).imp id (·.1))
    (fun p hp => (zip_levels_mem hp).elim (fun h => Nat.lt_of_lt_of_le (hA.ctx_lt p h)
      (Nat.le_add_right _ _)) (·.2))
    (fun p hp => List.mem_append_right _ hp)
    (ctx_uniq_zip hA.ctx_lt hA.ctx_uniq ts rvs nv (Nat.le_refl _)) hb2
    (fun x w hx hle => (hb3 x w hx hle).resolve_left (by simp [hnone x hle]))
    (fun p hp hle hn => hb4 p.1 p.2.1 p.2.2 hp hle hn)
  have hr1 := fun p hp => (hb1 p hp).elim (fun hp => ⟨hA1.regs p hp, hA1.regs_lt p hp⟩) id
  have hd1 : ∀ x d, Trie.find? (match recordDefC T.toIsa.gpr.addrCse st.defs code args with
      | some df => st.defs.insert nv df | none => st.defs) x = some d →
      DefOk G' x d ∧ x < nv + ts.length := by
    intro x d hx
    cases hrec : recordDefC T.toIsa.gpr.addrCse st.defs code args with
    | none => rw [hrec] at hx; exact ⟨hA1.defs x d hx, hA1.defs_lt x d hx⟩
    | some df =>
      rw [hrec] at hx; dsimp only at hx
      by_cases hxn : x = nv
      · subst hxn; rw [Trie.find?_insert_self] at hx; cases hx
        exact ⟨(hdef _ hrec).2, Nat.lt_add_of_pos_right (hdef _ hrec).1⟩
      · rw [Trie.find?_insert_ne _ _ hxn] at hx; exact ⟨hA1.defs x d hx, hA1.defs_lt x d hx⟩
  have hsubBind : ∀ p ∈ (bindDsts T.toIsa dsts nv (killed, st.vecWidths)).1,
      p ∈ killed ∨ symArgScopeOk nv p.1 = false := fun p hp =>
    (bindDsts_mem dsts nv killed st.vecWidths p hp).imp id fun ⟨z, hz, hp1⟩ =>
      Bool.eq_false_iff.mpr fun h => by
        rw [hp1] at h; exact Nat.not_lt.mpr hz (Nat.blt_eq.mp h)
  have hregsBase :
      (∀ p ∈ rvw.1, RegLocOk T.mach G' s' p.1 p.2 ∧ symArgScopeOk (nv + ts.length)
        p.1 = true) ∧
      rvw.2.1 = (bindDsts T.toIsa dsts nv (killed, st.vecWidths)).2 ∧
      (∀ r ∈ rvw.2.2, T.mach.getGpr s' r = ((T.mach.getGpr s' r).setWidth 32).setWidth 64) ∧
      (∀ p ∈ rvw.1, p ∈ killed ∨ symArgScopeOk nv p.1 = false) := by
    clear hdo hdef hex hflOk hflLt hscr hsa hK hb1 hb2 hb3 hb4 hnone hd1
    have hzk0 : ∀ r ∈ zExt, T.mach.getGpr s' r = ((T.mach.getGpr s' r).setWidth 32).setWidth 64 :=
      fun r hr => zeroExt32_frame hA hfr r hr
    rcases ts with _ | ⟨t0, _ | _⟩ <;> try exact ⟨hr1, rfl, hzk0, hsubBind⟩
    rcases dsts with ⟨d0, ⟨⟩⟩
    cases d0 with
    | flag _ | vec _ => exact ⟨hr1, rfl, hzk0, hsubBind⟩
    | gpr rd =>
      cases hiz_b : isZ
      · dsimp only [rvw, lowerOpBodyRvw]; rw [hiz_b]; exact ⟨hr1, rfl, hzk0, hsubBind⟩
      · dsimp only [rvw, lowerOpBodyRvw]; rw [hiz_b]
        simp only [Bool.true_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun p hp => ?_, rfl, hzk0, fun p hp => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · rcases rvs with ⟨rv, ⟨⟩⟩
            refine ⟨⟨fun t' v' hm' => ?_, fun t' v' hm' => ?_⟩,
              Nat.blt_eq.mpr (Nat.lt_succ_self nv)⟩
            · cases List.mem_singleton.mp (hGtop t' v' nv hm' (Nat.le_refl _))
              cases hdh with | cons hd0 _ => exact hd0
            · cases List.mem_singleton.mp (hGtop t' v' nv hm' (Nat.le_refl _))
              exact hiz hiz_b (ht := rfl) rfl
          · exact ⟨hA1.regs p hp', hA1.regs_lt p hp'⟩
        · rcases List.mem_cons.mp hp with rfl | hpK
          · exact Or.inr (Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl nv (Nat.blt_eq.mp h))
          · exact Or.inl hpK
  have hregFinal :
      (∀ p ∈ extraBoolRegs nv ts extraBool? rvw.1,
        RegLocOk T.mach G' s' p.1 p.2 ∧ symArgScopeOk (nv + ts.length) p.1 = true) ∧
      (∀ p ∈ extraBoolRegs nv ts extraBool? rvw.1, p ∈ killed ∨ symArgScopeOk nv p.1 = false) := by
    clear hA hdo hdef hdh hiz hflOk hflLt hscr hsa hfr hK hb1 hb2 hb3 hb4 hnone hA1 hr1 hd1 hsubBind
    cases hex_eq : extraBool? with
    | none => rw [extraBoolRegs_other (Or.inr rfl)]; exact ⟨hregsBase.1, hregsBase.2.2.2⟩
    | some cc =>
      by_cases hts : ts = [.bool]
      · subst hts; obtain ⟨_, b, rfl, heval⟩ := hex cc hex_eq
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · refine ⟨fun t' v' hm' => ?_, Nat.blt_eq.mpr (Nat.lt_succ_self nv)⟩
            cases List.mem_singleton.mp (hGtop t' v' nv hm' (Nat.le_refl _)); exact heval.symm
          · exact hregsBase.1 p hp'
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inr (Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl nv (Nat.blt_eq.mp h))
          · exact hregsBase.2.2.2 p hp'
      · rw [extraBoolRegs_other (Or.inl hts)]; exact ⟨hregsBase.1, hregsBase.2.2.2⟩
  have hsubOk : SubZextOk T G' (nv + ts.length)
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
    fun x d hx => (hd1 x d hx).1, by rw [hregsBase.2.1]; exact hA1.vw,
    fun p hp => (hregFinal.1 p hp).2, hA1.slots_lt, fun x d hx => (hd1 x d hx).2,
    by rw [hregsBase.2.1]; exact hA1.vw_lt, by rw [hregsBase.2.1]; exact hA1.vt,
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
  subst hst'
  exact kont rvs s' hP
    (lowerOpBody_fin_agree hA hdo hGtop hdef hdh hiz hex hflOk hflLt hscr hsa hfr)
    (hMgrow rvs) (hI.keep hm (keep_of_frame hfr.1 hdg))

private theorem map_post_c {I : Isa} {α β : Type} {Q : Prop} {c : List I.Directive}
    {o : Option (List I.Directive × α)} {f : List I.Directive × α → List I.Directive × β}
    {res : List I.Directive × β} {P : β → Prop}
    (hm : o.map f = some res) (h1 : res.1 = c) (hp : P res.2)
    (hf1 : ∀ p, (f p).1 = p.1)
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
      · simp [IsVecBankTy]
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [IsVecBankTy]
      · exact absurd (hA.ctx_lt p hp) (Nat.not_lt.mpr hle))
  have hu0 : ∀ t' v', ⟨t', v', nv⟩ ∈ G' → (⟨t', v'⟩ : Sigma Val) = ⟨.bits n0, rv0⟩ := by
    intro t' v' hm'
    rcases List.mem_cons.mp hm' with h1 | hm'
    · cases h1; rfl
    rcases List.mem_cons.mp hm' with h2 | hmG
    · exfalso; exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg (·.2.2) h2)
    · exact absurd (hA.ctx_lt _ hmG) (Nat.lt_irrefl _)
  have hu1 : ∀ t' v', ⟨t', v', nv + 1⟩ ∈ G' → (⟨t', v'⟩ : Sigma Val) = ⟨.bool, rv1⟩ := by
    intro t' v' hm'
    rcases List.mem_cons.mp hm' with h1 | hm'
    · exfalso; exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg (·.2.2) h1).symm
    rcases List.mem_cons.mp hm' with h2 | hmG
    · cases h2; rfl
    · exact absurd (hA.ctx_lt _ hmG) (Nat.not_lt.mpr (Nat.le_succ _))
  have hdh0 : if allZ then T.mach.PDstHoldsZ s' (.bits n0) (.gpr rd) rv0
              else T.mach.PDstHolds s' (.bits n0) (.gpr rd) rv0 := by
    cases allZ <;> (cases hdh with | cons h0 _ => exact h0)
  have hdh1 : if allZ then T.mach.PDstHoldsZ s' .bool d1 rv1
              else T.mach.PDstHolds s' .bool d1 rv1 := by
    cases allZ <;> (cases hdh with | cons _ hrest => cases hrest with | cons h1 _ => exact h1)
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
        obtain rfl : n0 = 32 := Nat.beq_eq.mp hn32
        simp only [haz, ↓reduceIte] at hdh0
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
    {isZ : T.Reg → Bool}
    (hA : Agree T G nv st s σ) (hcin : ArgRel G .bool c₁ cin)
    (hpa : T.mach.PArgHolds s (.bits n0) pa a₁.val)
    (hpb : T.mach.PArgHolds s (.bits n0) pb b₁.val)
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
  · cases hcin with | @var vc _ hmxc =>
    have hcinZ : T.mach.PArgHoldsZ (· == rc) s .bool (.gpr rc) vc := by
      change if (rc == rc) = true then _ else _
      simp only [beq_self_eq_true, ↓reduceIte]; exact (holdsVarGprZ_ok hA hhz).2 .bool vc hmxc
    exact .cons (parg_holdsZ_ne hnpa hpa) (.cons (parg_holdsZ_ne hnpb hpb) (.cons hcinZ .nil))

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
  delta carryOpZGo at hcz
  obtain ⟨opZFn, hfn, hcz0⟩ := Option.bind_eq_some_iff.mp hcz; clear hcz
  obtain ⟨pas, hk0, hpg, _, hph⟩ := pickPArgsCode_ok hA code' hargs hcz0; clear hcz0
  rcases pas with ⟨pa, pb, pcin, ⟨⟩⟩; dsimp only at hk0
  obtain ⟨_, hk⟩ := ite_none_eq hk0; clear hk0
  obtain ⟨rl0', hrl0, hk⟩ := Option.bind_eq_some_iff.mp hk
  cases d0 with
  | vec _ => cases hrl0
  | gpr rd =>
  obtain ⟨rl1', hrl1, hk⟩ := Option.bind_eq_some_iff.mp hk
  obtain ⟨⟨c0, cl0⟩, hopZ0, heq⟩ := Option.map_eq_some_iff.mp hk; clear hk
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl, hz32Eq⟩
  rcases hargs with _ | ⟨_, _ | ⟨_, _ | ⟨hcin, _⟩⟩⟩
  rcases hph with _ | ⟨hpa, _ | ⟨hpb, _ | ⟨hpcin, _⟩⟩⟩
  obtain ⟨isZ, hopZ, hisZ⟩ : ∃ isZ : T.Reg → Bool,
      opZFn isZ code'
        ((pa, pb, pcin, ()) : Tup (PArg T.Reg T.VReg T.Cond) [.bits n0, .bits n0, .bool])
        ((.gpr rd, d1, ()) : Tup (PDst T.Reg T.VReg T.Cond) [.bits n0, .bool])
        (hints.variant.getD ip .default) = some (c0, cl0) ∧
      ((isZ = fun _ => false) ∨
        ∃ xc rc, cin = .var xc ∧ pcin = .gpr rc ∧ isZ = (· == rc) ∧
          holdsVarGprZ T.toIsa st.regs xc rc = true ∧
          pa.gprs.contains rc = false ∧ pb.gprs.contains rc = false) := by
    clear hA hM hI hwp hc kont hdg hdg' hpg hrl0 hrl1 hz32Eq hpa hpb hpcin hcin hfn
    cases cin with
    | imm _ => exact ⟨_, hopZ0, Or.inl rfl⟩
    | var xc =>
      cases pcin with
      | vec _ | flag _ | imm _ => exact ⟨_, hopZ0, Or.inl rfl⟩
      | gpr rc =>
        dsimp only at hopZ0
        cases hcond : (holdsVarGprZ T.toIsa st.regs xc rc &&
            !(pa.gprs.contains rc) && !(pb.gprs.contains rc)) <;>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hopZ0
        · exact ⟨_, hopZ0, Or.inl rfl⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          exact ⟨(· == rc), hopZ0, Or.inr ⟨xc, rc, rfl, rfl, rfl, hcond.1.1, hcond.1.2, hcond.2⟩⟩
  have hphZ := carryOpZGo_holdsZ hA hcin hpa hpb hpcin hisZ
  let allZ := T.gpr.zeroExtOpZ code'
    ((pa, pb, pcin, ()) : Tup (PArg T.Reg T.VReg T.Cond) [.bits n0, .bits n0, .bool])
    ((.gpr rd, d1, ()) : Tup (PDst T.Reg T.VReg T.Cond) [.bits n0, .bool])
  cases haz : allZ
  · refine T.gprSpec.opZ_spec hfn hopZ hpg hdg' hphZ hwp hc fun s' hres hfr => ?_
    rcases hres with ⟨⟨⟨rv0, rv1, ⟨⟩⟩, hP, hdh⟩, hm⟩
    exact carryOpZGo_finish (allZ := allZ) hdg hrl0 hrl1 hz32Eq hA hM hI hP
      (by simp only [haz, Bool.false_eq_true, ↓reduceIte]; exact hdh) hm hfr kont
  · refine T.gprSpec.opZ_zext haz hfn hopZ hpg hdg' hphZ hwp hc fun s' hres hfr => ?_
    rcases hres with ⟨⟨⟨rv0, rv1, ⟨⟩⟩, hP, hdh⟩, hm⟩
    exact carryOpZGo_finish (allZ := allZ) hdg hrl0 hrl1 hz32Eq hA hM hI hP
      (by simp only [haz, ↓reduceIte]; exact hdh) hm hfr kont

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
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    {P : Tup Val ts → Prop} (hwp : op₁.wp P)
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
      rcases dsts' with ⟨d0, d1, ⟨⟩⟩
      exact carryOpZGo_ok hsv ha' hd' hcz' hc hA hM hI hwp'
        fun rvs s' hP hA' hM' hI' => k' rvs s' hP (by cases z32? <;> exact hA') hM' hI'
    cases code using OpCode.cases_carry with
    | other _ hne => exact isNone_ne_some ((rega3b_op_isNone _ _ dsts).2.1 hne) hcz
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
    (s' : T.mach.MData) (rv : BitVec 32)
    (hP : P (ht ▸ (rv, ())))
    (hdef : ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
      0 < ts.length ∧ DefOk (Tup.zip (ht ▸ (rv, ())) (Tup.levels ts nv) ++ G) nv df)
    (hrd_eq : T.mach.getGpr s' rd = rv.setWidth 64)
    (hfo : FlagFactOk T (Tup.zip (ht ▸ (rv, ())) (Tup.levels ts nv) ++ G) s' flagsPost)
    (hfl : FlagFactScope (nv + ts.length) flagsPost)
    (hm : T.mach.mem s' = T.mach.mem s)
    (hscr : ScrOk T.mach T.frame.scratch scrOut s')
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] saOut) s')
    (hfr : T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob) :
    T.mach.Run host (k + c.length) s' post := by
  subst ht; dsimp only at hd; subst hd
  have hrda : isAllocGpr T.toIsa hints.saved rd = true := hdg rd (List.mem_singleton_self _)
  refine lowerOp_z32_finish hA hI (hMgrow (rv, ())) hdef hfo hfl hP hrd_eq hm hfr hrda hscr hsa
    fun rvs s'' hP'' hA'' hM'' hI'' => ?_
  refine kont rvs s'' hP'' ?_ (by rw [hst']; exact hM'') hI''
  rw [hst']
  dsimp only [lowerOpBodyPost, lowerOpBodyRvw, extraBoolRegs]
  rw [Bool.or_true]
  exact hA''

private def VecFmaKont (T : Target) (host : T.mach.Host) (post : T.mach.State → Prop)
    (k : Nat) (s : T.mach.MData) {ts : List Ty} (dsts : Tup (PDst T.Reg T.VReg T.Cond) ts)
    (Q : Tup Val ts → Prop) (c : List T.Directive) (clob : FlagMask) : Prop :=
  ∀ s' (rvs : Tup Val ts), Q rvs → TRel (T.mach.PDstHolds s') dsts rvs →
    T.mach.mem s' = T.mach.mem s →
    T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch)
      (tupDstVecs dsts ++ T.vec.vecScratch) clob →
    T.mach.Run host (k + c.length) s' post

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
  | other _ hne => exact isNone_ne_some ((rega3b_op_isNone _ argsN dsts).2.2 hne) hvf
  | ffma t0 =>
    dsimp only [tryFuseVecFma] at hvf
    rcases argsN with ⟨aN, bN, cN, ⟨⟩⟩; rcases args₁N with ⟨a₁, b₁, c₁, ⟨⟩⟩
    rcases dsts with ⟨d0, ⟨⟩⟩
    cases bN with | imm _ => exact none_ne_some hvf | var xb =>
    cases d0 with | gpr _ | flag _ => exact none_ne_some hvf | vec vd =>
    dsimp only at hvf
    cases hfn : T.toIsa.vec.vffmaMem? with
    | none => rw [hfn] at hvf; exact none_ne_some hvf
    | some fn =>
    cases hm : st.memDefs.find? xb with
    | none => rw [hfn, hm] at hvf; exact none_ne_some hvf
    | some p =>
    rcases p with ⟨tb, addrArg⟩; rw [hfn, hm] at hvf; dsimp only at hvf
    by_cases htb : tb = t0
    · rw [dite_eq_left htb] at hvf; subst htb
      rcases hargsN with _ | ⟨haRel, _ | ⟨hbRel, _ | ⟨hcRel, _⟩⟩⟩
      obtain ⟨pa, h1, hpaG0, hpaV0, hpaH⟩ := tryArg_ok hA haRel hvf; clear hvf
      obtain ⟨pc, h2, hpcG0, hpcV0, hpcH⟩ := tryArg_ok hA hcRel h1; clear h1
      cases hbRel with | var hmem =>
      rename_i v₁
      obtain ⟨addr₁, haRel1, hload1⟩ := (hM xb tb addrArg hm).2 v₁ hmem
      obtain ⟨addrB, h3, haddrG, haddrEv⟩ := tryAddr_ok hA haRel1 h2; clear h2
      have hloadS : loadVal (T.mach.mem s) tb (addrB.eval (T.mach.getGpr s)) = some v₁ := by
        rw [haddrEv]; exact loadVal_frame hI.2.2.2.1 hload1
      have hvdNs : vd ∉ T.vec.vecScratch :=
        not_vecScratch_of_isAllocVec (hdv vd (by simp [tupDstVecs, tupFlatMap, PDst.vecs]))
      have hpaV : ∀ vr ∈ pa.vecs ++ pc.vecs, vr ∉ T.vec.vecScratch := fun vr hvr => by
        rcases List.mem_append.mp hvr with hvr | hvr
        · cases pa <;> simp [PArg.vecs] at hvr; subst hvr; exact hpaV0 _ rfl
        · cases pc <;> simp [PArg.vecs] at hvr; subst hvr; exact hpcV0 _ rfl
      have hpaG : ∀ r ∈ pa.gprs ++ pc.gprs, r ∉ T.frame.scratch := fun r hr =>
        (List.mem_append.mp hr).elim (hpaG0 r) (hpcG0 r)
      exact T.vecSpec.vffmaMem_spec hfn h3 haddrG hpaG hvdNs hpaV hpaH hloadS hpcH hwpN hc
        fun s' h hfr => by
          rcases h with ⟨⟨rvs, hP, hdh⟩, hm'⟩; exact kont s' rvs hP (.cons hdh .nil) hm' hfr
    · rw [dite_eq_right htb] at hvf; exact none_ne_some hvf
  | vfcvt sTy dTy =>
    dsimp only [tryFuseVecFma] at hvf
    rcases argsN with ⟨aN, ⟨⟩⟩; rcases args₁N with ⟨a₁, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases aN with | imm _ => exact none_ne_some hvf | var x =>
    cases d0 with | gpr _ | flag _ => exact none_ne_some hvf | vec vd =>
    dsimp only at hvf
    cases hfn : T.toIsa.vec.vfcvtMem? with
    | none => rw [hfn] at hvf; exact none_ne_some hvf
    | some fn =>
    cases hm : st.memDefs.find? x with
    | none => rw [hfn, hm] at hvf; exact none_ne_some hvf
    | some p =>
    rcases p with ⟨tx, addrArg⟩; rw [hfn, hm] at hvf; dsimp only at hvf
    by_cases htx : tx = sTy
    · rw [dite_eq_left htx] at hvf; subst htx
      rcases hargsN with _ | ⟨haRel, _⟩; cases haRel with | var hmem =>
      rename_i v₁
      obtain ⟨addr₁, haRel1, hload1⟩ := (hM x tx addrArg hm).2 v₁ hmem
      obtain ⟨addr, h1, haddrG, haddrEv⟩ := tryAddr_ok hA haRel1 hvf; clear hvf
      have hloadS : loadVal (T.mach.mem s) tx (addr.eval (T.mach.getGpr s)) = some v₁ := by
        rw [haddrEv]; exact loadVal_frame hI.2.2.2.1 hload1
      have hvdNs : vd ∉ T.vec.vecScratch :=
        not_vecScratch_of_isAllocVec (hdv vd (by simp [tupDstVecs, tupFlatMap, PDst.vecs]))
      exact T.vecSpec.vfcvtMem_spec hfn h1 haddrG hvdNs hloadS hwpN hc fun s' h hfr => by
        rcases h with ⟨⟨rvs, hP, hdh⟩, hm'⟩; exact kont s' rvs hP (.cons hdh .nil) hm' hfr
    · rw [dite_eq_right htx] at hvf; exact none_ne_some hvf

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

private theorem lowerOpBody_ok {zl : Bool}
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv ip : Nat}
    {st st' : SymState T.toIsa} {c : List T.Directive} {k : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {ts : List Ty} {op₁ : Op Val ts} {op : Op VNat ts}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    (hop : OpRel G op₁ op) (hdg : ∀ r ∈ tupDstGprs dsts, isAllocGpr T.toIsa hints.saved r = true)
    (hdv : ∀ v ∈ tupDstVecs dsts, isAllocVec T.toIsa v = true)
    (hdo : DstsOk T.toIsa dsts)
    (hl : lowerOpBody T.toIsa hints nv ip st op dsts = some (c, st'))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    {P : Tup Val ts → Prop} (hwp : op₁.wp P)
    (kont : OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P) :
    T.mach.Run host k s post := by
  cases hop with
  | mk code hargs =>
  rename_i sig args₁ args
  have hMgrow : ∀ rvs : Tup Val ts,
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st.memDefs := fun rvs =>
    hM.grow (Nat.le_add_right _ _)
      (fun p hp => (zip_levels_mem hp).imp id (·.1))
      (fun _ h => List.mem_append_right _ h)
  have hdg' : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch :=
    fun r hr => not_scratch_of_isAllocGpr hsv (hdg r hr)
  let G' : Tup Val ts → VCtx := fun rvs => Tup.zip rvs (Tup.levels ts nv) ++ G
  have hwp' : code.wp (vals args₁) (fun rvs => P rvs ∧
      ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
        0 < ts.length ∧ DefOk (G' rvs) nv df) := by
    cases hd : recordDefC T.toIsa.gpr.addrCse st.defs code args with
    | none => exact OpCode.wp_mono code _ (fun r hp => ⟨hp, fun _ h => nomatch h⟩) hwp
    | some df =>
      exact OpCode.wp_mono code _ (fun r hp => ⟨hp.1, fun _ he => by cases he; exact hp.2⟩)
        (wp_recordDefC hA.defs hargs hA.ctx_lt hwp hd)
  have hGtop : ∀ {rvs : Tup Val ts} t v x, ⟨t, v, x⟩ ∈ G' rvs → nv ≤ x →
      ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) : VCtx) := fun {rvs} t v x hm hx => by
    rcases List.mem_append.mp hm with hm | hm
    · exact hm
    · exact absurd hx (Nat.not_le_of_lt (hA.ctx_lt _ hm))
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
  rw [hOpN] at hopN; cases hopN with | mk codeN hargsN =>
  rename_i sigN args₁N argsN
  have hflTr : ∀ rvs {s'} {fl : Option FlagFact},
      FlagFactOk T G s' fl → FlagFactScope nv fl →
      FlagFactOk T (G' rvs) s' fl ∧ FlagFactScope (nv + ts.length) fl := fun rvs _ _ hfo hfl =>
    ⟨hfo.tr (fun _ hp => List.mem_append_right _ hp)
      (fun p hp => (zip_levels_mem hp).imp id (·.1)) hfl, hfl.mono (Nat.le_add_right _ _)⟩
  have hflKill : ∀ rvs {s' gC vC clob},
      T.mach.Frame T.gpr.condReads s s' gC vC clob →
      FlagFactOk T (G' rvs) s' (killFlags T.toIsa clob st.flags) ∧
      FlagFactScope (nv + ts.length) (killFlags T.toIsa clob st.flags) := fun rvs {_ _ _ _} hfr =>
    hflTr rvs (hA.flags_ok.kill hfr) hA.flags_lt.kill
  have finNoZ : ∀ {clob},
      st' = lowerOpBodyPost T.toIsa nv st code args dsts clob false false false
        (killFlags T.toIsa clob st.flags) none [] none →
      ∀ s', (∃ rvs, (P rvs ∧ ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
          0 < ts.length ∧ DefOk (G' rvs) nv df) ∧ TRel (T.mach.PDstHolds s') dsts rvs) →
        T.mach.mem s' = T.mach.mem s →
        T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
        T.mach.Run host (k + c.length) s' post := fun hst' s' hres hm hfr => by
    rcases hres with ⟨rvs, hP, hdh⟩
    exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont rfl s' []
      ⟨rvs, hP, hdh, (fun h => by cases h), (fun _ h => nomatch h),
        (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm (scrOk_nil _ _ _) scrAddrOk_none hfr rfl
  have finFlags : ∀ {clob fl ex isZ scr sa},
      st' = lowerOpBodyPost T.toIsa nv st code args dsts clob false isZ false fl ex scr sa →
      ∀ s',
        ((∃ rvs, (P rvs ∧ ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
            0 < ts.length ∧ DefOk (G' rvs) nv df) ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (isZ = true → ∀ {t0} {ht : ts = [t0]} {rd},
            @Eq (Tup (PDst T.Reg T.VReg T.Cond) ts) dsts (ht ▸ (.gpr rd, ())) →
            AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ cc, ex = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
            rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)) ∧
        FlagFactOk T G s' fl ∧ FlagFactScope nv fl ∧ T.mach.mem s' = T.mach.mem s ∧
        ScrOk T.mach T.frame.scratch scr s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr (tupDstGprs dsts) sa) s') →
        T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
        T.mach.Run host (k + c.length) s' post := fun hst' s' hres hfr => by
    rcases hres with ⟨⟨rvs, hP, hdh, hiz, hex⟩, hfo, hfl, hm, hscr, hsa⟩
    exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont rfl s' []
      ⟨rvs, hP, hdh, hiz, hex, (hflTr rvs hfo hfl).1, (hflTr rvs hfo hfl).2⟩ hm hscr hsa hfr rfl
  have finZ : ∀ {clob isZ z32},
      st' = lowerOpBodyPost T.toIsa nv st code args dsts clob false isZ z32
        (killFlags T.toIsa clob st.flags) none [] none →
      z32 = true → ∀ {rd} (ht : ts = [.bits 32]), dsts = ht ▸ (.gpr rd, ()) →
      ∀ s' (rv : BitVec 32),
        (P (ht ▸ (rv, ())) ∧ ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
          0 < ts.length ∧ DefOk (G' (ht ▸ (rv, ()))) nv df) →
        T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
        T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
        T.mach.Run host (k + c.length) s' post := by
    intro clob isZ z32 hst' hz rd ht hd s' rv hPd hrd hm hfr
    exact lowerOpBody_finZ32 hA hI hMgrow hdg (hz ▸ hst') kont ht hd s' rv hPd.1 hPd.2 hrd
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
  · refine tryLoadSext_ok hA hI hM hargsN hdg' hwpN hls hc fun s' hres hfr => ?_
    rcases hres with ⟨⟨rvs, hP, hdh⟩, hm, hscr, hsa⟩
    exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont rfl s' []
      ⟨rvs, hP, hdh, (fun h => by cases h), (fun _ h => nomatch h),
        (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm hscr hsa hfr rfl
  · refine tryLoadTrunc_ok hA hI hM hargsN hdg' hwpN hlt' hc fun s' hres hfr => ?_
    rcases hres with ⟨⟨rvs, hP, hdh, hiz, hzu⟩, hm, hscr, hsa⟩
    cases hz : z32 with
    | true =>
      obtain ⟨ht32, rd', hdr', hrd_eq⟩ := hzu hz
      have hrv := tup_eq_singleton ht32 rvs
      rw [tupDstGprs_gpr ht32 hdr'] at hsa hfr
      have hfk := hflKill rvs hfr; rw [← hrv] at hfk
      exact lowerOpBody_finZ32 hA hI hMgrow hdg (hz ▸ hst') kont ht32 hdr' s' (ht32 ▸ rvs).1
        (hrv.symm ▸ hP.1) (hrv.symm ▸ hP.2) hrd_eq hfk.1 hfk.2 hm hscr hsa hfr
    | false =>
      exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
        ⟨rvs, hP, hdh,
          (fun hiz_t {t0} {ht} {rd} hdr => by
            obtain ⟨t0', ht', rd', hdr', hab⟩ := hiz hiz_t
            cases ht; cases ht'; dsimp only at hdr hdr'
            have hpr : rd' = rd := by cases hdr.symm.trans hdr'; rfl
            subst hpr; exact hab),
          (fun _ h => nomatch h), (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm hscr hsa hfr rfl
  · refine tryLeaArith_ok hA hI hargsN hdg' hwpN hc htl
      (fun hz s' hres hm hsa hfr => by
        rcases hres with ⟨rvs, hP, hdh⟩
        exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
          ⟨rvs, hP, hdh, (fun h => by cases hz.symm.trans h), (fun _ h => nomatch h),
            (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm (scrOk_nil _ _ _) hsa hfr rfl)
      (fun hz {rd} ht hd s' rv hPd hrd_eq hm hsa hfr =>
        lowerOpBody_finZ32 hA hI hMgrow hdg (hz ▸ hst') kont ht hd s' rv hPd.1 hPd.2 hrd_eq
          (hflKill (ht ▸ (rv, ())) hfr).1 (hflKill (ht ▸ (rv, ())) hfr).2 hm
          (scrOk_nil _ _ _) hsa hfr)
  · exact tryMoviZero_ok hargsN hwpN hc htz (fun hz => finNoZ (by subst hz; exact hst')) (finZ hst')
  · exact trySelectNeg_ok hA hargsN hdg' hwpN hc hsn (fun hz => finNoZ (by subst hz; exact hst'))
      (finZ hst')
  · refine trySelectBitMask_ok hA hargsN hdg' hwpN hsb hc fun s' hres hfr => ?_
    rcases hres with ⟨⟨rvs, hP, hdh, hz32⟩, hm, hscr⟩
    cases hz : z32 with
    | false =>
      exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
        ⟨rvs, hP, hdh, (fun h => by cases hz.symm.trans h), (fun _ h => nomatch h),
          (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm hscr scrAddrOk_none hfr rfl
    | true =>
      obtain ⟨ht32, rd, hdr, hrd_eq⟩ := hz32 hz
      have hrv := tup_eq_singleton ht32 rvs
      rw [tupDstGprs_gpr ht32 hdr] at hfr
      have hfk := hflKill rvs hfr; rw [← hrv] at hfk
      exact lowerOpBody_finZ32 hA hI hMgrow hdg (hz ▸ hst') kont ht32 hdr s' (ht32 ▸ rvs).1
        (hrv.symm ▸ hP.1) (hrv.symm ▸ hP.2) hrd_eq hfk.1 hfk.2 hm hscr scrAddrOk_none hfr
  · exact tryAddCarry_ok hA hargsN hdg' hwpN hac' hc fun s' h hfr => finNoZ hst' s' h.1 h.2 hfr
  · exact tryMulAdd_ok hA hargsN hdg' hwpN hc hma (fun hz => finNoZ (by subst hz; exact hst'))
      (finZ hst')
  · exact tryMoveZextOp?_ok hA hargsN hwpN hc hmz'
      (fun hz s' hres hm hfr => by
        rcases hres with ⟨rvs, hP, hdh, hiz⟩
        exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
          ⟨rvs, hP, hdh, hiz, (fun _ h => nomatch h),
            (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hm (scrOk_nil _ _ _) scrAddrOk_none hfr rfl)
      (finZ hst')
  · exact tryAluMemVar_ok hA hI hM hargsN hdg' hwpN hc ham
      (fun hz => finNoZ (by subst hz; exact hst')) (finZ hst')
  · exact tryFuseVecFma_ok hA hI hM hargsN hdv hwpN hc hvf fun s' rvs hP hdh hmem' hfr =>
      lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont rfl s'
        (tupDstVecs dsts ++ T.vec.vecScratch)
        ⟨rvs, hP, hdh, (fun h => nomatch h), (fun _ h => nomatch h),
          (hflKill rvs hfr).1, (hflKill rvs hfr).2⟩ hmem' (scrOk_nil _ _ _) scrAddrOk_none hfr rfl
  · refine lowerOpBody_pickPArgs_ok hsv (hdef := fun _ =>
        match recordDefC T.toIsa.gpr.addrCse st.defs code args with
        | some df => st.defs.insert nv df | none => st.defs)
      (fun rvs hPd x d hx => by
        have hgrow : ∀ h : st.defs.find? x = some d, DefOk (G' rvs) x d ∧ x < nv + ts.length :=
          fun h => ⟨DefOk.grow (fun p hp => (zip_levels_mem hp).imp id (·.1))
            (fun _ hp => List.mem_append_right _ hp) (hA.defs_lt x d h) (hA.defs x d h),
            Nat.lt_of_lt_of_le (hA.defs_lt x d h) (Nat.le_add_right _ _)⟩
        cases hrec : recordDefC T.toIsa.gpr.addrCse st.defs code args with
        | none => rw [hrec] at hx; exact hgrow hx
        | some df =>
          rw [hrec] at hx; dsimp only at hx
          by_cases hxn : x = nv
          · subst hxn; rw [Trie.find?_insert_self] at hx; cases hx
            exact ⟨(hPd.2 _ hrec).2, Nat.lt_add_of_pos_right (hPd.2 _ hrec).1⟩
          · rw [Trie.find?_insert_ne _ _ hxn] at hx; exact hgrow hx)
      (fun _ y hy => by
        cases recordDefC T.toIsa.gpr.addrCse st.defs code args with
        | none => rfl | some _ => exact Trie.find?_insert_ne _ _ (Nat.ne_of_lt hy))
      hMgrow hA hI hargsN hwpN hdg hdv hc hpick'
      (lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont)
      fun rvs s' hPd hA' hM' hI' =>
        kont rvs s' hPd.1 (lowerOpBodyPost_pick_agree hst' hA') (by rw [hst']; exact hM') hI'
  · exact tryRematDirect_ok hA hargs hdg' hwp' hc hrd fun s' h hfr => finNoZ hst' s' h.1 h.2 hfr
  · exact tryRematCmpEqImm_ok hA hargsN hdg' hwpN hc hrc fun s' h hfr => finNoZ hst' s' h.1 h.2 hfr
  · exact tryRematAdd64SameDst_ok hA hargsN hdg' hwpN hc hra fun s' h hfr =>
      finNoZ hst' s' h.1 h.2 hfr
  · refine trySlotOp_ok hA hI hargsN hdg' hwpN hc hsl
      (fun hz s' hres hfo hfl hm hfr => by
        rcases hres with ⟨rvs, hP, hdh, hiz, hex⟩
        exact lowerOpBody_fin hA hI hMgrow hdg hdo (fun {rvs} => hGtop) hst' kont hz s' []
          ⟨rvs, hP, hdh, hiz, hex, (hflTr rvs hfo hfl).1, (hflTr rvs hfo hfl).2⟩ hm
          (scrOk_nil _ _ _) scrAddrOk_none hfr rfl)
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

public theorem lowerOp_ok {zl : Bool} (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp))
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv ip : Nat}
    {st st' : SymState T.toIsa} {c : List T.Directive} {k : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {ts : List Ty} {op₁ : Op Val ts} {op : Op VNat ts}
    {deferFuse : Bool} {mulHiOk : Bool}
    (hop : OpRel G op₁ op) (hl : lowerOp T.toIsa hints nv ip st op deferFuse mulHiOk = some (c,
      st'))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    {P : Tup Val ts → Prop} (hwp : op₁.wp P)
    (kont : ∀ (rvs : Tup Val ts) s', P rvs →
      Agree T (Tup.zip rvs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s' σ →
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st'.memDefs →
      Inv T hints s₀ ra n Rf m s' σ zl → T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have _hspE := hspE
  change OpKont T host post hints s₀ ra n Rf zl G nv k st' c σ m P at kont
  have hMgrow : ∀ rvs : Tup Val ts,
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st.memDefs := fun rvs =>
    hM.grow (Nat.le_add_right _ _)
      (fun p hp => (zip_levels_mem hp).imp id (·.1))
      (fun _ h => List.mem_append_right _ h)
  have elide_push : ∀ (t0 : Ty) (hrs : ts = [t0]), ¬IsVecBankTy t0 →
      ∀ (rvs : Tup Val ts) (df : DefFact),
      c = [] → st' = { st with defs := st.defs.insert nv df } →
      P rvs → DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df →
      T.mach.Run host (k + ([] : List T.Directive).length) s post := by
    intro t0 hrs hnp rvs df hc0 hst hP hdef
    subst hrs; subst hc0; subst hst; rcases rvs with ⟨rv, ⟨⟩⟩
    exact kont (rv, ()) s hP
      ((hA.bindNonVec rv hnp).insertDef hdef (Nat.lt_succ_self _)
        fun _ _ _ hsf => Nat.ne_of_lt (hA.subZext_ok _ _ _ hsf).1)
      (hMgrow (rv, ())) hI
  delta lowerOp at hl
  cases hdf : deferFuse with
  | true =>
    simp only [hdf, ↓reduceIte] at hl
    cases hop with | mk code hargs =>
    rcases orElse_eq_some hl with hrb_m | hrd_m
    · obtain ⟨df, hrb, rfl, rfl⟩ := Option.map_eq_some_iff.mp hrb_m
      obtain ⟨hrs, rvs, hP, hdef⟩ := recordBoolDef_ok hA.defs hargs hA.ctx_lt hwp hrb
      exact elide_push .bool hrs (by simp [IsVecBankTy]) rvs df rfl rfl hP hdef
    · obtain ⟨df, hd, rfl, rfl⟩ := Option.map_eq_some_iff.mp hrd_m
      obtain ⟨w, hrs, rvs, hP, hdef⟩ := recordDefC_elide_ok hA.defs hargs hA.ctx_lt hwp hd
      exact elide_push (.bits w) hrs (by simp [IsVecBankTy]) rvs df rfl rfl hP hdef
  | false =>
  simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hl
  cases hel : hints.elide.getD ip false with
  | true =>
    simp only [hel, ↓reduceIte] at hl
    cases hop with | mk code hargs =>
    rename_i sig args₁ args
    rcases orElse_eq_some hl with hl | hl
    · cases hd : recordDefC T.toIsa.gpr.addrCse st.defs code args with
      | none => rw [hd] at hl; cases hl
      | some df =>
        rw [hd] at hl; cases hl
        obtain ⟨w, hrs, rvs, hP, hdef⟩ := recordDefC_elide_ok hA.defs hargs hA.ctx_lt hwp hd
        exact elide_push (.bits w) hrs (by simp [IsVecBankTy]) rvs df rfl rfl hP hdef
    · cases hv : recordDefVec T.toIsa code args with
      | none => rw [hv] at hl; cases hl
      | some wc =>
        rcases wc with ⟨w, c512⟩; rw [hv] at hl; cases hl
        obtain ⟨a, b, hrs, rvs, hw, hP, hdef⟩ := recordDefVec_elide_ok hargs hA.ctx_lt hwp hv
        subst hrs; rcases rvs with ⟨rv, ⟨⟩⟩
        have hA1 := (hA.bindIns rv hw).insertDef
          (by simpa only [Tup.zip, Tup.levels, List.cons_append, List.nil_append] using hdef)
          (Nat.lt_succ_self _) fun _ _ _ hsf => Nat.ne_of_lt (hA.subZext_ok _ _ _ hsf).1
        exact kont (rv, ()) s hP
          (by simpa only [Tup.zip, Tup.levels, List.cons_append, List.nil_append,
            List.length_cons, List.length_nil] using hA1)
          (hMgrow (rv, ())) hI
  | false =>
  simp only [hel, Bool.false_eq_true, ↓reduceIte] at hl
  rcases orElse_eq_some hl with hmul0 | hl
  · obtain ⟨_, hmul⟩ := ite_else_none_eq hmul0
    cases hop with | mk code hargs =>
    obtain ⟨⟨c0, cl0, dhi⟩, hm, he⟩ := Option.map_eq_some_iff.mp hmul
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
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
