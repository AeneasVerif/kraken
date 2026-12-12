module

public import LeanQbe.T.Rega
public import LeanQbe.T.RegaLemmas0
public import LeanQbe.T.TargetLemmas
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.Bytes

/-!
# `RegaLemmas` Part 1: Semantic Invariants, Frame `Inv`, Checked Moves, and `shuffle`

Interface shared by `RegaLemmas2` (operands/ABI/frame code) and `RegaLemmas3` (`Wf.induct`):
* `GprSym`/`VecSym`/`FlagSym`: what a `SymArg` entry asserts about a 64-bit GPR word, a
  512-bit vector (truncated to a slot width), or a flag, quantified over *all* context entries
  `⟨t, v, x⟩ ∈ G` (so out-of-scope ids are vacuous).
* `Agree G nv st s σ`: every register/slot/def/width fact of `st` holds in `(s, σ)`.
* `Inv hints s₀ ra n Rf m s σ`: the frame invariant (typed `array64` slots).
* `execMoves_ok`, `stepPre_ok`, `holdsLoc_ok`, `shuffle_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

private theorem ite_none_eq_some {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then none else x) = some y) : b = false ∧ x = some y := by
  cases b with | true => cases h | false => exact ⟨rfl, h⟩

private theorem ite_some_none_eq_some {α : Type} {c : Bool} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩

private theorem ite_le_of_le {c : Bool} {a b k : Nat} (ha : a ≤ k) (hb : b ≤ k) :
    (if c then a else b) ≤ k := by cases c; exact hb; exact ha

public theorem array64_splice_eq (a : BitVec 64) (pre ws post : List (BitVec 64)) :
    array64 a (pre ++ ws ++ post) = (array64 (a + BitVec.ofNat 64 (8 * pre.length)) ws ⋆
      (array64 a pre ⋆ array64 (a + BitVec.ofNat 64 (8 * (pre.length + ws.length))) post)) := by
  rw [List.append_assoc, array64_append, array64_append, Std.ExtHashMap.sep_comm_l]; congr 3
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

public theorem array64_single (a v : BitVec 64) : array64 a [v] = cell64 a v := by
  simp [Std.ExtHashMap.sep_emp]
public theorem cell64_region {a v : BitVec 64} {f : Mem 64} (h : cell64 a v f) : region a 8 f :=
  ⟨_, Int.toBytes_length 8 v.toInt, h.symm⟩
public theorem array64_toRegion (a : BitVec 64) (xs : List (BitVec 64)) (f : Mem 64)
    (hl : 8 * xs.length ≤ 2 ^ 64) (h : array64 a xs f) : region a (8 * xs.length) f :=
  ⟨bytesOf (t := i64) xs, bytesOf_length (t := i64) xs,
    array_eq_bytesOf (t := i64) a xs hl (array64_eq_array a xs ▸ h)⟩
/-! ## 1. Semantic content of symbolic arguments -/
/-- `w` holds the canonical zero-extended (ABI) form of every context value of `sa`. -/
@[expose] public def SymZ (G : VCtx) (w : BitVec 64) : SymArg → Prop
  | .var x => ∀ t v, ⟨t, v, x⟩ ∈ G → AbiGprHolds w t v | _ => True

@[expose] public def FlagHolds (b : Bool) : (t : Ty) → Val t → Prop
  | .bool, v => v = b
  | _, _ => False
@[expose] public def GprSym (G : VCtx) (w : BitVec 64) : SymArg → Prop
  | .var x => ∀ t v, ⟨t, v, x⟩ ∈ G → GprHolds w t v
  | .immBool b => GprHolds w .bool b
  | .immBits n c => n ≤ 64 ∧ w.setWidth n = c.setWidth n
  | .immVec _ _ => False
@[expose] public def VecSym (G : VCtx) (sw : SlotWidth) (bv : BitVec 512) : SymArg → Prop
  | .var x => ∀ t v, ⟨t, v, x⟩ ∈ G → t.size ≤ sw.bits ∧ VecHolds bv t v
  | .immVec w c => w.bits ≤ sw.bits ∧ bv.setWidth w.bits = c.setWidth w.bits
  | _ => False
@[expose] public def FlagSym (G : VCtx) (b : Bool) : SymArg → Prop
  | .var x => ∀ t v, ⟨t, v, x⟩ ∈ G → FlagHolds b t v
  | .immBool b' => b = b'
  | _ => False

/-- Types allocated in the vector/FP register bank (`.pair` vectors and `.float` scalars). -/
@[expose] public def IsVecBankTy : Ty → Prop | .pair _ _ | .float _ => True | _ => False
/-- A variable's context entries are all vector/FP bank typed. -/
@[expose] public def VecTy (G : VCtx) : SymArg → Prop
  | .var x => ∀ t v, ⟨t, v, x⟩ ∈ G → IsVecBankTy t | _ => True

@[expose] public def SymBits (G : VCtx) (w : Nat) (bv : BitVec w) : SymArg → Prop
  | .var x => ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G → v = bv
  | .immBits w' c => w' = w ∧ c.setWidth w = bv
  | _ => False

@[expose] public def FlagFactOk (T : Target) (G : VCtx) (s : T.mach.MData) : Option FlagFact → Prop
  | none => True
  | some (.cmp w lhs rhs eqNe) =>
    w ≤ 64 ∧ ∃ va vb : BitVec w,
      SymValAt G w va lhs ∧ SymBits G w va lhs ∧
      SymValAt G w vb rhs ∧ SymBits G w vb rhs ∧
      FlagCmpOk T.mach T.gpr s va vb eqNe

@[expose] public def FlagFactScope (nv : Nat) : Option FlagFact → Prop
  | none => True
  | some (.cmp _ lhs rhs _) => symArgScopeOk nv lhs = true ∧ symArgScopeOk nv rhs = true

@[simp] public theorem FlagFactOk_none (T : Target) (G : VCtx) (s : T.mach.MData) :
    FlagFactOk T G s none = True := rfl
@[simp] public theorem FlagFactScope_none (nv : Nat) : FlagFactScope nv none = True := rfl

@[expose] public def SlotEntry.sas : SlotEntry → List SymArg
  | .gpr sas => sas | .gprZ sas => sas.map (·.1) | .vec _ sas => sas
@[expose] public def SlotOk (G : VCtx) (σ : List (BitVec 64)) (i : Nat) : SlotEntry → Prop
  | .gpr sas => ∃ w, σ[i]? = some w ∧ ∀ sa ∈ sas, GprSym G w sa
  | .gprZ sas => ∃ w, σ[i]? = some w ∧
    ∀ p ∈ sas, GprSym G w p.1 ∧ (p.2 = true → SymZ G w p.1)
  | .vec sw sas => ∃ bv, slice σ i sw.slots = unpackSlotWords sw bv ∧ ∀ sa ∈ sas, VecSym G sw bv sa

section Mach
variable {R V C D : Type} (M : Machine R V C D)

@[expose] public def RegLocOk (G : VCtx) (s : M.MData) (sa : SymArg) : RegLoc R V C → Prop
  | .gpr r => GprSym G (M.getGpr s r) sa
  | .gprZ r => GprSym G (M.getGpr s r) sa ∧ SymZ G (M.getGpr s r) sa
  | .vec v => VecSym G .w512 (M.getVec s v) sa
  | .flag c => FlagSym G (M.evalCond s c) sa

/-- Meaning of a target/entry pair `(sa, loc)` (used by jumps, block entries, ABI shuffles). -/
@[expose] public def LocOk (G : VCtx) (s : M.MData) (σ : List (BitVec 64)) (sa : SymArg) :
    Loc R V C → Prop
  | .gpr r => GprSym G (M.getGpr s r) sa
  | .vec v => VecSym G .w512 (M.getVec s v) sa
  | .flag c => FlagSym G (M.evalCond s c) sa
  | .slot i w => (SlotOk G σ i (.vec w [sa]) ∧ VecTy G sa) ∨ (w = .w64 ∧ SlotOk G σ i (.gpr [sa]))

/-- Meaning of a block parameter value `v : Val t` placed at `loc`. -/
@[expose] public def LocVal (s : M.MData) (σ : List (BitVec 64)) (t : Ty) (v : Val t) :
    Loc R V C → Prop
  | .gpr r => GprHolds (M.getGpr s r) t v
  | .vec vr => VecHolds (M.getVec s vr) t v
  | .flag c => FlagHolds (M.evalCond s c) t v
  | .slot i w =>
    ((∃ bv, slice σ i w.slots = unpackSlotWords w bv ∧ t.size ≤ w.bits ∧ VecHolds bv t v) ∧
      IsVecBankTy t) ∨
    (w = .w64 ∧ ∃ x, σ[i]? = some x ∧ GprHolds x t v)

@[expose] public def ParamsOk (s : M.MData) (σ : List (BitVec 64)) :
    (ts : List Ty) → Tup Val ts → List (Loc R V C) → Prop
  | [], (), [] => True
  | t :: ts, (v, vs), loc :: locs => LocVal M s σ t v loc ∧ ParamsOk s σ ts vs locs
  | _, _, _ => False

end Mach

/-- Validity of straight-line elided-load memory definitions against abstract heap `m`. -/
@[expose] public def MemDefsOk (G : VCtx) (m : Mem 64) (nv : Nat)
    (md : Trie (Ty × Arg VNat i64)) : Prop :=
  ∀ x t a, md.find? x = some (t, a) →
    x < nv ∧ ∀ (v : Val t), ⟨t, v, x⟩ ∈ G →
      ∃ (a₁ : Arg Val i64), ArgRel G i64 a₁ a ∧ loadVal m t a₁.val = some v

public theorem MemDefsOk.empty (G : VCtx) (m : Mem 64) (nv : Nat) : MemDefsOk G m nv .empty := by
  intro _ _ _ h; cases h

public theorem argRel_mono {G G' : VCtx} (hsub : ∀ p ∈ G, p ∈ G') {t : Ty} {a₁ : Arg Val t}
    {a₂ : Arg VNat t} (h : ArgRel G t a₁ a₂) : ArgRel G' t a₁ a₂ := by
  cases h with
  | var hm => exact .var (hsub _ hm)
  | imm c => exact .imm c

public theorem MemDefsOk.grow {G G' : VCtx} {m : Mem 64} {nv nv' : Nat}
    {md : Trie (Ty × Arg VNat i64)} (hle : nv ≤ nv')
    (hG : ∀ p ∈ G', p ∈ G ∨ nv ≤ p.2.2) (hsub : ∀ p ∈ G, p ∈ G')
    (hM : MemDefsOk G m nv md) : MemDefsOk G' m nv' md := by
  intro x t a hx
  obtain ⟨hlt, hv⟩ := hM x t a hx
  refine ⟨Nat.lt_of_lt_of_le hlt hle, fun v hm => ?_⟩
  have hm0 : ⟨t, v, x⟩ ∈ G := (hG _ hm).resolve_right (Nat.not_le.mpr hlt)
  obtain ⟨a₁, hr, hl⟩ := hv v hm0
  exact ⟨a₁, argRel_mono hsub hr, hl⟩

public theorem MemDefsOk.insert {G : VCtx} {m : Mem 64} {nv : Nat}
    {md : Trie (Ty × Arg VNat i64)}
    {t : Ty} {v : Val t} {a₁ : Arg Val i64} {a : Arg VNat i64}
    (hltG : ∀ p ∈ G, p.2.2 < nv) (hrel : ArgRel G i64 a₁ a) (hlv : loadVal m t a₁.val = some v)
    (hM : MemDefsOk G m nv md) :
    MemDefsOk (⟨t, v, nv⟩ :: G) m (nv + 1) (md.insert nv (t, a)) := by
  intro x t' a' hx
  rw [Trie.find?_insert] at hx
  by_cases hxn : x = nv
  · rw [ite_eq_left hxn] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩; subst hxn
    refine ⟨Nat.lt_succ_self _, fun v' hm => ?_⟩
    rcases List.mem_cons.mp hm with heq | hm0
    · cases heq; exact ⟨a₁, argRel_mono (fun _ h => List.mem_cons_of_mem _ h) hrel, hlv⟩
    · exact absurd (hltG _ hm0) (Nat.lt_irrefl _)
  · rw [ite_eq_right hxn] at hx
    exact (hM.grow (Nat.le_succ _)
      (fun p hp => (List.mem_cons.mp hp).elim (fun h => Or.inr (h ▸ Nat.le_refl _)) Or.inl)
      (fun _ h => List.mem_cons_of_mem _ h)) x t' a' hx

/-! ## 2. `Agree` -/

/-- Semantic validity of narrow canonical-`.gprZ` subtraction facts `st.subZext` (`OPT-13`). -/
@[expose]
public def SubZextOk (T : Target) (G : VCtx) (nv : Nat) (st : SymState T.toIsa)
    (s : T.mach.MData) (σ : List (BitVec 64)) : Prop :=
  ∀ y m c1, st.subZext.find? y = some (m, c1) →
    y < nv ∧ (m = 8 ∨ m = 16) ∧
    (∀ b d, st.defs.find? y ≠ some (.addImm64 b d)) ∧
    ∃ vx : BitVec m,
      ((∀ t v, ⟨t, v, y⟩ ∈ G → t = .bits m) ∧
        ∀ v : BitVec m, ⟨.bits m, v, y⟩ ∈ G → v = vx - c1.truncate m) ∧
      (∀ p ∈ st.regs, p.1 = .var y →
        (∀ r, p.2 = .gpr r ∨ p.2 = .gprZ r →
          (T.mach.getGpr s r).setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) ∧
        (∀ c, p.2 ≠ .flag c)) ∧
      (∀ i sas, st.slots.find? i = some (.gpr sas) → .var y ∈ sas →
        ∃ w, σ[i]? = some w ∧ w.setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) ∧
      (∀ i sas, st.slots.find? i = some (.gprZ sas) → (∃ z, (.var y, z) ∈ sas) →
        ∃ w, σ[i]? = some w ∧ w.setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32)

public structure Agree (T : Target) (G : VCtx) (nv : Nat) (st : SymState T.toIsa)
    (s : T.mach.MData) (σ : List (BitVec 64)) : Prop where
  ctx_lt : ∀ p ∈ G, p.2.2 < nv
  ctx_uniq : ∀ {t : Ty} {x : Nat} {v₁ v₂ : Val t}, ⟨t, v₁, x⟩ ∈ G → ⟨t, v₂, x⟩ ∈ G → v₁ = v₂
  regs : ∀ p ∈ st.regs, RegLocOk T.mach G s p.1 p.2
  slots : ∀ i se, st.slots.find? i = some se → SlotOk G σ i se
  defs : ∀ x d, st.defs.find? x = some d → DefOk G x d
  vw : ∀ x w, st.vecWidths.find? x = some w → ∀ t v, ⟨t, v, x⟩ ∈ G →
    t.size ≤ w.bits ∧ IsVecBankTy t
  regs_lt : ∀ p ∈ st.regs, symArgScopeOk nv p.1 = true
  slots_lt : ∀ i se, st.slots.find? i = some se → ∀ sa ∈ se.sas, symArgScopeOk nv sa = true
  defs_lt : ∀ x d, st.defs.find? x = some d → x < nv
  vw_lt : ∀ x w, st.vecWidths.find? x = some w → x < nv
  /-- Converse of `vw`: a variable without a vector width is not vector/FP bank typed. -/
  vt : ∀ x t v, ⟨t, v, x⟩ ∈ G → st.vecWidths.find? x = none → ¬IsVecBankTy t
  zeroExt32_ok : ∀ r ∈ st.zeroExt32,
    T.mach.getGpr s r = ((T.mach.getGpr s r).setWidth 32).setWidth 64
  flags_ok : FlagFactOk T G s st.flags
  flags_lt : FlagFactScope nv st.flags
  scrConsts_ok : ScrOk T.mach T.frame.scratch st.scrConsts s
  scrAddr_ok : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? st.scrAddr s
  subZext_ok : SubZextOk T G nv st s σ

public theorem scrAddrOk_of_keeps_gen {R V C D : Type} {M : Machine R V C D} {scratch : List R}
    {sr? : Option R} {sa : Option (ScrAddr R)} {s s' : M.MData}
    (hsa : ScrAddrOk M scratch sr? sa s)
    (hkSr : ∀ a, sa = some a → ∀ sr, sr? = some sr → M.getGpr s' sr = M.getGpr s sr)
    (hkRegs : ∀ a, sa = some a → ∀ r ∈ a.regs, M.getGpr s' r = M.getGpr s r) :
    ScrAddrOk M scratch sr? sa s' := by
  cases sa with
  | none => trivial
  | some a =>
    obtain ⟨sr, hsr, hmem, haS, hev⟩ := hsa
    refine ⟨sr, hsr, hmem, haS, ?_⟩
    rw [hkSr a rfl sr hsr, hev]
    cases a with
    | baseDisp b d =>
      have hb := hkRegs _ rfl b (List.mem_singleton_self b)
      dsimp only [ScrAddr.eval]; rw [hb]
    | idxShift z b i sc =>
      have hb := hkRegs _ rfl b (List.mem_cons_self ..)
      have hi := hkRegs _ rfl i (List.mem_cons_of_mem _ (List.mem_singleton_self i))
      cases z <;> (dsimp only [ScrAddr.eval]; rw [hb, hi])

public theorem scrAddrOk_kill_reg_gen {R V C D : Type} [DecidableEq R] {M : Machine R V C D}
    {scratch : List R} {sr? : Option R} {sa : Option (ScrAddr R)} {d : R} {s s' : M.MData}
    (_hd : d ∉ scratch) (hsa : ScrAddrOk M scratch sr? sa s)
    (hkSr : ∀ a, sa = some a → ∀ sr, sr? = some sr → M.getGpr s' sr = M.getGpr s sr)
    (hkRegs : ∀ r, r ∉ scratch → r ≠ d → M.getGpr s' r = M.getGpr s r) :
    ScrAddrOk M scratch sr? (killScrAddr [d] sa) s' := by
  cases sa with
  | none => trivial
  | some a =>
    cases a with
    | baseDisp b disp =>
      dsimp only [killScrAddr]
      by_cases hc : [d].contains b = true
      · rw [ite_eq_left hc]; trivial
      · rw [ite_eq_right hc]
        have hne : b ≠ d := fun e => hc (by simp [e])
        obtain ⟨sr, hsr, hmem, haS, hev⟩ := hsa
        have hb := hkRegs b (haS b (List.mem_singleton_self b)) hne
        exact ⟨sr, hsr, hmem, haS, by
          rw [hkSr _ rfl sr hsr, hev]; dsimp only [ScrAddr.eval]; rw [hb]⟩
    | idxShift z b i sc =>
      dsimp only [killScrAddr]
      by_cases hc : ([d].contains b || [d].contains i) = true
      · rw [ite_eq_left hc]; trivial
      · rw [ite_eq_right hc]
        have hnb : b ≠ d := fun e => hc (by simp [e])
        have hni : i ≠ d := fun e => hc (by simp [e])
        obtain ⟨sr, hsr, hmem, haS, hev⟩ := hsa
        have hb := hkRegs b (haS b (List.mem_cons_self ..)) hnb
        have hi := hkRegs i (haS i (List.mem_cons_of_mem _ (List.mem_singleton_self i))) hni
        refine ⟨sr, hsr, hmem, haS, ?_⟩
        rw [hkSr _ rfl sr hsr, hev]
        cases z <;> (dsimp only [ScrAddr.eval]; rw [hb, hi])

public theorem setWidth_setWidth_64_32 (w : BitVec 64) :
    ((w.setWidth 32).setWidth 64).setWidth 32 = w.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [show (i : Nat) < 32 from hi]
public theorem setWidth_32_64_idem (w : BitVec 64) :
    ((((w.setWidth 32).setWidth 64).setWidth 32).setWidth 64) = ((w.setWidth 32).setWidth 64) := by
  rw [setWidth_setWidth_64_32]
public theorem setWidth_32_64_val (v : BitVec 32) :
    ((v.setWidth 64).setWidth 32).setWidth 64 = v.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [show (i : Nat) < 64 from hi]

public theorem tyEq_iff {a b : Ty} : tyEq a b = true ↔ a = b := by
  induction a generalizing b with
  | pair a1 b1 ih1 ih2 => cases b <;> (dsimp only [tyEq]; simp [ih1, ih2])
  | _ => cases b <;> (dsimp only [tyEq]; simp [Nat.beq_eq])

/-! ## 3. The frame invariant -/

section Frame
variable (T : Target) (hints : T.toIsa.Hints) (s₀ : T.mach.MData) (ra : T.mach.Addr) (n : Nat)
  (Rf : Mem 64 → Prop)

public abbrev frameZ (zl : Bool) : Nat := if zl then 0 else T.frame.frameSize hints.totalSlots

public theorem effFrame_le (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := []) :
    effFrame I h E tables ≤ I.frame.frameSize h.totalSlots :=
  ite_le_of_le (Nat.zero_le _) (Nat.le_refl _)
public abbrev base : BitVec 64 := T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 (frame T hints)
public abbrev baseZ (zl : Bool) : BitVec 64 :=
  T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 (frameZ T hints zl)

@[expose] public def csSlots : Mem 64 → Prop :=
  array64 (base T hints s₀ + BitVec.ofNat 64 (8 * hints.frameLocalSlots))
    (hints.saved.map (T.mach.getGpr s₀))
@[expose] public def csSlotsZ (zl : Bool) : Mem 64 → Prop :=
  array64 (baseZ T hints s₀ zl + BitVec.ofNat 64 (8 * hints.frameLocalSlots))
    (hints.saved.map (T.mach.getGpr s₀))

@[expose] public def csSaved : Mem 64 → Prop :=
  if T.frame.enterFn?.isSome && T.frame.leaveFn?.isSome then
    T.frameSpec.CsFrame (T.mach.getGpr s₀ T.frame.sp) ra hints.frameLocalSlots
      (hints.saved.map (T.mach.getGpr s₀))
  else
    csSlots T hints s₀ ⋆
      T.frameSpec.Saved (T.mach.getGpr s₀ T.frame.sp) ra hints.totalSlots

@[expose] public def Fr : Mem 64 → Prop :=
  csSaved T hints s₀ ra ⋆
    (region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n) (n - frame T hints) ⋆ Rf)
@[expose] public def FrZ (zl : Bool) : Mem 64 → Prop :=
  (if zl then T.frameSpec.RetAddr (T.mach.getGpr s₀ T.frame.sp) ra
   else csSaved T hints s₀ ra) ⋆
    (region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n) (n - frameZ T hints zl) ⋆ Rf)

@[expose]
public def Inv (m : Mem 64) (s : T.mach.MData) (σ : List (BitVec 64)) (zl : Bool := false) : Prop :=
  σ.length = hints.nslots ∧ T.mach.getGpr s T.frame.sp = baseZ T hints s₀ zl ∧
  (∀ r ∈ T.frame.calleeSaved, r ∉ hints.saved → T.mach.getGpr s r = T.mach.getGpr s₀ r) ∧
  (T.mach.mem s =⋆ Eq m ⋆ (array64 (baseZ T hints s₀ zl) σ ⋆ FrZ T hints s₀ ra n Rf zl)) ∧
  (∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) ∧ hints.saved.Nodup ∧
  (zl = true → hints.totalSlots = 0 ∧ T.frameSpec.raReg s ra)

public abbrev slabBase : BitVec 64 :=
  base T hints s₀ + BitVec.ofNat 64 (8 * hints.slabBaseSlot)

@[expose] public def slabRegion : Mem 64 → Prop :=
  region (base T hints s₀ + BitVec.ofNat 64 (8 * hints.nslots))
    (8 * (hints.frameLocalSlots - hints.nslots))

@[expose] public def SlabPad : Mem 64 → Prop :=
  region (base T hints s₀ + BitVec.ofNat 64 (8 * hints.nslots))
    (8 * (hints.slabBaseSlot - hints.nslots)) ⋆
  region (slabBase T hints s₀ + BitVec.ofNat 64 hints.allocBytes)
    (8 * hints.slabSlots - hints.allocBytes)

@[expose] public def FreeSlab (spCur : Nat) : Mem 64 → Prop :=
  region (slabBase T hints s₀ + BitVec.ofNat 64 spCur) (hints.allocBytes - spCur)

end Frame

@[expose] public def RfTop (T : Target) (hints : T.toIsa.Hints) (s₀ : T.mach.MData)
    (zl : Bool) (Rf : Mem 64 → Prop) : Mem 64 → Prop :=
  if zl then Rf else slabRegion T hints s₀ ⋆ Rf

@[expose] public def RfAt (T : Target) (hints : T.toIsa.Hints) (s₀ : T.mach.MData)
    (zl : Bool) (spCur : Nat) (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  if zl then Rest else FreeSlab T hints s₀ spCur ⋆ Rest

public theorem hints_nslots_le_slabBaseSlot {R V C : Type} (h : Hints R V C) :
    h.nslots ≤ h.slabBaseSlot := by
  dsimp only [Hints.slabBaseSlot]; generalize h.allocBytes = ab
  cases ab with
  | zero => change h.nslots ≤ h.nslots + h.outSlots; omega
  | succ _ => change h.nslots ≤ (h.nslots + h.outSlots) + (h.nslots + h.outSlots) % 2; omega

public theorem hints_slabBaseSlot_le_frameLocalSlots {R V C : Type} (h : Hints R V C) :
    h.slabBaseSlot ≤ h.frameLocalSlots := Nat.le_add_right _ _

public theorem hints_nslots_le_frameLocalSlots {R V C : Type} (h : Hints R V C) :
    h.nslots ≤ h.frameLocalSlots :=
  Nat.le_trans (hints_nslots_le_slabBaseSlot h) (hints_slabBaseSlot_le_frameLocalSlots h)

public theorem hints_nslots_le_totalSlots {R V C : Type} (h : Hints R V C) :
    h.nslots ≤ h.totalSlots :=
  Nat.le_trans (hints_nslots_le_frameLocalSlots h) (Nat.le_add_right _ _)

public theorem hints_allocBytes_le_8_slabSlots {R V C : Type} (h : Hints R V C) :
    h.allocBytes ≤ 8 * h.slabSlots := by
  dsimp only [Hints.slabSlots]; generalize h.allocBytes = ab
  cases ab with
  | zero => change 0 ≤ 8 * 0; omega
  | succ n => change n + 1 ≤ 8 * ((n + 1 + 7) / 8); omega

public theorem hints_slabBaseSlot_even_of_pos {R V C : Type} {h : Hints R V C}
    (hp : 0 < h.allocBytes) : h.slabBaseSlot % 2 = 0 := by
  dsimp only [Hints.slabBaseSlot]; generalize h.allocBytes = ab at hp ⊢
  cases ab with
  | zero => omega
  | succ _ => change ((h.nslots + h.outSlots) + (h.nslots + h.outSlots) % 2) % 2 = 0; omega

public theorem slabRegion_eq_freeSlab_pad {T : Target} {hints : T.toIsa.Hints} {s₀ : T.mach.MData}
    (hb : 8 * hints.frameLocalSlots ≤ 2 ^ 64) :
    slabRegion T hints s₀ = (FreeSlab T hints s₀ 0 ⋆ SlabPad T hints s₀) := by
  have hns : hints.nslots ≤ hints.slabBaseSlot := hints_nslots_le_slabBaseSlot hints
  have hal : hints.allocBytes ≤ 8 * hints.slabSlots := hints_allocBytes_le_8_slabSlots hints
  have hfl : hints.frameLocalSlots = hints.slabBaseSlot + hints.slabSlots := rfl
  have hlen1 : 8 * (hints.frameLocalSlots - hints.nslots) =
      8 * (hints.slabBaseSlot - hints.nslots) + 8 * hints.slabSlots := by omega
  have hlen2 : 8 * hints.slabSlots =
      hints.allocBytes + (8 * hints.slabSlots - hints.allocBytes) := by
    omega
  dsimp only [slabRegion, FreeSlab, SlabPad, slabBase]
  rw [hlen1, region_split (by omega)]
  have ha1 : base T hints s₀ + BitVec.ofNat 64 (8 * hints.nslots) +
      BitVec.ofNat 64 (8 * (hints.slabBaseSlot - hints.nslots)) =
      base T hints s₀ + BitVec.ofNat 64 (8 * hints.slabBaseSlot) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hsp := region_split (a := base T hints s₀ + BitVec.ofNat 64 (8 * hints.slabBaseSlot))
    (n1 := hints.allocBytes) (n2 := 8 * hints.slabSlots - hints.allocBytes) (by omega)
  rw [← hlen2] at hsp
  rw [ha1, hsp, Nat.sub_zero, BitVec.add_zero]
  ac_rfl

public theorem freeSlab_carve {T : Target} {hints : T.toIsa.Hints} {s₀ : T.mach.MData}
    {spCur relOff size : Nat} (h1 : spCur ≤ relOff) (h2 : relOff + size ≤ hints.allocBytes)
    (hb : hints.allocBytes ≤ 2 ^ 64) :
    FreeSlab T hints s₀ spCur =
      (region (slabBase T hints s₀ + BitVec.ofNat 64 spCur) (relOff - spCur) ⋆
        (region (slabBase T hints s₀ + BitVec.ofNat 64 relOff) size ⋆
          FreeSlab T hints s₀ (relOff + size))) := by
  dsimp only [FreeSlab]
  have hl1 : hints.allocBytes - spCur = (relOff - spCur) + (hints.allocBytes - relOff) := by omega
  have hl2 : hints.allocBytes - relOff = size + (hints.allocBytes - (relOff + size)) := by omega
  rw [hl1, region_split (by omega)]
  have ha1 : slabBase T hints s₀ + BitVec.ofNat 64 spCur + BitVec.ofNat 64 (relOff - spCur) =
      slabBase T hints s₀ + BitVec.ofNat 64 relOff := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have ha2 : slabBase T hints s₀ + BitVec.ofNat 64 relOff + BitVec.ofNat 64 size =
      slabBase T hints s₀ + BitVec.ofNat 64 (relOff + size) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, hl2, region_split (by omega), ha2]

public theorem stackAlignUp_ge (n align : Nat) : n ≤ stackAlignUp n align := by
  dsimp only [stackAlignUp]
  by_cases ha : align = 0
  · subst ha; simp
  · simp only [beq_iff_eq, ha, ↓reduceIte]
    have hpos : 0 < align := Nat.pos_of_ne_zero ha
    have hmod := Nat.div_add_mod (n + align - 1) align
    have hlt := Nat.mod_lt (n + align - 1) hpos
    rw [Nat.mul_comm] at hmod
    omega

public theorem stackAlignUp_mod (n align : Nat) (hpos : 0 < align) :
    stackAlignUp n align % align = 0 := by
  dsimp only [stackAlignUp]
  have hne : align ≠ 0 := by omega
  simp only [beq_iff_eq, hne, ↓reduceIte]
  exact Nat.mul_mod_left _ _

public theorem aligned_add_of_dvd16 {a : BitVec 64} {off align : Nat}
    (ha : a.toNat % 16 = 0) (hdvd : align ∣ 16) (hoff : off % align = 0) :
    aligned (a + BitVec.ofNat 64 off) align := by
  dsimp only [aligned]
  rcases hdvd with ⟨k, hk⟩
  have h264 : 2 ^ 64 = align * (k * 2 ^ 60) := by
    have : 2 ^ 64 = 16 * 2 ^ 60 := by decide
    rw [this, hk, Nat.mul_assoc]
  have hmod1 : a.toNat % align = 0 := by
    have h1 := Nat.mod_mul_right_mod a.toNat align k
    rw [← hk, ha] at h1
    exact h1.symm.trans (Nat.zero_mod align)
  have hmod2 : ∀ x, (x % 2 ^ 64) % align = x % align := fun x => by
    rw [h264]; exact Nat.mod_mul_right_mod x align (k * 2 ^ 60)
  have hadd : (a + BitVec.ofNat 64 off).toNat = (a.toNat + off % 2 ^ 64) % 2 ^ 64 := by
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [hadd, hmod2, Nat.add_mod, hmod1, hmod2, hoff, Nat.zero_add, Nat.zero_mod]

public theorem Inv.reframe {T : Target} {hints : T.toIsa.Hints} {s₀ : T.mach.MData}
    {ra : T.mach.Addr} {n : Nat} {Rf Rf' : Mem 64 → Prop} {m m' : Mem 64} {s : T.mach.MData}
    {σ : List (BitVec 64)} {zl : Bool}
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hmap : ∀ M, (Eq m ⋆ Rf) M → (Eq m' ⋆ Rf') M) :
    Inv T hints s₀ ra n Rf' m' s σ zl := by
  refine ⟨hI.1, hI.2.1, hI.2.2.1, ?_, hI.2.2.2.2⟩
  have h1 : T.mach.mem s =⋆ (Eq m ⋆ Rf) ⋆
      (array64 (baseZ T hints s₀ zl) σ ⋆
        ((if zl then T.frameSpec.RetAddr (T.mach.getGpr s₀ T.frame.sp) ra
          else csSaved T hints s₀ ra) ⋆
          region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n)
            (n - frameZ T hints zl))) :=
    sep_cast hI.2.2.2.1 (by dsimp only [FrZ]; ac_rfl)
  have h2 := sep_mono hmap h1
  exact sep_cast h2 (by dsimp only [FrZ]; ac_rfl)

/-! ## `clearSlotRange` -/

public theorem eraseIfOverlaps_find {i d j : Nat} {sl : Trie SlotEntry} {se : SlotEntry}
    (h : (eraseIfOverlaps i d sl).find? j = some se) :
    sl.find? j = some se ∧ ¬(d ≤ i ∧ j = i - d ∧ d + 1 ≤ se.slots) := by
  dsimp only [eraseIfOverlaps] at h
  by_cases hdi : Nat.ble d i = true
  · rw [ite_eq_left hdi] at h
    cases hf : sl.find? (i - d) with
    | some se' =>
      rw [hf] at h; dsimp only at h
      by_cases hs : Nat.ble (d + 1) se'.slots = true
      · rw [ite_eq_left hs] at h
        by_cases hj : j = i - d
        · subst hj; rw [Trie.find?_erase_self] at h; cases h
        · rw [Trie.find?_erase_ne _ hj] at h; exact ⟨h, fun hh => hj hh.2.1⟩
      · rw [ite_eq_right hs] at h
        refine ⟨h, fun ⟨_, hj, hd⟩ => hs ?_⟩
        subst hj; rw [hf] at h; cases h; exact Nat.ble_eq.mpr hd
    | none =>
      rw [hf] at h; dsimp only at h
      refine ⟨h, fun ⟨_, hj, _⟩ => ?_⟩
      subst hj; rw [hf] at h; cases h
  · rw [ite_eq_right hdi] at h; exact ⟨h, fun hh => hdi (Nat.ble_eq.mpr hh.1)⟩

public theorem eraseSeq_find : ∀ (k i j : Nat) (sl : Trie SlotEntry) (se : SlotEntry),
    (eraseSeq i k sl).find? j = some se → sl.find? j = some se ∧ ¬(i ≤ j ∧ j < i + k)
  | 0, _, _, _, _, h => ⟨h, by omega⟩
  | k + 1, i, j, sl, se, h => by
    obtain ⟨h1, h2⟩ := eraseSeq_find k (i + 1) j _ se h
    by_cases hj : j = i
    · subst hj; rw [Trie.find?_erase_self] at h1; cases h1
    · rw [Trie.find?_erase_ne _ hj] at h1; exact ⟨h1, by omega⟩

public theorem SlotEntry.slots_le (se : SlotEntry) : se.slots ≤ 8 := by
  cases se <;> (dsimp only [SlotEntry.slots]; simp [SlotWidth.slots_le_eight])

public theorem clearSlotRange_find {i k j : Nat} {sl : Trie SlotEntry} {se : SlotEntry}
    (h : (clearSlotRange i k sl).find? j = some se) :
    sl.find? j = some se ∧ (j + se.slots ≤ i ∨ i + k ≤ j) := by
  dsimp only [clearSlotRange] at h
  obtain ⟨h, h0⟩ := eraseSeq_find _ _ _ _ _ h
  obtain ⟨h, h1⟩ := eraseIfOverlaps_find h; obtain ⟨h, h2⟩ := eraseIfOverlaps_find h
  obtain ⟨h, h3⟩ := eraseIfOverlaps_find h; obtain ⟨h, h4⟩ := eraseIfOverlaps_find h
  obtain ⟨h, h5⟩ := eraseIfOverlaps_find h; obtain ⟨h, h6⟩ := eraseIfOverlaps_find h
  obtain ⟨h, h7⟩ := eraseIfOverlaps_find h
  refine ⟨h, ?_⟩
  have h8 := se.slots_le
  have key : ∀ d, 1 ≤ d → d ≤ 7 → ¬(d ≤ i ∧ j = i - d ∧ d + 1 ≤ se.slots) := fun d h1 h7 => by
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  by_cases hji : i ≤ j
  · exact Or.inr (Decidable.byContradiction fun hc => h0 ⟨hji, by omega⟩)
  · exact Or.inl (Decidable.byContradiction fun hc =>
      key (i - j) (by omega) (by omega) ⟨by omega, by omega, by omega⟩)

public theorem clearSlotRange_sub {i k j : Nat} {sl : Trie SlotEntry} {se : SlotEntry}
    (h : (clearSlotRange i k sl).find? j = some se) : sl.find? j = some se :=
  (clearSlotRange_find h).1

public theorem SlotOk.splice {G : VCtx} {σ ws : List (BitVec 64)} {i k j : Nat} {se : SlotEntry}
    (h : i + k ≤ σ.length) (hw : ws.length = k) (hd : j + se.slots ≤ i ∨ i + k ≤ j)
    (hs : SlotOk G σ j se) : SlotOk G (splice σ i k ws) j se := by
  cases se with
  | gpr sas =>
    obtain ⟨x, h1, h2⟩ := hs
    exact ⟨x, by
      dsimp only [SlotEntry.slots] at hd
      rw [getElem?_splice_disj h hw (by omega)]; exact h1, h2⟩
  | gprZ sas =>
    obtain ⟨x, h1, h2⟩ := hs
    exact ⟨x, by
      dsimp only [SlotEntry.slots] at hd
      rw [getElem?_splice_disj h hw (by omega)]; exact h1, h2⟩
  | vec sw sas =>
    obtain ⟨bv, h1, h2⟩ := hs
    exact ⟨bv, by rw [slice_splice_disj (kj := sw.slots) h hw hd]; exact h1, h2⟩

/-! ## 4. Interface lemmas (`execMoves_ok`, `stepPre_ok`, `holdsLoc_ok`, `shuffle_ok`) -/

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop} {G : VCtx} {nv : Nat}
  {st : SymState T.toIsa} {s s' : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}

public theorem scrAddrOk_moveKeeps {sa : Option (ScrAddr T.Reg)} {d r : T.Reg}
    {s s' : T.mach.MData}
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? sa s)
    (hfr : T.mach.Frame T.gpr.condReads s s' [d] [] FlagMask.none) :
    ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
      (moveKeepsScrAddr T.toIsa (.mov d r) sa) s' := by
  dsimp only [moveKeepsScrAddr]
  by_cases hdS : T.frame.scratch.contains d = true
  · rw [ite_eq_left hdS]; trivial
  · rw [ite_eq_right hdS]
    have hd : d ∉ T.frame.scratch := fun hm => hdS (List.elem_eq_true_of_mem hm)
    exact scrAddrOk_kill_reg_gen hd hsa
      (fun a ha sr hsr => by
        rw [ha] at hsa
        obtain ⟨sr', hsr', hmem, _⟩ := hsa
        have hss : sr = sr' := Option.some.inj (hsr.symm.trans hsr')
        subst hss
        exact hfr.1 sr (by simpa using fun (e : sr = d) => hd (e ▸ hmem)))
      (fun q _ hq => hfr.1 q (by simpa using hq))

section Tr
variable {G G' : VCtx} {sa : SymArg}
  (hT : ∀ x, sa = .var x → ∀ t (v : Val t), ⟨t, v, x⟩ ∈ G → ⟨t, v, x⟩ ∈ G')
include hT

public theorem GprSym.tr {w : BitVec 64} (h : GprSym G' w sa) : GprSym G w sa := by
  cases sa <;> first | exact h | exact fun t v hm => h t v (hT _ rfl t v hm)
public theorem SymZ.tr {w : BitVec 64} (h : SymZ G' w sa) : SymZ G w sa := by
  cases sa with
  | var x => exact fun t v hm => h t v (hT x rfl t v hm)
  | _ => trivial
public theorem VecSym.tr {sw : SlotWidth} {bv : BitVec 512} (h : VecSym G' sw bv sa) :
    VecSym G sw bv sa := by
  cases sa <;> first | exact h | exact fun t v hm => h t v (hT _ rfl t v hm)
public theorem FlagSym.tr {b : Bool} (h : FlagSym G' b sa) : FlagSym G b sa := by
  cases sa <;> first | exact h | exact fun t v hm => h t v (hT _ rfl t v hm)
public theorem VecTy.tr (h : VecTy G' sa) : VecTy G sa := by
  cases sa <;> first | exact h | exact fun t v hm => h t v (hT _ rfl t v hm)
public theorem SymBits.tr {w : Nat} {bv : BitVec w} (h : SymBits G' w bv sa) :
    SymBits G w bv sa := by
  cases sa with
  | var x => exact fun v hm => h v (hT x rfl (.bits w) v hm)
  | _ => exact h
public theorem RegLocOk.tr {R V C D : Type} {M : Machine R V C D} {s : M.MData}
    {rl : RegLoc R V C} (h : RegLocOk M G' s sa rl) : RegLocOk M G s sa rl := by
  cases rl with
  | gpr _ => exact GprSym.tr hT h
  | gprZ _ => exact ⟨GprSym.tr hT h.1, SymZ.tr hT h.2⟩
  | vec _ => exact VecSym.tr hT h
  | flag _ => exact FlagSym.tr hT h
end Tr

public theorem SlotOk.tr {G G' : VCtx} {i : Nat} {se : SlotEntry}
    (hT : ∀ sa ∈ se.sas, ∀ x, sa = .var x → ∀ t (v : Val t), ⟨t, v, x⟩ ∈ G → ⟨t, v, x⟩ ∈ G')
    (h : SlotOk G' σ i se) : SlotOk G σ i se := by
  cases se with
  | gpr sas =>
    obtain ⟨w, h1, h2⟩ := h; exact ⟨w, h1, fun sa hsa => GprSym.tr (hT sa hsa) (h2 sa hsa)⟩
  | gprZ sas =>
    obtain ⟨w, h1, h2⟩ := h
    refine ⟨w, h1, fun p hp => ?_⟩
    have hmem : p.1 ∈ SlotEntry.sas (.gprZ sas) := List.mem_map.mpr ⟨p, hp, rfl⟩
    exact ⟨GprSym.tr (hT p.1 hmem) (h2 p hp).1, fun hz => SymZ.tr (hT p.1 hmem) ((h2 p hp).2 hz)⟩
  | vec sw sas =>
    obtain ⟨w, h1, h2⟩ := h; exact ⟨w, h1, fun sa hsa => VecSym.tr (hT sa hsa) (h2 sa hsa)⟩

public theorem execMove_memDefs {I : Isa} {nslots : Nat} {saved : List I.Reg} {mv : I.Move}
    {st st' : SymState I} {deadHint : Bool} {c : List I.Directive}
    (h : execMove I nslots saved mv st deadHint = some (c, st')) : st'.memDefs = st.memDefs := by
  cases mv with
  | mov d r =>
    dsimp only [execMove] at h; obtain ⟨_, h⟩ := ite_none_eq_some h
    by_cases hdr : (d == r) = true
    · rw [ite_eq_left hdr] at h; cases h; rfl
    · rw [ite_eq_right hdr] at h; cases h; rfl
  | movi _ _ | ld _ _ | st _ _ | setcc _ _ | vmov _ _ _ | vld _ _ _ | vst _ _ _ =>
    dsimp only [execMove] at h; obtain ⟨_, h⟩ := ite_none_eq_some h; cases h; rfl
  | vmovi w d c0 =>
    dsimp only [execMove] at h; obtain ⟨_, h⟩ := ite_none_eq_some h
    cases hv : I.vec.vmovi w d c0 <;> rw [hv] at h <;> cases h; rfl

public theorem execMoves_memDefs {I : Isa} {nslots : Nat} {saved : List I.Reg} {deadHint : Bool} :
    ∀ {mvs : List I.Move} {st st' : SymState I} {c : List I.Directive},
    execMoves I nslots saved mvs st deadHint = some (c, st') → st'.memDefs = st.memDefs
  | [], _, _, _, h => by
    dsimp only [execMoves] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact congrArg SymState.memDefs h.2.symm
  | _ :: _, _, _, _, h => by
    dsimp only [execMoves] at h; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, he⟩ := h; rw [← (Prod.mk.inj he).2]
    exact (execMoves_memDefs h2).trans (execMove_memDefs h1)

public theorem stepPre_memDefs {I : Isa} {h : I.Hints} {ip : Nat} {st st' : SymState I}
    {c : List I.Directive} (hs : stepPre I h ip st = some (c, st')) :
    st'.memDefs = st.memDefs := by
  dsimp only [stepPre] at hs
  cases hpre : h.pre.find? ip with
  | none =>
    rw [hpre] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs
    exact congrArg SymState.memDefs hs.2.symm
  | some ps =>
    rw [hpre] at hs; obtain ⟨⟨_, st1⟩, h1, he⟩ := Option.map_eq_some_iff.mp hs
    dsimp only [execClearFlags] at he
    by_cases hcf : ps.clearFlags = true
    · rw [ite_eq_left hcf] at he; rw [← (Prod.mk.inj he).2]; dsimp only; exact execMoves_memDefs h1
    · rw [ite_eq_right hcf] at he; rw [← (Prod.mk.inj he).2]; exact execMoves_memDefs h1

public theorem buildEntryBase_memDefs {I : Isa} {nslots : Nat} {vw : Trie SlotWidth} :
    ∀ {xs : List (SymArg × I.Loc)} {st0 st' : SymState I},
    buildEntryBase I nslots vw xs st0 = some st' → st'.memDefs = st0.memDefs
  | [], _, _, h => by dsimp only [buildEntryBase] at h; cases h; rfl
  | (sa, loc) :: _, st0, _, h => by
    cases loc with
    | gpr r =>
      dsimp only [buildEntryBase] at h
      by_cases hc : (!I.frame.scratch.contains r) = true
      · rw [ite_eq_left hc] at h; exact (buildEntryBase_memDefs h).trans rfl
      · rw [ite_eq_right hc] at h; cases h
    | vec v =>
      dsimp only [buildEntryBase] at h
      by_cases hc : (!I.vec.vecScratch.contains v && (symArgWidth vw sa).isSome) = true
      · rw [ite_eq_left hc] at h; exact (buildEntryBase_memDefs h).trans rfl
      · rw [ite_eq_right hc] at h; cases h
    | flag _ => dsimp only [buildEntryBase] at h; exact (buildEntryBase_memDefs h).trans rfl
    | slot _ _ =>
      dsimp only [buildEntryBase] at h; obtain ⟨_, h⟩ := ite_none_eq_some h
      obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.mp h; exact (buildEntryBase_memDefs h').trans rfl

public theorem bindBlockParams_memDefs {I : Isa} {nslots : Nat} :
    ∀ {ts : List Ty} {locs : List I.Loc} {nv0 : Nat} {st0 st' : SymState I},
    bindBlockParams I nslots ts locs nv0 st0 = some st' → st'.memDefs = st0.memDefs
  | [], [], _, _, _, h => by dsimp only [bindBlockParams] at h; cases h; rfl
  | t :: _, loc :: _, _, st0, _, h => by
    cases loc with
    | gpr r =>
      dsimp only [bindBlockParams] at h
      by_cases hc : (!I.frame.scratch.contains r && isGprTy I t) = true
      · rw [ite_eq_left hc] at h; exact (bindBlockParams_memDefs h).trans rfl
      · rw [ite_eq_right hc] at h; cases h
    | vec v =>
      dsimp only [bindBlockParams] at h; obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
      by_cases hc : (!I.vec.vecScratch.contains v) = true
      · rw [ite_eq_left hc] at h; exact (bindBlockParams_memDefs h).trans rfl
      · rw [ite_eq_right hc] at h; cases h
    | flag _ =>
      dsimp only [bindBlockParams] at h; cases t <;> try cases h
      exact (bindBlockParams_memDefs h).trans rfl
    | slot _ _ =>
      dsimp only [bindBlockParams] at h; obtain ⟨_, h⟩ := ite_none_eq_some h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h; exact (bindBlockParams_memDefs h).trans rfl
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by cases h

public theorem bindAbiParams_memDefs {I : Isa} :
    ∀ {ts : List Ty} {locs : Tup (AbiReg I.Reg I.VReg) ts} {nv0 : Nat} {st0 st' : SymState I},
    bindAbiParams I locs nv0 st0 = some st' → st'.memDefs = st0.memDefs
  | [], (), _, _, _, h => by dsimp only [bindAbiParams] at h; cases h; rfl
  | t :: _, (.gpr _, _), _, st0, _, h => by
    dsimp only [bindAbiParams] at h; by_cases hc : isGprTy I t = true
    · rw [ite_eq_left hc] at h; exact (bindAbiParams_memDefs h).trans rfl
    · rw [ite_eq_right hc] at h; cases h
  | _ :: _, (.vec _, _), _, st0, _, h => by
    dsimp only [bindAbiParams] at h; obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact (bindAbiParams_memDefs h).trans rfl

public theorem keepRegLoc_frame {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
    (hfr : T.mach.Frame T.gpr.condReads s s' gClob vClob fClob) {sa : SymArg}
    {rl : RegLoc T.Reg T.VReg T.Cond} (hk : keepRegLoc T.toIsa gClob vClob fClob rl = true)
    (h : RegLocOk T.mach G s sa rl) : RegLocOk T.mach G s' sa rl := by
  cases rl with
  | gpr r => dsimp only [RegLocOk] at h ⊢; dsimp only [keepRegLoc] at hk
             rwa [hfr.1 r (by simpa using hk)]
  | gprZ r => dsimp only [RegLocOk] at h ⊢; dsimp only [keepRegLoc] at hk
              rwa [hfr.1 r (by simpa using hk)]
  | vec v => dsimp only [RegLocOk] at h ⊢; dsimp only [keepRegLoc] at hk
             rwa [hfr.2.1 v (by simpa using hk)]
  | flag c => dsimp only [RegLocOk] at h ⊢; rwa [hfr.2.2 c hk]

public theorem zeroExt32_frame {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
    (hA : Agree T G nv st s σ)
    (hfr : T.mach.Frame T.gpr.condReads s s' gClob vClob fClob) :
    ∀ r ∈ killZeroExt gClob st.zeroExt32,
      T.mach.getGpr s' r = ((T.mach.getGpr s' r).setWidth 32).setWidth 64 := by
  intro r hr; dsimp only [killZeroExt] at hr; rw [List.mem_filter] at hr
  have hr_not : r ∉ gClob := by
    have h2 := hr.2; intro hmem
    have hc : gClob.contains r = true := by simpa [List.contains_iff_mem] using hmem
    rw [hc] at h2; cases h2
  rw [hfr.1 r hr_not]; exact hA.zeroExt32_ok r hr.1

public theorem keepFlagCmp_none (I : Isa) (eqNe : Bool) :
    keepFlagCmp I FlagMask.none eqNe = true := by
  dsimp only [keepFlagCmp]; rw [List.all_eq_true]; intro co _
  cases h : I.gpr.condOfCmp? co with
  | none => rfl
  | some _ => dsimp only [FlagMask.none]; simp [FlagMask.disjoint]
public theorem killFlags_none (I : Isa) (fl : Option FlagFact) :
    killFlags I FlagMask.none fl = fl := by
  cases fl with
  | none => rfl
  | some f => cases f; dsimp only [killFlags]; rw [keepFlagCmp_none, ite_eq_left rfl]

public theorem FlagFactOk.frame {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
    (hfr : T.mach.Frame T.gpr.condReads s s' gClob vClob fClob)
    (hf : fClob = FlagMask.none) {fl : Option FlagFact} (h : FlagFactOk T G s fl) :
    FlagFactOk T G s' fl := by
  cases fl with
  | none => trivial
  | some f =>
    cases f with
    | cmp w lhs rhs eqNe =>
      obtain ⟨hw, va, vb, hva, ha, hvb, hb, hcmp⟩ := h
      refine ⟨hw, va, vb, hva, ha, hvb, hb, fun co cc hco hcc => ?_⟩
      subst hf
      rw [hfr.2.2 cc (by dsimp only [FlagMask.none]; simp [FlagMask.disjoint])]
      exact hcmp co cc hco hcc

public theorem FlagFactOk.kill {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
    (hfr : T.mach.Frame T.gpr.condReads s s' gClob vClob fClob)
    {fl : Option FlagFact} (h : FlagFactOk T G s fl) :
    FlagFactOk T G s' (killFlags T.toIsa fClob fl) := by
  cases fl with
  | none => trivial
  | some f =>
    cases f with
    | cmp w lhs rhs eqNe =>
      dsimp only [killFlags]
      by_cases hk : keepFlagCmp T.toIsa fClob eqNe = true
      · rw [ite_eq_left hk]
        obtain ⟨hw, va, vb, hva, ha, hvb, hb, hcmp⟩ := h
        refine ⟨hw, va, vb, hva, ha, hvb, hb, fun co cc hco hcc => ?_⟩
        dsimp only [keepFlagCmp] at hk
        have hmem : co ∈ (if eqNe then [.eq, .ne]
            else [.eq, .ne, .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge]) := by
          cases eqNe <;> cases co <;> simp at hco ⊢
        have hd := List.all_eq_true.mp hk co hmem; rw [hcc] at hd
        rw [hfr.2.2 cc hd]; exact hcmp co cc hco hcc
      · rw [ite_eq_right hk]; trivial

public theorem symArgScopeOk_mono {nv nv' : Nat} (hle : nv ≤ nv') {sa : SymArg}
    (h : symArgScopeOk nv sa = true) : symArgScopeOk nv' sa = true := by
  cases sa <;> first | rfl | (dsimp only [symArgScopeOk] at h ⊢; rw [Nat.ble_eq] at h ⊢; omega)
public theorem FlagFactScope.mono {nv nv' : Nat} (hle : nv ≤ nv') {fl : Option FlagFact}
    (h : FlagFactScope nv fl) : FlagFactScope nv' fl := by
  cases fl with
  | none => trivial
  | some f => cases f; exact ⟨symArgScopeOk_mono hle h.1, symArgScopeOk_mono hle h.2⟩
public theorem FlagFactOk.tr {G G' : VCtx} {nv : Nat} {s : T.mach.MData} {fl : Option FlagFact}
    (hsub : ∀ p ∈ G, p ∈ G') (hG : ∀ p ∈ G', p ∈ G ∨ nv ≤ p.2.2) (hsc : FlagFactScope nv fl)
    (h : FlagFactOk T G s fl) : FlagFactOk T G' s fl := by
  cases fl with
  | none => trivial
  | some f =>
    cases f with
    | cmp w lhs rhs eqNe =>
      obtain ⟨hw, va, vb, hva, ha, hvb, hb, hcmp⟩ := h
      exact ⟨hw, va, vb, hva.mono hsub, SymBits.tr (mem_grow hG hsc.1) ha,
        hvb.mono hsub, SymBits.tr (mem_grow hG hsc.2) hb, hcmp⟩

public theorem FlagFactScope.kill {I : Isa} {nv : Nat} {fClob : FlagMask} {fl : Option FlagFact}
    (h : FlagFactScope nv fl) : FlagFactScope nv (killFlags I fClob fl) := by
  cases fl with
  | none => trivial
  | some f =>
    cases f with
    | cmp w l r eqNe =>
      dsimp only [killFlags]
      by_cases hk : keepFlagCmp I fClob eqNe = true
      · rw [ite_eq_left hk]; exact h
      · rw [ite_eq_right hk]; trivial

public theorem Agree.setRegs (hA : Agree T G nv st s σ)
    (R : List (SymArg × RegLoc T.Reg T.VReg T.Cond))
    (hR : ∀ p ∈ R, RegLocOk T.mach G s' p.1 p.2 ∧ symArgScopeOk nv p.1 = true)
    {zExt : List T.Reg}
    (hz : ∀ r ∈ zExt, T.mach.getGpr s' r = ((T.mach.getGpr s' r).setWidth 32).setWidth 64)
    (hfl : FlagFactOk T G s' st.flags)
    (scr' : List (T.Reg × BitVec 64)) (hscr : ScrOk T.mach T.frame.scratch scr' s')
    (sa' : Option (ScrAddr T.Reg))
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? sa' s')
    (hsz : SubZextOk T G nv
      { st with regs := R, zeroExt32 := zExt, scrConsts := scr', scrAddr := sa' } s' σ) :
    Agree T G nv
      { st with regs := R, zeroExt32 := zExt, scrConsts := scr', scrAddr := sa' } s' σ :=
  { hA with
    regs := fun p hp => (hR p hp).1, regs_lt := fun p hp => (hR p hp).2, zeroExt32_ok := hz,
    flags_ok := hfl, scrConsts_ok := hscr, scrAddr_ok := hsa, subZext_ok := hsz }

public theorem kill_ok (hA : Agree T G nv st s σ) {gClob : List T.Reg} {vClob : List T.VReg}
    {fClob : FlagMask} (hfr : T.mach.Frame T.gpr.condReads s s' gClob vClob fClob)
    {p : SymArg × RegLoc T.Reg T.VReg T.Cond}
    (hp : p ∈ killRegs T.toIsa gClob vClob fClob st.regs) :
    RegLocOk T.mach G s' p.1 p.2 ∧ symArgScopeOk nv p.1 = true :=
  have h : p ∈ st.regs ∧ keepRegLoc T.toIsa gClob vClob fClob p.2 = true :=
    List.mem_filter.mp hp
  ⟨keepRegLoc_frame hfr h.2 (hA.regs p h.1), hA.regs_lt p h.1⟩

public theorem isMoveGpr_false {saved : List T.Reg} {r : T.Reg} (h1 : r ∉ T.frame.allocatable)
    (h2 : r ∉ saved) (h3 : r ∉ T.frame.argRegs) (h4 : r ∉ T.frame.retRegs)
    (h5 : r ∉ T.frame.scratch) : isMoveGpr T.toIsa saved r = false := by
  dsimp only [isMoveGpr, isAllocGpr]; simp [h1, h2, h3, h4, h5]
public theorem vecWidth?_spec {I : Isa} {t : Ty} {w : SlotWidth} (h : vecWidth? I t = some w) :
    t.size ≤ w.bits ∧ IsVecBankTy t := by
  have go : ∀ t', IsVecBankTy t' → (match I.vec.vecSlotWidth t' with
      | some sw => if Nat.ble t'.size sw.bits then some sw else none | none => none) = some w →
      t'.size ≤ w.bits ∧ IsVecBankTy t' := fun t' ht h => by
    cases hsw : I.vec.vecSlotWidth t' with
    | none => rw [hsw] at h; cases h
    | some sw =>
      rw [hsw] at h; obtain ⟨hb, rfl⟩ := ite_some_none_eq_some h
      exact ⟨Nat.le_of_ble_eq_true hb, ht⟩
  cases t with | pair _ _ | float _ => exact go _ trivial h | _ => cases h

public theorem immVec_vecHolds {t : Ty} {c : Val t} {w : SlotWidth} {bv : BitVec 512}
    (hle : t.size ≤ w.bits)
    (h : bv.setWidth w.bits = ((toBits t c).setWidth 512).setWidth w.bits) : VecHolds bv t c := by
  have h512 : t.size ≤ 512 := Nat.le_trans hle (SlotWidth.bits_le_512 w); refine ⟨h512, ?_⟩
  rw [← BitVec.setWidth_setWidth_of_le bv hle, h, BitVec.setWidth_setWidth_of_le _ hle,
    BitVec.setWidth_setWidth_of_le _ h512, BitVec.setWidth_eq]

public theorem slotWidthEq_iff {a b : SlotWidth} : slotWidthEq a b = true ↔ a = b :=
  ⟨slotWidthEq_eq, fun h => by subst h; cases a <;> rfl⟩
public theorem symArgEq_iff {a b : SymArg} : symArgEq a b = true ↔ a = b :=
  ⟨symArgEq_eq, fun h => by
    subst h
    cases a with
    | var _ => dsimp only [symArgEq]; exact Nat.beq_eq.mpr rfl
    | immBool b => cases b <;> rfl
    | immBits _ _ => dsimp only [symArgEq]; simp
    | immVec _ _ => dsimp only [symArgEq]; simp [slotWidthEq_iff]⟩
public theorem gprHolds_boolImm (b : Bool) : GprHolds (if b then 1#64 else 0#64) .bool b := by
  cases b <;> rfl

public theorem GprSym.ofMatch {w : BitVec 64} {sa' sa : SymArg}
    (hm : symArgMatchesGpr sa' sa = true)
    (h : GprSym G w sa') : GprSym G w sa := by
  dsimp only [symArgMatchesGpr] at hm
  by_cases he : symArgEq sa' sa = true
  · rwa [← symArgEq_eq he]
  · rw [ite_eq_right he] at hm
    cases sa' with
    | immBits w' c =>
      cases sa with
      | immBits wk k =>
        dsimp only at hm
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq] at hm
        obtain ⟨⟨rfl, hk⟩, rfl⟩ := hm
        obtain ⟨_, heq⟩ := h
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at heq; subst heq; exact ⟨hk, rfl⟩
      | immBool b =>
        dsimp only at hm
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨_, heq⟩ := h
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at heq; subst heq; exact gprHolds_boolImm _
      | _ => cases hm
    | _ => cases hm

public theorem vecTy_of_width (hA : Agree T G nv st s σ) {sa : SymArg} {wsa : SlotWidth}
    (hw : symArgWidth st.vecWidths sa = some wsa) : VecTy G sa := by
  cases sa <;> first | trivial | exact fun t v hm => (hA.vw _ _ hw t v hm).2
public theorem isMoveGpr_scratch {saved : List T.Reg} {r : T.Reg} (h : r ∈ T.frame.scratch) :
    isMoveGpr T.toIsa saved r = true := by dsimp only [isMoveGpr]; simp [h]
public theorem isMoveGpr_of_alloc {saved : List T.Reg} {r : T.Reg}
    (h : isAllocGpr T.toIsa saved r = true) :
    isMoveGpr T.toIsa saved r = true := by dsimp only [isMoveGpr]; simp [h]
public theorem Agree.frame (hA : Agree T G nv st s σ) {gClob : List T.Reg} {vClob : List T.VReg}
    {fClob : FlagMask} (hfr : T.mach.Frame T.gpr.condReads s s' gClob vClob fClob)
    (hk : ∀ p ∈ st.regs, keepRegLoc T.toIsa gClob vClob fClob p.2 = true)
    (hz : ∀ r ∈ st.zeroExt32, T.mach.getGpr s' r = ((T.mach.getGpr s' r).setWidth 32).setWidth 64)
    (hf : fClob = FlagMask.none := by rfl)
    (hgs : ∀ r ∈ T.frame.scratch, r ∉ gClob := by simp)
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? st.scrAddr s' := by
      refine scrAddrOk_of_keeps_gen hA.scrAddr_ok (fun a ha sr hsr => ?_)
        (fun _ _ r _ => hfr.1 r (by simp))
      rw [ha] at hA
      have ⟨sr', hsr', hmem, _⟩ := hA.scrAddr_ok
      have hss : sr = sr' := Option.some.inj (hsr.symm.trans hsr')
      subst hss
      exact hfr.1 sr (hgs sr hmem)) :
    Agree T G nv st s' σ := by
  have hR : ∀ p ∈ st.regs, RegLocOk T.mach G s' p.1 p.2 ∧ symArgScopeOk nv p.1 = true :=
    fun p hp => ⟨keepRegLoc_frame hfr (hk p hp) (hA.regs p hp), hA.regs_lt p hp⟩
  exact { hA with
    regs := fun p hp => (hR p hp).1, regs_lt := fun p hp => (hR p hp).2, zeroExt32_ok := hz,
    flags_ok := hA.flags_ok.frame hfr hf,
    scrConsts_ok := scrOk_frame hgs hfr.1 hA.scrConsts_ok,
    scrAddr_ok := hsa,
    subZext_ok := fun y m c1 hsf => by
      obtain ⟨hy, hm, hnd, vx, hG, hReg, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
      refine ⟨hy, hm, hnd, vx, hG, fun p hp heq => ?_, hSg, hSz⟩
      refine ⟨fun r hr => ?_, (hReg p hp heq).2⟩
      have hnr : r ∉ gClob := by
        have hkp := hk p hp; rcases hr with h | h <;>
          (rw [h] at hkp; dsimp only [keepRegLoc] at hkp; simpa using hkp)
      rw [hfr.1 r hnr]
      exact (hReg p hp heq).1 r hr }

public theorem mem_gprTaggedEntries {I : Isa} {r : I.Reg}
    {R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)}
    {sa : SymArg} {z : Bool} (h : (sa, z) ∈ gprTaggedEntries r R) :
    (sa, if z then RegLoc.gprZ r else .gpr r) ∈ R := by
  dsimp only [gprTaggedEntries] at h; rw [List.mem_filterMap] at h
  obtain ⟨⟨sa', rl⟩, hm, he⟩ := h
  cases rl with
  | gpr r' =>
    obtain ⟨hr, he⟩ := ite_some_none_eq_some he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩; cases beq_iff_eq.mp hr; exact hm
  | gprZ r' =>
    obtain ⟨hr, he⟩ := ite_some_none_eq_some he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩; cases beq_iff_eq.mp hr; exact hm
  | _ => cases he

public theorem mem_flagEntries {I : Isa} {c : I.Cond}
    {R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)}
    {sa : SymArg} (h : sa ∈ flagEntries c R) : (sa, RegLoc.flag c) ∈ R := by
  dsimp only [flagEntries] at h; rw [List.mem_filterMap] at h
  obtain ⟨⟨sa', rl⟩, hm, he⟩ := h
  cases rl with
  | flag c' =>
    obtain ⟨hc, rfl⟩ := ite_some_none_eq_some he
    cases beq_iff_eq.mp hc; exact hm
  | _ => cases he

public theorem mem_vecEntries {I : Isa} {vw : Trie SlotWidth} {w : SlotWidth} {v : I.VReg}
    {R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)} {sa : SymArg}
    (h : sa ∈ vecEntries vw w v R) :
    (sa, RegLoc.vec v) ∈ R ∧ ∃ wsa, symArgWidth vw sa = some wsa ∧ wsa.bits ≤ w.bits := by
  dsimp only [vecEntries] at h; rw [List.mem_filterMap] at h
  obtain ⟨⟨sa', rl⟩, hm, he⟩ := h
  cases rl with
  | vec v' =>
    dsimp only at he
    by_cases hv : (v' == v) = true
    · rw [ite_eq_left hv] at he
      cases beq_iff_eq.mp hv
      cases hw : symArgWidth vw sa' with
      | none => rw [hw] at he; cases he
      | some wsa =>
        rw [hw] at he; dsimp only at he
        obtain ⟨hle, rfl⟩ := ite_some_none_eq_some he
        exact ⟨hm, wsa, hw, Nat.le_of_ble_eq_true hle⟩
    · rw [ite_eq_right hv] at he; cases he
  | _ => cases he

public theorem VecSym.setW {sw : SlotWidth} {bv bv' : BitVec 512} {sa : SymArg}
    (he : bv'.setWidth sw.bits = bv.setWidth sw.bits)
    (h : VecSym G sw bv sa) : VecSym G sw bv' sa := by
  cases sa with
  | var x =>
    exact fun t v hm => ⟨(h t v hm).1, VecHolds.of_setWidth_eq (h t v hm).1 he (h t v hm).2⟩
  | immVec w c =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, by
      rw [← BitVec.setWidth_setWidth_of_le bv' h1, he, BitVec.setWidth_setWidth_of_le bv h1, h2]⟩
  | _ => exact h
public theorem VecSym.widen {sw sw' : SlotWidth} {bv : BitVec 512} {sa : SymArg}
    (hle : sw.bits ≤ sw'.bits) (h : VecSym G sw bv sa) : VecSym G sw' bv sa := by
  cases sa with
  | var x => exact fun t v hm => ⟨Nat.le_trans (h t v hm).1 hle, (h t v hm).2⟩
  | immVec w c => exact ⟨Nat.le_trans h.1 hle, h.2⟩
  | _ => exact h
public theorem VecSym.narrow (hA : Agree T G nv st s σ) {sw w wsa : SlotWidth} {bv : BitVec 512}
    {sa : SymArg} (hw : symArgWidth st.vecWidths sa = some wsa) (hle : wsa.bits ≤ w.bits)
    (h : VecSym G sw bv sa) : VecSym G w bv sa := by
  cases sa with
  | var x => exact fun t v hm => ⟨Nat.le_trans (hA.vw x wsa hw t v hm).1 hle, (h t v hm).2⟩
  | immVec w' c => cases hw; exact ⟨hle, h.2⟩
  | _ => cases hw

public theorem FlagSym.toGpr {b : Bool} {w : BitVec 64} {sa : SymArg} (hb : GprHolds w .bool b)
    (h : FlagSym G b sa) : GprSym G w sa := by
  cases sa with
  | var x =>
    intro t v hm
    have h1 := h t v hm
    cases t with
    | bool => dsimp only [FlagHolds] at h1; subst h1; exact hb
    | _ => exact h1.elim
  | immBool b' => dsimp only [FlagSym] at h; subst h; exact hb
  | _ => exact h.elim

/-- The frame memory outside slots `[i, i + k)`. -/
public abbrev Rest (T : Target) (hints : T.toIsa.Hints) (s₀ : T.mach.MData) (ra : T.mach.Addr)
    (n : Nat) (Rf : Mem 64 → Prop) (m : Mem 64) (σ : List (BitVec 64)) (i k : Nat)
    (zl : Bool := false) : Mem 64 → Prop :=
  Eq m ⋆ ((array64 (baseZ T hints s₀ zl) (σ.take i) ⋆
    array64 (baseZ T hints s₀ zl + BitVec.ofNat 64 (8 * (i + k))) (σ.drop (i + k))) ⋆
      FrZ T hints s₀ ra n Rf zl)

public theorem Inv.window {zl : Bool} (hI : Inv T hints s₀ ra n Rf m s σ zl) {i k : Nat}
    (h : i + k ≤ σ.length) : T.mach.mem s =⋆ array64
    (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 (8 * i)) (slice σ i k) ⋆
      Rest T hints s₀ ra n Rf m σ i k zl := by
  obtain ⟨-, hsp, -, hmem, -, -, -⟩ := hI
  have e := array64_splice_eq (baseZ T hints s₀ zl) (σ.take i) (slice σ i k) (σ.drop (i + k))
  rw [List.length_take_of_le (by omega), slice_length h] at e
  rw [← splice_slice (σ := σ) (i := i) (k := k)] at hmem
  rw [show splice σ i k (slice σ i k) = σ.take i ++ slice σ i k ++ σ.drop (i + k) from rfl, e]
    at hmem
  rw [hsp]; dsimp only [Rest]; exact sep_cast hmem (by ac_rfl)

public theorem Inv.unwindow {zl : Bool} {σ ws : List (BitVec 64)}
    (hI : Inv T hints s₀ ra n Rf m s σ zl) {i k : Nat} (h : i + k ≤ σ.length)
    (hw : ws.length = k)
    (hmem : T.mach.mem s' =⋆ array64 (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 (8 * i)) ws ⋆
      Rest T hints s₀ ra n Rf m σ i k zl)
    (hg : ∀ r, r ∉ T.frame.scratch → T.mach.getGpr s' r = T.mach.getGpr s r) :
    Inv T hints s₀ ra n Rf m s' (splice σ i k ws) zl := by
  obtain ⟨hl, hsp, hcs, -, hsv, hnd, hzl⟩ := hI
  refine ⟨by rw [length_splice h hw, hl], ?_, fun r hr hns => ?_, ?_, hsv, hnd, fun h => ?_⟩
  · rw [hg _ T.frameSpec.sp_disj.1]; exact hsp
  · rw [hg r fun hs => (T.frameSpec.scratch_disj r hs).2.1 hr]; exact hcs r hr hns
  · have e := array64_splice_eq (baseZ T hints s₀ zl) (σ.take i) ws (σ.drop (i + k))
    rw [List.length_take_of_le (by omega), hw] at e
    show (Eq m ⋆ (array64 (baseZ T hints s₀ zl) (σ.take i ++ ws ++ σ.drop (i + k)) ⋆
      FrZ T hints s₀ ra n Rf zl)) (T.mach.mem s')
    rw [e]; rw [hsp] at hmem; dsimp only [Rest] at hmem; exact sep_cast hmem (by ac_rfl)
  · obtain ⟨htot, hra⟩ := hzl h
    exact ⟨htot, T.frameSpec.raReg_of_raRegs s s' ra
      (fun r hr => hg r (T.frameSpec.ra_disj r hr).2.1) hra⟩

public theorem Agree.writeSlot (hA : Agree T G nv st s σ) {i k : Nat} (h : i + k ≤ σ.length)
    {ws : List (BitVec 64)} (hw : ws.length = k) {E : SlotEntry}
    (hE : SlotOk G (splice σ i k ws) i E) (hEs : ∀ sa ∈ E.sas, symArgScopeOk nv sa = true)
    (hEsz : ∀ y m c1 (vx : BitVec m), st.subZext.find? y = some (m, c1) →
      (∀ p ∈ st.regs, p.1 = .var y →
        (∀ r, p.2 = .gpr r ∨ p.2 = .gprZ r →
          (T.mach.getGpr s r).setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) ∧
        (∀ c, p.2 ≠ .flag c)) →
      (∀ sas, E = .gpr sas → .var y ∈ sas →
        ∃ w, (splice σ i k ws)[i]? = some w ∧
          w.setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) ∧
      (∀ sas, E = .gprZ sas → (∃ z, (.var y, z) ∈ sas) →
        ∃ w, (splice σ i k ws)[i]? = some w ∧
          w.setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32)) :
    Agree T G nv { st with slots := (clearSlotRange i k st.slots).insert i E } s
      (splice σ i k ws) := by
  refine { hA with
    slots := fun j se hj => ?_, slots_lt := fun j se hj => ?_,
    subZext_ok := fun y m c1 hsf => ?_ }
  · by_cases hji : j = i
    · subst hji; rw [Trie.find?_insert_self] at hj; cases hj; exact hE
    · rw [Trie.find?_insert_ne _ _ hji] at hj
      obtain ⟨h1, h2⟩ := clearSlotRange_find hj
      exact (hA.slots j se h1).splice h hw h2
  · by_cases hji : j = i
    · subst hji; rw [Trie.find?_insert_self] at hj; cases hj; exact hEs
    · rw [Trie.find?_insert_ne _ _ hji] at hj; exact hA.slots_lt j se (clearSlotRange_sub hj)
  · obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
    refine ⟨hy, hm, hnd, vx, hG, hR, fun j sas hj hsa => ?_, fun j sas hj hsa => ?_⟩
    · by_cases hji : j = i
      · subst hji; rw [Trie.find?_insert_self] at hj
        exact (hEsz y m c1 vx hsf hR).1 sas (Option.some.inj hj) hsa
      · rw [Trie.find?_insert_ne _ _ hji] at hj
        obtain ⟨h1, h2⟩ := clearSlotRange_find hj
        dsimp only [SlotEntry.slots] at h2
        rw [getElem?_splice_disj h hw (by omega)]
        exact hSg j sas h1 hsa
    · by_cases hji : j = i
      · subst hji; rw [Trie.find?_insert_self] at hj
        exact (hEsz y m c1 vx hsf hR).2 sas (Option.some.inj hj) hsa
      · rw [Trie.find?_insert_ne _ _ hji] at hj
        obtain ⟨h1, h2⟩ := clearSlotRange_find hj
        dsimp only [SlotEntry.slots] at h2
        rw [getElem?_splice_disj h hw (by omega)]
        exact hSz j sas h1 hsa

/-- Machine-level framing of `Agree`: dropping clobbered facts. -/
public theorem Agree.kill {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s s' : T.mach.MData}
    {σ : List (BitVec 64)} {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
    (hA : Agree T G nv st s σ) (hfr : T.mach.Frame T.gpr.condReads s s' gClob vClob fClob) :
    Agree T G nv { st with
      regs := killRegs T.toIsa gClob vClob fClob st.regs
      zeroExt32 := killZeroExt gClob st.zeroExt32
      flags := killFlags T.toIsa fClob st.flags
      scrConsts := []
      scrAddr := none } s' σ :=
  { hA with
    regs := fun _ hp => (kill_ok hA hfr hp).1
    regs_lt := fun _ hp => (kill_ok hA hfr hp).2
    zeroExt32_ok := zeroExt32_frame hA hfr
    flags_ok := hA.flags_ok.kill hfr
    flags_lt := hA.flags_lt.kill
    scrConsts_ok := scrOk_nil _ _ _
    scrAddr_ok := trivial
    subZext_ok := fun y m c1 hsf => by
      obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
      refine ⟨hy, hm, hnd, vx, hG, fun p hp heq => ?_, hSg, hSz⟩
      have hp0 : p ∈ st.regs ∧ keepRegLoc T.toIsa gClob vClob fClob p.2 = true :=
        List.mem_filter.mp hp
      refine ⟨fun r hr => ?_, (hR p hp0.1 heq).2⟩
      have hnr : r ∉ gClob := by
        have hkp := hp0.2; rcases hr with h | h <;>
          (rw [h] at hkp; dsimp only [keepRegLoc] at hkp; simpa using hkp)
      rw [hfr.1 r hnr]
      exact (hR p hp0.1 heq).1 r hr }

/-- `Agree` is stable when the value context grows by binders at or above `nv`; the vector-width
trie may simultaneously gain entries for those new binders. -/
public theorem Agree.extend {G G' : VCtx} {nv nv' : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) (hle : nv ≤ nv')
    (hG : ∀ p ∈ G', p ∈ G ∨ nv ≤ p.2.2) (hG' : ∀ p ∈ G', p.2.2 < nv') (hsub : ∀ p ∈ G, p ∈ G')
    (huniq : ∀ {t : Ty} {x : Nat} {v₁ v₂ : Val t}, ⟨t, v₁, x⟩ ∈ G' → ⟨t, v₂, x⟩ ∈ G' → v₁ = v₂)
    {vw' : Trie SlotWidth} (hvw0 : ∀ x < nv, vw'.find? x = st.vecWidths.find? x)
    (hvw : ∀ x w, vw'.find? x = some w → nv ≤ x →
      x < nv' ∧ ∀ t v, ⟨t, v, x⟩ ∈ G' → t.size ≤ w.bits ∧ IsVecBankTy t)
    (hty : ∀ p ∈ G', nv ≤ p.2.2 → vw'.find? p.2.2 = none → ¬IsVecBankTy p.1) :
    Agree T G' nv' { st with vecWidths := vw' } s σ where
  ctx_lt := hG'
  ctx_uniq := huniq
  regs p hp := RegLocOk.tr (mem_grow hG (hA.regs_lt p hp)) (hA.regs p hp)
  slots i se h :=
    SlotOk.tr (fun sa hsa => mem_grow hG (hA.slots_lt i se h sa hsa)) (hA.slots i se h)
  defs x d h := DefOk.grow hG hsub (hA.defs_lt x d h) (hA.defs x d h)
  vw x w h t v hm := by
    by_cases hx : x < nv
    · rw [hvw0 x hx] at h
      exact hA.vw x w h t v (mem_grow hG (sa := .var x)
        (by dsimp only [symArgScopeOk]; rw [Nat.ble_eq]; omega) x rfl t v hm)
    · exact (hvw x w h (by omega)).2 t v hm
  regs_lt p hp := symArgScopeOk_mono hle (hA.regs_lt p hp)
  slots_lt i se h sa hsa := symArgScopeOk_mono hle (hA.slots_lt i se h sa hsa)
  defs_lt x d h := Nat.lt_of_lt_of_le (hA.defs_lt x d h) hle
  vw_lt x w h := by
    by_cases hx : x < nv
    · omega
    · exact (hvw x w h (by omega)).1
  vt x t v hm hn := by
    rcases hG _ hm with h | h
    · have hx : x < nv := hA.ctx_lt _ h; rw [hvw0 x hx] at hn; exact hA.vt x t v h hn
    · exact hty _ hm h hn
  zeroExt32_ok := hA.zeroExt32_ok
  flags_ok := hA.flags_ok.tr hsub hG hA.flags_lt
  flags_lt := hA.flags_lt.mono hle
  scrConsts_ok := hA.scrConsts_ok
  scrAddr_ok := hA.scrAddr_ok
  subZext_ok y m c1 hsf := by
    obtain ⟨hy, hm, hnd, vx, hG0, hR, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
    refine ⟨Nat.lt_of_lt_of_le hy hle, hm, hnd, vx,
      ⟨fun t v hmG => ?_, fun v hmG => ?_⟩, hR, hSg, hSz⟩
    · exact hG0.1 t v ((hG ⟨t, v, y⟩ hmG).resolve_right (by dsimp only; omega))
    · exact hG0.2 v ((hG ⟨.bits m, v, y⟩ hmG).resolve_right (by dsimp only; omega))

/-- `Inv` survives register writes outside `allocatable ∪ saved ∪ arg ∪ ret ∪ scratch`. -/
public theorem Inv.keep {zl : Bool} {m : Mem 64} {s s' : T.mach.MData} {σ : List (BitVec 64)}
    (hI : Inv T hints s₀ ra n Rf m s σ zl) (hm : T.mach.mem s' = T.mach.mem s)
    (hs : ∀ r, isMoveGpr T.toIsa hints.saved r = false → T.mach.getGpr s' r = T.mach.getGpr s r) :
    Inv T hints s₀ ra n Rf m s' σ zl := by
  obtain ⟨hl, hsp, hcs, hmem, hsv, hnd, hzl⟩ := hI
  have sd := T.frameSpec.sp_disj
  refine ⟨hl, ?_, fun r hr hns => ?_, by rw [hm]; exact hmem, hsv, hnd, fun h => ?_⟩
  · rw [hs _ (isMoveGpr_false sd.2.1 (fun h => sd.2.2.1 (hsv _ h)) sd.2.2.2.1 sd.2.2.2.2.1 sd.1)]
    exact hsp
  · have cd := T.frameSpec.cs_disj r hr
    rw [hs r (isMoveGpr_false cd.1 hns cd.2.1 cd.2.2 fun h =>
      (T.frameSpec.scratch_disj r h).2.1 hr)]
    exact hcs r hr hns
  · obtain ⟨htot, hra⟩ := hzl h
    refine ⟨htot, T.frameSpec.raReg_of_raRegs s s' ra (fun r hr => ?_) hra⟩
    have rd := T.frameSpec.ra_disj r hr
    exact hs r (isMoveGpr_false rd.1 (fun h => rd.2.2.1 (hsv r h))
      rd.2.2.2.1 rd.2.2.2.2 rd.2.1)

public theorem not_scratch_of_isAllocGpr (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved)
    {r : T.Reg} (h : isAllocGpr T.toIsa hints.saved r = true) : r ∉ T.frame.scratch := by
  intro hr
  have sd := T.frameSpec.scratch_disj r hr
  dsimp only [isAllocGpr] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with ((h | h) | h) | h
  · exact sd.1 h
  · exact sd.2.1 (hsv r h)
  · exact sd.2.2.1 h
  · exact sd.2.2.2 h

public theorem not_vecScratch_of_isAllocVec {v : T.VReg} (h : isAllocVec T.toIsa v = true) :
    v ∉ T.vec.vecScratch := by
  intro hv
  have sd := T.vecSpec.vecScratch_disj v hv
  dsimp only [isAllocVec] at h
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h; rcases h with (h | h) | h
  · exact sd.1 h
  · exact sd.2.1 h
  · exact sd.2.2 h

public theorem inv_of_frame {zl : Bool} (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hm : T.mach.mem s' = T.mach.mem s) {gC : List T.Reg}
    (hk : T.mach.KeepsGpr s s' gC) (hgc : ∀ r ∈ gC, isMoveGpr T.toIsa hints.saved r = true) :
    Inv T hints s₀ ra n Rf m s' σ zl :=
  Inv.keep hI hm fun r hr => hk r fun h => by rw [hgc r h] at hr; cases hr

public theorem spOk_of_inv (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp)) {m : Mem 64}
    {s : T.mach.MData} {σ : List (BitVec 64)} {zl : Bool}
    (hI : Inv T hints s₀ ra n Rf m s σ zl) (hns : 0 < hints.nslots) :
    T.frameSpec.spOk (T.mach.getGpr s T.frame.sp) := by
  cases zl with
  | false => rw [hI.2.1]; exact T.frameSpec.spOk_frame _ _ hspE
  | true =>
    have h0 := (hI.2.2.2.2.2.2 rfl).1
    have hle := hints_nslots_le_totalSlots hints
    omega

public theorem Agree.addKillZ (hA : Agree T G nv st s σ)
    {gC : List T.Reg} {vC : List T.VReg} {fC : FlagMask}
    (hfr : T.mach.Frame T.gpr.condReads s s' gC vC fC)
    (L : List (SymArg × RegLoc T.Reg T.VReg T.Cond))
    (hL : ∀ p ∈ L, RegLocOk T.mach G s' p.1 p.2 ∧ symArgScopeOk nv p.1 = true)
    (zExt : List T.Reg)
    (hz : ∀ r ∈ zExt, T.mach.getGpr s' r = ((T.mach.getGpr s' r).setWidth 32).setWidth 64)
    (hf : fC = FlagMask.none := by rfl)
    (scr' : List (T.Reg × BitVec 64)) (hscr : ScrOk T.mach T.frame.scratch scr' s')
    (sa' : Option (ScrAddr T.Reg))
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? sa' s')
    (hLsz : ∀ p ∈ L, ∀ y m c1 (vx : BitVec m), p.1 = .var y → st.subZext.find? y = some (m, c1) →
      (∀ p' ∈ st.regs, p'.1 = .var y →
        (∀ r, p'.2 = .gpr r ∨ p'.2 = .gprZ r →
          (T.mach.getGpr s r).setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) ∧
        (∀ c, p'.2 ≠ .flag c)) →
      (∀ i sas, st.slots.find? i = some (.gpr sas) → .var y ∈ sas →
        ∃ w, σ[i]? = some w ∧ w.setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) →
      (∀ i sas, st.slots.find? i = some (.gprZ sas) → (∃ z, (.var y, z) ∈ sas) →
        ∃ w, σ[i]? = some w ∧ w.setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) →
      (∀ r, p.2 = .gpr r ∨ p.2 = .gprZ r →
        (T.mach.getGpr s' r).setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) ∧
      (∀ c, p.2 ≠ .flag c)) :
    Agree T G nv { st with
      regs := L ++ killRegs T.toIsa gC vC fC st.regs
      zeroExt32 := zExt
      scrConsts := scr'
      scrAddr := sa' } s' σ :=
  hA.setRegs _ (fun p hp => (List.mem_append.mp hp).elim (hL p) (kill_ok hA hfr)) hz
    (hA.flags_ok.frame hfr hf) scr' hscr sa' hsa fun y m c1 hsf => by
      obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
      refine ⟨hy, hm, hnd, vx, hG, fun p hp heq => ?_, hSg, hSz⟩
      rcases List.mem_append.mp hp with hpL | hpK
      · exact hLsz p hpL y m c1 vx heq hsf hR hSg hSz
      · have hp0 : p ∈ st.regs ∧ keepRegLoc T.toIsa gC vC fC p.2 = true :=
          List.mem_filter.mp hpK
        refine ⟨fun r hr => ?_, (hR p hp0.1 heq).2⟩
        have hnr : r ∉ gC := by
          have hkp := hp0.2
          rcases hr with hrl | hrl <;>
            (rw [hrl] at hkp; dsimp only [keepRegLoc] at hkp; simpa using hkp)
        rw [hfr.1 r hnr]
        exact (hR p hp0.1 heq).1 r hr

public theorem Agree.addKill (hA : Agree T G nv st s σ)
    {gC : List T.Reg} {vC : List T.VReg} {fC : FlagMask}
    (hfr : T.mach.Frame T.gpr.condReads s s' gC vC fC)
    (L : List (SymArg × RegLoc T.Reg T.VReg T.Cond))
    (hL : ∀ p ∈ L, RegLocOk T.mach G s' p.1 p.2 ∧ symArgScopeOk nv p.1 = true)
    (hf : fC = FlagMask.none := by rfl)
    (hLsz : ∀ p ∈ L, ∀ y m c1 (vx : BitVec m), p.1 = .var y → st.subZext.find? y = some (m, c1) →
      (∀ p' ∈ st.regs, p'.1 = .var y →
        (∀ r, p'.2 = .gpr r ∨ p'.2 = .gprZ r →
          (T.mach.getGpr s r).setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) ∧
        (∀ c, p'.2 ≠ .flag c)) →
      (∀ i sas, st.slots.find? i = some (.gpr sas) → .var y ∈ sas →
        ∃ w, σ[i]? = some w ∧ w.setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) →
      (∀ i sas, st.slots.find? i = some (.gprZ sas) → (∃ z, (.var y, z) ∈ sas) →
        ∃ w, σ[i]? = some w ∧ w.setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) →
      (∀ r, p.2 = .gpr r ∨ p.2 = .gprZ r →
        (T.mach.getGpr s' r).setWidth 32 = vx.setWidth 32 - (c1.truncate m).setWidth 32) ∧
      (∀ c, p.2 ≠ .flag c)) :
    Agree T G nv { st with
      regs := L ++ killRegs T.toIsa gC vC fC st.regs
      zeroExt32 := killZeroExt gC st.zeroExt32
      scrConsts := []
      scrAddr := none } s' σ :=
  hA.addKillZ hfr L hL _ (zeroExt32_frame hA hfr) hf [] (scrOk_nil _ _ _) none trivial hLsz

public theorem moveCons {saved : List T.Reg} {d : T.Reg} (hd : isMoveGpr T.toIsa saved d = true) :
    ∀ r ∈ d :: T.frame.scratch, isMoveGpr T.toIsa saved r = true := fun _ hr =>
  (List.mem_cons.mp hr).elim (fun h => h ▸ hd) isMoveGpr_scratch

/-- Peel the guard of an `execMove` equation. -/
local macro "peel " he:ident : tactic =>
  `(tactic| (dsimp only [execMove] at $he:ident
             obtain ⟨_, $he:ident⟩ := ite_none_eq_some $he:ident))
/-- Peel the guard of an `execMove` equation, naming the simplified guard `hg : t`. -/
local macro "peel " he:ident hg:ident " : " t:term : tactic =>
  `(tactic| (dsimp only [execMove] at $he:ident
             obtain ⟨$hg:ident, $he:ident⟩ := ite_none_eq_some $he:ident
             replace $hg:ident : $t := by simpa using $hg:ident))
/-- Substitute `some (c, st') = some (_, _)`. -/
local macro "fin " he:ident : tactic =>
  `(tactic| (
    simp only [Option.some.injEq, Prod.mk.injEq] at $he:ident
    obtain ⟨h₁, h₂⟩ := $he:ident; subst h₁ h₂))

public theorem execMove_ok {zl : Bool}
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp))
    {mv : T.toIsa.Move} {st st' : SymState T.toIsa} {deadHint : Bool}
    {c : List T.Directive} {k : Nat}
    (he : execMove T.toIsa hints.nslots hints.saved mv st deadHint = some (c, st'))
    (hc : c.IsInfixAt (T.mach.prog host) k) (hA : Agree T G nv st s σ)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (kont : ∀ s' σ', Agree T G nv st' s' σ' → Inv T hints s₀ ra n Rf m s' σ' zl →
      T.mach.Run host (k + c.length) s' post)
    : T.mach.Run host k s post := by
  have hsv := hI.2.2.2.2.1
  have hscr : ∀ r ∈ T.frame.scratch, isMoveGpr T.toIsa hints.saved r = true :=
    fun _ h => isMoveGpr_scratch h
  have rsc : ∀ {sa rl}, (sa, rl) ∈ st.regs → symArgScopeOk nv sa = true := fun h => hA.regs_lt _ h
  cases mv with
  | mov d r =>
    peel he hg : isMoveGpr T.toIsa hints.saved d = true
    by_cases hdrb : (d == r) = true
    · rw [ite_eq_left hdrb] at he; fin he; obtain rfl := beq_iff_eq.mp hdrb
      refine T.gprSpec.mov_spec hc fun s1 ⟨hd1, hm1⟩ hfr =>
        kont s1 σ ?_ (inv_of_frame hI hm1 hfr.1 (by simpa using hg))
      refine hA.frame (gClob := []) ⟨fun q _ => ?_, hfr.2.1, hfr.2.2⟩
        (fun ⟨_, rl⟩ _ => by cases rl <;> (dsimp only [keepRegLoc]; simp)) (fun q hq => ?_)
        (hsa := scrAddrOk_of_keeps_gen hA.scrAddr_ok
          (fun _ _ sr _ => if hq : sr = d then hq ▸ hd1 else hfr.1 sr (by simpa using hq))
          (fun _ _ q _ => if hq : q = d then hq ▸ hd1 else hfr.1 q (by simpa using hq)))
      · exact if hq : q = d then hq ▸ hd1 else hfr.1 q (by simpa using hq)
      · rw [if hq_eq : q = d then hq_eq ▸ hd1 else hfr.1 q (by simpa using hq_eq)]
        exact hA.zeroExt32_ok q hq
    · rw [ite_eq_right hdrb] at he; fin he
      refine T.gprSpec.mov_spec hc fun s1 ⟨hd1, hm1⟩ hfr => ?_
      have hzExt : ∀ q ∈ (if st.zeroExt32.contains r = true then
            d :: killZeroExt [d] st.zeroExt32 else killZeroExt [d] st.zeroExt32),
          T.mach.getGpr s1 q = ((T.mach.getGpr s1 q).setWidth 32).setWidth 64 := by
        intro q hq; by_cases hcr : st.zeroExt32.contains r = true
        · rw [ite_eq_left hcr] at hq; rcases List.mem_cons.mp hq with rfl | hq'
          · rw [hd1]; exact hA.zeroExt32_ok r (List.contains_iff_mem.mp hcr)
          · exact zeroExt32_frame hA hfr q hq'
        · rw [ite_eq_right hcr] at hq; exact zeroExt32_frame hA hfr q hq
      refine kont s1 σ (hA.addKillZ hfr _ (fun p hp => ?_) _ hzExt (by rfl)
          (moveKeepsScr T.toIsa (.mov d r) st.scrConsts)
          (scrOk_moveKeepsScr hfr.1 hA.scrConsts_ok)
          (moveKeepsScrAddr T.toIsa (.mov d r) st.scrAddr)
          (scrAddrOk_moveKeeps hA.scrAddr_ok hfr)
          (fun p hp y m c1 vx heq _ hR _ _ => by
            obtain ⟨⟨sa, z⟩, hsa, rfl⟩ := List.mem_map.mp hp; dsimp only at heq; subst heq
            have hr0 := (hR _ (mem_gprTaggedEntries hsa) rfl).1 r (by cases z <;> simp)
            refine ⟨fun r' hr' => ?_, by cases z <;> intro c hc <;> cases hc⟩
            cases z <;> (rcases hr' with h | h <;> cases h; rw [hd1]; exact hr0)))
        (inv_of_frame hI hm1 hfr.1 (by simpa using hg))
      obtain ⟨⟨sa, z⟩, hsa, rfl⟩ := List.mem_map.mp hp
      have hm := hA.regs _ (mem_gprTaggedEntries hsa)
      have hsc := rsc (mem_gprTaggedEntries hsa)
      cases z
      · exact ⟨by show GprSym G (T.mach.getGpr s1 d) sa; rw [hd1]; exact hm, hsc⟩
      · exact ⟨by show GprSym G (T.mach.getGpr s1 d) sa ∧ SymZ G (T.mach.getGpr s1 d) sa
                  rw [hd1]; exact hm, hsc⟩
  | movi d c =>
    peel he hg : isMoveGpr T.toIsa hints.saved d = true; fin he
    refine execMovi_spec hc fun s1 ⟨hd1, hm1⟩ hfr => ?_
    have hzExt : ∀ q ∈ (if (BitVec.setWidth 64 (BitVec.setWidth 32 c) == c) = true then
        d :: killZeroExt (d :: T.frame.scratch) st.zeroExt32
      else killZeroExt (d :: T.frame.scratch) st.zeroExt32),
        T.mach.getGpr s1 q = ((T.mach.getGpr s1 q).setWidth 32).setWidth 64 := by
      intro q hq; by_cases hc_z : (BitVec.setWidth 64 (BitVec.setWidth 32 c) == c) = true
      · rw [ite_eq_left hc_z] at hq; rcases List.mem_cons.mp hq with rfl | hq'
        · rw [hd1]; exact (beq_iff_eq.mp hc_z).symm
        · exact zeroExt32_frame hA hfr q hq'
      · rw [ite_eq_right hc_z] at hq; exact zeroExt32_frame hA hfr q hq
    have hK := hA.kill (gClob := d :: T.frame.scratch) (vClob := [])
      (fClob := (execMovi T.toIsa st deadHint d c).2) hfr
    have hfl_eq : (if (execMovi T.toIsa st deadHint d c).2 == FlagMask.none then st.flags
        else killFlags T.toIsa (execMovi T.toIsa st deadHint d c).2 st.flags) =
        killFlags T.toIsa (execMovi T.toIsa st deadHint d c).2 st.flags := by
      by_cases hf : (execMovi T.toIsa st deadHint d c).2 = FlagMask.none <;>
        simp [hf, killFlags_none]
    refine kont s1 σ (by
      rw [hfl_eq]
      exact hK.setRegs _ (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨⟨Nat.le_refl _, by show (T.mach.getGpr s1 d).setWidth 64 = _; rw [hd1]⟩, rfl⟩
        · exact kill_ok hA hfr hp') hzExt hK.flags_ok [] (scrOk_nil _ _ _) none trivial (by
        intro y m c1 hsf; obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hK.subZext_ok y m c1 hsf
        refine ⟨hy, hm, hnd, vx, hG, fun p hp heq => ?_, hSg, hSz⟩
        exact (List.mem_cons.mp hp).elim (fun h => by subst h; cases heq)
          (fun hp' => hR p hp' heq)))
      (inv_of_frame hI hm1 hfr.1 (moveCons hg))
  | ld d i =>
    peel he hg : isAllocGpr T.toIsa hints.saved d = true ∧ i + 1 ≤ hints.nslots; fin he
    have hsp := spOk_of_inv hspE hI (by omega)
    have hi : i < σ.length := by rw [hI.1]; omega
    have hw := hI.window (i := i) (k := 1) (by omega)
    rw [slice_one hi, array64_single] at hw
    refine T.frameSpec.slotLd_spec (not_scratch_of_isAllocGpr hsv hg.1) hsp hw hc
      fun s1 ⟨hd1, hm1⟩ hfr =>
        kont s1 σ (hA.addKill hfr _ (fun p hp => ?_) (by rfl)
          fun p hp y m c1 vx heq _ _ hSg hSz => ?_)
          (inv_of_frame hI hm1 hfr.1 (moveCons (isMoveGpr_of_alloc hg.1)))
    · cases hf : st.slots.find? i with
      | none => rw [hf] at hp; cases hp
      | some se =>
        rw [hf] at hp; cases se with
        | gpr sas =>
          obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hp; obtain ⟨x, hx, hall⟩ := hA.slots i _ hf
          rw [List.getElem?_eq_getElem hi] at hx; cases hx
          exact ⟨by show GprSym G (T.mach.getGpr s1 d) sa; rw [hd1]; exact hall sa hsa,
            hA.slots_lt i _ hf sa hsa⟩
        | gprZ sas =>
          obtain ⟨⟨sa, z⟩, hsa, rfl⟩ := List.mem_map.mp hp; obtain ⟨x, hx, hall⟩ := hA.slots i _ hf
          rw [List.getElem?_eq_getElem hi] at hx; cases hx
          have hsc := hA.slots_lt i _ hf sa (List.mem_map.mpr ⟨(sa, z), hsa, rfl⟩)
          cases z
          · exact ⟨by show GprSym G (T.mach.getGpr s1 d) sa; rw [hd1]; exact (hall _ hsa).1, hsc⟩
          · exact ⟨by show GprSym G (T.mach.getGpr s1 d) sa ∧ SymZ G (T.mach.getGpr s1 d) sa
                      rw [hd1]; exact ⟨(hall _ hsa).1, (hall _ hsa).2 rfl⟩, hsc⟩
        | vec _ _ => cases hp
    · cases hf : st.slots.find? i with
      | none => rw [hf] at hp; cases hp
      | some se =>
        rw [hf] at hp; cases se with
        | gpr sas =>
          obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hp; dsimp only at heq; subst heq
          obtain ⟨w, hw', hw32⟩ := hSg i sas hf hsa
          rw [List.getElem?_eq_getElem hi] at hw'; cases hw'
          exact ⟨fun r hr => by rcases hr with h | h <;> cases h; rw [hd1]; exact hw32,
            fun c hc => by cases hc⟩
        | gprZ sas =>
          obtain ⟨⟨sa, z⟩, hsa, rfl⟩ := List.mem_map.mp hp; dsimp only at heq; subst heq
          obtain ⟨w, hw', hw32⟩ := hSz i sas hf ⟨z, hsa⟩
          rw [List.getElem?_eq_getElem hi] at hw'; cases hw'
          refine ⟨fun r hr => ?_, by cases z <;> intro c hc <;> cases hc⟩
          cases z <;> (rcases hr with h | h <;> cases h; rw [hd1]; exact hw32)
        | vec _ _ => cases hp
  | st i r =>
    peel he hg : r ∉ T.frame.scratch ∧ i + 1 ≤ hints.nslots; fin he
    have hsp := spOk_of_inv hspE hI (by omega)
    have hi : i < σ.length := by rw [hI.1]; omega
    have h1 : i + 1 ≤ σ.length := by omega
    have hw := hI.window h1
    rw [slice_one hi, array64_single] at hw
    refine T.frameSpec.slotSt_spec hg.1 hsp (sep_mono (fun _ => cell64_region) hw) hc
      fun s1 hm1 hfr => kont s1 (splice σ i 1 [T.mach.getGpr s r]) ?_
        (Inv.unwindow hI h1 rfl (by rw [array64_single]; exact hm1) hfr.1)
    have hK : Agree T G nv
        { st with
          regs := killRegs T.toIsa T.frame.scratch [] FlagMask.none st.regs
          zeroExt32 := killZeroExt T.frame.scratch st.zeroExt32
          scrConsts := []
          scrAddr := none } s1 σ := by
      simpa [killFlags_none] using hA.kill hfr
    refine hK.writeSlot h1 rfl (E := .gprZ (gprTaggedEntries r st.regs))
      ⟨T.mach.getGpr s r, ?_, fun q hq => ?_⟩
      (fun sa hsa => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hsa
        exact rsc (mem_gprTaggedEntries hq))
      (fun y m c1 vx hsf hR => ⟨(fun _ he => by cases he), (fun _ he ⟨z, hz⟩ => by
        cases he
        refine ⟨T.mach.getGpr s r, ?_, ?_⟩
        · rw [getElem?_splice h1 rfl]; simp
        · have hmem : (.var y, if z then RegLoc.gprZ r else .gpr r) ∈
              killRegs T.toIsa T.frame.scratch [] FlagMask.none st.regs :=
            List.mem_filter.mpr ⟨mem_gprTaggedEntries hz,
              by cases z <;> (dsimp only [keepRegLoc]; simpa using hg.1)⟩
          rw [← hfr.1 r hg.1]
          exact (hR _ hmem rfl).1 r (by cases z <;> simp))⟩)
    · rw [getElem?_splice h1 rfl]; simp
    · have hm := hA.regs _ (mem_gprTaggedEntries hq)
      cases hq2 : q.2
      · rw [hq2] at hm; exact ⟨hm, fun h => by cases h⟩
      · rw [hq2] at hm; exact ⟨hm.1, fun _ => hm.2⟩
  | setcc d c =>
    peel he hg : isAllocGpr T.toIsa hints.saved d = true; fin he
    by_cases hze : T.toIsa.gpr.zeroExtSetcc = true
    · refine T.gprSpec.setcc_zext hze (not_scratch_of_isAllocGpr hsv hg) hc
        fun s1 ⟨hd1, hm1⟩ hfr =>
          kont s1 σ (hA.addKill hfr _ (fun p hp => ?_) (by rfl)
            fun p hp y m c1 vx heq _ hR _ _ => by
            obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hp
            dsimp only at heq; subst heq
            exact absurd rfl ((hR _ (mem_flagEntries hsa) rfl).2 c))
            (inv_of_frame hI hm1 hfr.1 (moveCons (isMoveGpr_of_alloc hg)))
      obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hp
      have hsym := hA.regs _ (mem_flagEntries hsa)
      simp only [hze, ↓reduceIte]
      refine ⟨⟨FlagSym.toGpr hd1.toGprHolds hsym, ?_⟩, rsc (mem_flagEntries hsa)⟩
      cases sa with
      | var x =>
        intro t v hm
        have h1 := hsym t v hm
        cases t with
        | bool => dsimp only [FlagHolds] at h1; subst h1; exact hd1
        | _ => exact h1.elim
      | _ => trivial
    · have hzf : T.toIsa.gpr.zeroExtSetcc = false := Bool.eq_false_iff.mpr hze
      refine T.gprSpec.setcc_spec (not_scratch_of_isAllocGpr hsv hg) hc
        fun s1 ⟨hd1, hm1⟩ hfr =>
          kont s1 σ (hA.addKill hfr _ (fun p hp => ?_) (by rfl)
            fun p hp y m c1 vx heq _ hR _ _ => by
            obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hp
            dsimp only at heq; subst heq
            exact absurd rfl ((hR _ (mem_flagEntries hsa) rfl).2 c))
            (inv_of_frame hI hm1 hfr.1 (moveCons (isMoveGpr_of_alloc hg)))
      obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hp
      simp only [hzf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨FlagSym.toGpr hd1 (hA.regs _ (mem_flagEntries hsa)), rsc (mem_flagEntries hsa)⟩
  | vmov w d r =>
    peel he; fin he
    refine T.vecSpec.vmov_spec hc fun s1 ⟨hd1, hm1⟩ hfr =>
      kont s1 σ (hA.addKillZ hfr _ (fun p hp => ?_) st.zeroExt32
        (fun q hq => by rw [hfr.1 q (by simp)]; exact hA.zeroExt32_ok q hq)
        (by rfl) st.scrConsts
        (scrOk_frame (fun _ _ => List.not_mem_nil) hfr.1 hA.scrConsts_ok)
        st.scrAddr
        (scrAddrOk_of_keeps_gen hA.scrAddr_ok
          (fun _ _ sr _ => hfr.1 sr (by simp)) (fun _ _ r _ => hfr.1 r (by simp)))
        (fun p hp _ _ _ _ _ _ _ _ _ =>
          ⟨(fun r hr => by
              obtain ⟨sa, _, rfl⟩ := List.mem_map.mp hp; rcases hr with h | h <;> cases h),
           (fun c hc => by obtain ⟨sa, _, rfl⟩ := List.mem_map.mp hp; cases hc)⟩))
        (inv_of_frame hI hm1 hfr.1 (by simp))
    obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hm, wsa, hw, hle⟩ := mem_vecEntries hsa
    exact ⟨((VecSym.narrow hA hw hle (hA.regs _ hm)).setW hd1).widen (SlotWidth.bits_le_512 w),
      rsc hm⟩
  | vmovi w d c =>
    peel he hg : isAllocVec T.toIsa d = true
    cases hcode : T.vec.vmovi w d c with
    | none => rw [hcode] at he; cases he
    | some code =>
      rw [hcode] at he; fin he
      refine T.vecSpec.vmovi_spec hcode (not_vecScratch_of_isAllocVec hg) hc
        fun s1 ⟨hd1, hm1⟩ hfr =>
          kont s1 σ (hA.addKill hfr [_] (fun p hp => ?_) (by rfl)
            fun p hp _ _ _ _ heq _ _ _ _ => by
            rw [List.mem_singleton.mp hp] at heq; cases heq) (inv_of_frame hI hm1 hfr.1 hscr)
      rw [List.mem_singleton.mp hp]; exact ⟨⟨SlotWidth.bits_le_512 w, hd1⟩, rfl⟩
  | vld w d i =>
    peel he hg : isAllocVec T.toIsa d = true ∧ i + w.slots ≤ hints.nslots; fin he
    have hwpos : 0 < w.slots := by cases w <;> decide
    have hsp := spOk_of_inv hspE hI (by omega)
    have hk : i + w.slots ≤ σ.length := by rw [hI.1]; exact hg.2
    obtain ⟨bv0, hb0⟩ : ∃ bv, unpackSlotWords w bv = slice σ i w.slots :=
      ⟨_, unpack_packW (slice_length hk)⟩
    have hw := hI.window hk
    rw [← hb0] at hw; refine T.vecSpec.vslotLd_spec (not_vecScratch_of_isAllocVec hg.1) hsp hw hc
      fun s1 ⟨hd1, hm1⟩ hfr =>
        kont s1 σ (hA.addKill hfr _ (fun p hq => ?_) (by rfl)
          fun p hq _ _ _ _ _ _ _ _ _ => by
          rcases hf : st.slots.find? i with _ | ⟨sas⟩ | ⟨sas⟩ | ⟨w', sas⟩ <;>
            try (rw [hf] at hq; cases hq; done)
          rw [hf] at hq; dsimp only at hq
          by_cases hww : slotWidthEq w' w = true
          · rw [ite_eq_left hww] at hq
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
            exact ⟨(fun r hr => by rcases hr with h | h <;> cases h), (fun c hc => by cases hc)⟩
          · rw [ite_eq_right hww] at hq; cases hq) (inv_of_frame hI hm1 hfr.1 hscr)
    rcases hf : st.slots.find? i with _ | ⟨sas⟩ | ⟨sas⟩ | ⟨w', sas⟩ <;>
      try (rw [hf] at hq; cases hq; done)
    rw [hf] at hq; dsimp only at hq
    by_cases hww : slotWidthEq w' w = true
    · rw [ite_eq_left hww] at hq
      cases slotWidthEq_eq hww
      obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hq
      obtain ⟨bv1, h1, h2⟩ := hA.slots i _ hf
      exact ⟨(((h2 sa hsa).setW (unpack_inj (h1.symm.trans hb0.symm)).symm).setW hd1).widen
        (SlotWidth.bits_le_512 _), hA.slots_lt i _ hf sa hsa⟩
    · rw [ite_eq_right hww] at hq; cases hq
  | vst w i r =>
    peel he hg : r ∉ T.vec.vecScratch ∧ i + w.slots ≤ hints.nslots; fin he
    have hwpos : 0 < w.slots := by cases w <;> decide
    have hsp := spOk_of_inv hspE hI (by omega)
    have hk : i + w.slots ≤ σ.length := by rw [hI.1]; exact hg.2
    have hreg := sep_mono (fun f hf => array64_toRegion _ _ f
      (by rw [slice_length hk]; have := SlotWidth.slots_le_eight w; omega) hf) (hI.window hk)
    rw [slice_length hk] at hreg
    have hlen := unpackSlotWords_length w (T.mach.getVec s r)
    refine T.vecSpec.vslotSt_spec hg.1 hsp hreg hc fun s1 hm1 hfr =>
      kont s1 (splice σ i w.slots (unpackSlotWords w (T.mach.getVec s r))) ?_
        (Inv.unwindow hI hk hlen hm1 hfr.1)
    have hK : Agree T G nv
        { st with
          regs := killRegs T.toIsa T.frame.scratch T.vec.vecScratch FlagMask.none st.regs
          zeroExt32 := killZeroExt T.frame.scratch st.zeroExt32
          scrConsts := []
          scrAddr := none } s1 σ := by
      simpa [killFlags_none] using hA.kill hfr
    refine hK.writeSlot hk hlen (E := .vec w (vecEntries st.vecWidths w r st.regs))
      ⟨T.mach.getVec s r, slice_splice_self hk hlen, fun sa hsa => ?_⟩
      (fun sa hsa => rsc (mem_vecEntries hsa).1)
      (fun _ _ _ _ _ _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
    obtain ⟨hm, wsa, hw, hle⟩ := mem_vecEntries hsa
    exact VecSym.narrow hA hw hle (hA.regs _ hm)

public theorem execMoves_ok {zl : Bool}
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp))
    {G : VCtx} {nv : Nat} {m : Mem 64} {deadHint : Bool} :
    ∀ (mvs : List T.toIsa.Move) (st st' : SymState T.toIsa) (c : List T.Directive) (k : Nat)
      (s : T.mach.MData) (σ : List (BitVec 64)),
    execMoves T.toIsa hints.nslots hints.saved mvs st deadHint = some (c, st') →
    c.IsInfixAt (T.mach.prog host) k →
    Agree T G nv st s σ → Inv T hints s₀ ra n Rf m s σ zl →
    (∀ s' σ', Agree T G nv st' s' σ' → Inv T hints s₀ ra n Rf m s' σ' zl →
      T.mach.Run host (k + c.length) s' post) →
    T.mach.Run host k s post := by
  intro mvs; induction mvs with
  | nil =>
    intro st st' c k s σ he _ hA hI kont
    dsimp only [execMoves] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simpa using kont s σ hA hI
  | cons mv mvs ih =>
    intro st st' c k s σ he hc hA hI kont
    dsimp only [execMoves] at he
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨⟨c1, st1⟩, h1, ⟨c2, st2⟩, h2, he⟩ := he
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    have hc' := hc.append
    exact execMove_ok hspE h1 hc'.1 hA hI fun s1 σ1 hA1 hI1 =>
      ih st1 st2 c2 _ s1 σ1 h2 hc'.2 hA1 hI1 fun s2 σ2 hA2 hI2 => by
        simpa [List.length_append, Nat.add_assoc] using kont s2 σ2 hA2 hI2

public theorem stepPre_ok {zl : Bool}
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp)) {G : VCtx}
    {nv : Nat} {m : Mem 64} {ip : Nat} {st st' : SymState T.toIsa} {c : List T.Directive}
    {k : Nat} {s : T.mach.MData} {σ : List (BitVec 64)}
    (he : stepPre T.toIsa hints ip st = some (c, st')) (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (kont : ∀ s' σ', Agree T G nv st' s' σ' → Inv T hints s₀ ra n Rf m s' σ' zl →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  dsimp only [stepPre] at he
  cases hpre : hints.pre.find? ip with
  | none => rw [hpre] at he; fin he; simpa using kont s σ hA hI
  | some ps =>
    rw [hpre] at he
    obtain ⟨⟨mc, st1⟩, h1, he⟩ := Option.map_eq_some_iff.mp he
    by_cases hcf : ps.clearFlags = true
    · rw [ite_eq_left hcf] at he
      dsimp only [execClearFlags] at he
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hc' := hc.append
      refine execMoves_ok hspE _ _ _ _ _ _ _ h1 hc'.1 hA hI fun s1 σ1 hA1 hI1 =>
        T.gprSpec.clearFlags_spec hc'.2 fun s2 ⟨hz, hm2⟩ hfr => ?_
      have hA2 : Agree T G nv
          { st1 with
            regs := T.gpr.zeroFlags.map (SymArg.immBool false, RegLoc.flag ·) ++
                    killRegs T.toIsa T.frame.scratch [] FlagMask.all st1.regs
            zeroExt32 := killZeroExt T.frame.scratch st1.zeroExt32
            flags := none
            scrConsts := []
            scrAddr := none } s2 σ1 :=
        { hA1 with
          regs := fun p hp => (List.mem_append.mp hp).elim
            (fun hp' => by
              obtain ⟨c, hcz, rfl⟩ := List.mem_map.mp hp'
              exact hz c hcz)
            (fun hp' => (kill_ok hA1 hfr hp').1)
          regs_lt := fun p hp => (List.mem_append.mp hp).elim
            (fun hp' => by
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp'
              rfl)
            (fun hp' => (kill_ok hA1 hfr hp').2)
          zeroExt32_ok := zeroExt32_frame hA1 hfr
          flags_ok := trivial
          flags_lt := trivial
          scrConsts_ok := scrOk_nil _ _ _
          scrAddr_ok := trivial
          subZext_ok := fun y m c1 hsf => by
            obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA1.subZext_ok y m c1 hsf
            refine ⟨hy, hm, hnd, vx, hG, fun p hp heq => ?_, hSg, hSz⟩
            rcases List.mem_append.mp hp with hp' | hp'
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp'; cases heq
            · have hp0 : p ∈ st1.regs ∧
                  keepRegLoc T.toIsa T.frame.scratch [] FlagMask.all p.2 = true :=
                List.mem_filter.mp hp'
              refine ⟨fun r hr => ?_, (hR p hp0.1 heq).2⟩
              have hnr : r ∉ T.frame.scratch := by
                have hkp := hp0.2
                rcases hr with hrl | hrl <;>
                  (rw [hrl] at hkp; dsimp only [keepRegLoc] at hkp; simpa using hkp)
              rw [hfr.1 r hnr]; exact (hR p hp0.1 heq).1 r hr }
      simpa [Nat.add_assoc] using
        kont s2 σ1 hA2 (inv_of_frame hI1 hm2 hfr.1 fun _ h => isMoveGpr_scratch h)
    · rw [ite_eq_right hcf] at he
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact execMoves_ok hspE _ _ _ _ _ _ _ h1 hc hA hI kont

public theorem holdsLoc_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {sa : SymArg} {loc : T.toIsa.Loc}
    (hA : Agree T G nv st s σ) (hh : holdsLoc T.toIsa st sa loc = true) :
    LocOk T.mach G s σ sa loc := by
  cases loc with
  | gpr r =>
    dsimp only [holdsLoc] at hh; obtain ⟨⟨sa', rl⟩, hm, he⟩ := List.any_eq_true.mp hh
    cases rl with
    | gpr _ =>
      rw [Bool.and_eq_true, beq_iff_eq] at he; cases he.1; exact .ofMatch he.2 (hA.regs _ hm)
    | gprZ _ =>
      rw [Bool.and_eq_true, beq_iff_eq] at he; cases he.1; exact .ofMatch he.2 (hA.regs _ hm).1
    | _ => cases he
  | vec v =>
    dsimp only [holdsLoc] at hh; obtain ⟨⟨sa', rl⟩, hm, he⟩ := List.any_eq_true.mp hh
    cases rl with
    | vec _ =>
      rw [Bool.and_eq_true, beq_iff_eq] at he; cases he.1
      cases symArgEq_eq he.2; exact hA.regs _ hm
    | _ => cases he
  | flag c =>
    dsimp only [holdsLoc] at hh; obtain ⟨⟨sa', rl⟩, hm, he⟩ := List.any_eq_true.mp hh
    cases rl with
    | flag _ =>
      rw [Bool.and_eq_true, beq_iff_eq] at he; cases he.1
      cases symArgEq_eq he.2; exact hA.regs _ hm
    | _ => cases he
  | slot i w =>
    dsimp only [holdsLoc] at hh
    cases hw : symArgWidth st.vecWidths sa with
    | some wsa =>
      rw [hw] at hh; dsimp only at hh; obtain ⟨-, hh⟩ := Bool.and_eq_true _ _ |>.mp hh
      cases hf : st.slots.find? i with
      | none => rw [hf] at hh; cases hh
      | some se =>
        rw [hf] at hh; cases se with
        | vec w' sas =>
          dsimp only at hh
          simp only [Bool.and_eq_true, slotWidthEq_iff, List.any_eq_true, symArgEq_iff] at hh
          obtain ⟨rfl, sa'', hmem, rfl⟩ := hh; obtain ⟨bv, h1, h2⟩ := hA.slots i _ hf
          refine Or.inl ⟨⟨bv, h1, fun x hx => ?_⟩, vecTy_of_width hA hw⟩
          rw [List.mem_singleton] at hx; subst hx; exact h2 _ hmem
        | _ => cases hh
    | none =>
      rw [hw] at hh; dsimp only at hh; simp only [Bool.and_eq_true, slotWidthEq_iff] at hh
      obtain ⟨rfl, hh⟩ := hh
      cases hf : st.slots.find? i with
      | none => rw [hf] at hh; cases hh
      | some se =>
        rw [hf] at hh; cases se with
        | gpr sas =>
          dsimp only at hh; obtain ⟨sa', hmem, he⟩ := List.any_eq_true.mp hh
          obtain ⟨x, h1, h2⟩ := hA.slots i _ hf
          refine Or.inr ⟨rfl, x, h1, fun y hy => ?_⟩
          rw [List.mem_singleton] at hy; subst hy; exact GprSym.ofMatch he (h2 _ hmem)
        | gprZ sas =>
          dsimp only at hh; obtain ⟨⟨sa', z⟩, hmem, he⟩ := List.any_eq_true.mp hh
          obtain ⟨x, h1, h2⟩ := hA.slots i _ hf
          refine Or.inr ⟨rfl, x, h1, fun y hy => ?_⟩
          rw [List.mem_singleton] at hy; subst hy; exact GprSym.ofMatch he (h2 _ hmem).1
        | vec _ _ => cases hh

/-- Jump/ABI argument transfer: a target established for `toSymArg` of a related argument. -/
public theorem locVal_of_locOk {G : VCtx} {s : T.mach.MData} {σ : List (BitVec 64)} {t : Ty}
    {a₁ : Arg Val t} {a₂ : Arg VNat t} {sa : SymArg} {loc : T.toIsa.Loc}
    (hrel : ArgRel G t a₁ a₂) (hsa : toSymArg T.toIsa t a₂ = some sa)
    (hok : LocOk T.mach G s σ sa loc) : LocVal T.mach s σ t a₁.val loc := by
  have hm1 : ∀ {β : Type} (x : β), x ∈ [x] := fun x => List.mem_singleton_self x
  cases hrel with
  | var hm =>
    cases hsa
    cases loc with
    | vec r => exact (hok _ _ hm).2
    | slot i w =>
      exact hok.elim
        (fun ⟨⟨bv, h1, h2⟩, hty⟩ => Or.inl ⟨⟨bv, h1, h2 _ (hm1 _) _ _ hm⟩, hty _ _ hm⟩)
        fun ⟨hw, x', h1, h2⟩ => Or.inr ⟨hw, x', h1, h2 _ (hm1 _) _ _ hm⟩
    | _ => exact hok _ _ hm
  | imm c =>
    cases t with
    | bool =>
      cases hsa
      cases loc with
      | flag c' => exact hok.symm
      | slot i w =>
        exact hok.elim (fun ⟨⟨_, _, h2⟩, _⟩ => (h2 _ (hm1 _)).elim)
          fun ⟨hw, x', h1, h2⟩ => Or.inr ⟨hw, x', h1, h2 _ (hm1 _)⟩
      | _ => first | exact hok | exact hok.elim
    | bits k =>
      dsimp only [toSymArg] at hsa
      obtain ⟨hkb, rfl⟩ := ite_some_none_eq_some hsa
      have hk : k ≤ 64 := Nat.le_of_ble_eq_true hkb
      have e : ∀ x : BitVec 64,
          x.setWidth k = (c.setWidth 64).setWidth k → GprHolds x (.bits k) c :=
        fun x h => ⟨hk, by rw [h, BitVec.setWidth_setWidth_of_le _ hk, BitVec.setWidth_eq]⟩
      cases loc with
      | gpr r => exact e _ hok.2
      | slot i w =>
        exact hok.elim (fun ⟨⟨_, _, h2⟩, _⟩ => (h2 _ (hm1 _)).elim) fun ⟨hw, x', h1, h2⟩ =>
          Or.inr ⟨hw, x', h1, e _ (h2 _ (hm1 _)).2⟩
      | _ => exact hok.elim
    | pair a b =>
      dsimp only [toSymArg] at hsa; rw [Option.map_eq_some_iff] at hsa
      obtain ⟨w', hw', rfl⟩ := hsa
      have hle := (vecWidth?_spec hw').1
      cases loc with
      | vec r => exact immVec_vecHolds hle hok.2
      | slot i w =>
        refine hok.elim (fun ⟨⟨bv, h1, h2⟩, _⟩ => ?_) fun ⟨_, _, _, h2⟩ => (h2 _ (hm1 _)).elim
        obtain ⟨hww, he⟩ := h2 _ (hm1 _)
        exact Or.inl ⟨⟨bv, h1, Nat.le_trans hle hww, immVec_vecHolds hle he⟩, trivial⟩
      | _ => exact hok.elim
    | float f =>
      simp only [toSymArg, Option.map_eq_some_iff] at hsa
      obtain ⟨w', hw', rfl⟩ := hsa
      have hle := (vecWidth?_spec hw').1
      cases loc with
      | vec r => exact immVec_vecHolds hle hok.2
      | slot i w =>
        refine hok.elim (fun ⟨⟨bv, h1, h2⟩, _⟩ => ?_) fun ⟨_, _, _, h2⟩ => (h2 _ (hm1 _)).elim
        obtain ⟨hww, he⟩ := h2 _ (hm1 _)
        exact Or.inl ⟨⟨bv, h1, Nat.le_trans hle hww, immVec_vecHolds hle he⟩, trivial⟩
      | _ => exact hok.elim

/-- `LocOk` is antitone in the context (jumps from inner scopes to outer join points). -/
public theorem LocOk.mono {G G' : VCtx} (hsub : ∀ p ∈ G, p ∈ G') {s : T.mach.MData}
    {σ : List (BitVec 64)} {sa : SymArg} {loc : T.toIsa.Loc}
    (h : LocOk T.mach G' s σ sa loc) : LocOk T.mach G s σ sa loc := by
  have hT : ∀ x, sa = .var x → ∀ t (v : Val t), ⟨t, v, x⟩ ∈ G → ⟨t, v, x⟩ ∈ G' :=
    fun _ _ _ _ hm => hsub _ hm
  have hT' :
      ∀ sa' ∈ [sa], ∀ x, sa' = .var x → ∀ t (v : Val t), ⟨t, v, x⟩ ∈ G → ⟨t, v, x⟩ ∈ G' :=
    fun _ _ _ _ _ _ hm => hsub _ hm
  cases loc with
  | gpr r => exact GprSym.tr hT h
  | vec r => exact VecSym.tr hT h
  | flag c => exact FlagSym.tr hT h
  | slot i w =>
    exact h.imp (fun h => ⟨SlotOk.tr hT' h.1, VecTy.tr hT h.2⟩) fun h => ⟨h.1, SlotOk.tr hT' h.2⟩

public theorem paramsOk_of_jumpTargets {G : VCtx} {s : T.mach.MData} {σ : List (BitVec 64)} :
    ∀ {ts : List Ty} {args₁ : Tup (Arg Val) ts} {args : Tup (Arg VNat) ts}
      {ploc : List T.toIsa.Loc} {tgts : List (SymArg × T.toIsa.Loc)},
    TRel (ArgRel G) args₁ args → jumpTargets T.toIsa args ploc = some tgts →
    (∀ p ∈ tgts, LocOk T.mach G s σ p.1 p.2) → ParamsOk T.mach s σ ts (vals args₁) ploc := by
  intro ts args₁ args ploc tgts hrel; induction hrel generalizing ploc tgts with
  | nil => intro hj _; cases ploc with | nil => trivial | cons _ _ => cases hj
  | cons hr _ ih =>
    intro hj hok; cases ploc with
    | nil => cases hj
    | cons loc locs =>
      dsimp only [jumpTargets] at hj
      cases hsa : toSymArg T.toIsa _ _ with
      | none => rw [hsa] at hj; cases hj
      | some sa =>
        rw [hsa] at hj; cases hrest : jumpTargets T.toIsa _ locs with
        | none => rw [hrest] at hj; cases hj
        | some rest =>
          rw [hrest] at hj; cases hj
          exact ⟨locVal_of_locOk hr hsa (hok _ (List.mem_cons_self ..)),
            ih hrest fun p hp => hok p (List.mem_cons_of_mem _ hp)⟩

/-! ### Block entry and parameter binding -/

section Entry

/-- Slot facts plus scope bounds. -/
public abbrev SlotsOk (G : VCtx) (nv : Nat) (σ : List (BitVec 64)) (sl : Trie SlotEntry) : Prop :=
  ∀ j se, sl.find? j = some se → SlotOk G σ j se ∧ ∀ sa ∈ se.sas, symArgScopeOk nv sa = true

public theorem SlotsOk.insert {sl : Trie SlotEntry} (h : SlotsOk G nv σ sl) {i : Nat}
    {E : SlotEntry} (hE : SlotOk G σ i E ∧ ∀ sa ∈ E.sas, symArgScopeOk nv sa = true) :
    SlotsOk G nv σ (sl.insert i E) := by
  intro j se hj; by_cases hji : j = i
  · subst hji; rw [Trie.find?_insert_self] at hj; cases hj; exact hE
  · rw [Trie.find?_insert_ne _ _ hji] at hj; exact h j se hj

public theorem SlotsOk.clear {sl : Trie SlotEntry} (h : SlotsOk G nv σ sl) (i k : Nat) :
    SlotsOk G nv σ (clearSlotRange i k sl) := fun j se hj => h j se (clearSlotRange_sub hj)

public theorem addSlotEntry_ok {vw : Trie SlotWidth} {sa : SymArg} {i : Nat} {w : SlotWidth}
    {sl sl' : Trie SlotEntry} (ha : addSlotEntry vw sa i w sl = some sl') (hsl : SlotsOk G nv σ sl)
    (hloc : (SlotOk G σ i (.vec w [sa]) ∧ VecTy G sa) ∨ (w = .w64 ∧ SlotOk G σ i (.gpr [sa])))
    (hsc : symArgScopeOk nv sa = true)
    (hvw : ∀ x wx, vw.find? x = some wx → ∀ t (v : Val t), ⟨t, v, x⟩ ∈ G → IsVecBankTy t)
    (hvt : ∀ x, vw.find? x = none → ∀ t (v : Val t), ⟨t, v, x⟩ ∈ G → ¬IsVecBankTy t)
    (hi : i + w.slots ≤ σ.length) : SlotsOk G nv σ sl' := by
  have hm1 : sa ∈ [sa] := List.mem_singleton_self _
  have hsc' : ∀ sas : List SymArg, (∀ sa ∈ sas, symArgScopeOk nv sa = true) →
      ∀ sa' ∈ sa :: sas, symArgScopeOk nv sa' = true :=
    fun sas h sa' hm => (List.mem_cons.mp hm).elim (· ▸ hsc) (h sa')
  dsimp only [addSlotEntry] at ha; cases hw : symArgWidth vw sa with
  | some wsa =>
    rw [hw] at ha; dsimp only at ha; obtain ⟨_, ha⟩ := ite_none_eq_some ha
    have hall : ∀ bv, slice σ i w.slots = unpackSlotWords w bv → VecSym G w bv sa := by
      intro bv hbv; rcases hloc with ⟨⟨bv0, h1, h2⟩, _⟩ | ⟨rfl, x, _, h2⟩
      · exact (h2 sa hm1).setW (unpack_inj (hbv.symm.trans h1))
      · have h3 := h2 sa hm1; cases sa with
        | var x' =>
          exact fun t v hm => by
            have hvt' := hvw x' wsa hw t v hm
            cases t with
            | pair _ _ | float _ => exact (h3 _ v hm).elim
            | bool | bits _ => exact hvt'.elim
        | immVec _ _ => exact h3.elim
        | _ => cases hw
    have hfresh : SlotOk G σ i (.vec w [sa]) ∧
        ∀ sa' ∈ (SlotEntry.vec w [sa]).sas, symArgScopeOk nv sa' = true :=
      ⟨⟨packW (slice σ i w.slots), (unpack_packW (slice_length hi)).symm,
        by simpa using hall _ (unpack_packW (slice_length hi)).symm⟩,
        by dsimp only [SlotEntry.sas]; simpa using hsc⟩
    cases hf : sl.find? i with
    | none => rw [hf] at ha; cases ha; exact (hsl.clear _ _).insert hfresh
    | some se =>
      rw [hf] at ha; cases se with
      | vec w' sas =>
        dsimp only at ha; by_cases hww : slotWidthEq w' w = true
        · rw [ite_eq_left hww] at ha; cases slotWidthEq_eq hww; cases ha
          obtain ⟨⟨bv, h1, h2⟩, h3⟩ := hsl i _ hf
          exact hsl.insert ⟨⟨bv, h1,
            fun sa' hm => (List.mem_cons.mp hm).elim (· ▸ hall bv h1) (h2 sa')⟩, hsc' sas h3⟩
        · rw [ite_eq_right hww] at ha; cases ha; exact (hsl.clear _ _).insert hfresh
      | _ => cases ha; exact (hsl.clear _ _).insert hfresh
  | none =>
    rw [hw] at ha; dsimp only at ha; obtain ⟨hw64b, ha⟩ := ite_none_eq_some ha
    have hw64 : w = .w64 := by
      cases hsw : slotWidthEq w .w64 with
      | false => rw [hsw] at hw64b; cases hw64b | true => exact slotWidthEq_eq hsw
    subst hw64; have hi' : i < σ.length := by simp [SlotWidth.slots] at hi; omega
    have hall : ∀ x, σ[i]? = some x → GprSym G x sa := by
      intro x hx; rcases hloc with ⟨⟨bv0, _, h2⟩, hty⟩ | ⟨_, x0, h1, h2⟩
      · have h3 := h2 sa hm1; cases sa with
        | var x' =>
          exact fun t v hm => (hvt x' hw t v hm (hty t v hm)).elim
        | immVec _ _ => cases hw
        | _ => exact h3.elim
      · rw [hx] at h1; cases h1; exact h2 sa hm1
    have hfresh : SlotOk G σ i (.gpr [sa]) ∧
        ∀ sa' ∈ (SlotEntry.gpr [sa]).sas, symArgScopeOk nv sa' = true :=
      ⟨⟨σ[i], List.getElem?_eq_getElem hi', by simpa using hall _ (List.getElem?_eq_getElem hi')⟩,
        by dsimp only [SlotEntry.sas]; simpa using hsc⟩
    cases hf : sl.find? i with
    | none => rw [hf] at ha; cases ha; exact (hsl.clear _ _).insert hfresh
    | some se =>
      rw [hf] at ha; cases se with
      | gpr sas =>
        cases ha; obtain ⟨⟨x, h1, h2⟩, h3⟩ := hsl i _ hf
        exact hsl.insert ⟨⟨x, h1,
          fun sa' hm => (List.mem_cons.mp hm).elim (· ▸ hall x h1) (h2 sa')⟩, hsc' sas h3⟩
      | gprZ sas =>
        cases ha; obtain ⟨⟨x, h1, h2⟩, h3⟩ := hsl i _ hf
        refine hsl.insert ⟨⟨x, h1, fun p hp => ?_⟩, fun sa' hsa' => ?_⟩
        · exact (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨hall x h1, fun h => by cases h⟩) (h2 p)
        · dsimp only [SlotEntry.sas] at hsa'; simp only [List.map_cons, List.mem_cons] at hsa'
          exact hsa'.elim (· ▸ hsc) (h3 sa')
      | vec _ _ => cases ha; exact (hsl.clear _ _).insert hfresh

public theorem subZextOk_addSlotEntry (hsz : SubZextOk T G nv st s σ) {vw : Trie SlotWidth}
    {sa : SymArg} {i : Nat} {w : SlotWidth} {sl' : Trie SlotEntry}
    (ha : addSlotEntry vw sa i w st.slots = some sl')
    (hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → sa ≠ .var y) :
    SubZextOk T G nv { st with slots := sl' } s σ := by
  have cases_ha :
      (∃ sas, sl' = st.slots.insert i (.vec w (sa :: sas))) ∨
      (sl' = (clearSlotRange i w.slots st.slots).insert i (.vec w [sa])) ∨
      (∃ sas, st.slots.find? i = some (.gpr sas) ∧ sl' = st.slots.insert i (.gpr (sa :: sas))) ∨
      (∃ sas, st.slots.find? i = some (.gprZ sas) ∧
        sl' = st.slots.insert i (.gprZ ((sa, false) :: sas))) ∨
      (sl' = (clearSlotRange i 1 st.slots).insert i (.gpr [sa])) := by
    dsimp only [addSlotEntry] at ha; cases hw : symArgWidth vw sa with
    | some _ =>
      rw [hw] at ha; dsimp only at ha; obtain ⟨_, ha⟩ := ite_none_eq_some ha
      cases hf : st.slots.find? i with
      | none => rw [hf] at ha; cases ha; exact .inr (.inl rfl)
      | some se =>
        rw [hf] at ha; cases se with
        | vec w' sas =>
          dsimp only at ha; by_cases hww : slotWidthEq w' w = true
          · rw [ite_eq_left hww] at ha; cases slotWidthEq_eq hww; cases ha; exact .inl ⟨sas, rfl⟩
          · rw [ite_eq_right hww] at ha; cases ha; exact .inr (.inl rfl)
        | _ => cases ha; exact .inr (.inl rfl)
    | none =>
      rw [hw] at ha; dsimp only at ha; obtain ⟨_, ha⟩ := ite_none_eq_some ha
      cases hf : st.slots.find? i with
      | none => rw [hf] at ha; cases ha; exact .inr (.inr (.inr (.inr rfl)))
      | some se =>
        rw [hf] at ha; cases se with
        | gpr sas => cases ha; exact .inr (.inr (.inl ⟨sas, rfl, rfl⟩))
        | gprZ sas => cases ha; exact .inr (.inr (.inr (.inl ⟨sas, rfl, rfl⟩)))
        | vec _ _ => cases ha; exact .inr (.inr (.inr (.inr rfl)))
  intro y m c1 hsf
  obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hsz y m c1 hsf
  refine ⟨hy, hm, hnd, vx, hG, hR, fun j sas hfind hmem => ?_, fun j sas hfind ⟨z, hmem⟩ => ?_⟩
  · by_cases hji : j = i
    · subst hji; rcases cases_ha with ⟨_, rfl⟩ | rfl | ⟨sas0, hprev, rfl⟩ | ⟨_, _, rfl⟩ | rfl
      · rw [Trie.find?_insert_self] at hfind; cases hfind
      · rw [Trie.find?_insert_self] at hfind; cases hfind
      · rw [Trie.find?_insert_self] at hfind; cases hfind
        exact (List.mem_cons.mp hmem).elim (fun h => absurd h.symm (hnsz y m c1 hsf))
          (hSg _ sas0 hprev)
      · rw [Trie.find?_insert_self] at hfind; cases hfind
      · rw [Trie.find?_insert_self] at hfind; cases hfind
        exact absurd (List.mem_singleton.mp hmem).symm (hnsz y m c1 hsf)
    · refine hSg j sas ?_ hmem
      rcases cases_ha with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;>
        rw [Trie.find?_insert_ne _ _ hji] at hfind <;>
        first | exact hfind | exact clearSlotRange_sub hfind
  · by_cases hji : j = i
    · subst hji; rcases cases_ha with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨sas0, hprev, rfl⟩ | rfl
      · rw [Trie.find?_insert_self] at hfind; cases hfind
      · rw [Trie.find?_insert_self] at hfind; cases hfind
      · rw [Trie.find?_insert_self] at hfind; cases hfind
      · rw [Trie.find?_insert_self] at hfind; cases hfind
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead; exact absurd rfl (hnsz y m c1 hsf)
        · exact hSz _ sas0 hprev ⟨z, htail⟩
      · rw [Trie.find?_insert_self] at hfind; cases hfind
    · refine hSz j sas ?_ ⟨z, hmem⟩
      rcases cases_ha with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;>
        rw [Trie.find?_insert_ne _ _ hji] at hfind <;>
        first | exact hfind | exact clearSlotRange_sub hfind

public theorem Agree.setSlots (hA : Agree T G nv st s σ) {sl : Trie SlotEntry}
    (h : SlotsOk G nv σ sl) (hsz : SubZextOk T G nv { st with slots := sl } s σ) :
    Agree T G nv { st with slots := sl } s σ :=
  { hA with
    slots := fun j se hj => (h j se hj).1, slots_lt := fun j se hj => (h j se hj).2,
    subZext_ok := hsz }

public theorem Agree.pushRegZ (hA : Agree T G nv st s σ) {sa : SymArg}
    {rl : RegLoc T.Reg T.VReg T.Cond}
    (h : RegLocOk T.mach G s sa rl) (hsc : symArgScopeOk nv sa = true) (zExt : List T.Reg)
    (hz : ∀ r ∈ zExt, T.mach.getGpr s r = ((T.mach.getGpr s r).setWidth 32).setWidth 64)
    (hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → sa ≠ .var y) :
    Agree T G nv { st with regs := (sa, rl) :: st.regs, zeroExt32 := zExt } s σ :=
  hA.setRegs _ (fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ ⟨h, hsc⟩)
    fun hp => ⟨hA.regs p hp, hA.regs_lt p hp⟩) hz hA.flags_ok st.scrConsts hA.scrConsts_ok
    st.scrAddr hA.scrAddr_ok fun y m c1 hsf => by
      obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
      refine ⟨hy, hm, hnd, vx, hG, fun p hp heq => ?_, hSg, hSz⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd heq (hnsz y m c1 hsf)
      · exact hR p hp' heq

public theorem Agree.pushReg (hA : Agree T G nv st s σ) {sa : SymArg}
    {rl : RegLoc T.Reg T.VReg T.Cond}
    (h : RegLocOk T.mach G s sa rl) (hsc : symArgScopeOk nv sa = true)
    (hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → sa ≠ .var y) :
    Agree T G nv { st with regs := (sa, rl) :: st.regs } s σ :=
  hA.pushRegZ h hsc st.zeroExt32 hA.zeroExt32_ok hnsz

public theorem buildEntryBase_aux {vw : Trie SlotWidth} {s : T.mach.MData}
    (hσ : σ.length = hints.nslots) :
    ∀ (live : List (SymArg × T.toIsa.Loc)) (st st' : SymState T.toIsa),
    st.vecWidths = vw → st.subZext = .empty →
    buildEntryBase T.toIsa hints.nslots vw live st = some st' →
    (∀ p ∈ live, LocOk T.mach G s σ p.1 p.2) → (∀ p ∈ live, symArgScopeOk nv p.1 = true) →
    Agree T G nv st s σ → Agree T G nv st' s σ
  | [], st, st', _, _, hb, _, _, hA => by dsimp only [buildEntryBase] at hb; cases hb; exact hA
  | (sa, loc) :: rest, st, st', hvw, hszE, hb, hl, hs, hA => by
    have hl0 := hl _ (List.mem_cons_self ..)
    have hs0 : symArgScopeOk nv sa = true := hs _ (List.mem_cons_self ..)
    have hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → sa ≠ .var y :=
      fun y _ _ h => by rw [hszE] at h; cases h
    have IH := fun st1 (h1 : st1.vecWidths = vw) (h2 : st1.subZext = .empty) hb1 =>
      buildEntryBase_aux hσ rest st1 st' h1 h2 hb1
        (fun p hp => hl p (List.mem_cons_of_mem _ hp)) fun p hp => hs p (List.mem_cons_of_mem _ hp)
    cases loc with
    | gpr r =>
      dsimp only [buildEntryBase] at hb; by_cases hc : (!T.frame.scratch.contains r) = true
      · rw [ite_eq_left hc] at hb
        exact IH { st with regs := (sa, .gpr r) :: st.regs } hvw hszE hb
          (hA.pushReg (rl := .gpr r) hl0 hs0 hnsz)
      · rw [ite_eq_right hc] at hb; cases hb
    | vec v =>
      dsimp only [buildEntryBase] at hb
      by_cases hc : (!T.vec.vecScratch.contains v && (symArgWidth vw sa).isSome) = true
      · rw [ite_eq_left hc] at hb
        exact IH { st with regs := (sa, .vec v) :: st.regs } hvw hszE hb
          (hA.pushReg (rl := .vec v) hl0 hs0 hnsz)
      · rw [ite_eq_right hc] at hb; cases hb
    | flag c =>
      dsimp only [buildEntryBase] at hb
      exact IH { st with regs := (sa, .flag c) :: st.regs } hvw hszE hb
        (hA.pushReg (rl := .flag c) hl0 hs0 hnsz)
    | slot i w =>
      dsimp only [buildEntryBase] at hb; obtain ⟨hi, hb⟩ := ite_none_eq_some hb
      obtain ⟨sl', ha, hb⟩ := Option.bind_eq_some_iff.mp hb
      exact IH { st with slots := sl' } hvw hszE hb (hA.setSlots (addSlotEntry_ok ha
        (fun j se hj => ⟨hA.slots j se hj, hA.slots_lt j se hj⟩) hl0 hs0
        (fun x wx hx t v hm => (hA.vw x wx (hvw ▸ hx) t v hm).2)
        (fun x hx t v hm => hA.vt x t v hm (hvw ▸ hx))
        (by rw [hσ]; simpa using hi)) (subZextOk_addSlotEntry hA.subZext_ok ha hnsz))

public theorem mem_head_cases (hlt : ∀ p ∈ G, p.2.2 < nv) {t t' : Ty} {x : Val t} {v' : Val t'}
    (hm : (⟨t', v', nv⟩ : (t : Ty) × Val t × VNat t) ∈ (⟨t, x, nv⟩ :: G : VCtx))
    (P : (t : Ty) → Val t → Prop) (hP : P t x) : P t' v' := by
  rcases List.mem_cons.mp hm with he | hm
  · cases he; exact hP
  · exact absurd (hlt _ hm) (Nat.lt_irrefl _)

public theorem not_vecBank_of_isGprTy {I : Isa} {t : Ty} (h : isGprTy I t = true) :
    ¬IsVecBankTy t := by
  cases t with | pair _ _ | float _ => cases h | bool | bits _ => exact id

public theorem not_pair_of_isGprTy {I : Isa} {t : Ty} (h : isGprTy I t = true) :
    ∀ a b, t ≠ .pair a b := by rintro a b rfl; cases h

public theorem Agree.bindVar (hA : Agree T G nv st s σ) {t : Ty} (x : Val t)
    {vw' : Trie SlotWidth}
    (hvw0 : ∀ y < nv, vw'.find? y = st.vecWidths.find? y)
    (hvwn : ∀ w, vw'.find? nv = some w → t.size ≤ w.bits ∧ IsVecBankTy t)
    (hvwy : ∀ y, nv < y → vw'.find? y = none)
    (hvtn : vw'.find? nv = none → ¬IsVecBankTy t) :
    Agree T (⟨t, x, nv⟩ :: G) (nv + 1) { st with vecWidths := vw' } s σ := by
  have hlt := hA.ctx_lt
  refine hA.extend (Nat.le_succ nv) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => List.mem_cons_of_mem _ hp) (ctx_uniq_cons hlt hA.ctx_uniq)
    hvw0 (fun y w hy hle => ?_) (fun p hp hle hn => ?_)
  · exact (List.mem_cons.mp hp).imp (fun e => e ▸ Nat.le_refl _) id |>.symm
  · exact (List.mem_cons.mp hp).elim (fun e => e ▸ Nat.lt_succ_self _)
      fun hp => Nat.lt_succ_of_lt (hlt p hp)
  · obtain rfl : y = nv := Decidable.byContradiction fun hy' => by
      rw [hvwy y (by omega)] at hy; cases hy
    exact ⟨Nat.lt_succ_self _, fun t' v' hm =>
      mem_head_cases hlt hm (fun t' _ => t'.size ≤ w.bits ∧ IsVecBankTy t') (hvwn w hy)⟩
  · exact (List.mem_cons.mp hp).elim (fun e => by subst e; exact hvtn hn)
      fun hp => absurd (hlt p hp) (Nat.not_lt.mpr hle)

public theorem Agree.congrG {G' : VCtx} {nv' : Nat} (hA : Agree T G nv st s σ)
    (hG : ∀ p, p ∈ G ↔ p ∈ G') (hn : nv = nv') : Agree T G' nv' st s σ := by
  subst hn
  exact hA.extend (Nat.le_refl _) (fun p hp => Or.inl ((hG p).mpr hp))
    (fun p hp => hA.ctx_lt p ((hG p).mpr hp))
    (fun p hp => (hG p).mp hp) (fun h1 h2 => hA.ctx_uniq ((hG _).mpr h1) ((hG _).mpr h2))
    (fun _ _ => rfl) (fun y w hy hle => absurd (hA.vw_lt y w hy) (by omega))
    (fun p hp hle _ => absurd (hA.ctx_lt p ((hG p).mpr hp)) (Nat.not_lt.mpr hle))

public theorem vw_none_of_ge (hA : Agree T G nv st s σ) {y : Nat} (hy : nv ≤ y) :
    st.vecWidths.find? y = none := by
  cases h : st.vecWidths.find? y with
  | none => rfl
  | some w => exact absurd (hA.vw_lt y w h) (by omega)

/-- Binding a non-vector variable (no new width). -/
public theorem Agree.bindSame (hA : Agree T G nv st s σ) {t : Ty} (x : Val t)
    (hty : ¬IsVecBankTy t) :
    Agree T (⟨t, x, nv⟩ :: G) (nv + 1) { st with vecWidths := st.vecWidths } s σ :=
  hA.bindVar x (fun _ _ => rfl) (fun w h => by rw [vw_none_of_ge hA (Nat.le_refl _)] at h; cases h)
    (fun y hy => vw_none_of_ge hA (by omega)) fun _ => hty

/-- Binding a vector variable with width `w`. -/
public theorem Agree.bindIns (hA : Agree T G nv st s σ) {t : Ty} (x : Val t) {w : SlotWidth}
    (hw : vecWidth? T.toIsa t = some w) :
    Agree T (⟨t, x, nv⟩ :: G) (nv + 1) { st with vecWidths := st.vecWidths.insert nv w } s σ :=
  hA.bindVar x (fun y hy => Trie.find?_insert_ne _ _ (by omega))
    (fun w' h => by rw [Trie.find?_insert_self] at h; cases h; exact vecWidth?_spec hw)
    (fun y hy => by rw [Trie.find?_insert_ne _ _ (by omega)]; exact vw_none_of_ge hA (by omega))
    fun hn => by rw [Trie.find?_insert_self] at hn; cases hn

end Entry

public theorem scope_nv (nv : Nat) : symArgScopeOk (nv + 1) (.var nv) = true :=
  Nat.ble_eq.mpr (Nat.le_refl _)

public theorem bindBlockParams_aux {s : T.mach.MData} {σ : List (BitVec 64)}
    (hσ : σ.length = hints.nslots) :
    ∀ (ts : List Ty) (xs : Tup Val ts) (ploc : List T.toIsa.Loc) (G : VCtx) (nv : Nat)
      (st st' : SymState T.toIsa),
    bindBlockParams T.toIsa hints.nslots ts ploc nv st = some st' → ParamsOk T.mach s σ ts xs ploc →
    Agree T G nv st s σ → Agree T (Tup.zip xs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s σ
  | [], _, [], G, nv, st, st', hb, _, hA => by
    dsimp only [bindBlockParams] at hb; cases hb; exact hA
  | [], _, _ :: _, _, _, _, _, hb, _, _ | _ :: _, _, [], _, _, _, _, hb, _, _ => by cases hb
  | t :: ts, (x, xs), loc :: locs, G, nv, st, st', hb, ⟨hp0, hp'⟩, hA => by
    have fin := fun st1 hb1 hA1 =>
      (bindBlockParams_aux hσ ts xs locs (⟨t, x, nv⟩ :: G) _ st1 st' hb1 hp' hA1).congrG
        (G' := Tup.zip (x, xs) (Tup.levels (t :: ts) nv) ++ G) (fun p => List.perm_middle.mem_iff)
        (show nv + 1 + ts.length = nv + (ts.length + 1) by omega)
    have hlt := hA.ctx_lt
    have hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → SymArg.var nv ≠ .var y :=
      fun y m c1 hsf e => by
        have h := (hA.subZext_ok y m c1 hsf).1; cases e; exact Nat.lt_irrefl _ h
    cases loc with
    | gpr r =>
      dsimp only [bindBlockParams] at hb
      by_cases hgb : (!T.frame.scratch.contains r && isGprTy T.toIsa t) = true
      · rw [ite_eq_left hgb] at hb
        have hg : r ∉ T.frame.scratch ∧ isGprTy T.toIsa t = true := by simpa using hgb
        exact fin _ hb ((hA.bindSame x (not_vecBank_of_isGprTy hg.2)).pushReg (rl := .gpr r)
          (fun t' v' hm => mem_head_cases hlt hm
            (fun t v => GprHolds (T.mach.getGpr s r) t v) hp0) (scope_nv nv) hnsz)
      · rw [ite_eq_right hgb] at hb; cases hb
    | vec v =>
      dsimp only [bindBlockParams] at hb
      obtain ⟨w, hw, hb⟩ := Option.bind_eq_some_iff.mp hb
      by_cases hvb : (!T.vec.vecScratch.contains v) = true
      · rw [ite_eq_left hvb] at hb
        exact fin _ hb ((hA.bindIns x hw).pushReg (rl := .vec v)
          (fun t' v' hm => mem_head_cases hlt hm
            (fun t0 v0 => t0.size ≤ SlotWidth.w512.bits ∧ VecHolds (T.mach.getVec s v) t0 v0)
            ⟨hp0.1, hp0⟩) (scope_nv nv) hnsz)
      · rw [ite_eq_right hvb] at hb; cases hb
    | flag c =>
      dsimp only [bindBlockParams] at hb
      cases t with
      | bool =>
        exact fin _ hb ((hA.bindSame x id).pushReg (rl := .flag c)
          (fun t' v' hm =>
            mem_head_cases hlt hm (fun t v => FlagHolds (T.mach.evalCond s c) t v) hp0)
          (scope_nv nv) hnsz)
      | _ => cases hb
    | slot i w =>
      dsimp only [bindBlockParams] at hb
      obtain ⟨hgb, hb⟩ := ite_none_eq_some hb
      have hg : i + w.slots ≤ hints.nslots ∧
          (isGprTy T.toIsa t = false → ¬vecWidth? T.toIsa t = none) := by
        simpa [Option.isSome_iff_ne_none] using hgb
      obtain ⟨sl', ha, hb⟩ := Option.bind_eq_some_iff.mp hb
      have hA1 : Agree T (⟨t, x, nv⟩ :: G) (nv + 1)
          { st with vecWidths := match vecWidth? T.toIsa t with
            | some wt => st.vecWidths.insert nv wt | none => st.vecWidths } s σ := by
        cases hwt : vecWidth? T.toIsa t with
        | some wt => exact hA.bindIns x hwt
        | none =>
          refine hA.bindSame x ?_
          cases hgt : isGprTy T.toIsa t
          · exact (hg.2 hgt hwt).elim
          · exact not_vecBank_of_isGprTy hgt
      refine fin _ hb (hA1.setSlots (addSlotEntry_ok ha
        (fun j se hj => ⟨hA1.slots j se hj, hA1.slots_lt j se hj⟩) ?_ (scope_nv nv)
        (fun y wy hy t' v' hm => (hA1.vw y wy hy t' v' hm).2)
        (fun y hy t' v' hm => hA1.vt y t' v' hm hy)
        (by rw [hσ]; exact hg.1))
        (subZextOk_addSlotEntry hA1.subZext_ok ha hnsz))
      rcases hp0 with ⟨⟨bv, h1, h2, h3⟩, hpair⟩ | ⟨rfl, y, h1, h2⟩
      · refine Or.inl ⟨⟨bv, h1, fun sa hm => ?_⟩,
          fun t' v' hm => mem_head_cases hlt hm (fun t _ => IsVecBankTy t) hpair⟩
        rw [List.mem_singleton] at hm; subst hm
        exact fun t' v' hm =>
          mem_head_cases hlt hm (fun t v => t.size ≤ w.bits ∧ VecHolds bv t v) ⟨h2, h3⟩
      · refine Or.inr ⟨rfl, y, h1, fun sa hm => ?_⟩
        rw [List.mem_singleton] at hm; subst hm
        exact fun t' v' hm => mem_head_cases hlt hm (fun t v => GprHolds y t v) h2

public theorem bindAbiParams_aux {s : T.mach.MData} {σ : List (BitVec 64)} :
    ∀ (ts : List Ty) (xs : Tup Val ts) (locs : Tup (AbiReg T.Reg T.VReg) ts) (G : VCtx) (nv : Nat)
      (st st' : SymState T.toIsa), bindAbiParams T.toIsa locs nv st = some st' →
      TRel (T.mach.AbiHolds s) locs xs →
    Agree T G nv st s σ → Agree T (Tup.zip xs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s σ
  | [], _, _, G, nv, st, st', hb, _, hA => by dsimp only [bindAbiParams] at hb; cases hb; exact hA
  | t :: ts, (x, xs), (loc, locs), G, nv, st, st', hb, .cons hr0 hr', hA => by
    have fin := fun st1 hb1 (hA1 : Agree T _ _ st1 s σ) =>
      (bindAbiParams_aux ts xs locs (⟨t, x, nv⟩ :: G) _ st1 st' hb1 hr' hA1).congrG
        (G' := Tup.zip (x, xs) (Tup.levels (t :: ts) nv) ++ G) (fun p => List.perm_middle.mem_iff)
        (show nv + 1 + ts.length = nv + (ts.length + 1) by omega)
    have hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → SymArg.var nv ≠ .var y :=
      fun y m c1 hsf e => by
        have h := (hA.subZext_ok y m c1 hsf).1; cases e; exact Nat.lt_irrefl _ h
    cases loc with
    | gpr r =>
      dsimp only [bindAbiParams] at hb
      by_cases hg : isGprTy T.toIsa t = true
      · rw [ite_eq_left hg] at hb
        let zExt := if tyEq t (.bits 32) then r :: killZeroExt [r] st.zeroExt32 else st.zeroExt32
        have hzExt : ∀ q ∈ zExt,
            T.mach.getGpr s q = ((T.mach.getGpr s q).setWidth 32).setWidth 64 := by
          intro q hq; dsimp only [zExt] at hq
          by_cases ht32 : tyEq t (.bits 32) = true
          · rw [ite_eq_left ht32] at hq
            have ht32' : t = .bits 32 := tyEq_iff.mp ht32
            rcases List.mem_cons.mp hq with rfl | hq'
            · subst ht32'; have ⟨_, hw⟩ := hr0; rw [hw, setWidth_32_64_val]
            · exact hA.zeroExt32_ok q (List.mem_filter.mp hq').1
          · rw [ite_eq_right ht32] at hq; exact hA.zeroExt32_ok q hq
        have hreg : RegLocOk T.mach (⟨t, x, nv⟩ :: G) s (.var nv) (.gprZ r) :=
          ⟨fun t' v' hm => mem_head_cases hA.ctx_lt hm
              (fun t v => GprHolds (T.mach.getGpr s r) t v) (AbiGprHolds.toGprHolds hr0),
            fun t' v' hm => mem_head_cases hA.ctx_lt hm
              (fun t v => AbiGprHolds (T.mach.getGpr s r) t v) hr0⟩
        exact fin _ hb ((hA.bindSame x (not_vecBank_of_isGprTy hg)).pushRegZ (rl := .gprZ r)
          hreg (scope_nv nv) zExt hzExt hnsz)
      · rw [ite_eq_right hg] at hb; cases hb
    | vec v =>
      dsimp only [bindAbiParams] at hb
      obtain ⟨w, hw, hb⟩ := Option.bind_eq_some_iff.mp hb
      exact fin _ hb ((hA.bindIns x hw).pushReg (rl := .vec v)
        (fun t' v' hm => mem_head_cases hA.ctx_lt hm
          (fun t0 v0 => t0.size ≤ SlotWidth.w512.bits ∧ VecHolds (T.mach.getVec s v) t0 v0)
          ⟨hr0.1, hr0⟩) (scope_nv nv) hnsz)

/-- Block entry: the live set of `Entry` (lexical `defs`/`vw` of the enclosing group). -/
public theorem buildEntryBase_ok {G : VCtx} {nv : Nat} {vw : Trie SlotWidth} {defs : Trie DefFact}
    {live : List (SymArg × T.toIsa.Loc)} {st' : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)}
    (hb : buildEntryBase T.toIsa hints.nslots vw live
      { regs := [], slots := .empty, defs := defs, vecWidths := vw } = some st')
    (hlive : ∀ p ∈ live, LocOk T.mach G s σ p.1 p.2)
    (hlt : ∀ p ∈ live, symArgScopeOk nv p.1 = true) (hσ : σ.length = hints.nslots)
    (hA : Agree T G nv { regs := [], slots := .empty, defs := defs, vecWidths := vw } s σ) :
    Agree T G nv st' s σ :=
  buildEntryBase_aux hσ live _ _ rfl rfl hb hlive hlt hA

public theorem bindBlockParams_ok {G : VCtx} {nv : Nat} :
    ∀ {ts : List Ty} {xs : Tup Val ts} {ploc : List T.toIsa.Loc} {st st' : SymState T.toIsa}
      {s : T.mach.MData} {σ : List (BitVec 64)},
    bindBlockParams T.toIsa hints.nslots ts ploc nv st = some st' →
    ParamsOk T.mach s σ ts xs ploc → σ.length = hints.nslots → Agree T G nv st s σ →
    Agree T (Tup.zip xs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s σ :=
  fun hb hp hσ hA => bindBlockParams_aux hσ _ _ _ _ _ _ _ hb hp hA

public theorem bindAbiParams_ok {G : VCtx} {nv : Nat} :
    ∀ {ts : List Ty} {xs : Tup Val ts} {locs : Tup (AbiReg T.Reg T.VReg) ts}
      {st st' : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)},
    bindAbiParams T.toIsa locs nv st = some st' → TRel (T.mach.AbiHolds s) locs xs →
    Agree T G nv st s σ → Agree T (Tup.zip xs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s σ :=
  fun hb hr hA => bindAbiParams_aux _ _ _ _ _ _ _ hb hr hA

public theorem isStdBitWidth_spec {n : Nat} (h : isStdBitWidth n = true) :
    n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 := by
  dsimp only [isStdBitWidth] at h; simp only [Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with ((h | h) | h) | h <;> simp [h]

private theorem findSlotGprGo_spec {G : VCtx} {σ : List (BitVec 64)} {slots : Trie SlotEntry}
    (hS : ∀ j se, slots.find? j = some se → SlotOk G σ j se) {x : Nat} :
    ∀ (i fuel idx : Nat), findSlotGprGo slots x i fuel = some idx →
      idx < i + fuel ∧ ∃ w, σ[idx]? = some w ∧ ∀ t v, ⟨t, v, x⟩ ∈ G → GprHolds w t v
  | _, 0, _, h => by cases h
  | i, fuel + 1, idx, h => by
    dsimp only [findSlotGprGo] at h; cases hf : slots.find? i with
    | none =>
      rw [hf] at h
      obtain ⟨hlt, hw⟩ := findSlotGprGo_spec hS (i + 1) fuel idx h; exact ⟨by omega, hw⟩
    | some se =>
      rw [hf] at h; cases se with
      | vec _ _ =>
        obtain ⟨hlt, hw⟩ := findSlotGprGo_spec hS (i + 1) fuel idx h; exact ⟨by omega, hw⟩
      | gpr sas =>
        dsimp only at h; by_cases hany : (sas.any fun sa => symArgEq sa (.var x)) = true
        · rw [ite_eq_left hany] at h; cases h
          obtain ⟨sa, hsa, heq⟩ := List.any_eq_true.mp hany; cases symArgEq_eq heq
          obtain ⟨w, hw, hall⟩ := hS i _ hf; exact ⟨by omega, w, hw, hall (.var x) hsa⟩
        · rw [ite_eq_right hany] at h
          obtain ⟨hlt, hw⟩ := findSlotGprGo_spec hS (i + 1) fuel idx h; exact ⟨by omega, hw⟩
      | gprZ sas =>
        dsimp only at h; by_cases hany : (sas.any fun (sa, _) => symArgEq sa (.var x)) = true
        · rw [ite_eq_left hany] at h; cases h
          obtain ⟨⟨sa, z⟩, hsa, heq⟩ := List.any_eq_true.mp hany; cases symArgEq_eq heq
          obtain ⟨w, hw, hall⟩ := hS i _ hf; exact ⟨by omega, w, hw, (hall (.var x, z) hsa).1⟩
        · rw [ite_eq_right hany] at h
          obtain ⟨hlt, hw⟩ := findSlotGprGo_spec hS (i + 1) fuel idx h; exact ⟨by omega, hw⟩

public theorem findSlotGpr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {x idx : Nat}
    (hf : findSlotGpr hints.nslots st.slots x = some idx) :
    idx < hints.nslots ∧ ∃ w, σ[idx]? = some w ∧ ∀ t v, ⟨t, v, x⟩ ∈ G → GprHolds w t v := by
  simpa using findSlotGprGo_spec hA.slots 0 hints.nslots idx hf

private theorem spAddr_cell64 {zl : Bool} {idx : Nat} {w64 : BitVec 64}
    (hlt : idx < hints.nslots) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hσ : σ[idx]? = some w64) :
    ∃ R : Mem 64 → Prop, (cell64 ((spAddr T.toIsa idx).eval (T.mach.getGpr s)) w64 ⋆ R)
      (T.mach.mem s) := by
  have hi : idx < σ.length := by rw [hI.1]; omega
  have hwin := hI.window (i := idx) (k := 1) (by omega)
  rw [slice_one hi, array64_single] at hwin; rw [List.getElem?_eq_getElem hi] at hσ; cases hσ
  exact ⟨_, hwin⟩

public theorem spAddr_load_bits {zl : Bool} {idx w : Nat} {w64 : BitVec 64} {vx : BitVec w}
    (hlt : idx < hints.nslots) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hw : isStdBitWidth w = true) (hσ : σ[idx]? = some w64)
    (hgpr : GprHolds w64 (.bits w) vx) :
    loadVal (T.mach.mem s) (.bits w) ((spAddr T.toIsa idx).eval (T.mach.getGpr s)) = some vx := by
  obtain ⟨R, hcell⟩ := spAddr_cell64 hlt hI hσ
  rw [loadVal_bits_of_cell64 (isStdBitWidth_spec hw) hcell, hgpr.2]

public theorem spAddr_load_bool {zl : Bool} {idx : Nat} {w64 : BitVec 64} {b : Bool}
    (hlt : idx < hints.nslots) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hσ : σ[idx]? = some w64) (hgpr : GprHolds w64 .bool b) :
    ∃ v8 : BitVec 8,
      loadVal (T.mach.mem s) (.bits 8) ((spAddr T.toIsa idx).eval (T.mach.getGpr s)) = some v8 ∧
      v8 = BitVec.ofNat 8 b.toNat := by
  obtain ⟨R, hcell⟩ := spAddr_cell64 hlt hI hσ
  exact ⟨w64.setWidth 8, loadVal_bits_of_cell64 (.inl rfl) hcell, hgpr⟩

end Lemmas

public theorem gprSym_match {G : VCtx} {w : BitVec 64} {sa' sa : SymArg} (h : GprSym G w sa')
    (hm : symArgMatchesGpr sa' sa = true) : GprSym G w sa := GprSym.ofMatch hm h

public theorem asZext32_ok {G : VCtx} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {v idx : Nat}
    (h : asZext32? defs v = some idx) :
    ∀ vv : BitVec 64, ⟨i64, vv, v⟩ ∈ G →
      ∃ vi : BitVec 32, ⟨.bits 32, vi, idx⟩ ∈ G ∧ vv = vi.setWidth 64 := by
  intro vv hmv; dsimp only [asZext32?] at h; cases hdv : defs.find? v with
  | none => rw [hdv] at h; cases h
  | some df =>
    rw [hdv] at h; cases df with
    | zextVar m n idx0 =>
      dsimp only at h; obtain ⟨hc, rfl⟩ := ite_some_none_eq_some h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc; rcases hc with ⟨rfl, rfl⟩
      obtain ⟨vi32, hmi, hvv⟩ := (hdefs v _ hdv).2.2.2 vv hmv
      exact ⟨vi32, hmi, by simp [hvv, BitVec.zeroExtend]⟩
    | _ => cases h

public theorem zextAddrSumVar_ok {G : VCtx} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {b i sh rb ridx zv : Nat}
    {d : BitVec 64} {vb0 vi0 : BitVec 64} (hb0 : ⟨i64, vb0, b⟩ ∈ G) (hi0 : ⟨i64, vi0, i⟩ ∈ G)
    (h : zextAddrSumVar? defs b i sh = some (rb, ridx, zv)) :
    ∃ (vb : BitVec 64) (vi : BitVec 32),
      ⟨i64, vb, rb⟩ ∈ G ∧ ⟨.bits 32, vi, ridx⟩ ∈ G ∧
      vb0 + (vi0 <<< sh) + d = vb + (vi.setWidth 64 <<< sh) + d := by
  dsimp only [zextAddrSumVar?] at h; cases hi : asZext32? defs i with
  | some idx =>
    rw [hi] at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hed⟩
    rcases Prod.mk.inj hed with ⟨rfl, rfl⟩
    obtain ⟨vi, hmi, hvi⟩ := asZext32_ok hdefs hi vi0 hi0
    exact ⟨vb0, vi, hb0, hmi, by simp [hvi]⟩
  | none =>
    rw [hi] at h; dsimp only at h; by_cases hsh0 : Nat.beq sh 0 = true
    · rw [ite_eq_left hsh0] at h; obtain rfl : sh = 0 := Nat.beq_eq.mp hsh0
      obtain ⟨idx, hbz, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, rfl⟩
      obtain ⟨vb, hmb, hvb⟩ := asZext32_ok hdefs hbz vb0 hb0
      exact ⟨vi0, vb, hi0, hmb, by simp [hvb, BitVec.add_comm]⟩
    · rw [ite_eq_right hsh0] at h; cases h

end Rega
end LeanQbe.T
