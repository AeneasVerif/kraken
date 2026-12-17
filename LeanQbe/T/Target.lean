module

meta import Lean.Elab.Deriving.ToExpr
public import Kraken.OmniSemantics
public import LeanQbe.T.Slice
public import LeanQbe.T.Trie
public import LeanQbe.T.Logic.Mem

/-!
# Typed Target Interface, Disjoint Sub-Records, `Hints`, `FnSpec`, and `backendOk`

Target-generic contract for `Rega`, scalar/vector instruction selection (`Gpr*`/`Vec*`),
ABI frames (`Frame*`), and `Main`. Representation-agnostic (PHOAS-first; zero `Kraken.X64`/
`AArch64`/`TFlat` imports), specifying machine invariants, clobber masks, and ABI rules.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false
set_option deriving.decEq.linear_construction_threshold 6

public section

namespace LeanQbe.T

/-- Continuation-passing form of `Eventually.step` (relocated from `Kraken/OmniSemantics.lean`). -/
theorem step_cps {State : Type} (trans : State → @_root_.Post State → Prop)
    (post : @_root_.Post State) (initial : State) :
    trans initial (fun mid => Eventually trans post mid) → Eventually trans post initial := by
  intro h
  exact .step initial _ h (fun _ => id)

section
@[expose] public section

/-! ## 1. 8-Byte Stack-Slot Granules (reusing `region`/`cell64`/`array64` from `Logic.Mem`) -/

set_option genInjectivity true in set_option genCtorIdx true in
inductive SlotWidth where
  | w64 | w128 | w256 | w512
  deriving DecidableEq, Inhabited
@[reducible] def SlotWidth.slots (w : SlotWidth) : Nat := SlotWidth.casesOn w 1 2 4 8
@[reducible] def SlotWidth.bits (w : SlotWidth) : Nat := SlotWidth.casesOn w 64 128 256 512
def unpackSlotWords : SlotWidth → BitVec 512 → List (BitVec 64)
  | .w64, v => [v.extractLsb' 0 64]
  | .w128, v => [v.extractLsb' 0 64, v.extractLsb' 64 64]
  | .w256, v =>
    [v.extractLsb' 0 64, v.extractLsb' 64 64, v.extractLsb' 128 64, v.extractLsb' 192 64]
  | .w512, v =>
    [v.extractLsb' 0 64, v.extractLsb' 64 64, v.extractLsb' 128 64, v.extractLsb' 192 64,
     v.extractLsb' 256 64, v.extractLsb' 320 64, v.extractLsb' 384 64, v.extractLsb' 448 64]

/-! ## 2. Flat `Loc`, Clobber Masks, Moves, and Logarithmic Trie `Hints` -/

abbrev FlagMask : Type := BitVec 8
def FlagMask.none : FlagMask := 0x00#8
def FlagMask.all  : FlagMask := 0xFF#8
@[reducible] def FlagMask.disjoint (reads clob : FlagMask) : Bool := (reads &&& clob) == 0#8

set_option genInjectivity true in set_option genCtorIdx true in
inductive Loc (Reg VReg Cond : Type) where
  | gpr (r : Reg) | vec (v : VReg) | flag (c : Cond) | slot (i : Nat) (w : SlotWidth)
  deriving DecidableEq

set_option genInjectivity true in set_option genCtorIdx true in
inductive VariantHint where
  | default | adcx | adox | mulxFast | decInc | disp (off : Int64) | noFlags
  deriving Inhabited
def VariantHint.toKey (v : VariantHint) : Nat × Int64 :=
  VariantHint.casesOn v (0, 0) (1, 0) (2, 0) (3, 0) (4, 0) (fun o => (5, o)) (6, 0)
def VariantHint.ofKey : Nat × Int64 → Option VariantHint
  | (0, _) => some .default | (1, _) => some .adcx | (2, _) => some .adox
  | (3, _) => some .mulxFast | (4, _) => some .decInc | (5, o) => some (.disp o)
  | (6, _) => some .noFlags | _ => none
theorem VariantHint.ofKey_toKey (v : VariantHint) : VariantHint.ofKey v.toKey = some v := by
  cases v <;> rfl
def VariantHint.decEq (a b : VariantHint) : Decidable (a = b) :=
  if h : a.toKey = b.toKey then
    isTrue (Option.some.inj ((VariantHint.ofKey_toKey a).symm.trans
      (by rw [h]; exact VariantHint.ofKey_toKey b)))
  else isFalse (fun he => h (congrArg VariantHint.toKey he))

instance : DecidableEq VariantHint := VariantHint.decEq

set_option genInjectivity true in set_option genCtorIdx true in
/-- Checked moves: all preserve flags (`clob = 0#8`). `setcc` is the sole flag move. -/
inductive Move (Reg VReg Cond : Type) where
  | mov (d s : Reg) | movi (d : Reg) (c : BitVec 64) | ld (d : Reg) (i : Nat)
  | st (i : Nat) (s : Reg) | setcc (d : Reg) (c : Cond) | vmov (w : SlotWidth) (d s : VReg)
  | vmovi (w : SlotWidth) (d : VReg) (c : BitVec 512)
  | vld (w : SlotWidth) (d : VReg) (i : Nat) | vst (w : SlotWidth) (i : Nat) (s : VReg)

structure PreStep (Reg VReg Cond : Type) where
  clearFlags : Bool := false
  moves : List (Move Reg VReg Cond) := []
  deriving Inhabited

set_option genInjectivity true in set_option genCtorIdx true in
inductive SymArg where
  | var (x : Nat) | immBool (b : Bool)
  | immBits (w : Nat) (c : BitVec 64) | immVec (w : SlotWidth) (c : BitVec 512)
  deriving DecidableEq

structure Entry (Reg VReg Cond : Type) where
  live : List (SymArg × Loc Reg VReg Cond) := []
  ploc : List (Loc Reg VReg Cond) := []
  liveZ : List Bool := []
  plocZ : List Bool := []
  deriving Inhabited

structure Hints (Reg VReg Cond : Type) where
  dest : Trie (Loc Reg VReg Cond) := .empty
  entry : Trie (Entry Reg VReg Cond) := .empty
  pre : Trie (PreStep Reg VReg Cond) := .empty
  variant : Trie VariantHint := .empty
  elide : Trie Bool := .empty
  invertJnz : Trie Bool := .empty
  /-- `ip`s of `let [.bool] …; jnz (.var nv) t e` sites whose flag is dead in both arms
  (precomputed `Rega.exprFreeOfVar` lookahead; consumed by `Rega.deferJnzNext`). -/
  deferJnz : Trie Bool := .empty
  /-- `ip`s of `let [_] op …; let op2 k` sites (`Rega.isLeaDeferCand op`) whose result is dead in
  `k` (precomputed `Rega.exprFreeOfVar` lookahead; consumed by `Rega.deferLeaNext`). -/
  deferLea : Trie Bool := .empty
  /-- Untrusted hint: `true` at `ip`s where status flags are dead after `ip` (enabling
  flag-clobbering zero materialization via `GprIsa.moviDeadFlags?`). -/
  deadFlags : Trie Bool := .empty
  /-- Untrusted hint: `true` at `umulw`/`smulw` `ip`s whose low result is dead (`mulHi?`). -/
  mulHiIps : Trie Bool := .empty
  /-- Untrusted hint: `true` at `cmp` `ip`s whose `.bool` result is only consumed as a flag. -/
  flagOnlyBool : Trie Bool := .empty
  nslots : Nat := 0
  saved : List Reg := []
  /-- Optional RLE-encoded precomputed `CrossPlan`s `(p1, p2 [, p3, p4])` for
  `Func.pathCondOptWith` / `pathCondOptFlatWith` (`[]` = fallback to `planCrossOpt`). -/
  crossData : List Nat := []
  /-- Total static byte size reserved for addressable `Expr.stackalloc` objects (`0` = no slab). -/
  allocBytes : Nat := 0
  /-- Maximum number of 8-byte outgoing stack-argument slots across `.call`/`.callTable` sites
  (`0` = register-only ABI; outgoing stack args occupy physical slots `[0 .. outSlots)`). -/
  outSlots : Nat := 0

end
end

deriving instance Repr for SlotWidth
deriving instance Repr for SymArg
deriving instance Repr for Move

private def Move.toKey {R V C : Type} (m : Move R V C) :
    (Nat × Option R × Option R) × (Option V × Option V × Option C) ×
      (SlotWidth × Nat × BitVec 64 × BitVec 512) :=
  Move.casesOn m
    (fun d s => ((0, some d, some s), (none, none, none), (.w64, 0, 0, 0)))
    (fun d c => ((1, some d, none), (none, none, none), (.w64, 0, c, 0)))
    (fun d i => ((2, some d, none), (none, none, none), (.w64, i, 0, 0)))
    (fun i s => ((3, none, some s), (none, none, none), (.w64, i, 0, 0)))
    (fun d c => ((4, some d, none), (none, none, some c), (.w64, 0, 0, 0)))
    (fun w d s => ((5, none, none), (some d, some s, none), (w, 0, 0, 0)))
    (fun w d c => ((6, none, none), (some d, none, none), (w, 0, 0, c)))
    (fun w d i => ((7, none, none), (some d, none, none), (w, i, 0, 0)))
    (fun w i s => ((8, none, none), (none, some s, none), (w, i, 0, 0)))

private def Move.ofKey {R V C : Type}
    (k : (Nat × Option R × Option R) × (Option V × Option V × Option C) ×
      (SlotWidth × Nat × BitVec 64 × BitVec 512)) : Option (Move R V C) :=
  let t := k.1.1; let r1 := k.1.2.1; let r2 := k.1.2.2
  let v1 := k.2.1.1; let v2 := k.2.1.2.1; let c1 := k.2.1.2.2
  let w := k.2.2.1; let i := k.2.2.2.1; let b64 := k.2.2.2.2.1; let b512 := k.2.2.2.2.2
  Nat.casesOn t (r1.bind fun d => r2.map fun s => .mov d s) fun t =>
  Nat.casesOn t (r1.map fun d => .movi d b64) fun t =>
  Nat.casesOn t (r1.map fun d => .ld d i) fun t =>
  Nat.casesOn t (r2.map fun s => .st i s) fun t =>
  Nat.casesOn t (r1.bind fun d => c1.map fun c => .setcc d c) fun t =>
  Nat.casesOn t (v1.bind fun d => v2.map fun s => .vmov w d s) fun t =>
  Nat.casesOn t (v1.map fun d => .vmovi w d b512) fun t =>
  Nat.casesOn t (v1.map fun d => .vld w d i) fun t =>
  Nat.casesOn t (v2.map fun s => .vst w i s) fun _ => none

private theorem Move.ofKey_toKey {R V C : Type} (m : Move R V C) :
    Move.ofKey m.toKey = some m := by
  cases m <;> rfl

/-- Compact non-exposed `O(N)` `DecidableEq` for `Move` (avoids `Move.match_on_same_ctor`). -/
def Move.decEq {R V C : Type} [DecidableEq R] [DecidableEq V] [DecidableEq C]
    (a b : Move R V C) : Decidable (a = b) :=
  if h : (a.toKey == b.toKey) = true then
    isTrue (by
      have hk : a.toKey = b.toKey := LawfulBEq.eq_of_beq h
      exact Option.some.inj
        ((Move.ofKey_toKey a).symm.trans (by rw [hk]; exact Move.ofKey_toKey b)))
  else isFalse (fun he => h (by subst he; exact beq_self_eq_true a.toKey))

instance {R V C : Type} [DecidableEq R] [DecidableEq V] [DecidableEq C] :
    DecidableEq (Move R V C) := Move.decEq
deriving instance Hashable for SlotWidth
deriving instance Hashable for VariantHint
public meta section
deriving instance Lean.ToExpr for SlotWidth
deriving instance Lean.ToExpr for Loc
deriving instance Lean.ToExpr for VariantHint
deriving instance Lean.ToExpr for Move
deriving instance Lean.ToExpr for PreStep
deriving instance Lean.ToExpr for SymArg
deriving instance Lean.ToExpr for Entry
def Hints.natChunkToExpr (ns : List Nat) : Lean.Expr :=
  let natTy := Lean.mkConst ``Nat
  ns.foldr (fun n acc =>
    Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) natTy (Lean.toExpr n) acc)
    (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) natTy)
def Hints.splitChunks {α : Type _} (sz : Nat) (xs : List α) : Array (List α) :=
  let rec go : Nat → List α → Array (List α) → Array (List α)
    | 0, _, acc => acc
    | fuel + 1, cur, acc =>
      List.casesOn cur acc fun _ _ => go fuel (cur.drop sz) (acc.push (cur.take sz))
    termination_by structural fuel => fuel
  go (xs.length + 1) xs #[]
def Hints.mergeAppendExpr (chunks : Array Lean.Expr) (lo hi : Nat) : Lean.Expr :=
  let natTy := Lean.mkConst ``Nat
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) natTy
  let rec go (fuel lo hi : Nat) : Lean.Expr :=
    Nat.casesOn fuel nilE fun f =>
      if hi ≤ lo then nilE
      else if lo + 1 < hi then
        let mid := (lo + hi) / 2
        Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) natTy (go f lo mid) (go f mid hi)
      else chunks[lo]!
    termination_by structural fuel
  go (hi - lo + 1) lo hi
/-- Encode `List Nat` as a balanced tree of `List.append` over `≤ 128`-element chunks so kernel
typechecking never exceeds `maxRecDepth` on large `Hints.crossData` payloads. -/
def balancedListNatToExpr (ns : List Nat) : Lean.Expr :=
  let cs := (Hints.splitChunks 128 ns).map Hints.natChunkToExpr
  Hints.mergeAppendExpr cs 0 cs.size
instance {R V C : Type} [Lean.ToExpr R] [Lean.ToExpr V] [Lean.ToExpr C] :
    Lean.ToExpr (Hints R V C) where
  toTypeExpr := Lean.mkApp3 (Lean.mkConst ``Hints)
    (Lean.toTypeExpr R) (Lean.toTypeExpr V) (Lean.toTypeExpr C)
  toExpr h := Lean.mkAppN (Lean.mkConst ``Hints.mk)
    #[Lean.toTypeExpr R, Lean.toTypeExpr V, Lean.toTypeExpr C,
      Lean.toExpr h.dest, Lean.toExpr h.entry, Lean.toExpr h.pre, Lean.toExpr h.variant,
      Lean.toExpr h.elide, Lean.toExpr h.invertJnz, Lean.toExpr h.deferJnz, Lean.toExpr h.deferLea,
      Lean.toExpr h.deadFlags, Lean.toExpr h.mulHiIps, Lean.toExpr h.flagOnlyBool,
      Lean.toExpr h.nslots, Lean.toExpr h.saved,
      balancedListNatToExpr h.crossData, Lean.toExpr h.allocBytes, Lean.toExpr h.outSlots]
end

section
@[expose] public section

/-- Total local body slots (`h.nslots + h.outSlots`; `h.nslots` by `rfl` when `outSlots = 0`). -/
@[reducible] def Hints.localSlots {R V C : Type} (h : Hints R V C) : Nat :=
  h.nslots + h.outSlots

/-- Starting 8-byte slot index of the addressable stack slab (`h.nslots` by `rfl` when
`outSlots = 0 ∧ allocBytes = 0`; rounded to an even slot so `8 * slabBaseSlot % 16 = 0` when
`allocBytes > 0`). -/
def Hints.slabBaseSlot {R V C : Type} (h : Hints R V C) : Nat :=
  let n := h.nslots + h.outSlots
  Nat.casesOn h.allocBytes n fun _ => n + n % 2

/-- Number of 8-byte granules reserved for addressable `stackalloc` objects
(`0` when `allocBytes = 0`). -/
def Hints.slabSlots {R V C : Type} (h : Hints R V C) : Nat :=
  Nat.casesOn h.allocBytes 0 fun b => (b + 8) / 8

/-- Total local slots passed to `enterFn?`/`leaveFn?`/`prologue`/`epilogue` (`h.nslots` by `rfl`
when `allocBytes = 0`). -/
def Hints.frameLocalSlots {R V C : Type} (h : Hints R V C) : Nat :=
  h.slabBaseSlot + h.slabSlots
def Hints.totalSlots {R V C : Type} (h : Hints R V C) : Nat :=
  h.frameLocalSlots + h.saved.length

/-! ## 3. Physical Snippet Operands and Disjoint `Isa` Sub-Records -/

set_option genInjectivity true in set_option genCtorIdx true in
/-- Supported SIB / scaled-index address scale factors (`scale ∈ {1, 2, 4, 8}`). -/
inductive AddrScale | s1 | s2 | s4 | s8 deriving DecidableEq, Inhabited
def AddrScale.shift : AddrScale → Nat
  | .s1 => 0 | .s2 => 1 | .s4 => 2 | .s8 => 3
def AddrScale.bytes : AddrScale → Nat
  | .s1 => 1 | .s2 => 2 | .s4 => 4 | .s8 => 8
def AddrScale.ofShift? (n : Nat) : Option AddrScale :=
  Nat.casesOn n (some .s1) fun n => Nat.casesOn n (some .s2) fun n =>
    Nat.casesOn n (some .s4) fun n => Nat.casesOn n (some .s8) fun _ => none

set_option genInjectivity true in set_option genCtorIdx true in
/-- Immediate shift applied to the second operand of a fused `GprIsa.shiftAlu` ALU op. -/
inductive AluShift | lsl | lsr | asr deriving DecidableEq
def AluShift.eval {w : Nat} : AluShift → BitVec w → Nat → BitVec w
  | .lsl, v, k => v <<< k | .lsr, v, k => v >>> k | .asr, v, k => v.sshiftRight k

set_option genInjectivity true in set_option genCtorIdx true in
/-- Unary bitfield extract/insert operations for `GprIsa.bitfield?` (`UBFX`/`SBFX`/`UBFIZ`). -/
inductive BitfieldOp | ubfx | sbfx | ubfiz deriving DecidableEq, BEq
def BitfieldOp.eval {w : Nat} : BitfieldOp → BitVec w → Nat → Nat → BitVec w
  | .ubfx, x, lsb, width => ((x >>> lsb).setWidth width).setWidth w
  | .sbfx, x, lsb, width => ((x >>> lsb).setWidth width).signExtend w
  | .ubfiz, x, lsb, width => ((x.setWidth width).setWidth w) <<< lsb

set_option genInjectivity true in set_option genCtorIdx true in
inductive AddrArg (Reg : Type) where
  | baseDisp (base : Reg) (disp : Int64 := 0)
  | baseIdxDisp (base idx : Reg) (scale : AddrScale := .s1) (disp : Int64 := 0)
  | imm (addr : BitVec 64)
  deriving DecidableEq
def AddrArg.eval {Reg : Type} (get : Reg → BitVec 64) : AddrArg Reg → BitVec 64
  | .baseDisp r d => get r + d.toBitVec
  | .baseIdxDisp b i sc d => get b + (get i <<< sc.shift) + d.toBitVec
  | .imm a => a
def AddrArg.regs {Reg : Type} : AddrArg Reg → List Reg
  | .baseDisp r _ => [r] | .baseIdxDisp b i _ _ => [b, i] | .imm _ => []

set_option genInjectivity true in set_option genCtorIdx true in
inductive PArg (Reg VReg Cond : Type) : Ty → Type where
  | gpr {t : Ty} (r : Reg) : PArg Reg VReg Cond t
  | vec {t : Ty} (v : VReg) : PArg Reg VReg Cond t
  | flag (c : Cond) : PArg Reg VReg Cond .bool
  | imm {t : Ty} (c : Val t) : PArg Reg VReg Cond t

set_option genInjectivity true in set_option genCtorIdx true in
inductive PDst (Reg VReg Cond : Type) : Ty → Type where
  | gpr {t : Ty} (r : Reg) : PDst Reg VReg Cond t
  | vec {t : Ty} (v : VReg) : PDst Reg VReg Cond t
  | flag (c : Cond) : PDst Reg VReg Cond .bool

@[simp] def PArg.gprs {R V C : Type} {t : Ty} : PArg R V C t → List R
  | .gpr r => [r] | .vec _ => [] | .flag _ => [] | .imm _ => []

@[simp] def PArg.vecs {R V C : Type} {t : Ty} : PArg R V C t → List V
  | .gpr _ => [] | .vec v => [v] | .flag _ => [] | .imm _ => []

@[simp] def PDst.gprs {R V C : Type} {t : Ty} : PDst R V C t → List R
  | .gpr r => [r] | .vec _ => [] | .flag _ => []

@[simp] def PDst.vecs {R V C : Type} {t : Ty} : PDst R V C t → List V
  | .gpr _ => [] | .vec v => [v] | .flag _ => []

end
end

deriving instance Hashable for AddrScale
public meta section
deriving instance Lean.ToExpr for AddrScale
end
deriving instance Repr for AluShift
@[expose] def tupFlatMap {F : Ty → Type} {α : Type} (f : {t : Ty} → F t → List α) :
    {ts : List Ty} → Tup F ts → List α
  | [], () => []
  | _ :: _, (x, xs) => f x ++ tupFlatMap f xs
  termination_by structural ts => ts

@[simp] theorem tupFlatMap_nil {F : Ty → Type} {α : Type} (f : {t : Ty} → F t → List α)
    (xs : Tup F []) :
    tupFlatMap (F := F) f (ts := []) xs = [] := rfl

@[simp] theorem tupFlatMap_cons {F : Ty → Type} {α : Type} (f : {t : Ty} → F t → List α)
    {t : Ty} {ts : List Ty} (xs : Tup F (t :: ts)) :
    tupFlatMap (F := F) f (ts := t :: ts) xs = f xs.1 ++ tupFlatMap (F := F) f xs.2 := rfl
@[expose] def tupArgGprs {R V C : Type} {ts : List Ty} (xs : Tup (PArg R V C) ts) : List R :=
  tupFlatMap PArg.gprs xs
@[expose] def tupArgVecs {R V C : Type} {ts : List Ty} (xs : Tup (PArg R V C) ts) : List V :=
  tupFlatMap PArg.vecs xs
@[expose] def tupDstGprs {R V C : Type} {ts : List Ty} (xs : Tup (PDst R V C) ts) : List R :=
  tupFlatMap PDst.gprs xs
@[expose] def tupDstVecs {R V C : Type} {ts : List Ty} (xs : Tup (PDst R V C) ts) : List V :=
  tupFlatMap PDst.vecs xs
theorem tupArgGprs_nil {R V C : Type} (xs : Tup (PArg R V C) []) :
    tupArgGprs (R := R) (V := V) (C := C) (ts := []) xs = [] := rfl
theorem tupArgGprs_cons {R V C : Type} {t : Ty} {ts : List Ty} (xs : Tup (PArg R V C) (t :: ts)) :
    tupArgGprs (ts := t :: ts) xs = xs.1.gprs ++ tupArgGprs xs.2 := rfl
theorem tupArgVecs_nil {R V C : Type} (xs : Tup (PArg R V C) []) :
    tupArgVecs (R := R) (V := V) (C := C) (ts := []) xs = [] := rfl
theorem tupArgVecs_cons {R V C : Type} {t : Ty} {ts : List Ty} (xs : Tup (PArg R V C) (t :: ts)) :
    tupArgVecs (ts := t :: ts) xs = xs.1.vecs ++ tupArgVecs xs.2 := rfl
theorem tupDstGprs_nil {R V C : Type} (xs : Tup (PDst R V C) []) :
    tupDstGprs (R := R) (V := V) (C := C) (ts := []) xs = [] := rfl
theorem tupDstGprs_cons {R V C : Type} {t : Ty} {ts : List Ty} (xs : Tup (PDst R V C) (t :: ts)) :
    tupDstGprs (ts := t :: ts) xs = xs.1.gprs ++ tupDstGprs xs.2 := rfl
theorem tupDstVecs_nil {R V C : Type} (xs : Tup (PDst R V C) []) :
    tupDstVecs (R := R) (V := V) (C := C) (ts := []) xs = [] := rfl
theorem tupDstVecs_cons {R V C : Type} {t : Ty} {ts : List Ty} (xs : Tup (PDst R V C) (t :: ts)) :
    tupDstVecs (ts := t :: ts) xs = xs.1.vecs ++ tupDstVecs xs.2 := rfl

/-- Scalar opcode gate (`module` `rfl`-safe via `contains`/`Nat.ble`):
splits `hasBitCounts` from `hasPopcnt`. -/
@[expose] def defaultSupportsScalarOp (ws : List Nat) (hasBitCounts hasPopcnt hasDiv0 : Bool)
    {sig rs : List Ty} (code : OpCode sig rs)
    (_args : Tup (Arg (fun _ => Unit)) sig) : Bool :=
  let hasW (n : Nat) : Bool := ws.contains n
  let bitsOk (t : Ty) : Bool := Ty.casesOn t false hasW (fun _ => false) (fun _ _ => false)
  let bbOk (t : Ty) : Bool := Ty.casesOn t true hasW (fun _ => false) (fun _ _ => false)
  let bswapOk (t : Ty) : Bool :=
    Ty.casesOn t false (fun n => hasW n && (n % 8 == 0) && Nat.ble 9 n)
      (fun _ => false) (fun _ _ => false)
  let extOk (m n : Nat) : Bool := hasW m && hasW n && Nat.ble (m + 1) n
  let bcOk (n : Nat) : Bool := hasBitCounts && hasW n
  let d0Ok (n : Nat) : Bool := hasDiv0 && hasW n
  let f1 : Ty → Bool := fun _ => false
  let f2 : Ty → Ty → Bool := fun _ _ => false
  let fb : Ty → BitVec 8 → Bool := fun _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    bbOk bitsOk bitsOk bitsOk bitsOk bbOk bbOk bbOk bbOk fb
    bitsOk bitsOk bitsOk bitsOk bitsOk hasW hasW bswapOk bcOk bcOk bcOk bcOk
    (fun n => hasPopcnt && hasW n) (fun _ t _ _ => bitsOk t) bitsOk (fun _ _ _ => false)
    extOk extOk (fun m n => hasW m && hasW n && Nat.ble (n + 1) m) hasW
    hasW hasW hasW hasW hasW hasW hasW hasW d0Ok d0Ok d0Ok d0Ok
    f2 f2 (fun t u _ => bitsOk t && bitsOk u) fb f1 fb fb false false false
    (fun _ _ => false) f1 f2 (fun _ _ _ => false) (fun _ _ _ => false) fb f2
    f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) f2 (fun _ => false) bbOk

section
@[expose] public section

set_option genInjectivity true in set_option genCtorIdx true in
/-- Cached intra-block scratch-register (`.X16`) address base expression for `armSetupAddrScr`. -/
inductive ScrAddr (Reg : Type) where
  | idxShift (zextIdx : Bool) (base idx : Reg) (sc : AddrScale)
  | baseDisp (base : Reg) (disp : BitVec 64)
  deriving DecidableEq

/-- Exact 64-bit address value represented by `sa` under `getGpr`. -/
def ScrAddr.eval {Reg : Type} (getGpr : Reg → BitVec 64) : ScrAddr Reg → BitVec 64
  | .idxShift true b i sc => getGpr b + (((getGpr i).setWidth 32).setWidth 64 <<< sc.shift)
  | .idxShift false b i sc => getGpr b + (getGpr i <<< sc.shift)
  | .baseDisp b d => getGpr b + d

/-- Registers referenced by cached scratch-address expression `sa`. -/
def ScrAddr.regs {Reg : Type} : ScrAddr Reg → List Reg
  | .idxShift _ b i _ => [b, i] | .baseDisp b _ => [b]

/-- Drop cached scratch-address entry if any referenced base/index register is in `gClob`. -/
def killScrAddr {Reg : Type} [DecidableEq Reg] (gClob : List Reg)
    (sa : Option (ScrAddr Reg)) : Option (ScrAddr Reg) :=
  Option.casesOn sa none fun a =>
    ScrAddr.casesOn a
      (fun z b i sc => if gClob.contains b || gClob.contains i then none
        else some (.idxShift z b i sc))
      (fun b d => if gClob.contains b then none else some (.baseDisp b d))
abbrev GprEmit (D : Type) : Type := Option (List D × FlagMask)
abbrev GprScr (R : Type) : Type := List (R × BitVec 64)
abbrev GprScrRes (R D : Type) : Type := Option (List D × FlagMask × List (R × BitVec 64))
abbrev GprAddrScrRes (R D : Type) : Type :=
  Option (List D × FlagMask × List (R × BitVec 64) × Option (ScrAddr R))
abbrev GprOpFn (R V C D : Type) : Type :=
  {sig rs : List Ty} → OpCode sig rs → Tup (PArg R V C) sig → Tup (PDst R V C) rs →
    VariantHint → GprEmit D
abbrev GprOpPred (R V C : Type) : Type :=
  {sig rs : List Ty} → OpCode sig rs → Tup (PArg R V C) sig → Tup (PDst R V C) rs → Bool
abbrev GprTestOpFn (R V C D : Type) : Type :=
  (w : Nat) → (neg : Bool) → PArg R V C (.bits w) → PArg R V C (.bits w) → PDst R V C .bool →
    GprEmit D
abbrev GprCmpMemFn (R V C D : Type) : Type :=
  (co : CmpOp) → (w : Nat) → AddrArg R → PArg R V C (.bits w) → PDst R V C .bool → GprEmit D
abbrev GprTestMemFn (R V C D : Type) : Type :=
  (w : Nat) → (neg : Bool) → AddrArg R → PArg R V C (.bits w) → PDst R V C .bool → GprEmit D
abbrev GprAluMemFn (R V C D : Type) : Type :=
  (w : Nat) → OpCode [.bits w, .bits w] [.bits w] → (memRhs : Bool) → AddrArg R →
    PArg R V C (.bits w) → R → GprEmit D
abbrev GprCmpMemZextFn (R V C D : Type) : Type :=
  (co : CmpOp) → (w : Nat) → R → R → AddrScale → Int64 → PArg R V C (.bits w) →
    PDst R V C .bool → GprEmit D
abbrev GprShiftAluFn (R D : Type) : Type :=
  (w : Nat) → OpCode [.bits w, .bits w] [.bits w] → R → R → AluShift → Nat → R → GprEmit D
abbrev GprShiftCmpFn (R V C D : Type) : Type :=
  (o : CmpOp) → (w : Nat) → R → R → AluShift → Nat → Bool → PDst R V C .bool → GprEmit D
abbrev GprStoreScrFn (R V C D : Type) : Type :=
  GprScr R → (t : Ty) → PArg R V C t → AddrArg R → GprScrRes R D
abbrev GprStoreZextScrFn (R V C D : Type) : Type :=
  GprScr R → (t : Ty) → PArg R V C t → R → R → AddrScale → Int64 → GprScrRes R D
abbrev GprLoadScrFn (R D : Type) : Type := GprScr R → Ty → R → AddrArg R → GprScrRes R D
abbrev GprLoadZextScrFn (R D : Type) : Type :=
  GprScr R → Ty → R → R → R → AddrScale → Int64 → GprScrRes R D
abbrev GprOpScrFn (R V C D : Type) : Type :=
  GprScr R → {sig rs : List Ty} → OpCode sig rs → Tup (PArg R V C) sig → Tup (PDst R V C) rs →
    VariantHint → GprScrRes R D
abbrev GprStoreAddrScrFn (R V C D : Type) : Type :=
  GprScr R → Option (ScrAddr R) → (t : Ty) → PArg R V C t → AddrArg R → GprAddrScrRes R D
abbrev GprStoreZextAddrScrFn (R V C D : Type) : Type :=
  GprScr R → Option (ScrAddr R) → (t : Ty) → PArg R V C t → R → R → AddrScale → Int64 →
    GprAddrScrRes R D
abbrev GprLoadAddrScrFn (R D : Type) : Type :=
  GprScr R → Option (ScrAddr R) → Ty → R → AddrArg R → GprAddrScrRes R D
abbrev GprLoadZextAddrScrFn (R D : Type) : Type :=
  GprScr R → Option (ScrAddr R) → Ty → R → R → R → AddrScale → Int64 → GprAddrScrRes R D
abbrev GprOpAddrScrFn (R V C D : Type) : Type :=
  GprScr R → Option (ScrAddr R) → {sig rs : List Ty} → OpCode sig rs → Tup (PArg R V C) sig →
    Tup (PDst R V C) rs → VariantHint → GprAddrScrRes R D
abbrev GprLeaScrFn (R D : Type) : Type :=
  Option (ScrAddr R) → (w : Nat) → Option R → R → AddrScale → Int64 → R →
    Option (List D × FlagMask × Option (ScrAddr R))
abbrev GprLeaZextScrFn (R D : Type) : Type :=
  Option (ScrAddr R) → Option R → R → Nat → Int64 → R →
    Option (List D × FlagMask × Option (ScrAddr R))
abbrev GprCmpMemAddrScrFn (R V C D : Type) : Type :=
  GprScr R → Option (ScrAddr R) → CmpOp → (w : Nat) → AddrArg R → PArg R V C (.bits w) →
    PDst R V C .bool → GprAddrScrRes R D
abbrev GprCmpMemZextAddrScrFn (R V C D : Type) : Type :=
  GprScr R → Option (ScrAddr R) → CmpOp → (w : Nat) → R → R → AddrScale → Int64 →
    PArg R V C (.bits w) → PDst R V C .bool → GprAddrScrRes R D
abbrev GprLoadSextAddrScrFn (R D : Type) : Type :=
  GprScr R → Option (ScrAddr R) → (m n : Nat) → R → AddrArg R → GprAddrScrRes R D
abbrev GprLoadSextZextAddrScrFn (R D : Type) : Type :=
  GprScr R → Option (ScrAddr R) → (m n : Nat) → R → R → R → AddrScale → Int64 → GprAddrScrRes R D
abbrev GprTestMemZextFn (R V C D : Type) : Type :=
  (w : Nat) → (neg : Bool) → R → R → AddrScale → Int64 → PArg R V C (.bits w) →
    PDst R V C .bool → GprEmit D
abbrev GprTestOpScrFn (R V C D : Type) : Type :=
  GprScr R → (w : Nat) → (neg : Bool) → PArg R V C (.bits w) → PArg R V C (.bits w) →
    PDst R V C .bool → GprScrRes R D
abbrev GprTestMemScrFn (R V C D : Type) : Type :=
  GprScr R → (w : Nat) → (neg : Bool) → AddrArg R → PArg R V C (.bits w) → PDst R V C .bool →
    GprScrRes R D
abbrev GprMulHiFn (R V C D : Type) : Type :=
  (isSigned : Bool) → (n : Nat) → PArg R V C (.bits n) → PArg R V C (.bits n) → R → GprEmit D
abbrev GprCcmpFn (R V C D : Type) : Type :=
  C → Bool → CmpOp → (n : Nat) → PArg R V C (.bits n) → PArg R V C (.bits n) →
    Option (C × List D × FlagMask)
abbrev GprSelectNegFn (R V C D : Type) : Type :=
  (n : Nat) → PArg R V C .bool → R → Bool → R → GprEmit D
abbrev GprSelectExtFn (R V C D : Type) : Type :=
  (isInv : Bool) → (n : Nat) → PArg R V C .bool → R → R → (opFirst : Bool) → R → GprEmit D
abbrev GprShiftTestFn (R V C D : Type) : Type :=
  (neg : Bool) → (w : Nat) → R → R → AluShift → Nat → (lhsShift : Bool) → PDst R V C .bool →
    GprEmit D
abbrev GprCmnImmFn (R V C D : Type) : Type :=
  CmpOp → (w : Nat) → R → BitVec w → PDst R V C .bool → GprEmit D
abbrev GprBitfieldFn (R D : Type) : Type :=
  BitfieldOp → (w : Nat) → R → (lsb width : Nat) → R → GprEmit D
abbrev GprCmpZeroZextFn (R D : Type) : Type :=
  CmpOp → (w : Nat) → R → R → AddrScale → Int64 → Sym → GprEmit D
abbrev GprBoolFlagFn (R V C : Type) : Type :=
  {sig : List Ty} → OpCode sig [.bool] → Tup (PArg R V C) sig → PDst R V C .bool → Option C
abbrev GprCmpFlagsOutFn (R V C : Type) : Type :=
  (co : CmpOp) → (w : Nat) → PArg R V C (.bits w) → PArg R V C (.bits w) →
    PDst R V C .bool → Option Bool
abbrev GprRmwMemFn (R V C D : Type) : Type :=
  (w : Nat) → OpCode [.bits w, .bits w] [.bits w] → AddrArg R → PArg R V C (.bits w) → GprEmit D
abbrev GprLeaArithFn (R D : Type) : Type :=
  (w : Nat) → Option R → R → AddrScale → Int64 → R → GprEmit D
abbrev GprLoadZextFn (R D : Type) : Type := Ty → R → R → R → AddrScale → Int64 → GprEmit D
abbrev GprLoadSextZextFn (R D : Type) : Type :=
  (m n : Nat) → R → R → R → AddrScale → Int64 → GprEmit D
abbrev GprStoreZextFn (R V C D : Type) : Type :=
  (t : Ty) → PArg R V C t → R → R → AddrScale → Int64 → GprEmit D
abbrev GprMulAddFn (R D : Type) : Type := (w : Nat) → (isSub : Bool) → R → R → R → R → GprEmit D
abbrev GprPrefRegImmFn : Type := {sig rs : List Ty} → OpCode sig rs → Nat → BitVec 64 → Bool
abbrev GprPrefRegImmArgFn : Type :=
  {sig rs : List Ty} → OpCode sig rs → Nat → Nat → BitVec 64 → Bool

structure GprIsa (Reg VReg Cond Directive : Type) where
  condReads : Cond → FlagMask
  negCond : Cond → Cond
  zeroFlags : List Cond
  clearFlags : List Directive
  mov : Reg → Reg → List Directive
  movi : Reg → BitVec 64 → List Directive
  setcc : Reg → Cond → List Directive
  jmp : Sym → List Directive
  jcc : Cond → Sym → List Directive
  jnzGpr : Reg → Sym → List Directive × FlagMask
  op : GprOpFn Reg VReg Cond Directive
  load : Ty → Reg → AddrArg Reg → GprEmit Directive
  store : (t : Ty) → PArg Reg VReg Cond t → AddrArg Reg → GprEmit Directive
  supportsScalarOp : {sig rs : List Ty} → (c : OpCode sig rs) →
    Tup (Arg (fun _ => Unit)) sig → Bool
  cmpFlags : List Cond := []
  zeroUpper32Load : Bool := false
  zeroExtLoad : Bool := false
  zeroUpper32Op : GprOpPred Reg VReg Cond := fun _ _ _ => false
  elideZext32 : Bool := false
  testOp : GprTestOpFn Reg VReg Cond Directive := fun _ _ _ _ _ => none
  cmpMem : GprCmpMemFn Reg VReg Cond Directive := fun _ _ _ _ _ => none
  testMem : GprTestMemFn Reg VReg Cond Directive := fun _ _ _ _ _ => none
  loadSext : (m n : Nat) → Reg → AddrArg Reg → GprEmit Directive := fun _ _ _ _ => none
  cmpZeroJcc : (co : CmpOp) → (w : Nat) → Reg → Sym → GprEmit Directive := fun _ _ _ _ => none
  testJcc : (neg : Bool) → (w : Nat) → Reg → BitVec w → Sym → GprEmit Directive :=
    fun _ _ _ _ _ => none
  aluMem : GprAluMemFn Reg VReg Cond Directive := fun _ _ _ _ _ _ => none
  zeroUpper32AluMem : Bool := false
  jnzMem : AddrArg Reg → (inv : Bool) → Sym → GprEmit Directive := fun _ _ _ => none
  rmwMem : GprRmwMemFn Reg VReg Cond Directive := fun _ _ _ _ => none
  leaArith : GprLeaArithFn Reg Directive := fun _ _ _ _ _ _ => none
  zeroUpper32LeaArith : Bool := false
  jnzGprInv? : Option (Reg → Bool → Sym → List Directive × FlagMask) := none
  condOfCmp? : CmpOp → Option Cond := fun _ => none
  boolFlagOut? : GprBoolFlagFn Reg VReg Cond := fun _ _ _ => none
  cmpFlagsOut? : GprCmpFlagsOutFn Reg VReg Cond := fun _ _ _ _ _ => none
  aluZeroOut? : {sig : List Ty} → (w : Nat) → OpCode sig [.bits w] →
    PDst Reg VReg Cond (.bits w) → Option Bool := fun _ _ _ => none
  hasTestFlags : Bool := false
  cmpMemFlagsOut? : CmpOp → PDst Reg VReg Cond .bool → Option Bool := fun _ _ => none
  loadZextIdx : GprLoadZextFn Reg Directive := fun _ _ _ _ _ _ => none
  loadSextZextIdx : GprLoadSextZextFn Reg Directive := fun _ _ _ _ _ _ _ => none
  cmpMemZextIdx : GprCmpMemZextFn Reg VReg Cond Directive := fun _ _ _ _ _ _ _ _ => none
  storeZextIdx : GprStoreZextFn Reg VReg Cond Directive := fun _ _ _ _ _ _ => none
  leaArithZext : Option Reg → Reg → Nat → Int64 → Reg → GprEmit Directive :=
    fun _ _ _ _ _ => none
  moviDeadFlags? : Option (Reg → BitVec 64 → List Directive × FlagMask) := none
  addrCse : Bool := false
  widenZextCmp : Bool := false
  shiftAlu : GprShiftAluFn Reg Directive := fun _ _ _ _ _ _ _ => none
  zeroUpper32ShiftAlu : Bool := false
  deferShiftAlu : Bool := false
  shiftCmp : GprShiftCmpFn Reg VReg Cond Directive := fun _ _ _ _ _ _ _ _ => none
  shiftCmpFlagsOut? : CmpOp → Nat → Bool → PDst Reg VReg Cond .bool → Option Bool :=
    fun _ _ _ _ => none
  zeroExtOp : GprOpPred Reg VReg Cond := fun _ _ _ => false
  zeroExtBoolCmp : Bool := false
  zeroExtSetcc : Bool := false
  preferRegImm? : Option GprPrefRegImmFn := none
  preferStoreRegImm : Nat → BitVec 64 → Bool := fun _ _ => false
  mulHi? : Option (GprMulHiFn Reg VReg Cond Directive) := none
  storeScr? : Option (GprStoreScrFn Reg VReg Cond Directive) := none
  storeZextIdxScr? : Option (GprStoreZextScrFn Reg VReg Cond Directive) := none
  loadScr? : Option (GprLoadScrFn Reg Directive) := none
  loadZextIdxScr? : Option (GprLoadZextScrFn Reg Directive) := none
  opScr? : Option (GprOpScrFn Reg VReg Cond Directive) := none
  ccmp? : Option (GprCcmpFn Reg VReg Cond Directive) := none
  selectNeg? : Option (GprSelectNegFn Reg VReg Cond Directive) := none
  zeroUpper32SelectNeg : Bool := false
  mulAdd? : Option (GprMulAddFn Reg Directive) := none
  zeroUpper32MulAdd : Bool := false
  storeAddrScr? : Option (GprStoreAddrScrFn Reg VReg Cond Directive) := none
  storeZextIdxAddrScr? : Option (GprStoreZextAddrScrFn Reg VReg Cond Directive) := none
  loadAddrScr? : Option (GprLoadAddrScrFn Reg Directive) := none
  loadZextIdxAddrScr? : Option (GprLoadZextAddrScrFn Reg Directive) := none
  opAddrScr? : Option (GprOpAddrScrFn Reg VReg Cond Directive) := none
  leaArithScr? : Option (GprLeaScrFn Reg Directive) := none
  leaArithZextScr? : Option (GprLeaZextScrFn Reg Directive) := none
  scrAddrReg? : Option Reg := none
  cmpMemAddrScr? : Option (GprCmpMemAddrScrFn Reg VReg Cond Directive) := none
  cmpMemZextIdxAddrScr? : Option (GprCmpMemZextAddrScrFn Reg VReg Cond Directive) := none
  loadSextAddrScr? : Option (GprLoadSextAddrScrFn Reg Directive) := none
  loadSextZextIdxAddrScr? : Option (GprLoadSextZextAddrScrFn Reg Directive) := none
  testMemZextIdx? : Option (GprTestMemZextFn Reg VReg Cond Directive) := none
  opZ? : Option ((Reg → Bool) → GprOpFn Reg VReg Cond Directive) := none
  testOpScr? : Option (GprTestOpScrFn Reg VReg Cond Directive) := none
  testMemScr? : Option (GprTestMemScrFn Reg VReg Cond Directive) := none
  cmpZeroMemJcc? : Option (CmpOp → (w : Nat) → AddrArg Reg → Sym → GprEmit Directive) := none
  cmpZeroMemZextIdxJcc? : Option (GprCmpZeroZextFn Reg Directive) := none
  preferRegImmArg? : Option GprPrefRegImmArgFn := none
  zeroExtOpZ : GprOpPred Reg VReg Cond := fun _ _ _ => false
  bitfield? : Option (GprBitfieldFn Reg Directive) := none
  zeroUpper32Bitfield : Bool := false
  selectExt? : Option (GprSelectExtFn Reg VReg Cond Directive) := none
  zeroUpper32SelectExt : Bool := false
  shiftInvAlu? : Option (GprShiftAluFn Reg Directive) := none
  zeroUpper32ShiftInvAlu : Bool := false
  shiftTest? : Option (GprShiftTestFn Reg VReg Cond Directive) := none
  shiftCmnZero? : Option (GprShiftCmpFn Reg VReg Cond Directive) := none
  cmnImmZero? : Option (GprCmnImmFn Reg VReg Cond Directive) := none
  shiftCmnNegEqNe? : Option (GprShiftCmpFn Reg VReg Cond Directive) := none

/-- Live-GPR preference for the `n`-bit immediate `c64` at argument `idx` of `code`
(`preferRegImmArg?`, falling back to the position-independent `preferRegImm?`). -/
def GprIsa.prefersRegImm {Reg VReg Cond Directive : Type}
    (g : GprIsa Reg VReg Cond Directive) {sig rs : List Ty} (code : OpCode sig rs)
    (idx n : Nat) (c64 : BitVec 64) : Bool :=
  Option.casesOn g.preferRegImmArg?
    (Option.casesOn g.preferRegImm? false fun fn => fn code n c64)
    (fun fn => fn code idx n c64)

abbrev VecVffmaMemFn (R V C D : Type) : Type :=
  (t : Ty) → V → PArg R V C t → AddrArg R → PArg R V C t → GprEmit D
abbrev VecVfcvtMemFn (R V D : Type) : Type := (s d : Ty) → V → AddrArg R → GprEmit D
abbrev VecFcmpJccFn (R V C D : Type) : Type :=
  (o : FCmpOp) → (f : Fmt) → PArg R V C (.float f) → PArg R V C (.float f) → (inv : Bool) →
    Sym → GprEmit D

structure VecIsa (Reg VReg Cond Directive : Type) where
  vecScratch : List VReg
  vecAllocatable : List VReg
  vecArgRegs : List VReg
  vecRetRegs : List VReg
  isAbiVec : Ty → Bool
  vecSlotWidth : Ty → Option SlotWidth
  vmov : SlotWidth → VReg → VReg → List Directive
  vmovi : SlotWidth → VReg → BitVec 512 → Option (List Directive)
  vslotSt : SlotWidth → Nat → VReg → List Directive
  vslotLd : SlotWidth → VReg → Nat → List Directive
  vop : GprOpFn Reg VReg Cond Directive
  vload : Ty → VReg → AddrArg Reg → GprEmit Directive
  vstore : Ty → VReg → AddrArg Reg → GprEmit Directive
  supportsVecOp : {sig rs : List Ty} → (c : OpCode sig rs) →
    Tup (Arg (fun _ => Unit)) sig → Bool
  /-- Optional fused memory-operand vector/scalar FMA (`vfmadd231pd`/`vfmadd231sd`). -/
  vffmaMem? : Option (VecVffmaMemFn Reg VReg Cond Directive) := none
  /-- Optional fused memory-operand packed float conversion (`vcvtps2pd ymm, [mem]`). -/
  vfcvtMem? : Option (VecVfcvtMemFn Reg VReg Directive) := none
  /-- Optional fused float-compare-and-branch (`vucomisd; jp l; jne l` for `.ne`/inverted `.eq`). -/
  fcmpJcc? : Option (VecFcmpJccFn Reg VReg Cond Directive) := none
def VecIsa.empty (Reg Cond Directive : Type) : VecIsa Reg Empty Cond Directive :=
  ⟨[], [], [], [], fun _ => false, fun _ => none, fun _ r => r.elim, fun _ r _ => r.elim,
   fun _ _ r => r.elim, fun _ r => r.elim, fun _ _ _ _ => none, fun _ r _ => r.elim,
   fun _ r _ => r.elim, fun _ _ => false, none, none, none⟩

structure FrameIsa (Reg Directive : Type) where
  label : Sym → Directive
  sp : Reg
  scratch : List Reg
  allocatable : List Reg
  calleeSaved : List Reg
  raRegs : List Reg
  argRegs : List Reg
  retRegs : List Reg
  bitWidths : List Nat := [8, 16, 32, 64]
  raBytes : Nat
  frameSize : Nat → Nat
  prologue : Nat → List Directive × FlagMask
  epilogue : Nat → List Directive × FlagMask
  slotSt : Nat → Reg → List Directive
  slotLd : Reg → Nat → List Directive
  canonAbi : Ty → Reg → List Directive × FlagMask
  call : Sym → List Directive
  exitJmp : Sym → List Directive
  ret : List Directive
  /-- `true` when 0-slot leaf functions (`callees = []`, `totalSlots = 0`) elide prologue/epilogue
  completely (`effFrame = 0`, `prologue = []`, `epilogue = []`). -/
  leafZeroFrame : Bool := false
  /-- Optional fused function entry setup (`prologue + saveCs`, `E3`), given `(nslots, saved)`
  and replacing `prologue (nslots + saved.length) ++ saveCs` when paired with `leaveFn?`. -/
  enterFn? : Option (Nat → List Reg → List Directive × FlagMask) := none
  /-- Optional fused function exit teardown (`restoreCs + epilogue`, `E3`), given
  `(nslots, saved)` and replacing `restoreCs ++ epilogue (nslots + saved.length)` with
  `enterFn?`. -/
  leaveFn? : Option (Nat → List Reg → List Directive × FlagMask) := none
  /-- Optional caller-saved allocatable register carrying the `i32` table index into
  `callTable` (`none` = target does not enable indirect call tables). -/
  callIdxReg? : Option Reg := none
  /-- Fixed byte stride between consecutive trampoline entries emitted by `emitTable`
  (e.g. `8` on x86-64, `4` on AArch64). -/
  tableStride : Nat := 0
  /-- Emit an indirect call sequence through jump table `tbl` using zero-extended index
  register `idxReg`. -/
  callTable : Sym → Reg → List Directive := fun _ _ => []
  /-- Emit the executable `.text` trampoline table for `tbl`. -/
  emitTable : CallTable → List Directive := fun _ => []
  /-- Optional `vzeroupper` transition snippet emitted before ABI calls when a function touches
  >128-bit (`ymm`/`zmm`) vectors (`none` = no pre-call transition directive). -/
  preCallVzero? : Option (List Directive) := none
  /-- Optional `vzeroupper` transition snippet emitted before function returns/exits when a
  function touches >128-bit (`ymm`/`zmm`) vectors (`none` = no epilogue transition directive). -/
  epilogueVzero? : Option (List Directive) := none
  /-- Optional materialization of a 64-bit symbol address (`Expr.roAddr sym`) into GPR `rd`
  preserving all flags (`none` = target does not enable `.roAddr`). -/
  roAddr? : Option (Reg → Sym → List Directive) := none
  /-- Optional stack-offset address materializer `rd := sp + off` (`FlagMask.none`, for
  `Expr.stackalloc` pointer materialization; `none` = target does not enable `stackalloc`). -/
  spOff? : Option (Reg → Nat → List Directive) := none
  /-- Optional caller-saved allocatable register carrying the 64-bit target into `callInd`. -/
  callIndReg? : Option Reg := none
  /-- Optional indirect call sequence (`call *%r` / `blr r`) jumping to 64-bit target in `r`. -/
  callInd? : Option (Reg → List Directive) := none
  /-- Optional materialization of a 64-bit function symbol address (`Expr.fnAddr sym`). -/
  fnAddr? : Option (Reg → Sym → List Directive) := none
  /-- Optional incoming stack-argument load hook (`none` = default `slotLd`). -/
  inArgLd? : Option (Reg → Nat → List Directive) := none
  /-- Optional outgoing stack-argument store hook (`none` = default `slotSt`). -/
  outArgSt? : Option (Nat → Reg → List Directive) := none

/-- Pre-call `vzeroupper` directive sequence (`[]` when `!usesYmm` or `preCallVzero? = none`). -/
@[reducible] def FrameIsa.preCallVzero {Reg Directive : Type}
    (f : FrameIsa Reg Directive) (usesYmm : Bool) : List Directive :=
  if usesYmm then f.preCallVzero?.getD [] else []

/-- Epilogue `vzeroupper` directive sequence (`[]` when `!usesYmm` or `epilogueVzero? = none`). -/
@[reducible] def FrameIsa.epilogueVzero {Reg Directive : Type}
    (f : FrameIsa Reg Directive) (usesYmm : Bool) : List Directive :=
  if usesYmm then f.epilogueVzero?.getD [] else []

structure Isa where
  Reg : Type
  VReg : Type
  Cond : Type
  Directive : Type
  [decEqReg : DecidableEq Reg]
  [decEqVReg : DecidableEq VReg]
  [decEqCond : DecidableEq Cond]
  gpr : GprIsa Reg VReg Cond Directive
  vec : VecIsa Reg VReg Cond Directive
  frame : FrameIsa Reg Directive
  /-- Untrusted displacement legality predicate (`base + disp`) for address-op elision. -/
  supportsAddrDisp : Ty → BitVec 64 → Bool := fun _ _ => false
  /-- Untrusted scaled-index legality predicate (`base + idx*scale + disp`) for elision. -/
  supportsAddrIdx : Ty → AddrScale → BitVec 64 → Bool := fun _ _ _ => false
  /-- Untrusted flag indicating `(a & b) ==/!= 0` and narrow `sext`/`zext` compare fusion. -/
  supportsTestFuse : Bool := false
  /-- Untrusted predicate for fusing a single-use `load t` into `cmpMem`. -/
  supportsCmpMem : Ty → Bool := fun _ => false
  /-- Untrusted predicate for fusing a single-use `load t` into `testMem`. -/
  supportsTestMem : Ty → Bool := fun _ => false
  /-- Untrusted `zext 32 64` scaled-index legality predicate for address-op elision. -/
  supportsAddrZextIdx : Ty → AddrScale → BitVec 64 → Bool := fun _ _ _ => false
  /-- Untrusted predicate for fusing a `zext 32 64`-indexed `load t` into `cmpMemZextIdx`. -/
  supportsCmpMemZextIdx : Ty → Bool := fun _ => false
  /-- Untrusted gate restricting `supportsAddrZextIdx` elision/folding to canonical `.gprZ`
  32-bit index registers (for targets without hardware `UXTW` index modes, e.g. x86-64). -/
  addrZextGprZOnly : Bool := false
  /-- Optional post-`Rega.lowerFn` pure directive peephole pass (`none` = identity; e.g. Arm64
  `some pairDirs` adjacent `STR`/`LDR` -> `STP`/`LDP`). -/
  postPair? : Option (List Directive → List Directive) := none

attribute [instance] Isa.decEqReg Isa.decEqVReg Isa.decEqCond
abbrev Isa.Loc (I : Isa) : Type := _root_.LeanQbe.T.Loc I.Reg I.VReg I.Cond
abbrev Isa.Move (I : Isa) : Type := _root_.LeanQbe.T.Move I.Reg I.VReg I.Cond
abbrev Isa.Hints (I : Isa) : Type := _root_.LeanQbe.T.Hints I.Reg I.VReg I.Cond

/-- Apply the target's optional post-lowering directive pass (`id` when `postPair? = none`). -/
@[reducible] def Isa.postPair (I : Isa) (ds : List I.Directive) : List I.Directive :=
  Option.casesOn I.postPair? ds fun f => f ds

/-- Untrusted predicate for fusing a `zext 32 64`-indexed `load t` into `testMemZextIdx?`. -/
@[reducible] def Isa.supportsTestMemZextIdx (I : Isa) (t : Ty) : Bool :=
  I.gpr.testMemZextIdx?.isSome && I.supportsTestMem t

end
end

/-! ## 4. ABI Register Assignment and PHOAS-First `backendOk` -/

set_option genInjectivity true in set_option genCtorIdx true in
inductive AbiReg (Reg VReg : Type) : Ty → Type where
  | gpr {t : Ty} (r : Reg) : AbiReg Reg VReg t
  | vec {t : Ty} (v : VReg) : AbiReg Reg VReg t
@[expose] def Isa.isLegalTy (I : Isa) (t : Ty) : Bool :=
  Ty.casesOn t true (fun n => I.frame.bitWidths.contains n)
    (fun f => I.vec.isAbiVec (.float f)) (fun a b => I.vec.isAbiVec (.pair a b))
@[expose] def Isa.hasBank (I : Isa) (t : Ty) : Bool :=
  Ty.casesOn t true (fun n => I.frame.bitWidths.contains n)
    (fun f => (I.vec.vecSlotWidth (.float f)).isSome)
    (fun a b => (I.vec.vecSlotWidth (.pair a b)).isSome)
@[expose] def Isa.assignSig (I : Isa) :
    (ts : List Ty) → List I.Reg → List I.VReg → Option (Tup (AbiReg I.Reg I.VReg) ts)
  | [], _, _ => some ()
  | .bool :: ts, r :: gs, vs => (I.assignSig ts gs vs).map (.gpr r, ·)
  | .bits n :: ts, r :: gs, vs =>
    if I.frame.bitWidths.contains n then (I.assignSig ts gs vs).map (.gpr r, ·) else none
  | .float f :: ts, gs, v :: vs =>
    if I.vec.isAbiVec (.float f) then (I.assignSig ts gs vs).map (.vec v, ·) else none
  | .pair a b :: ts, gs, v :: vs =>
    if I.vec.isAbiVec (.pair a b) then (I.assignSig ts gs vs).map (.vec v, ·) else none
  | _, _, _ => none
  termination_by structural ts => ts
@[expose] def Isa.assignArgs (I : Isa) (as : List Ty) :=
  I.assignSig as I.frame.argRegs I.vec.vecArgRegs
@[expose] def Isa.assignRets (I : Isa) (rs : List Ty) :=
  I.assignSig rs I.frame.retRegs I.vec.vecRetRegs
@[expose] def Isa.supportsOp (I : Isa) {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg (fun _ => Unit)) sig) : Bool :=
  sig.all I.hasBank && rs.all I.hasBank &&
    (I.gpr.supportsScalarOp code args || I.vec.supportsVecOp code args)

mutual
@[expose] def Expr.backendOk (I : Isa) {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ (ts := ts) op k =>
    I.supportsOp op.code op.args && (k (Tup.units ts)).backendOk I
  | .roAddr _ k => I.frame.roAddr?.isSome && I.isLegalTy i64 && (k ()).backendOk I
  | .fnAddr _ _ | .callInd _ _ _ => false
  | .load t _ k => I.isLegalTy i64 && I.isLegalTy t && (k ()).backendOk I
  | .store (t := t) _ _ k => I.isLegalTy i64 && I.isLegalTy t && k.backendOk I
  | .call _ (as := as) (bs := bs) _ k _ =>
    (I.assignArgs as).isSome && (I.assignRets bs).isSome && (k (Tup.units bs)).backendOk I
  | .callTable _ (as := as) (bs := bs) _ _ k =>
    I.frame.callIdxReg?.isSome && I.isLegalTy i32 &&
      (I.assignArgs as).isSome && (I.assignRets bs).isSome && (k (Tup.units bs)).backendOk I
  | .stackalloc size align (ts := ts) body k =>
    I.frame.spOff?.isSome && I.isLegalTy i64 && checkStackAllocOk size align &&
      ts.all I.isLegalTy && (body () ()).backendOk I && (k (Tup.units ts)).backendOk I
  | .jnz _ t e => I.isLegalTy .bool && t.backendOk I && e.backendOk I
  | .jump (ts := ts) _ _ => ts.all I.isLegalTy
  | .ret _ => (I.assignRets rs).isSome
  | .exit _ (as := as) _ => (I.assignArgs as).isSome
  | .hlt => true
  | .group (sig := sig) bodies k =>
    sig.all (·.all I.isLegalTy) &&
      (bodies (Tup.units sig)).backendOk I && (k (Tup.units sig)).backendOk I
  termination_by structural e => e
@[expose] def Blocks.backendOk (I : Isa) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs => (b (Tup.units ts)).backendOk I && bs.backendOk I
  termination_by structural _ bs => bs
end

@[expose] def Fn.backendOk (I : Isa) (fn : Fn) : Bool :=
  (I.assignArgs fn.as).isSome && (I.assignRets fn.rs).isSome &&
    (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).backendOk I
theorem Fn.assign_of_backendOk {I : Isa} {fn : Fn} (h : fn.backendOk I = true) :
    (I.assignArgs fn.as).isSome = true ∧ (I.assignRets fn.rs).isSome = true := by
  simp only [Fn.backendOk, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2⟩

/-! ## 5. Machine Semantics, Value Invariants, `Target`, and `FnSpec` -/

@[expose] def GprHolds (regVal : BitVec 64) : (t : Ty) → Val t → Prop
  | .bool, b => regVal.setWidth 8 = BitVec.ofNat 8 b.toNat
  | .bits n, v => n ≤ 64 ∧ regVal.setWidth n = v
  | _, _ => False
@[expose] def AbiGprHolds (regVal : BitVec 64) : (t : Ty) → Val t → Prop
  | .bool, b => regVal = BitVec.ofNat 64 b.toNat
  | .bits n, v => n ≤ 64 ∧ regVal = v.setWidth 64
  | _, _ => False
theorem AbiGprHolds.toGprHolds {w : BitVec 64} {t : Ty} {v : Val t}
    (h : AbiGprHolds w t v) : GprHolds w t v := by
  cases t with
  | bool => subst h; cases v <;> rfl
  | bits n =>
    have ⟨hn, hw⟩ := h
    refine ⟨hn, ?_⟩
    rw [hw]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [show (i : Nat) < n from hi, show (i : Nat) < 64 by omega]
  | float _ | pair _ _ => exact h
@[expose] def VecHolds (vecVal : BitVec 512) (t : Ty) (v : Val t) : Prop :=
  t.size ≤ 512 ∧ vecVal.setWidth t.size = toBits t v

structure Machine (Reg VReg Cond Directive : Type) where
  MData : Type
  Addr : Type
  State : Type
  Host : Type
  getGpr : MData → Reg → BitVec 64
  getVec : MData → VReg → BitVec 512
  evalCond : MData → Cond → Bool
  mem : MData → Mem 64
  mkState : MData → Addr → State
  pc : State → Addr
  data : State → MData
  pc_mk : ∀ s a, pc (mkState s a) = a
  data_mk : ∀ s a, data (mkState s a) = s
  mk_eta : ∀ st, mkState (data st) (pc st) = st
  prog : Host → List Directive
  addrOf : Host → Nat → Addr
  labelAddr : Host → Sym → Addr
  addrBits : Addr → BitVec 64
  ofBits : BitVec 64 → Addr
  addrValid : Addr → Prop := fun _ => True
  addrBits_ofBits : ∀ bv, addrBits (ofBits bv) = bv
  ofBits_addrBits : ∀ {a}, addrValid a → ofBits (addrBits a) = a
  addrValid_ofBits : ∀ bv, addrValid (ofBits bv) := by intros; trivial
  addrValid_labelAddr : ∀ h l, addrValid (labelAddr h l) := by intros; trivial
  step : Host → State → (State → Prop) → Prop

namespace Machine
variable {R V C D : Type} (M : Machine R V C D)
@[expose] def Run (h : M.Host) (k : Nat) (s : M.MData) (post : M.State → Prop) : Prop :=
  Eventually (M.step h) post (M.mkState s (M.addrOf h k))
@[expose] def KeepsGpr (s s' : M.MData) (clob : List R) : Prop :=
  ∀ r, r ∉ clob → M.getGpr s' r = M.getGpr s r
@[expose] def KeepsVec (s s' : M.MData) (clob : List V) : Prop :=
  ∀ v, v ∉ clob → M.getVec s' v = M.getVec s v
@[expose] def UpdFlags (condReads : C → FlagMask) (s s' : M.MData) (mask : FlagMask) : Prop :=
  ∀ c, FlagMask.disjoint (condReads c) mask = true → M.evalCond s' c = M.evalCond s c
@[expose] def Frame (condReads : C → FlagMask) (s s' : M.MData)
    (gClob : List R) (vClob : List V) (fClob : FlagMask) : Prop :=
  M.KeepsGpr s s' gClob ∧ M.KeepsVec s s' vClob ∧ M.UpdFlags condReads s s' fClob
@[expose] def FallsTo (condReads : C → FlagMask) (h : M.Host) (k : Nat) (c : List D)
    (gClob : List R) (vClob : List V) (fClob : FlagMask)
    (s : M.MData) (Q : M.MData → Prop) (post : M.State → Prop) : Prop :=
  c.IsInfixAt (M.prog h) k →
    (∀ s', Q s' → M.Frame condReads s s' gClob vClob fClob → M.Run h (k + c.length) s' post) →
    M.Run h k s post
@[expose] def PArgHolds (s : M.MData) : (t : Ty) → PArg R V C t → Val t → Prop
  | t, .gpr r, v => GprHolds (M.getGpr s r) t v
  | t, .vec vr, v => VecHolds (M.getVec s vr) t v
  | .bool, .flag c, b => M.evalCond s c = b
  | _, .imm c, v => c = v
@[expose] def PArgHoldsZ (isZ : R → Bool) (s : M.MData) :
    (t : Ty) → PArg R V C t → Val t → Prop
  | t, .gpr r, v =>
    if isZ r then AbiGprHolds (M.getGpr s r) t v else GprHolds (M.getGpr s r) t v
  | t, .vec vr, v => VecHolds (M.getVec s vr) t v
  | .bool, .flag c, b => M.evalCond s c = b
  | _, .imm c, v => c = v
@[expose] def PDstHolds (s : M.MData) : (t : Ty) → PDst R V C t → Val t → Prop
  | t, .gpr r, v => GprHolds (M.getGpr s r) t v
  | t, .vec vr, v => VecHolds (M.getVec s vr) t v
  | .bool, .flag c, b => M.evalCond s c = b
@[expose] def PDstHoldsZ (s : M.MData) : (t : Ty) → PDst R V C t → Val t → Prop
  | t, .gpr r, v => AbiGprHolds (M.getGpr s r) t v
  | t, pd, v => M.PDstHolds s t pd v
theorem PDstHoldsZ.toPDstHolds {s : M.MData} {t : Ty} {pd : PDst R V C t} {v : Val t}
    (h : M.PDstHoldsZ s t pd v) : M.PDstHolds s t pd v := by
  cases pd with
  | gpr _ => exact AbiGprHolds.toGprHolds h
  | vec _ | flag _ => exact h
@[expose] def AbiHolds (s : M.MData) : (t : Ty) → AbiReg R V t → Val t → Prop
  | t, .gpr r, v => AbiGprHolds (M.getGpr s r) t v
  | t, .vec vr, v => VecHolds (M.getVec s vr) t v
end Machine

/-- Machine flags in `s` match comparing `va` against `vb` (`sub va vb`), or zero-equality
(`==`, `!=`) only when `eqNeOnly = true`. -/
@[expose] def FlagCmpOk {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (s : M.MData) {w : Nat} (va vb : BitVec w) (eqNeOnly : Bool) : Prop :=
  ∀ co cc, (!eqNeOnly || co == .eq || co == .ne) = true → g.condOfCmp? co = some cc →
    M.evalCond s cc = co.evalBits va vb

/-- Known scratch-register 64-bit constants in machine state `s`. -/
@[expose] def ScrOk {R V C D : Type} (M : Machine R V C D) (scratch : List R)
    (scr : List (R × BitVec 64)) (s : M.MData) : Prop :=
  ∀ p ∈ scr, p.1 ∈ scratch ∧ M.getGpr s p.1 = p.2

/-- Known scratch-register (`sr?`) cached address expression in machine state `s`. -/
@[expose] def ScrAddrOk {R V C D : Type} (M : Machine R V C D) (scratch : List R)
    (sr? : Option R) (sa : Option (ScrAddr R)) (s : M.MData) : Prop :=
  Option.casesOn sa True fun a =>
    ∃ sr, sr? = some sr ∧ sr ∈ scratch ∧ (∀ r ∈ a.regs, r ∉ scratch) ∧
      M.getGpr s sr = a.eval (M.getGpr s)

/-- Conditional-branch continuation contract (`M.Run h j` on `true`, `k + len` on `false`). -/
abbrev GprJccPost {R V C D : Type} (M : Machine R V C D) (condReads : C → FlagMask)
    (scratch : List R) (vClob : List V) (h : M.Host) (k j len : Nat) (clob : FlagMask)
    (cond : Bool) (s : M.MData) (post : M.State → Prop) : Prop :=
  (∀ s', M.Frame condReads s s' scratch vClob clob → M.mem s' = M.mem s →
    (cond = true → M.Run h j s' post) ∧ (cond = false → M.Run h (k + len) s' post)) →
  M.Run h k s post
/-- Shared postcondition for scratch-tracking scalar loads (`loadScr`/`loadAddrScr` families). -/
abbrev GprLoadScrPost {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (scratch : List R) (t : Ty) (rd : R) (v : Val t) (scrOut : List (R × BitVec 64))
    (s s' : M.MData) (tail : Prop) : Prop :=
  (if g.zeroExtLoad then AbiGprHolds (M.getGpr s' rd) t v else GprHolds (M.getGpr s' rd) t v) ∧
  (g.zeroUpper32Load = true → ∀ (ht : t = .bits 32), M.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
  M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧ tail
/-- Shared postcondition for `cmpMemAddrScr`/`cmpMemZextIdxAddrScr`. -/
abbrev GprCmpMemAddrPost {R V C D : Type} [DecidableEq R] (M : Machine R V C D)
    (g : GprIsa R V C D) (scratch : List R) (co : CmpOp) {w : Nat} (pd : PDst R V C .bool)
    (va vb : BitVec w) (scrOut : List (R × BitVec 64)) (saOut : Option (ScrAddr R))
    (s s' : M.MData) : Prop :=
  M.PDstHolds s' .bool pd (co.evalBits va vb) ∧
  (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
    AbiGprHolds (M.getGpr s' rd) .bool (co.evalBits va vb)) ∧
  (∀ lf, g.cmpMemFlagsOut? co pd = some lf →
    FlagCmpOk M g s' (if lf then va else vb) (if lf then vb else va) false) ∧
  M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
  ScrAddrOk M scratch g.scrAddrReg? (killScrAddr pd.gprs saOut) s'
/-- Shared postcondition for `testOpScr`/`testMemScr`. -/
abbrev GprTestScrPost {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (scratch : List R) {w : Nat} (neg : Bool) (pd : PDst R V C .bool) (clob : FlagMask)
    (va vb : BitVec w) (scrOut : List (R × BitVec 64)) (s s' : M.MData) : Prop :=
  let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
  M.PDstHolds s' .bool pd res ∧
  (g.hasTestFlags = true → clob ≠ FlagMask.none →
    ∀ cc, g.condOfCmp? (if neg then .ne else .eq) = some cc → M.evalCond s' cc = res) ∧
  (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
  M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s'

section GprCoreSpecs
variable {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D) (scratch : List R)
abbrev GprC.clearFlags : Prop :=
  ∀ {h k s post}, M.FallsTo g.condReads h k g.clearFlags scratch [] FlagMask.all s
    (fun s' => (∀ c ∈ g.zeroFlags, M.evalCond s' c = false) ∧ M.mem s' = M.mem s) post
abbrev GprC.mov : Prop :=
  ∀ {h k rd rs s post}, M.FallsTo g.condReads h k (g.mov rd rs) [rd] [] FlagMask.none s
    (fun s' => M.getGpr s' rd = M.getGpr s rs ∧ M.mem s' = M.mem s) post
abbrev GprC.movi : Prop :=
  ∀ {h k rd c s post}, M.FallsTo g.condReads h k (g.movi rd c) (rd :: scratch) [] FlagMask.none s
    (fun s' => M.getGpr s' rd = c ∧ M.mem s' = M.mem s) post
abbrev GprC.setcc : Prop :=
  ∀ {h k rd c s post}, rd ∉ scratch →
    M.FallsTo g.condReads h k (g.setcc rd c) (rd :: scratch) [] FlagMask.none s
      (fun s' => GprHolds (M.getGpr s' rd) .bool (M.evalCond s c) ∧ M.mem s' = M.mem s) post
abbrev GprC.jmp : Prop :=
  ∀ {h k j l s post}, (g.jmp l).IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    (∀ s', M.Frame g.condReads s s' scratch [] FlagMask.none →
      M.mem s' = M.mem s → M.Run h j s' post) → M.Run h k s post
abbrev GprC.jcc : Prop :=
  ∀ {h k j c l s post}, (g.jcc c l).IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    GprJccPost M g.condReads scratch [] h k j (g.jcc c l).length FlagMask.none
      (M.evalCond s c) s post
abbrev GprC.jnzGpr : Prop :=
  ∀ {h k j r l b s post}, (g.jnzGpr r l).1.IsInfixAt (M.prog h) k →
    M.labelAddr h l = M.addrOf h j → r ∉ scratch → GprHolds (M.getGpr s r) .bool b →
    GprJccPost M g.condReads scratch [] h k j (g.jnzGpr r l).1.length (g.jnzGpr r l).2 b s post
abbrev GprC.op : Prop :=
  ∀ {h k sig rs} {code : OpCode sig rs} {pas dsts vh c clob vs P s post},
    g.op code pas dsts vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs) ∧ M.mem s' = M.mem s) post
abbrev GprC.load : Prop :=
  ∀ {h k t rd a c clob v s post}, g.load t rd a = some (c, clob) → rd ∉ scratch →
    (∀ r ∈ a.regs, r ∉ scratch) → loadVal (M.mem s) t (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) t v ∧ M.mem s' = M.mem s) post
abbrev GprC.store : Prop :=
  ∀ {h k t pa a c clob v s post}, g.store t pa a = some (c, clob) →
    (∀ r ∈ pa.gprs ++ a.regs, r ∉ scratch) → M.PArgHolds s t pa v →
    storeOk (M.mem s) t (a.eval (M.getGpr s)) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' = storeMem (M.mem s) t (a.eval (M.getGpr s)) v) post

end GprCoreSpecs

/-- Mandatory core scalar GPR lowering specifications (`12` required fields). -/
structure GprTargetCore {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (scratch : List R) : Prop where
  negCond_reads : ∀ c, g.condReads (g.negCond c) = g.condReads c
  negCond_eval : ∀ s c, M.evalCond s (g.negCond c) = !M.evalCond s c
  clearFlags_spec : GprC.clearFlags M g scratch
  mov_spec : GprC.mov M g
  movi_spec : GprC.movi M g scratch
  setcc_spec : GprC.setcc M g scratch
  jmp_spec : GprC.jmp M g scratch
  jcc_spec : GprC.jcc M g scratch
  jnzGpr_spec : GprC.jnzGpr M g scratch
  op_spec : GprC.op M g scratch
  load_spec : GprC.load M g scratch
  store_spec : GprC.store M g scratch

section GprHooksSpecs
variable {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D) (scratch : List R)
abbrev GprH.opZ : Prop :=
  ∀ {fn h k isZ sig rs} {code : OpCode sig rs}
    {pas : Tup (PArg R V C) sig} {dsts : Tup (PDst R V C) rs} {vh c clob vs P s post},
    g.opZ? = some fn → fn isZ code pas dsts vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    TRel (M.PArgHoldsZ isZ s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs) ∧ M.mem s' = M.mem s) post
abbrev GprH.loadZero32 : Prop :=
  g.zeroUpper32Load = true → ∀ {h k rd a c clob s post} {v : BitVec 32},
    g.load (.bits 32) rd a = some (c, clob) → rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) (.bits 32) (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.setWidth 64 ∧ M.mem s' = M.mem s) post
abbrev GprH.loadZext : Prop :=
  g.zeroExtLoad = true → ∀ {h k t rd a c clob v s post},
    g.load t rd a = some (c, clob) → rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) t (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) t v ∧ M.mem s' = M.mem s) post
abbrev GprH.opZero32 : Prop :=
  ∀ {h k sig} {code : OpCode sig [.bits 32]} {pas dsts rd vh c clob vs P s post},
    g.zeroUpper32Op code pas dsts = true → g.op code pas dsts vh = some (c, clob) →
    dsts = (.gpr rd, ()) → (∀ r ∈ tupArgGprs pas, r ∉ scratch) → rd ∉ scratch →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => (∃ rv : BitVec 32, P (rv, ()) ∧ M.getGpr s' rd = rv.setWidth 64) ∧
        M.mem s' = M.mem s) post
abbrev GprH.testOp : Prop :=
  ∀ {h k w neg pa pb pd c clob va vb s post}, g.testOp w neg pa pb pd = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w) ∧
        M.mem s' = M.mem s) post
abbrev GprH.cmpMem : Prop :=
  ∀ {h k co w a pb pd c clob va vb s post}, g.cmpMem co w a pb pd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb) ∧ M.mem s' = M.mem s) post
abbrev GprH.testMem : Prop :=
  ∀ {h k w neg a pb pd c clob va vb s post}, g.testMem w neg a pb pd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w) ∧
        M.mem s' = M.mem s) post
abbrev GprH.loadSext : Prop :=
  ∀ {h k m n rd a c clob v s post}, g.loadSext m n rd a = some (c, clob) →
    rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) (.bits m) (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.signExtend 64 ∧ M.mem s' = M.mem s) post
abbrev GprH.cmpZeroJcc : Prop :=
  ∀ {h k j co w r l c clob} {v : BitVec w} {s post}, g.cmpZeroJcc co w r l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j → r ∉ scratch →
    GprHolds (M.getGpr s r) (.bits w) v →
    GprJccPost M g.condReads scratch [] h k j c.length clob (co.evalBits v 0#w) s post
abbrev GprH.testJcc : Prop :=
  ∀ {h k j neg w r mask l c clob} {v : BitVec w} {s post},
    g.testJcc neg w r mask l = some (c, clob) → c.IsInfixAt (M.prog h) k →
    M.labelAddr h l = M.addrOf h j → r ∉ scratch → GprHolds (M.getGpr s r) (.bits w) v →
    GprJccPost M g.condReads scratch [] h k j c.length clob
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#w) s post
abbrev GprH.aluMem : Prop :=
  ∀ {h k w memRhs} {code : OpCode [.bits w, .bits w] [.bits w]}
    {a : AddrArg R} {pb : PArg R V C (.bits w)} {rd : R} {c : List D} {clob : FlagMask}
    {va vb : BitVec w} {P : Tup Val [.bits w] → Prop} {s : M.MData} {post : M.State → Prop},
    g.aluMem w code memRhs a pb rd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va → M.PArgHolds s (.bits w) pb vb →
    code.wp (if memRhs then (vb, va, ()) else (va, vb, ())) P →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ GprHolds (M.getGpr s' rd) (.bits w) rv) ∧
        M.mem s' = M.mem s) post
abbrev GprH.aluMemZero32 : Prop :=
  g.zeroUpper32AluMem = true →
  ∀ {h k memRhs} {code : OpCode [.bits 32, .bits 32] [.bits 32]}
    {a : AddrArg R} {pb : PArg R V C (.bits 32)} {rd : R} {c : List D} {clob : FlagMask}
    {va vb : BitVec 32} {P : Tup Val [.bits 32] → Prop} {s : M.MData} {post : M.State → Prop},
    g.aluMem 32 code memRhs a pb rd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    loadVal (M.mem s) (.bits 32) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits 32) pb vb → code.wp (if memRhs then (vb, va, ()) else (va, vb, ())) P →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => (∃ rv : BitVec 32, P (rv, ()) ∧ M.getGpr s' rd = rv.setWidth 64) ∧
        M.mem s' = M.mem s) post
abbrev GprH.jnzMem : Prop :=
  ∀ {h k j a inv l c clob} {v8 : BitVec 8} {b : Bool} {s : M.MData} {post : M.State → Prop},
    g.jnzMem a inv l = some (c, clob) → c.IsInfixAt (M.prog h) k →
    M.labelAddr h l = M.addrOf h j → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) (.bits 8) (a.eval (M.getGpr s)) = some v8 → v8 = BitVec.ofNat 8 b.toNat →
    GprJccPost M g.condReads scratch [] h k j c.length clob (if inv then !b else b) s post
abbrev GprH.rmwMem : Prop :=
  ∀ {h k w} {code : OpCode [.bits w, .bits w] [.bits w]}
    {a : AddrArg R} {pb : PArg R V C (.bits w)} {c : List D} {clob : FlagMask}
    {va vb : BitVec w} {P : Tup Val [.bits w] → Prop} {s : M.MData} {post : M.State → Prop},
    g.rmwMem w code a pb = some (c, clob) → (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    storeOk (M.mem s) (.bits w) (a.eval (M.getGpr s)) → M.PArgHolds s (.bits w) pb vb →
    code.wp (va, vb, ()) P →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => ∃ rv : BitVec w, P (rv, ()) ∧
        M.mem s' = storeMem (M.mem s) (.bits w) (a.eval (M.getGpr s)) rv) post
abbrev GprH.leaArith : Prop :=
  ∀ {h k w base? idx sc disp rd c clob vb vi s post},
    g.leaArith w base? idx sc disp rd = some (c, clob) →
    (∀ r, base? = some r → r ∉ scratch) → idx ∉ scratch → rd ∉ scratch →
    (∀ r, base? = some r → GprHolds (M.getGpr s r) (.bits w) vb) →
    GprHolds (M.getGpr s idx) (.bits w) vi →
    let res : BitVec w :=
      (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits w) res ∧ M.mem s' = M.mem s) post
abbrev GprH.leaArithZero32 : Prop :=
  g.zeroUpper32LeaArith = true → ∀ {h k base? idx sc disp rd c clob vb vi s post},
    g.leaArith 32 base? idx sc disp rd = some (c, clob) →
    (∀ r, base? = some r → r ∉ scratch) → idx ∉ scratch → rd ∉ scratch →
    (∀ r, base? = some r → GprHolds (M.getGpr s r) (.bits 32) vb) →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    let res : BitVec 32 :=
      (if base?.isSome then vb else 0#32) + (vi <<< sc.shift) + disp.toBitVec.setWidth 32
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = res.setWidth 64 ∧ M.mem s' = M.mem s) post
abbrev GprH.jnzGprInv : Prop :=
  ∀ {fn h k j r inv l b s post}, g.jnzGprInv? = some fn →
    (fn r inv l).1.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j → r ∉ scratch →
    GprHolds (M.getGpr s r) .bool b →
    GprJccPost M g.condReads scratch [] h k j (fn r inv l).1.length (fn r inv l).2
      (if inv then !b else b) s post
abbrev GprH.opBoolFlag : Prop :=
  ∀ {h k sig} {code : OpCode sig [.bool]} {pas pd cc vh c clob vs P s post},
    g.boolFlagOut? code pas pd = some cc → g.op code pas (pd, ()) vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => (∃ b : Bool, P (b, ()) ∧ M.PDstHolds s' .bool pd b ∧
          M.evalCond s' cc = b) ∧ M.mem s' = M.mem s) post
abbrev GprH.opCmpFlags : Prop :=
  ∀ {h k co w pa pb pd lhsFirst vh c clob va vb s post},
    g.cmpFlagsOut? co w pa pb pd = some lhsFirst →
    g.op (.cmp co (.bits w) .bool rfl) (pa, pb, ()) (pd, ()) vh = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk M g s' (if lhsFirst then va else vb) (if lhsFirst then vb else va) false ∧
        M.mem s' = M.mem s) post
abbrev GprH.opAluZero : Prop :=
  ∀ {h k sig w} {code : OpCode sig [.bits w]} {pas pd eqNe vh c clob vs P s post},
    g.aluZeroOut? w code pd = some eqNe → clob ≠ FlagMask.none →
    g.op code pas (pd, ()) vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ M.PDstHolds s' (.bits w) pd rv ∧
          (∀ rd, w = 32 → pd = .gpr rd → g.zeroUpper32Op code pas (.gpr rd, ()) = true →
            M.getGpr s' rd = rv.setWidth 64) ∧ FlagCmpOk M g s' rv 0#w eqNe) ∧
        M.mem s' = M.mem s) post
abbrev GprH.testOpBoolFlag : Prop :=
  g.hasTestFlags = true → ∀ {h k w neg pa pb pd c clob va vb cc s post},
    clob ≠ FlagMask.none → g.condOfCmp? (if neg then .ne else .eq) = some cc →
    g.testOp w neg pa pb pd = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
        M.PDstHolds s' .bool pd res ∧ M.evalCond s' cc = res ∧ M.mem s' = M.mem s) post
abbrev GprH.testMemBoolFlag : Prop :=
  g.hasTestFlags = true → ∀ {h k w neg a pb pd c clob va vb cc s post},
    clob ≠ FlagMask.none → g.condOfCmp? (if neg then .ne else .eq) = some cc →
    g.testMem w neg a pb pd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
        M.PDstHolds s' .bool pd res ∧ M.evalCond s' cc = res ∧ M.mem s' = M.mem s) post
abbrev GprH.cmpMemFlags : Prop :=
  ∀ {h k co w a pb pd lhsFirst c clob va vb s post},
    g.cmpMemFlagsOut? co pd = some lhsFirst → g.cmpMem co w a pb pd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk M g s' (if lhsFirst then va else vb) (if lhsFirst then vb else va) false ∧
        M.mem s' = M.mem s) post

end GprHooksSpecs

/-- Optional optimization/extension scalar GPR lowering specifications (`E1` `opZ_spec` +
flag/zext/scratch/branch hooks), factored cleanly out of `GprTargetCore`. -/
structure GprTargetHooks {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (scratch : List R) : Prop where
  opZ_spec : GprH.opZ M g scratch := by intro _; intros; contradiction
  load_zero32 : GprH.loadZero32 M g scratch := by intro _; intros; contradiction
  load_zext : GprH.loadZext M g scratch := by intro _; intros; contradiction
  op_zero32 : GprH.opZero32 M g scratch := by intro _; intros; contradiction
  testOp_spec : GprH.testOp M g scratch := by intro _; intros; contradiction
  cmpMem_spec : GprH.cmpMem M g scratch := by intro _; intros; contradiction
  testMem_spec : GprH.testMem M g scratch := by intro _; intros; contradiction
  loadSext_spec : GprH.loadSext M g scratch := by intro _; intros; contradiction
  cmpZeroJcc_spec : GprH.cmpZeroJcc M g scratch := by intro _; intros; contradiction
  testJcc_spec : GprH.testJcc M g scratch := by intro _; intros; contradiction
  aluMem_spec : GprH.aluMem M g scratch := by intro _; intros; contradiction
  aluMem_zero32 : GprH.aluMemZero32 M g scratch := by intro _; intros; contradiction
  jnzMem_spec : GprH.jnzMem M g scratch := by intro _; intros; contradiction
  rmwMem_spec : GprH.rmwMem M g scratch := by intro _; intros; contradiction
  leaArith_spec : GprH.leaArith M g scratch := by intro _; intros; contradiction
  leaArith_zero32 : GprH.leaArithZero32 M g scratch := by intro _; intros; contradiction
  jnzGprInv_spec : GprH.jnzGprInv M g scratch := by intro _; intros; contradiction
  op_boolFlag_spec : GprH.opBoolFlag M g scratch := by intro _; intros; contradiction
  op_cmpFlags_spec : GprH.opCmpFlags M g scratch := by intro _; intros; contradiction
  op_aluZero_spec : GprH.opAluZero M g scratch := by intro _; intros; contradiction
  testOp_boolFlag_spec : GprH.testOpBoolFlag M g scratch := by intro _; intros; contradiction
  testMem_boolFlag_spec : GprH.testMemBoolFlag M g scratch := by intro _; intros; contradiction
  cmpMem_flags_spec : GprH.cmpMemFlags M g scratch := by intro _; intros; contradiction

section GprHooksExtSpecs
variable {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D) (scratch : List R)
abbrev GprHExt.loadZextIdx : Prop :=
  ∀ {h k t rd base idx sc disp c clob v vb vi s post},
    g.loadZextIdx t rd base idx sc disp = some (c, clob) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) t v ∧ M.mem s' = M.mem s) post
abbrev GprHExt.loadZextIdxZero32 : Prop :=
  g.zeroUpper32Load = true →
  ∀ {h k rd base idx sc disp c clob} {v : BitVec 32} {vb : BitVec 64} {vi : BitVec 32} {s post},
    g.loadZextIdx (.bits 32) rd base idx sc disp = some (c, clob) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) (.bits 32) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.setWidth 64 ∧ M.mem s' = M.mem s) post
abbrev GprHExt.loadZextIdxZext : Prop :=
  g.zeroExtLoad = true → ∀ {h k t rd base idx sc disp c clob v vb vi s post},
    g.loadZextIdx t rd base idx sc disp = some (c, clob) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) t v ∧ M.mem s' = M.mem s) post
abbrev GprHExt.loadSextZextIdx : Prop :=
  ∀ {h k m n rd base idx sc disp c clob v vb vi s post},
    g.loadSextZextIdx m n rd base idx sc disp = some (c, clob) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) (.bits m) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.signExtend 64 ∧ M.mem s' = M.mem s) post
abbrev GprHExt.storeZextIdx : Prop :=
  ∀ {h k t pa base idx sc disp c clob v vb vi s post},
    g.storeZextIdx t pa base idx sc disp = some (c, clob) →
    (∀ r ∈ pa.gprs, r ∉ scratch) → base ∉ scratch → idx ∉ scratch → M.PArgHolds s t pa v →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    storeOk (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' =
        storeMem (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) v) post
abbrev GprHExt.leaArithZext : Prop :=
  ∀ {h k base? idx shift disp rd c clob vb vi s post},
    g.leaArithZext base? idx shift disp rd = some (c, clob) →
    (∀ r, base? = some r → r ∉ scratch) → idx ∉ scratch → rd ∉ scratch →
    (∀ r, base? = some r → GprHolds (M.getGpr s r) (.bits 64) vb) →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    let res : BitVec 64 :=
      (if base?.isSome then vb else 0#64) + (vi.setWidth 64 <<< shift) + disp.toBitVec
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits 64) res ∧ M.mem s' = M.mem s) post
abbrev GprHExt.moviDeadFlags : Prop :=
  ∀ {fn h k rd c s post}, g.moviDeadFlags? = some fn →
    M.FallsTo g.condReads h k (fn rd c).1 (rd :: scratch) [] (fn rd c).2 s
      (fun s' => M.getGpr s' rd = c ∧ M.mem s' = M.mem s) post
abbrev GprHExt.shiftAlu : Prop :=
  ∀ {h k w code ra rb sh n rd c clob va vb s post},
    g.shiftAlu w code ra rb sh n rd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => code.wp (va, sh.eval vb n, ()) (fun (res, ()) =>
        GprHolds (M.getGpr s' rd) (.bits w) res) ∧ M.mem s' = M.mem s) post
abbrev GprHExt.shiftAluZero32 : Prop :=
  g.zeroUpper32ShiftAlu = true → ∀ {h k code ra rb sh n rd c clob va vb s post},
    g.shiftAlu 32 code ra rb sh n rd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits 32) va → GprHolds (M.getGpr s rb) (.bits 32) vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => code.wp (va, sh.eval vb n, ()) (fun (res, ()) =>
        M.getGpr s' rd = res.setWidth 64) ∧ M.mem s' = M.mem s) post
abbrev GprHExt.shiftCmp : Prop :=
  ∀ {h k o w ra rb sh n lhsShift pd c clob va vb s post},
    g.shiftCmp o w ra rb sh n lhsShift pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (o.evalBits lhs rhs) ∧ M.mem s' = M.mem s) post
abbrev GprHExt.shiftCmpFlags : Prop :=
  ∀ {h k o w ra rb sh n lhsShift pd lf c clob va vb s post},
    g.shiftCmpFlagsOut? o w lhsShift pd = some lf →
    g.shiftCmp o w ra rb sh n lhsShift pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (o.evalBits lhs rhs) ∧
        FlagCmpOk M g s' (if lf then lhs else rhs) (if lf then rhs else lhs) false ∧
        M.mem s' = M.mem s) post
abbrev GprHExt.setccZext : Prop :=
  g.zeroExtSetcc = true → ∀ {h k rd c s post}, rd ∉ scratch →
    M.FallsTo g.condReads h k (g.setcc rd c) (rd :: scratch) [] FlagMask.none s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool (M.evalCond s c) ∧ M.mem s' = M.mem s) post
abbrev GprHExt.opZext : Prop :=
  ∀ {h k sig t0} {code : OpCode sig [t0]} {pas rd vh c clob vs P s post},
    g.zeroExtOp code pas (.gpr rd, ()) = true → g.op code pas (.gpr rd, ()) vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → rd ∉ scratch → TRel (M.PArgHolds s) pas vs →
    code.wp vs P → M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => (∃ rv : Val t0, P (rv, ()) ∧ AbiGprHolds (M.getGpr s' rd) t0 rv) ∧
        M.mem s' = M.mem s) post
abbrev GprHExt.testOpZext : Prop :=
  g.zeroExtBoolCmp = true → ∀ {h k w neg pa pb rd c clob va vb s post},
    g.testOp w neg pa pb (.gpr rd) = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w) ∧
        M.mem s' = M.mem s) post
abbrev GprHExt.cmpMemZext : Prop :=
  g.zeroExtBoolCmp = true → ∀ {h k co w a pb rd c clob va vb s post},
    g.cmpMem co w a pb (.gpr rd) = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool (co.evalBits va vb) ∧ M.mem s' = M.mem s) post
abbrev GprHExt.testMemZext : Prop :=
  g.zeroExtBoolCmp = true → ∀ {h k w neg a pb rd c clob va vb s post},
    g.testMem w neg a pb (.gpr rd) = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w) ∧
        M.mem s' = M.mem s) post
abbrev GprHExt.shiftCmpZext : Prop :=
  g.zeroExtBoolCmp = true → ∀ {h k o w ra rb sh n lhsShift rd c clob va vb s post},
    g.shiftCmp o w ra rb sh n lhsShift (.gpr rd) = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool (o.evalBits lhs rhs) ∧ M.mem s' = M.mem s) post
abbrev GprHExt.mulHi : Prop :=
  ∀ {fn h k isSigned n pa pb rd c clob va vb s post},
    g.mulHi? = some fn → fn isSigned n pa pb rd = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    M.PArgHolds s (.bits n) pa va → M.PArgHolds s (.bits n) pb vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
        let hi : BitVec n :=
          if isSigned then (BitVec.ofInt (n + n) (va.toInt * vb.toInt)).extractLsb' n n
          else BitVec.ofNat n (va.toNat * vb.toNat / 2 ^ n)
        GprHolds (M.getGpr s' rd) (.bits n) hi ∧ M.mem s' = M.mem s) post
abbrev GprHExt.storeScr : Prop :=
  ∀ {fn h k scr t pa a c clob scrOut v s post},
    g.storeScr? = some fn → fn scr t pa a = some (c, clob, scrOut) →
    (∀ r ∈ pa.gprs ++ a.regs, r ∉ scratch) → ScrOk M scratch scr s → M.PArgHolds s t pa v →
    storeOk (M.mem s) t (a.eval (M.getGpr s)) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' = storeMem (M.mem s) t (a.eval (M.getGpr s)) v ∧
        ScrOk M scratch scrOut s') post
abbrev GprHExt.storeZextIdxScr : Prop :=
  ∀ {fn h k scr t pa base idx sc disp c clob scrOut v vb vi s post},
    g.storeZextIdxScr? = some fn → fn scr t pa base idx sc disp = some (c, clob, scrOut) →
    (∀ r ∈ pa.gprs, r ∉ scratch) → base ∉ scratch → idx ∉ scratch → ScrOk M scratch scr s →
    M.PArgHolds s t pa v →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    storeOk (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' =
          storeMem (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) v ∧
        ScrOk M scratch scrOut s') post
abbrev GprHExt.loadScr : Prop :=
  ∀ {fn h k scr t rd a c clob scrOut v s post},
    g.loadScr? = some fn → fn scr t rd a = some (c, clob, scrOut) →
    rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) → ScrOk M scratch scr s →
    loadVal (M.mem s) t (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
  (if g.zeroExtLoad then AbiGprHolds (M.getGpr s' rd) t v
    else GprHolds (M.getGpr s' rd) t v) ∧
        (g.zeroUpper32Load = true → ∀ (ht : t = .bits 32), M.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post
abbrev GprHExt.loadZextIdxScr : Prop :=
  ∀ {fn h k scr t rd base idx sc disp c clob scrOut v vb vi s post},
    g.loadZextIdxScr? = some fn → fn scr t rd base idx sc disp = some (c, clob, scrOut) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch → ScrOk M scratch scr s →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
  (if g.zeroExtLoad then AbiGprHolds (M.getGpr s' rd) t v
    else GprHolds (M.getGpr s' rd) t v) ∧
        (g.zeroUpper32Load = true → ∀ (ht : t = .bits 32), M.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post
abbrev GprHExt.opScr : Prop :=
  ∀ {fn h k scr sig rs} {code : OpCode sig rs}
    {pas : Tup (PArg R V C) sig} {dsts : Tup (PDst R V C) rs} {vh c clob scrOut vs P s post},
    g.opScr? = some fn → fn scr code pas dsts vh = some (c, clob, scrOut) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    ScrOk M scratch scr s → TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            g.zeroExtOp code pas dsts = true → AbiGprHolds (M.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            g.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk M g s' (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post
abbrev GprHExt.ccmp : Prop :=
  ∀ {fn h k prevCond isOr co n pa pb dstCond c clob va vb s post},
    g.ccmp? = some fn → fn prevCond isOr co n pa pb = some (dstCond, c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) →
    M.PArgHolds s (.bits n) pa va → M.PArgHolds s (.bits n) pb vb →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.evalCond s' dstCond =
          (if isOr then M.evalCond s prevCond || co.evalBits va vb
           else M.evalCond s prevCond && co.evalBits va vb) ∧ M.mem s' = M.mem s) post
abbrev GprHExt.selectNeg : Prop :=
  ∀ {fn h k n pc rx negFirst rd c clob vc vx s post},
    g.selectNeg? = some fn → fn n pc rx negFirst rd = some (c, clob) →
    (∀ r ∈ pc.gprs, r ∉ scratch) → rx ∉ scratch → rd ∉ scratch →
    M.PArgHolds s .bool pc vc → GprHolds (M.getGpr s rx) (.bits n) vx →
    let res : BitVec n :=
      if vc then (if negFirst then -vx else vx) else (if negFirst then vx else -vx)
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits n) res ∧
        (n = 32 → g.zeroUpper32SelectNeg = true → M.getGpr s' rd = res.setWidth 64) ∧
        M.mem s' = M.mem s) post
abbrev GprHExt.cmpZeroMemJcc : Prop :=
  ∀ {fn h k j co w a l c clob va s post},
    g.cmpZeroMemJcc? = some fn → fn co w a l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    GprJccPost M g.condReads scratch [] h k j c.length clob (co.evalBits va 0#w) s post
abbrev GprHExt.cmpZeroMemZextIdxJcc : Prop :=
  ∀ {fn h k j co w rb ri sc disp l c clob va vb vi s post},
    g.cmpZeroMemZextIdxJcc? = some fn → fn co w rb ri sc disp l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j → rb ∉ scratch → ri ∉ scratch →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    GprJccPost M g.condReads scratch [] h k j c.length clob (co.evalBits va 0#w) s post
abbrev GprHExt.opZZext : Prop :=
  ∀ {fn h k isZ sig rs} {code : OpCode sig rs}
    {pas : Tup (PArg R V C) sig} {dsts : Tup (PDst R V C) rs} {vh c clob vs P s post},
    g.zeroExtOpZ code pas dsts = true → g.opZ? = some fn →
    fn isZ code pas dsts vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    TRel (M.PArgHoldsZ isZ s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHoldsZ s') dsts rvs) ∧ M.mem s' = M.mem s) post
abbrev GprHExt.bitfield : Prop :=
  ∀ {fn h k op w rn lsb width rd c clob vx s post},
    g.bitfield? = some fn → fn op w rn lsb width rd = some (c, clob) →
    rn ∉ scratch → rd ∉ scratch → GprHolds (M.getGpr s rn) (.bits w) vx →
    let res : BitVec w := op.eval vx lsb width
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits w) res ∧
        (w = 32 → g.zeroUpper32Bitfield = true → M.getGpr s' rd = res.setWidth 64) ∧
        M.mem s' = M.mem s) post
abbrev GprHExt.selectExt : Prop :=
  ∀ {fn h k isInv n pc ra rb opFirst rd c clob vc va vb s post},
    g.selectExt? = some fn → fn isInv n pc ra rb opFirst rd = some (c, clob) →
    (∀ r ∈ pc.gprs, r ∉ scratch) → ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    M.PArgHolds s .bool pc vc →
    GprHolds (M.getGpr s ra) (.bits n) va → GprHolds (M.getGpr s rb) (.bits n) vb →
    let vop : BitVec n := if isInv then ~~~vb else vb + 1#n
    let res : BitVec n :=
      if vc then (if opFirst then vop else va) else (if opFirst then va else vop)
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits n) res ∧
        (n = 32 → g.zeroUpper32SelectExt = true → M.getGpr s' rd = res.setWidth 64) ∧
        M.mem s' = M.mem s) post
abbrev GprHExt.shiftInvAlu : Prop :=
  ∀ {fn h k w code ra rb sh n rd c clob va vb s post},
    g.shiftInvAlu? = some fn → fn w code ra rb sh n rd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => code.wp (va, ~~~(sh.eval vb n), ()) (fun (res, ()) =>
        GprHolds (M.getGpr s' rd) (.bits w) res ∧
        (w = 32 → g.zeroUpper32ShiftInvAlu = true → M.getGpr s' rd = res.setWidth 64)) ∧
        M.mem s' = M.mem s) post
abbrev GprHExt.shiftTest : Prop :=
  ∀ {fn h k neg w ra rb sh n lhsShift pd c clob va vb s post},
    g.shiftTest? = some fn → fn neg w ra rb sh n lhsShift pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (lhs &&& rhs) 0#w
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd res ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        FlagCmpOk M g s' (lhs &&& rhs) 0#w true ∧ M.mem s' = M.mem s) post
abbrev GprHExt.shiftCmnZero : Prop :=
  ∀ {fn h k o w ra rb sh n lhsShift pd c clob va vb s post},
    g.shiftCmnZero? = some fn → fn o w ra rb sh n lhsShift pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    let res := o.evalBits (lhs + rhs) 0#w
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd res ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        FlagCmpOk M g s' (lhs + rhs) 0#w true ∧ M.mem s' = M.mem s) post
abbrev GprHExt.cmnImmZero : Prop :=
  ∀ {fn h k o w ra imm pd c clob va s post},
    g.cmnImmZero? = some fn → fn o w ra imm pd = some (c, clob) →
    ra ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) → GprHolds (M.getGpr s ra) (.bits w) va →
    let res := o.evalBits (va + imm) 0#w
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd res ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        FlagCmpOk M g s' (va + imm) 0#w true ∧ M.mem s' = M.mem s) post
abbrev GprHExt.shiftCmnNegEqNe : Prop :=
  ∀ {fn h k o w ra rb sh n lhsShiftNeg pd c clob va vb s post}, (o = .eq ∨ o = .ne) →
    g.shiftCmnNegEqNe? = some fn → fn o w ra rb sh n lhsShiftNeg pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShiftNeg then -(sh.eval va n) else va
    let rhs := if lhsShiftNeg then vb else -(sh.eval vb n)
    let res := o.evalBits lhs rhs
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd res ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        M.mem s' = M.mem s) post

end GprHooksExtSpecs

/-- Additional optional scalar GPR hooks (`zext`-index addressing, shifted ALU/CMP, scratch
constants, `ccmp`, `selectNeg`), split out of `GprTargetHooks` to keep declarations concise. -/
structure GprTargetHooksExt {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (scratch : List R) : Prop where
  loadZextIdx_spec : GprHExt.loadZextIdx M g scratch := by intro _; intros; contradiction
  loadZextIdx_zero32 : GprHExt.loadZextIdxZero32 M g scratch := by intro _; intros; contradiction
  loadZextIdx_zext : GprHExt.loadZextIdxZext M g scratch := by intro _; intros; contradiction
  loadSextZextIdx_spec : GprHExt.loadSextZextIdx M g scratch := by intro _; intros; contradiction
  storeZextIdx_spec : GprHExt.storeZextIdx M g scratch := by intro _; intros; contradiction
  leaArithZext_spec : GprHExt.leaArithZext M g scratch := by intro _; intros; contradiction
  moviDeadFlags?_spec : GprHExt.moviDeadFlags M g scratch := by intro _; intros; contradiction
  shiftAlu_spec : GprHExt.shiftAlu M g scratch := by intro _; intros; contradiction
  shiftAlu_zero32 : GprHExt.shiftAluZero32 M g scratch := by intro _; intros; contradiction
  shiftCmp_spec : GprHExt.shiftCmp M g scratch := by intro _; intros; contradiction
  shiftCmp_flags_spec : GprHExt.shiftCmpFlags M g scratch := by intro _; intros; contradiction
  setcc_zext : GprHExt.setccZext M g scratch := by intro _; intros; contradiction
  op_zext : GprHExt.opZext M g scratch := by intro _; intros; contradiction
  testOp_zext : GprHExt.testOpZext M g scratch := by intro _; intros; contradiction
  cmpMem_zext : GprHExt.cmpMemZext M g scratch := by intro _; intros; contradiction
  testMem_zext : GprHExt.testMemZext M g scratch := by intro _; intros; contradiction
  shiftCmp_zext : GprHExt.shiftCmpZext M g scratch := by intro _; intros; contradiction
  mulHi_spec : GprHExt.mulHi M g scratch := by intro _; intros; contradiction
  storeScr_spec : GprHExt.storeScr M g scratch := by intro _; intros; contradiction
  storeZextIdxScr_spec : GprHExt.storeZextIdxScr M g scratch := by intro _; intros; contradiction
  loadScr_spec : GprHExt.loadScr M g scratch := by intro _; intros; contradiction
  loadZextIdxScr_spec : GprHExt.loadZextIdxScr M g scratch := by intro _; intros; contradiction
  opScr_spec : GprHExt.opScr M g scratch := by intro _; intros; contradiction
  ccmp_spec : GprHExt.ccmp M g scratch := by intro _; intros; contradiction
  selectNeg_spec : GprHExt.selectNeg M g scratch := by intro _; intros; contradiction
  cmpZeroMemJcc_spec : GprHExt.cmpZeroMemJcc M g scratch := by intro _; intros; contradiction
  cmpZeroMemZextIdxJcc_spec : GprHExt.cmpZeroMemZextIdxJcc M g scratch :=
    by intro _; intros; contradiction
  opZ_zext : GprHExt.opZZext M g scratch := by intro _; intros; contradiction
  bitfield_spec : GprHExt.bitfield M g scratch := by intro _; intros; contradiction
  selectExt_spec : GprHExt.selectExt M g scratch := by intro _; intros; contradiction
  shiftInvAlu_spec : GprHExt.shiftInvAlu M g scratch := by intro _; intros; contradiction
  shiftTest_spec : GprHExt.shiftTest M g scratch := by intro _; intros; contradiction
  shiftCmnZero_spec : GprHExt.shiftCmnZero M g scratch := by intro _; intros; contradiction
  cmnImmZero_spec : GprHExt.cmnImmZero M g scratch := by intro _; intros; contradiction
  shiftCmnNegEqNe_spec : GprHExt.shiftCmnNegEqNe M g scratch := by intro _; intros; contradiction

/-- Complete scalar GPR target contract combining `GprTargetCore`, `GprTargetHooks`, and
`GprTargetHooksExt`. -/
structure GprTarget {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (scratch : List R) : Prop extends
  GprTargetCore M g scratch, GprTargetHooks M g scratch, GprTargetHooksExt M g scratch

structure FramePreds {R V C D : Type} (M : Machine R V C D) : Type where
  RetAddr : BitVec 64 → M.Addr → Mem 64 → Prop
  raReg : M.MData → M.Addr → Prop
  spEntry : BitVec 64 → Prop
  spOk : BitVec 64 → Prop
  Saved : BitVec 64 → M.Addr → Nat → Mem 64 → Prop
  /-- Abstract saved callee-register + RA frame footprint `(spEntry, ra, nslots, savedVals)`
  preserved across compiled bodies for fused `enterFn?`/`leaveFn?` contracts (`E3`). -/
  CsFrame : BitVec 64 → M.Addr → Nat → List (BitVec 64) → Mem 64 → Prop :=
    fun _ _ _ _ _ => False

section FrameSpecs
variable {R V C D : Type} (M : Machine R V C D) (f : FrameIsa R D)
  (condReads : C → FlagMask) (P : FramePreds M)
abbrev FrS.prologue : Prop :=
  ∀ {h k ns s ra G post}, P.raReg s ra → P.spEntry (M.getGpr s f.sp) →
    f.frameSize ns + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ P.RetAddr (M.getGpr s f.sp) ra ⋆
      region (M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize ns)) (f.frameSize ns) ⋆ G) →
    M.FallsTo condReads h k (f.prologue ns).1 (f.sp :: f.raRegs ++ f.scratch) [] (f.prologue ns).2 s
      (fun s' => M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize ns) ∧
        (M.mem s' =⋆ P.Saved (M.getGpr s f.sp) ra ns ⋆
          region (M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize ns)) (8 * ns) ⋆ G)) post
abbrev FrS.epilogue : Prop :=
  ∀ {h k ns s ra G post}, P.spOk (M.getGpr s f.sp) → f.frameSize ns + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ P.Saved (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize ns)) ra ns ⋆ G) →
    M.FallsTo condReads h k (f.epilogue ns).1 (f.sp :: f.raRegs ++ f.scratch) [] (f.epilogue ns).2 s
      (fun s' => M.getGpr s' f.sp = M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize ns) ∧
        P.raReg s' ra ∧
        (M.mem s' =⋆ P.RetAddr (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize ns)) ra ⋆
          region (M.getGpr s f.sp + BitVec.ofNat 64 (8 * ns)) (f.frameSize ns - 8 * ns) ⋆ G)) post
abbrev FrS.slotSt : Prop :=
  ∀ {h k i r s G post}, r ∉ f.scratch → P.spOk (M.getGpr s f.sp) →
    (M.mem s =⋆ region (M.getGpr s f.sp + BitVec.ofNat 64 (8 * i)) 8 ⋆ G) →
    M.FallsTo condReads h k (f.slotSt i r) f.scratch [] FlagMask.none s
      (fun s' => M.mem s' =⋆ cell64 (M.getGpr s f.sp + BitVec.ofNat 64 (8 * i)) (M.getGpr s r) ⋆ G)
      post
abbrev FrS.slotLd : Prop :=
  ∀ {h k i rd v s G post}, rd ∉ f.scratch → P.spOk (M.getGpr s f.sp) →
    (M.mem s =⋆ cell64 (M.getGpr s f.sp + BitVec.ofNat 64 (8 * i)) v ⋆ G) →
    M.FallsTo condReads h k (f.slotLd rd i) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = v ∧ M.mem s' = M.mem s) post
abbrev FrS.canonAbi : Prop :=
  ∀ {h k t r v s post}, (t = .bool ∨ ∃ n ∈ f.bitWidths, t = .bits n) → r ∉ f.scratch →
    GprHolds (M.getGpr s r) t v →
    M.FallsTo condReads h k (f.canonAbi t r).1 (r :: f.scratch) [] (f.canonAbi t r).2 s
      (fun s' => AbiGprHolds (M.getGpr s' r) t v ∧ M.mem s' = M.mem s) post
abbrev FrS.call : Prop :=
  ∀ {h k sym s G post}, (f.call sym).IsInfixAt (M.prog h) k →
    (M.mem s =⋆ region (M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes) f.raBytes ⋆ G) →
    (∀ s', M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes →
      M.Frame condReads s s' (f.sp :: f.raRegs ++ f.scratch) [] FlagMask.all →
      P.raReg s' (M.addrOf h (k + (f.call sym).length)) →
      (M.mem s' =⋆ P.RetAddr (M.getGpr s' f.sp) (M.addrOf h (k + (f.call sym).length)) ⋆ G) →
      Eventually (M.step h) post (M.mkState s' (M.labelAddr h sym))) → M.Run h k s post
abbrev FrS.ret : Prop :=
  ∀ {h k s ra R post}, f.ret.IsInfixAt (M.prog h) k → P.raReg s ra →
    (M.mem s =⋆ P.RetAddr (M.getGpr s f.sp) ra ⋆ R) →
    (∀ s', M.KeepsGpr s s' (f.sp :: f.scratch) → M.KeepsVec s s' [] →
      M.getGpr s' f.sp = M.getGpr s f.sp + BitVec.ofNat 64 f.raBytes →
      M.mem s' = M.mem s → Eventually (M.step h) post (M.mkState s' ra)) → M.Run h k s post
abbrev FrS.enterFn : Prop :=
  ∀ {fn h k nslots saved s ra G post}, f.enterFn? = some fn →
    P.raReg s ra → P.spEntry (M.getGpr s f.sp) → saved.Nodup → (∀ r ∈ saved, r ∈ f.calleeSaved) →
    f.frameSize (nslots + saved.length) + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ P.RetAddr (M.getGpr s f.sp) ra ⋆
      region (M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize (nslots + saved.length)))
        (f.frameSize (nslots + saved.length)) ⋆ G) →
    M.FallsTo condReads h k (fn nslots saved).1 (f.sp :: f.raRegs ++ f.scratch) []
      (fn nslots saved).2 s
      (fun s' => M.getGpr s' f.sp =
          M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize (nslots + saved.length)) ∧
        (M.mem s' =⋆ region (M.getGpr s' f.sp) (8 * nslots) ⋆
          P.CsFrame (M.getGpr s f.sp) ra nslots (saved.map (M.getGpr s)) ⋆ G)) post
abbrev FrS.leaveFn : Prop :=
  ∀ {fn h k nslots saved s₀ s ra G post}, f.leaveFn? = some fn →
    saved.Nodup → (∀ r ∈ saved, r ∈ f.calleeSaved) → P.spOk (M.getGpr s f.sp) →
    f.frameSize (nslots + saved.length) + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ region (M.getGpr s f.sp) (8 * nslots) ⋆
      P.CsFrame (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize (nslots + saved.length)))
        ra nslots (saved.map (M.getGpr s₀)) ⋆ G) →
    M.FallsTo condReads h k (fn nslots saved).1
      (saved ++ (f.sp :: f.raRegs ++ f.scratch)) [] (fn nslots saved).2 s
      (fun s' => M.getGpr s' f.sp =
          M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize (nslots + saved.length)) ∧
        P.raReg s' ra ∧ (∀ r ∈ saved, M.getGpr s' r = M.getGpr s₀ r) ∧
        (M.mem s' =⋆
          P.RetAddr (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize (nslots + saved.length))) ra ⋆
          region (M.getGpr s f.sp) (f.frameSize (nslots + saved.length)) ⋆ G)) post
abbrev FrS.callTable : Prop :=
  ∀ {h k tblName r} {idx : BitVec 32} {s G post}, f.callIdxReg? = some r →
    (f.callTable tblName r).IsInfixAt (M.prog h) k → AbiGprHolds (M.getGpr s r) i32 idx →
    (M.mem s =⋆ region (M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes) f.raBytes ⋆ G) →
    (∀ s', M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes →
      M.Frame condReads s s' (f.sp :: f.raRegs ++ f.scratch) [] FlagMask.all →
      P.raReg s' (M.addrOf h (k + (f.callTable tblName r).length)) →
      (M.mem s' =⋆
        P.RetAddr (M.getGpr s' f.sp) (M.addrOf h (k + (f.callTable tblName r).length)) ⋆ G) →
      Eventually (M.step h) post (M.mkState s' (M.ofBits
        (M.addrBits (M.labelAddr h tblName) + BitVec.ofNat 64 (f.tableStride * idx.toNat))))) →
    M.Run h k s post
abbrev FrS.vzero (vz? : Option (List D)) : Prop :=
  ∀ {vz}, vz? = some vz → ∃ vClob : List V, ∀ {h k s post},
    M.FallsTo condReads h k vz [] vClob FlagMask.none s
      (fun s' => (∀ vr, (M.getVec s' vr).setWidth 128 = (M.getVec s vr).setWidth 128) ∧
        M.mem s' = M.mem s) post
abbrev FrS.symAddr (fn? : Option (R → Sym → List D)) : Prop :=
  ∀ {fn h k rd sym s post}, fn? = some fn → rd ∉ f.scratch → rd ≠ f.sp →
    M.FallsTo condReads h k (fn rd sym) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = M.addrBits (M.labelAddr h sym) ∧ M.mem s' = M.mem s) post
abbrev FrS.spOff : Prop :=
  ∀ {fn h k rd off s post}, f.spOff? = some fn → rd ∉ f.scratch → rd ≠ f.sp →
    M.FallsTo condReads h k (fn rd off) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = M.getGpr s f.sp + BitVec.ofNat 64 off ∧ M.mem s' = M.mem s) post
abbrev FrS.exitJmp : Prop :=
  ∀ {h k sym s post}, (f.exitJmp sym).IsInfixAt (M.prog h) k →
    (∀ s', M.Frame condReads s s' f.scratch [] FlagMask.none → M.mem s' = M.mem s →
      Eventually (M.step h) post (M.mkState s' (M.labelAddr h sym))) → M.Run h k s post
abbrev FrS.callRegDisj (r? : Option R) : Prop :=
  ∀ {r}, r? = some r → r ∈ f.allocatable ∧ r ∉ f.argRegs ∧ r ∉ f.scratch ∧
    r ∉ f.calleeSaved ∧ r ∉ f.raRegs ∧ r ≠ f.sp
abbrev FrS.callInd : Prop :=
  ∀ {fn h k r s G post}, f.callIndReg? = some r → f.callInd? = some fn →
    (fn r).IsInfixAt (M.prog h) k →
    (M.mem s =⋆ region (M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes) f.raBytes ⋆ G) →
    (∀ s', M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes →
      M.Frame condReads s s' (f.sp :: f.raRegs ++ f.scratch) [] FlagMask.all →
      P.raReg s' (M.addrOf h (k + (fn r).length)) →
      (M.mem s' =⋆ P.RetAddr (M.getGpr s' f.sp) (M.addrOf h (k + (fn r).length)) ⋆ G) →
      Eventually (M.step h) post (M.mkState s' (M.ofBits (M.getGpr s r)))) → M.Run h k s post

end FrameSpecs

structure FrameSpec {R V C D : Type} (M : Machine R V C D) (f : FrameIsa R D)
    (condReads : C → FlagMask) (P : FramePreds M) : Prop where
  sp_disj : f.sp ∉ f.scratch ∧ f.sp ∉ f.allocatable ∧ f.sp ∉ f.calleeSaved ∧
    f.sp ∉ f.argRegs ∧ f.sp ∉ f.retRegs ∧ f.sp ∉ f.raRegs
  scratch_disj : ∀ r ∈ f.scratch,
    r ∉ f.allocatable ∧ r ∉ f.calleeSaved ∧ r ∉ f.argRegs ∧ r ∉ f.retRegs
  cs_disj : ∀ r ∈ f.calleeSaved, r ∉ f.allocatable ∧ r ∉ f.argRegs ∧ r ∉ f.retRegs
  ra_disj : ∀ r ∈ f.raRegs,
    r ∉ f.allocatable ∧ r ∉ f.scratch ∧ r ∉ f.calleeSaved ∧ r ∉ f.argRegs ∧ r ∉ f.retRegs
  argRegs_nodup : f.argRegs.Nodup
  retRegs_nodup : f.retRegs.Nodup
  retAddr_region : ∀ a ra m, P.RetAddr a ra m → region a f.raBytes m
  raReg_of_raRegs : ∀ s s' ra,
    (∀ r ∈ f.raRegs, M.getGpr s' r = M.getGpr s r) → P.raReg s ra → P.raReg s' ra
  slots_le_frameSize : ∀ ns, 8 * ns ≤ f.frameSize ns
  spOk_frame : ∀ sp ns, P.spEntry sp → P.spOk (sp - BitVec.ofNat 64 (f.frameSize ns))
  spEntry_call : ∀ sp ns, P.spEntry sp →
    P.spEntry (sp - BitVec.ofNat 64 (f.frameSize ns) - BitVec.ofNat 64 f.raBytes)
  labelAddr_eq : ∀ {h} {k : Nat} {l}, (M.prog h)[k]? = some (f.label l) →
    (∀ j < k, (M.prog h)[j]? ≠ some (f.label l)) → M.labelAddr h l = M.addrOf h k
  label_spec : ∀ {h} {k : Nat} {l s post},
    (M.prog h)[k]? = some (f.label l) → M.Run h (k + 1) s post → M.Run h k s post
  prologue_spec : FrS.prologue M f condReads P
  epilogue_spec : FrS.epilogue M f condReads P
  slotSt_spec : FrS.slotSt M f condReads P
  slotLd_spec : FrS.slotLd M f condReads P
  canonAbi_spec : FrS.canonAbi M f condReads
  call_spec : FrS.call M f condReads P
  exitJmp_spec : FrS.exitJmp M f condReads
  ret_spec : FrS.ret M f P
  enterFn_spec : FrS.enterFn M f condReads P := by intro _; intros; contradiction
  leaveFn_spec : FrS.leaveFn M f condReads P := by intro _; intros; contradiction
  callIdxReg_disj : FrS.callRegDisj f f.callIdxReg? := by intro _; intros; contradiction
  callTable_spec : FrS.callTable M f condReads P := by intro _; intros; contradiction
  preCallVzero_spec : FrS.vzero M condReads f.preCallVzero? := by intro _; intros; contradiction
  epilogueVzero_spec : FrS.vzero M condReads f.epilogueVzero? := by intro _; intros; contradiction
  roAddr_spec : FrS.symAddr M f condReads f.roAddr? := by intro _; intros; contradiction
  spOff_spec : FrS.spOff M f condReads := by intro _; intros; contradiction
  spFrame_aligned : f.spOff?.isSome = true →
    ∀ sp ns, P.spEntry sp → (sp - BitVec.ofNat 64 (f.frameSize ns)).toNat % 16 = 0 :=
    by intro _; intros; contradiction
  callIndReg_disj : FrS.callRegDisj f f.callIndReg? := by intro _; intros; contradiction
  callInd_spec : FrS.callInd M f condReads P := by intro _; intros; contradiction
  fnAddr_spec : FrS.symAddr M f condReads f.fnAddr? := by intro _; intros; contradiction

structure FrameTarget {R V C D : Type} (M : Machine R V C D) (f : FrameIsa R D)
    (condReads : C → FlagMask) : Type extends FramePreds M where
  spec : FrameSpec M f condReads toFramePreds

section VecSpecs
variable {R V C D : Type} (M : Machine R V C D) (v : VecIsa R V C D)
  (condReads : C → FlagMask) (sp : R) (scratch : List R) (spOk : BitVec 64 → Prop)
abbrev VcS.vmov : Prop :=
  ∀ {h k w vd vs s post}, M.FallsTo condReads h k (v.vmov w vd vs) [] [vd] FlagMask.none s
    (fun s' => (M.getVec s' vd).setWidth w.bits = (M.getVec s vs).setWidth w.bits ∧
      M.mem s' = M.mem s) post
abbrev VcS.vmovi : Prop :=
  ∀ {h k w vd c code s post}, v.vmovi w vd c = some code → vd ∉ v.vecScratch →
    M.FallsTo condReads h k code scratch (vd :: v.vecScratch) FlagMask.none s
      (fun s' => (M.getVec s' vd).setWidth w.bits = c.setWidth w.bits ∧ M.mem s' = M.mem s) post
abbrev VcS.vslotSt : Prop :=
  ∀ {h k w i vr s G post}, vr ∉ v.vecScratch → spOk (M.getGpr s sp) →
    (M.mem s =⋆ region (M.getGpr s sp + BitVec.ofNat 64 (8 * i)) (8 * w.slots) ⋆ G) →
    M.FallsTo condReads h k (v.vslotSt w i vr) scratch v.vecScratch FlagMask.none s
      (fun s' => M.mem s' =⋆ array64 (M.getGpr s sp + BitVec.ofNat 64 (8 * i))
        (unpackSlotWords w (M.getVec s vr)) ⋆ G) post
abbrev VcS.vslotLd : Prop :=
  ∀ {h k w i vd bv s G post}, vd ∉ v.vecScratch → spOk (M.getGpr s sp) →
    (M.mem s =⋆ array64 (M.getGpr s sp + BitVec.ofNat 64 (8 * i)) (unpackSlotWords w bv) ⋆ G) →
    M.FallsTo condReads h k (v.vslotLd w vd i) scratch (vd :: v.vecScratch) FlagMask.none s
      (fun s' => (M.getVec s' vd).setWidth w.bits = bv.setWidth w.bits ∧ M.mem s' = M.mem s) post
abbrev VcS.vop : Prop :=
  ∀ {h k sig rs} {code : OpCode sig rs} {pas dsts vh c clob vs P s post},
    v.vop code pas dsts vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ vr ∈ tupArgVecs pas, vr ∉ v.vecScratch) →
    (∀ r ∈ tupDstGprs dsts, r ∉ scratch) → (∀ vr ∈ tupDstVecs dsts, vr ∉ v.vecScratch) →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo condReads h k c (tupDstGprs dsts ++ scratch) (tupDstVecs dsts ++ v.vecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs) ∧ M.mem s' = M.mem s) post
abbrev VcS.vload : Prop :=
  ∀ {h k t vd a c clob val s post}, v.vload t vd a = some (c, clob) → vd ∉ v.vecScratch →
    (∀ r ∈ a.regs, r ∉ scratch) → loadVal (M.mem s) t (a.eval (M.getGpr s)) = some val →
    M.FallsTo condReads h k c scratch (vd :: v.vecScratch) clob s
      (fun s' => VecHolds (M.getVec s' vd) t val ∧ M.mem s' = M.mem s) post
abbrev VcS.vstore : Prop :=
  ∀ {h k t vs a c clob val s post}, v.vstore t vs a = some (c, clob) →
    (∀ r ∈ a.regs, r ∉ scratch) → vs ∉ v.vecScratch → VecHolds (M.getVec s vs) t val →
    storeOk (M.mem s) t (a.eval (M.getGpr s)) →
    M.FallsTo condReads h k c scratch v.vecScratch clob s
      (fun s' => M.mem s' = storeMem (M.mem s) t (a.eval (M.getGpr s)) val) post
abbrev VcS.vffmaMem : Prop :=
  ∀ {fn h k t vd pa addrB pc c clob a vB cv P s post},
    v.vffmaMem? = some fn → fn t vd pa addrB pc = some (c, clob) →
    (∀ r ∈ addrB.regs, r ∉ scratch) → (∀ r ∈ pa.gprs ++ pc.gprs, r ∉ scratch) →
    vd ∉ v.vecScratch → (∀ vr ∈ pa.vecs ++ pc.vecs, vr ∉ v.vecScratch) →
    M.PArgHolds s t pa a → loadVal (M.mem s) t (addrB.eval (M.getGpr s)) = some vB →
    M.PArgHolds s t pc cv → OpCode.wp (.ffma t) (a, vB, cv, ()) P →
    M.FallsTo condReads h k c scratch (vd :: v.vecScratch) clob s
      (fun s' => (∃ r, P r ∧ M.PDstHolds s' t (.vec vd) r.1) ∧ M.mem s' = M.mem s) post
abbrev VcS.vfcvtMem : Prop :=
  ∀ {fn h k sTy dTy vd addr c clob vSrc P s post},
    v.vfcvtMem? = some fn → fn sTy dTy vd addr = some (c, clob) →
    (∀ r ∈ addr.regs, r ∉ scratch) → vd ∉ v.vecScratch →
    loadVal (M.mem s) sTy (addr.eval (M.getGpr s)) = some vSrc →
    OpCode.wp (.vfcvt sTy dTy) (vSrc, ()) P →
    M.FallsTo condReads h k c scratch (vd :: v.vecScratch) clob s
      (fun s' => (∃ r, P r ∧ M.PDstHolds s' dTy (.vec vd) r.1) ∧ M.mem s' = M.mem s) post
abbrev VcS.fcmpJcc : Prop :=
  ∀ {fn h k j o f pa pb inv l c clob va vb s post},
    v.fcmpJcc? = some fn → fn o f pa pb inv l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ vr ∈ pa.vecs ++ pb.vecs, vr ∉ v.vecScratch) →
    M.PArgHolds s (.float f) pa va → M.PArgHolds s (.float f) pb vb →
    GprJccPost M condReads scratch v.vecScratch h k j c.length clob
      (if inv then !(fcmpLeaf o f va vb) else fcmpLeaf o f va vb) s post

end VecSpecs

structure VecTarget {R V C D : Type} (M : Machine R V C D) (v : VecIsa R V C D)
    (condReads : C → FlagMask) (sp : R) (scratch : List R) (spOk : BitVec 64 → Prop) : Prop where
  vecScratch_disj : ∀ r ∈ v.vecScratch,
    r ∉ v.vecAllocatable ∧ r ∉ v.vecArgRegs ∧ r ∉ v.vecRetRegs
  vecArgRegs_nodup : v.vecArgRegs.Nodup
  vecRetRegs_nodup : v.vecRetRegs.Nodup
  abiVec_slot : ∀ t, v.isAbiVec t = true → (v.vecSlotWidth t).isSome = true
  vmov_spec : VcS.vmov M v condReads
  vmovi_spec : VcS.vmovi M v condReads scratch
  vslotSt_spec : VcS.vslotSt M v condReads sp scratch spOk
  vslotLd_spec : VcS.vslotLd M v condReads sp scratch spOk
  vop_spec : VcS.vop M v condReads scratch
  vload_spec : VcS.vload M v condReads scratch
  vstore_spec : VcS.vstore M v condReads scratch
  vffmaMem_spec : VcS.vffmaMem M v condReads scratch := by intro _; intros; contradiction
  vfcvtMem_spec : VcS.vfcvtMem M v condReads scratch := by intro _; intros; contradiction
  fcmpJcc_spec : VcS.fcmpJcc M v condReads scratch := by intro _; intros; contradiction
theorem VecTarget.empty {R C D : Type} (M : Machine R Empty C D) (condReads : C → FlagMask)
    (sp : R) (scratch : List R) (spOk : BitVec 64 → Prop) :
    VecTarget M (VecIsa.empty R C D) condReads sp scratch spOk :=
  ⟨fun r => r.elim, List.nodup_nil, List.nodup_nil, (fun _ h => nomatch h),
   fun {_ _ _ vd} => vd.elim, fun {_ _ _ vd} => vd.elim, fun {_ _ _ _ vr} => vr.elim,
   fun {_ _ _ _ vd} => vd.elim, (fun h => nomatch h), fun {_ _ _ vd} => vd.elim,
   fun {_ _ _ vs} => vs.elim, by intro _; intros; contradiction,
   by intro _; intros; contradiction, by intro _; intros; contradiction⟩

section GprExtSpecs
variable {R V C D : Type} [DecidableEq R] (M : Machine R V C D) (g : GprIsa R V C D)
  (scratch : List R)
abbrev GprE.cmpMemZextIdx : Prop :=
  ∀ {h k co w rb ri sc disp pb pd c clob va vb vi vb_arg s post},
    g.cmpMemZextIdx co w rb ri sc disp pb pd = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧ M.mem s' = M.mem s) post
abbrev GprE.cmpMemZextIdxFlags : Prop :=
  ∀ {h k co w rb ri sc disp pb pd lhsFirst c clob va vb vi vb_arg s post},
    g.cmpMemFlagsOut? co pd = some lhsFirst →
    g.cmpMemZextIdx co w rb ri sc disp pb pd = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧
        FlagCmpOk M g s' (if lhsFirst then va else vb_arg) (if lhsFirst then vb_arg else va)
          false ∧ M.mem s' = M.mem s) post
abbrev GprE.cmpMemZextIdxZext : Prop :=
  g.zeroExtBoolCmp = true →
  ∀ {h k co w rb ri sc disp pb rd c clob va vb vi vb_arg s post},
    g.cmpMemZextIdx co w rb ri sc disp pb (.gpr rd) = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool (co.evalBits va vb_arg) ∧
        M.mem s' = M.mem s) post
abbrev GprE.opSubZext32 : Prop :=
  g.widenZextCmp = true →
  ∀ {h k m rx c rd vh code clob vx s post},
    (m = 8 ∨ m = 16) → c.toNat < 4096 → rx ∉ scratch → rd ∉ scratch →
    g.op (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh = some (code, clob) →
    GprHolds (M.getGpr s rx) (.bits m) vx →
    M.FallsTo g.condReads h k code (rd :: scratch) [] clob s
      (fun s' => (M.getGpr s' rd).setWidth 32 = (M.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        M.mem s' = M.mem s) post
abbrev GprE.opScrSubZext32 : Prop :=
  g.widenZextCmp = true →
  ∀ {fn h k scr m rx c rd vh code clob scrOut vx s post},
    g.opScr? = some fn → (m = 8 ∨ m = 16) → c.toNat < 4096 → rx ∉ scratch → rd ∉ scratch →
    fn scr (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh = some (code, clob, scrOut) →
    ScrOk M scratch scr s → GprHolds (M.getGpr s rx) (.bits m) vx →
    M.FallsTo g.condReads h k code (rd :: scratch) [] clob s
      (fun s' => (M.getGpr s' rd).setWidth 32 = (M.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post
abbrev GprE.opAddrScrSubZext32 : Prop :=
  g.widenZextCmp = true →
  ∀ {fn h k scr sa m rx c rd vh code clob scrOut saOut vx s post},
    g.opAddrScr? = some fn → (m = 8 ∨ m = 16) → c.toNat < 4096 → rx ∉ scratch → rd ∉ scratch →
    fn scr sa (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh =
      some (code, clob, scrOut, saOut) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    GprHolds (M.getGpr s rx) (.bits m) vx →
    M.FallsTo g.condReads h k code (rd :: scratch) [] clob s
      (fun s' => (M.getGpr s' rd).setWidth 32 = (M.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post
abbrev GprE.storeAddrScr : Prop :=
  ∀ {fn h k scr sa t pa a c clob scrOut saOut v s post},
    g.storeAddrScr? = some fn → fn scr sa t pa a = some (c, clob, scrOut, saOut) →
    (∀ r ∈ pa.gprs ++ a.regs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    M.PArgHolds s t pa v → storeOk (M.mem s) t (a.eval (M.getGpr s)) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' = storeMem (M.mem s) t (a.eval (M.getGpr s)) v ∧
        ScrOk M scratch scrOut s' ∧ ScrAddrOk M scratch g.scrAddrReg? saOut s') post
abbrev GprE.storeZextIdxAddrScr : Prop :=
  ∀ {fn h k scr sa t pa base idx sc disp c clob scrOut saOut v vb vi s post},
    g.storeZextIdxAddrScr? = some fn →
    fn scr sa t pa base idx sc disp = some (c, clob, scrOut, saOut) →
    (∀ r ∈ pa.gprs, r ∉ scratch) → base ∉ scratch → idx ∉ scratch →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    M.PArgHolds s t pa v →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    storeOk (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' =
          storeMem (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) v ∧
        ScrOk M scratch scrOut s' ∧ ScrAddrOk M scratch g.scrAddrReg? saOut s') post
abbrev GprE.loadAddrScr : Prop :=
  ∀ {fn h k scr sa t rd a c clob scrOut saOut v s post},
    g.loadAddrScr? = some fn → fn scr sa t rd a = some (c, clob, scrOut, saOut) →
    rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    loadVal (M.mem s) t (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprLoadScrPost M g scratch t rd v scrOut s s'
        (ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s')) post
abbrev GprE.loadZextIdxAddrScr : Prop :=
  ∀ {fn h k scr sa t rd base idx sc disp c clob scrOut saOut v vb vi s post},
    g.loadZextIdxAddrScr? = some fn →
    fn scr sa t rd base idx sc disp = some (c, clob, scrOut, saOut) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprLoadScrPost M g scratch t rd v scrOut s s'
        (ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s')) post
abbrev GprE.opAddrScr : Prop :=
  ∀ {fn h k scr sa sig rs} {code : OpCode sig rs}
    {pas : Tup (PArg R V C) sig} {dsts : Tup (PDst R V C) rs}
    {vh c clob scrOut saOut vs P s post},
    g.opAddrScr? = some fn → fn scr sa code pas dsts vh = some (c, clob, scrOut, saOut) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            g.zeroExtOp code pas dsts = true → AbiGprHolds (M.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            g.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk M g s' (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr (tupDstGprs dsts) saOut) s') post
abbrev GprE.leaArithScr : Prop :=
  ∀ {fn h k sa w base? idx sc disp rd c clob saOut vb vi s post},
    g.leaArithScr? = some fn → fn sa w base? idx sc disp rd = some (c, clob, saOut) →
    (∀ r, base? = some r → r ∉ scratch) → idx ∉ scratch → rd ∉ scratch →
    ScrAddrOk M scratch g.scrAddrReg? sa s →
    (∀ r, base? = some r → GprHolds (M.getGpr s r) (.bits w) vb) →
    GprHolds (M.getGpr s idx) (.bits w) vi →
    let res : BitVec w :=
      (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits w) res ∧
        (w = 32 → g.zeroUpper32LeaArith = true → M.getGpr s' rd = res.setWidth 64) ∧
        M.mem s' = M.mem s ∧ ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post
abbrev GprE.leaArithZextScr : Prop :=
  ∀ {fn h k sa base? idx shift disp rd c clob saOut vb vi s post},
    g.leaArithZextScr? = some fn → fn sa base? idx shift disp rd = some (c, clob, saOut) →
    (∀ r, base? = some r → r ∉ scratch) → idx ∉ scratch → rd ∉ scratch →
    ScrAddrOk M scratch g.scrAddrReg? sa s →
    (∀ r, base? = some r → GprHolds (M.getGpr s r) (.bits 64) vb) →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    let res : BitVec 64 :=
      (if base?.isSome then vb else 0#64) + (vi.setWidth 64 <<< shift) + disp.toBitVec
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits 64) res ∧ M.mem s' = M.mem s ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post
abbrev GprE.shiftAluScrReg : Prop :=
  ∀ {sr h k w code ra rb sh n rd c clob va vb s post},
    g.scrAddrReg? = some sr → g.shiftAlu w code ra rb sh n rd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => code.wp (va, sh.eval vb n, ()) (fun (res, ()) =>
        GprHolds (M.getGpr s' rd) (.bits w) res ∧
        (w = 32 → g.zeroUpper32ShiftAlu = true → M.getGpr s' rd = res.setWidth 64)) ∧
        M.mem s' = M.mem s ∧ M.getGpr s' sr = M.getGpr s sr) post
abbrev GprE.opAddrScrAluZero : Prop :=
  ∀ {fn h k scr sa sig w} {code : OpCode sig [.bits w]}
    {pas : Tup (PArg R V C) sig} {pd : PDst R V C (.bits w)}
    {eqNe vh c clob scrOut saOut vs P s post},
    g.opAddrScr? = some fn → g.aluZeroOut? w code pd = some eqNe → clob ≠ FlagMask.none →
    fn scr sa code pas (pd, ()) vh = some (c, clob, scrOut, saOut) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ M.PDstHolds s' (.bits w) pd rv ∧
          (∀ rd, w = 32 → pd = .gpr rd → g.zeroUpper32Op code pas (.gpr rd, ()) = true →
            M.getGpr s' rd = rv.setWidth 64) ∧ FlagCmpOk M g s' rv 0#w eqNe) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr pd.gprs saOut) s') post
abbrev GprE.cmpMemAddrScr : Prop :=
  ∀ {fn h k scr sa co w a pb pd c clob scrOut saOut va vb s post},
    g.cmpMemAddrScr? = some fn → fn scr sa co w a pb pd = some (c, clob, scrOut, saOut) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (GprCmpMemAddrPost M g scratch co pd va vb scrOut saOut s) post
abbrev GprE.cmpMemZextIdxAddrScr : Prop :=
  ∀ {fn h k scr sa co w rb ri sc disp pb pd c clob scrOut saOut va vb vi vb_arg s post},
    g.cmpMemZextIdxAddrScr? = some fn →
    fn scr sa co w rb ri sc disp pb pd = some (c, clob, scrOut, saOut) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (GprCmpMemAddrPost M g scratch co pd va vb_arg scrOut saOut s) post
abbrev GprE.loadSextAddrScr : Prop :=
  ∀ {fn h k scr sa m n rd a c clob scrOut saOut v s post},
    g.loadSextAddrScr? = some fn → fn scr sa m n rd a = some (c, clob, scrOut, saOut) →
    rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    loadVal (M.mem s) (.bits m) (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.signExtend 64 ∧ M.mem s' = M.mem s ∧
        ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post
abbrev GprE.loadSextZextIdxAddrScr : Prop :=
  ∀ {fn h k scr sa m n rd base idx sc disp c clob scrOut saOut v vb vi s post},
    g.loadSextZextIdxAddrScr? = some fn →
    fn scr sa m n rd base idx sc disp = some (c, clob, scrOut, saOut) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) (.bits m) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.signExtend 64 ∧ M.mem s' = M.mem s ∧
        ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post
abbrev GprE.mulAdd : Prop :=
  ∀ {fn h k w isSub rn rm ra rd c clob vn vm va s post},
    g.mulAdd? = some fn → fn w isSub rn rm ra rd = some (c, clob) →
    rn ∉ scratch → rm ∉ scratch → ra ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s rn) (.bits w) vn → GprHolds (M.getGpr s rm) (.bits w) vm →
    GprHolds (M.getGpr s ra) (.bits w) va →
    let res : BitVec w := if isSub then va - vn * vm else va + vn * vm
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits w) res ∧
        (w = 32 → g.zeroUpper32MulAdd = true → M.getGpr s' rd = res.setWidth 64) ∧
        M.mem s' = M.mem s) post
abbrev GprE.testMemZextIdx : Prop :=
  ∀ {fn h k w neg rb ri sc disp pb pd c clob va vb vi vb_arg s post},
    g.testMemZextIdx? = some fn → fn w neg rb ri sc disp pb pd = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#w) ∧
        M.mem s' = M.mem s) post
abbrev GprE.testMemZextIdxBoolFlag : Prop :=
  g.hasTestFlags = true →
  ∀ {fn h k w neg rb ri sc disp pb pd c clob va vb vi vb_arg cc s post},
    g.testMemZextIdx? = some fn → clob ≠ FlagMask.none →
    g.condOfCmp? (if neg then .ne else .eq) = some cc →
    fn w neg rb ri sc disp pb pd = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#w
        M.PDstHolds s' .bool pd res ∧ M.evalCond s' cc = res ∧ M.mem s' = M.mem s) post
abbrev GprE.testMemZextIdxZext : Prop :=
  g.zeroExtBoolCmp = true →
  ∀ {fn h k w neg rb ri sc disp pb rd c clob va vb vi vb_arg s post},
    g.testMemZextIdx? = some fn → fn w neg rb ri sc disp pb (.gpr rd) = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#w) ∧
        M.mem s' = M.mem s) post
abbrev GprE.testOpScr : Prop :=
  ∀ {fn h k scr w neg pa pb pd c clob scrOut va vb s post},
    g.testOpScr? = some fn → fn scr w neg pa pb pd = some (c, clob, scrOut) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s → M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (GprTestScrPost M g scratch neg pd clob va vb scrOut s) post
abbrev GprE.testMemScr : Prop :=
  ∀ {fn h k scr w neg a pb pd c clob scrOut va vb s post},
    g.testMemScr? = some fn → fn scr w neg a pb pd = some (c, clob, scrOut) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s → loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (GprTestScrPost M g scratch neg pd clob va vb scrOut s) post

end GprExtSpecs

/-- Extended `GprTarget` soundness specifications for `OPT-3b` (`ScrAddr`) and `OPT-13`
(`cmpMemZextIdx`, narrow `sub` widening). -/
structure GprTargetExt {R V C D : Type} [DecidableEq R] (M : Machine R V C D)
    (g : GprIsa R V C D) (scratch : List R) : Prop where
  cmpMemZextIdx_spec : GprE.cmpMemZextIdx M g scratch := by intro _; intros; contradiction
  cmpMemZextIdx_flags_spec : GprE.cmpMemZextIdxFlags M g scratch :=
    by intro _; intros; contradiction
  cmpMemZextIdx_zext : GprE.cmpMemZextIdxZext M g scratch := by intro _; intros; contradiction
  widenZextCmp_aluMem_none : g.widenZextCmp = true →
    ∀ w code memRhs a pb rd, (w = 8 ∨ w = 16) → g.aluMem w code memRhs a pb rd = none :=
    by intro _; intros; contradiction
  op_sub_zext32 : GprE.opSubZext32 M g scratch := by intro _; intros; contradiction
  opScr_sub_zext32 : GprE.opScrSubZext32 M g scratch := by intro _; intros; contradiction
  opAddrScr_sub_zext32 : GprE.opAddrScrSubZext32 M g scratch := by intro _; intros; contradiction
  storeAddrScr_spec : GprE.storeAddrScr M g scratch := by intro _; intros; contradiction
  storeZextIdxAddrScr_spec : GprE.storeZextIdxAddrScr M g scratch :=
    by intro _; intros; contradiction
  loadAddrScr_spec : GprE.loadAddrScr M g scratch := by intro _; intros; contradiction
  loadZextIdxAddrScr_spec : GprE.loadZextIdxAddrScr M g scratch := by intro _; intros; contradiction
  opAddrScr_spec : GprE.opAddrScr M g scratch := by intro _; intros; contradiction
  leaArithScr_spec : GprE.leaArithScr M g scratch := by intro _; intros; contradiction
  leaArithZextScr_spec : GprE.leaArithZextScr M g scratch := by intro _; intros; contradiction
  shiftAlu_scrReg_spec : GprE.shiftAluScrReg M g scratch := by intro _; intros; contradiction
  opAddrScr_aluZero_spec : GprE.opAddrScrAluZero M g scratch := by intro _; intros; contradiction
  cmpMemAddrScr_spec : GprE.cmpMemAddrScr M g scratch := by intro _; intros; contradiction
  cmpMemZextIdxAddrScr_spec : GprE.cmpMemZextIdxAddrScr M g scratch :=
    by intro _; intros; contradiction
  loadSextAddrScr_spec : GprE.loadSextAddrScr M g scratch := by intro _; intros; contradiction
  loadSextZextIdxAddrScr_spec : GprE.loadSextZextIdxAddrScr M g scratch :=
    by intro _; intros; contradiction
  mulAdd_spec : GprE.mulAdd M g scratch := by intro _; intros; contradiction
  testMemZextIdx_spec : GprE.testMemZextIdx M g scratch := by intro _; intros; contradiction
  testMemZextIdx_boolFlag_spec : GprE.testMemZextIdxBoolFlag M g scratch :=
    by intro _; intros; contradiction
  testMemZextIdx_zext : GprE.testMemZextIdxZext M g scratch := by intro _; intros; contradiction
  testOpScr_spec : GprE.testOpScr M g scratch := by intro _; intros; contradiction
  testMemScr_spec : GprE.testMemScr M g scratch := by intro _; intros; contradiction

structure Target extends Isa where
  mach : Machine Reg VReg Cond Directive
  gprSpec : GprTarget mach gpr frame.scratch
  frameSpec : FrameTarget mach frame gpr.condReads
  vecSpec : VecTarget mach vec gpr.condReads frame.sp frame.scratch frameSpec.spOk
  gprSpecExt : GprTargetExt mach gpr frame.scratch

namespace Target
variable (T : Target)
@[expose] def LabelsUnique (h : T.mach.Host) : Prop :=
  ∀ (i j : Nat) l,
    (T.mach.prog h)[i]? = some (T.frame.label l) →
    (T.mach.prog h)[j]? = some (T.frame.label l) → i = j
@[expose] def Defined (h : T.mach.Host) (l : Sym) : Prop :=
  ∃ k : Nat, (T.mach.prog h)[k]? = some (T.frame.label l)
@[expose] def ArgsIn {as : List Ty} (args : Tup Val as) (s : T.mach.MData) : Prop :=
  ∃ locs, T.toIsa.assignArgs as = some locs ∧ TRel (T.mach.AbiHolds s) locs args
@[expose] def RetsIn {bs : List Ty} (rets : Tup Val bs) (s : T.mach.MData) : Prop :=
  ∃ locs, T.toIsa.assignRets bs = some locs ∧ TRel (T.mach.AbiHolds s) locs rets
@[expose] def Entry (sp : BitVec 64) (ra : T.mach.Addr) (n : Nat) : Mem 64 → Prop :=
  region (sp - BitVec.ofNat 64 n) n ⋆ T.frameSpec.RetAddr sp ra
@[expose] def Exit (sp : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  region (sp - BitVec.ofNat 64 n) (n + T.frame.raBytes)
@[expose] def Restored (s s' : T.mach.MData) : Prop :=
  (∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s' r = T.mach.getGpr s r) ∧
    T.mach.getGpr s' T.frame.sp = T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes

/-- Per-call machine-level step body parameterized by arbitrary entry PC `addr` and fixed frame
predicate `Fframe` (`R` for `FnSpec`, `Eq ro.mem ⋆ R` for `FnSpecRo`). -/
@[expose, reducible] def FnSpecAtStep (h : T.mach.Host) (addr : T.mach.Addr)
    {as bs : List Ty} (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost)
    (n nX : Nat) (s : T.mach.MData) (ra : T.mach.Addr) (Fframe : Mem 64 → Prop) : Prop :=
  T.ArgsIn args s → T.frameSpec.raReg s ra → T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
  (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆ Fframe) →
  Eventually (T.mach.step h)
    (fun st =>
      (T.mach.pc st = ra ∧
        ∃ (rets : Tup Val bs) (m' : Mem 64),
          Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧ T.Restored s (T.mach.data st) ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ Fframe)) ∨
      (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
        X sym' cs xs m' ∧ T.Defined h sym' ∧ T.mach.pc st = T.mach.labelAddr h sym' ∧
        T.ArgsIn xs (T.mach.data st) ∧
        T.frameSpec.spEntry (T.mach.getGpr (T.mach.data st) T.frame.sp) ∧
        ∃ (ra' : T.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
          nX ≤ n' ∧ n' + T.frame.raBytes ≤ 2 ^ 64 ∧ T.frameSpec.raReg (T.mach.data st) ra' ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n' ⋆ F ⋆ Fframe)))
    (T.mach.mkState s addr)

/-- Unified machine-level function contract over arbitrary entry PC `addr` and optional SLRO
frame `ro?`; specializes by `Iff.rfl` to both `FnSpec` (`none`) and `FnSpecRo` (`some ro`). -/
@[expose] def FnSpecGen (h : T.mach.Host) (ro? : Option RoState) (addr : T.mach.Addr)
    {as bs : List Ty} (spec : Spec as bs) (n nX : Nat) : Prop :=
  Option.casesOn ro?
    (∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
        T.FnSpecAtStep h addr args m Q X n nX s ra R)
    (fun ro =>
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
        T.FnSpecAtStep h addr args m Q X n nX s ra (Eq ro.mem ⋆ R))

@[expose, reducible] def FnSpec (h : T.mach.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) : Prop :=
  T.FnSpecGen h none (T.mach.labelAddr h sym) spec n nX

/-- Behavioral contract for emitted `.text` trampoline tables (`Ruling Q1`): for every
`tbl ∈ tables` and entry `tbl.targets[i]? = some f`, jumping to `labelAddr h tbl.name +
tableStride * i` steps cleanly to `labelAddr h f` preserving memory and all non-scratch
registers/flags. Vacuously `True` when `tables = []`. -/
@[expose] def TablesOk (h : T.mach.Host) (tables : List CallTable) : Prop :=
  ∀ tbl ∈ tables, ∀ (i : Nat) (f : Sym), tbl.targets[i]? = some f →
    let slotAddr := T.mach.ofBits
      (T.mach.addrBits (T.mach.labelAddr h tbl.name) +
        BitVec.ofNat 64 (T.frame.tableStride * i))
    ∀ s, Eventually (T.mach.step h)
      (fun st => T.mach.pc st = T.mach.labelAddr h f ∧
        T.mach.Frame T.gpr.condReads s (T.mach.data st) T.frame.scratch [] FlagMask.none ∧
        T.mach.mem (T.mach.data st) = T.mach.mem s)
      (T.mach.mkState s slotAddr)
theorem TablesOk_nil (h : T.mach.Host) : T.TablesOk h [] :=
  fun _ hmem => nomatch hmem

/-- Host-level `.rodata` symbol address agreement: every symbol mapped by `ro.addr`
resolves to the same 64-bit address as `T.mach.labelAddr h sym`. -/
@[expose] def RoAddrOk (h : T.mach.Host) (ro : RoState) : Prop :=
  ∀ sym p, ro.addr sym = some p → T.mach.addrBits (T.mach.labelAddr h sym) = p
theorem RoAddrOk_empty (h : T.mach.Host) : T.RoAddrOk h RoState.empty :=
  fun _ _ hp => by cases hp

/-- Host-level Harvard code-address agreement (`ro.codeAddr sym = some p`). -/
@[expose] def CodeAddrOk (h : T.mach.Host) (ro : RoState) : Prop :=
  ∀ sym p, ro.codeAddr sym = some p → T.mach.addrBits (T.mach.labelAddr h sym) = p
/-- Host-level open-world indirect-call contract table over raw 64-bit code pointers `p`. -/
@[expose] def CodeSpecOk (h : T.mach.Host) (ro : RoState) (Ψ : CodeSpecEnv)
    (indBound nX : Nat) : Prop :=
  ∀ (p : BitVec 64) (as bs : List Ty),
    T.FnSpecGen h (some ro) (T.mach.ofBits p) (Ψ p as bs) indBound nX
/-- SLRO sibling of `Target.FnSpec` fixing immutable `Eq ro.mem` in the caller frame `R`. -/
@[expose, reducible] def FnSpecRo (h : T.mach.Host) (ro : RoState) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) : Prop :=
  T.FnSpecGen h (some ro) (T.mach.labelAddr h sym) spec n nX
theorem FnSpecRo.of_fnSpec {h : T.mach.Host} {ro : RoState} {sym : Sym} {as bs : List Ty}
    {spec : Spec as bs} {n nX : Nat} (hf : T.FnSpec h sym spec n nX) :
    T.FnSpecRo h ro sym spec n nX :=
  fun args m Q X hspec s ra R hargs hra hsp hmem =>
    hf args m Q X hspec s ra (Eq ro.mem ⋆ R) hargs hra hsp hmem
end Target
theorem core_bitcount_and_fp_gates (n : Nat) (f : Fmt)
    (u1 : Tup (Arg (fun _ => Unit)) [.bits n])
    (uf : Tup (Arg (fun _ => Unit)) [.float f, .float f]) :
    defaultSupportsScalarOp [8, 16, 32, 64] false false false (.clz n) u1 = false ∧
    defaultSupportsScalarOp [8, 16, 32, 64] false false false (.ctz n) u1 = false ∧
    defaultSupportsScalarOp [8, 16, 32, 64] false false false (.popcnt n) u1 = false ∧
    defaultSupportsScalarOp [32, 64] true false false (.clz 64) (.var (), ()) = true ∧
    defaultSupportsScalarOp [32, 64] true false false (.popcnt n) u1 = false ∧
    defaultSupportsScalarOp [8, 16, 32, 64] false false false (.fadd (.float f)) uf = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
end LeanQbe.T
end
