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
  deriving DecidableEq, Inhabited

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
deriving instance DecidableEq for Move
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

theorem tupArgGprs_cons {R V C : Type} {t : Ty} {ts : List Ty}
    (xs : Tup (PArg R V C) (t :: ts)) :
    tupArgGprs (ts := t :: ts) xs = xs.1.gprs ++ tupArgGprs xs.2 := rfl

theorem tupArgVecs_nil {R V C : Type} (xs : Tup (PArg R V C) []) :
    tupArgVecs (R := R) (V := V) (C := C) (ts := []) xs = [] := rfl

theorem tupArgVecs_cons {R V C : Type} {t : Ty} {ts : List Ty}
    (xs : Tup (PArg R V C) (t :: ts)) :
    tupArgVecs (ts := t :: ts) xs = xs.1.vecs ++ tupArgVecs xs.2 := rfl

theorem tupDstGprs_nil {R V C : Type} (xs : Tup (PDst R V C) []) :
    tupDstGprs (R := R) (V := V) (C := C) (ts := []) xs = [] := rfl

theorem tupDstGprs_cons {R V C : Type} {t : Ty} {ts : List Ty}
    (xs : Tup (PDst R V C) (t :: ts)) :
    tupDstGprs (ts := t :: ts) xs = xs.1.gprs ++ tupDstGprs xs.2 := rfl

theorem tupDstVecs_nil {R V C : Type} (xs : Tup (PDst R V C) []) :
    tupDstVecs (R := R) (V := V) (C := C) (ts := []) xs = [] := rfl

theorem tupDstVecs_cons {R V C : Type} {t : Ty} {ts : List Ty}
    (xs : Tup (PDst R V C) (t :: ts)) :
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
  op : {sig rs : List Ty} → OpCode sig rs → Tup (PArg Reg VReg Cond) sig →
    Tup (PDst Reg VReg Cond) rs → VariantHint → Option (List Directive × FlagMask)
  load : Ty → Reg → AddrArg Reg → Option (List Directive × FlagMask)
  store : (t : Ty) → PArg Reg VReg Cond t → AddrArg Reg → Option (List Directive × FlagMask)
  supportsScalarOp : {sig rs : List Ty} → (c : OpCode sig rs) →
    Tup (Arg (fun _ => Unit)) sig → Bool
  /-- Comparison condition codes `Spill` may keep a `cmp` result in (untrusted hint input). -/
  cmpFlags : List Cond := []
  /-- `true` when `load (.bits 32)` zeroes bits `32..63` of `rd`. -/
  zeroUpper32Load : Bool := false
  /-- `true` when every scalar `load t` leaves `rd` in canonical zero-extended (ABI) form. -/
  zeroExtLoad : Bool := false
  /-- `true` when `op` writes `[.bits 32]` to `.gpr rd` with bits `32..63` zeroed. -/
  zeroUpper32Op : {sig rs : List Ty} → OpCode sig rs → Tup (PArg Reg VReg Cond) sig →
    Tup (PDst Reg VReg Cond) rs → Bool := fun _ _ _ => false
  /-- `true` when `.zext 32 64` into `.gpr rd` may be elided when the input is upper-32 zero. -/
  elideZext32 : Bool := false
  /-- Fused `(va &&& vb) ==/!= 0` bit-test lowering (`neg = false` -> `== 0`, `true` -> `!= 0`). -/
  testOp : (w : Nat) → (neg : Bool) → PArg Reg VReg Cond (.bits w) →
    PArg Reg VReg Cond (.bits w) → PDst Reg VReg Cond .bool →
    Option (List Directive × FlagMask) := fun _ _ _ _ _ => none
  /-- Fused memory-operand compare `co.evalBits (load (.bits w) addr) vb`. -/
  cmpMem : (co : CmpOp) → (w : Nat) → AddrArg Reg → PArg Reg VReg Cond (.bits w) →
    PDst Reg VReg Cond .bool → Option (List Directive × FlagMask) := fun _ _ _ _ _ => none
  /-- Fused memory-operand bit-test `(load (.bits w) addr &&& vb) ==/!= 0`. -/
  testMem : (w : Nat) → (neg : Bool) → AddrArg Reg → PArg Reg VReg Cond (.bits w) →
    PDst Reg VReg Cond .bool → Option (List Directive × FlagMask) := fun _ _ _ _ _ => none
  /-- Fused sign-extending load `rd := (load (.bits m) addr).signExtend 64` for `sext m n`. -/
  loadSext : (m n : Nat) → Reg → AddrArg Reg → Option (List Directive × FlagMask) :=
    fun _ _ _ _ => none
  /-- Fused compare-against-zero branch: jump to `l` iff `co.evalBits val 0#w`. -/
  cmpZeroJcc : (co : CmpOp) → (w : Nat) → Reg → Sym → Option (List Directive × FlagMask) :=
    fun _ _ _ _ => none
  /-- Fused `(val &&& mask) ==/!= 0` branch (`neg = true` jumps on `!= 0`). -/
  testJcc : (neg : Bool) → (w : Nat) → Reg → BitVec w → Sym →
    Option (List Directive × FlagMask) := fun _ _ _ _ _ => none
  /-- Lower binary scalar op with one memory operand (`memRhs`: memory is RHS vs LHS). -/
  aluMem : (w : Nat) → OpCode [.bits w, .bits w] [.bits w] → (memRhs : Bool) →
    AddrArg Reg → PArg Reg VReg Cond (.bits w) → Reg → Option (List Directive × FlagMask) :=
    fun _ _ _ _ _ _ => none
  /-- `true` when `aluMem` at `w = 32` zeroes bits `32..63` of `rd`. -/
  zeroUpper32AluMem : Bool := false
  /-- Branch to `sym` when low byte of `[addr]` is non-zero (or zero if `inv = true`). -/
  jnzMem : AddrArg Reg → (inv : Bool) → Sym → Option (List Directive × FlagMask) :=
    fun _ _ _ => none
  /-- Fused memory read-modify-write `[addr] := op [addr] pb`. -/
  rmwMem : (w : Nat) → OpCode [.bits w, .bits w] [.bits w] → AddrArg Reg →
    PArg Reg VReg Cond (.bits w) → Option (List Directive × FlagMask) :=
    fun _ _ _ _ => none
  /-- Fused 3-op address-arithmetic lowering: `rd := (base? + (idx <<< sc.shift) + disp)`. -/
  leaArith : (w : Nat) → Option Reg → Reg → AddrScale → Int64 → Reg →
    Option (List Directive × FlagMask) := fun _ _ _ _ _ _ => none
  /-- `true` when `leaArith` at `w = 32` zeroes bits `32..63` of `rd`. -/
  zeroUpper32LeaArith : Bool := false
  /-- Optional polarity-aware GPR branch: jumps to `sym` iff `(if inv then !b else b) = true`. -/
  jnzGprInv? : Option (Reg → Bool → Sym → List Directive × FlagMask) := none
  /-- Condition code corresponding to `CmpOp` after subtracting `lhs - rhs`. -/
  condOfCmp? : CmpOp → Option Cond := fun _ => none
  /-- Condition code carrying the `.bool` GPR result when simultaneously computed in flags. -/
  boolFlagOut? : {sig : List Ty} → OpCode sig [.bool] → Tup (PArg Reg VReg Cond) sig →
    PDst Reg VReg Cond .bool → Option Cond := fun _ _ _ => none
  /-- For `.cmp co (.bits w) .bool _`,
    returns `some true` (`sub va vb`) or `some false` (`sub vb va`)
  when flags hold `FlagCmpOk`. -/
  cmpFlagsOut? : (co : CmpOp) → (w : Nat) → PArg Reg VReg Cond (.bits w) →
    PArg Reg VReg Cond (.bits w) → PDst Reg VReg Cond .bool → Option Bool :=
    fun _ _ _ _ _ => none
  /-- For `[.bits w]` ops into `.gpr` leaving flags compared against `0#w` when `clob ≠ .none`,
  returns `some eqNeOnly`. -/
  aluZeroOut? : {sig : List Ty} → (w : Nat) → OpCode sig [.bits w] →
    PDst Reg VReg Cond (.bits w) → Option Bool := fun _ _ _ => none
  /-- `true` when flag-writing `testOp`/`testMem` leave `condOfCmp? (if neg then .ne else .eq)`
  equal to the boolean result. -/
  hasTestFlags : Bool := false
  /-- Returns `some lhsFirst` when `cmpMem` leaves `FlagCmpOk` in `(lhs, rhs)` order. -/
  cmpMemFlagsOut? : CmpOp → PDst Reg VReg Cond .bool → Option Bool := fun _ _ => none
  /-- Fused `zext 32 64` scaled-index load
  `rd := load t (base + ((zext 32 64 idx) <<< sc) + disp)`. -/
  loadZextIdx : Ty → Reg → Reg → Reg → AddrScale → Int64 →
    Option (List Directive × FlagMask) := fun _ _ _ _ _ _ => none
  /-- Fused `sext m n (load (.bits m) (base + ((zext 32 64 idx) <<< sc) + disp))`. -/
  loadSextZextIdx : (m n : Nat) → Reg → Reg → Reg → AddrScale → Int64 →
    Option (List Directive × FlagMask) := fun _ _ _ _ _ _ _ => none
  /-- Fused `zext 32 64` scaled-index memory-operand compare (`ldrsb`/`ldrsh`/`ldrb` + `cmp`). -/
  cmpMemZextIdx : (co : CmpOp) → (w : Nat) → Reg → Reg → AddrScale → Int64 →
    PArg Reg VReg Cond (.bits w) → PDst Reg VReg Cond .bool →
    Option (List Directive × FlagMask) := fun _ _ _ _ _ _ _ _ => none
  /-- Fused `zext 32 64` scaled-index store
  `store t pa (base + ((zext 32 64 idx) <<< sc) + disp)`. -/
  storeZextIdx : (t : Ty) → PArg Reg VReg Cond t → Reg → Reg → AddrScale → Int64 →
    Option (List Directive × FlagMask) := fun _ _ _ _ _ _ => none
  /-- Fused 64-bit `rd := (base? + ((zext 32 64 idx) <<< shift) + disp)`. -/
  leaArithZext : Option Reg → Reg → Nat → Int64 → Reg →
    Option (List Directive × FlagMask) := fun _ _ _ _ _ => none
  /-- Optional flag-clobbering immediate materializer used when status flags are dead
  (e.g. 2-byte `xorl %ed, %ed` for `0#64`, returning `(code, clobMask)`). -/
  moviDeadFlags? : Option (Reg → BitVec 64 → List Directive × FlagMask) := none
  /-- `true` when `x + c` over a scaled `addrSum` `x` should stay linked to `x` (`addImm64 x c`)
  so one materialized base serves several `[x, #c]` accesses (in-block address CSE). -/
  addrCse : Bool := false
  /-- `true` when unsigned/equality compares of narrow canonical `.gprZ` operands may be lowered
  at a wider width (no zero-extension), e.g. `CBZ w_x` instead of `UXTB` + `CBZ`. -/
  widenZextCmp : Bool := false
  /-- Fused shifted-register ALU op `rd := code ra (sh.eval rb k)` (`code ∈ add/sub/and/or/xor`). -/
  shiftAlu : (w : Nat) → OpCode [.bits w, .bits w] [.bits w] → Reg → Reg → AluShift → Nat →
    Reg → Option (List Directive × FlagMask) := fun _ _ _ _ _ _ _ => none
  /-- `true` when `shiftAlu` at `w = 32` zeroes bits `32..63` of `rd`. -/
  zeroUpper32ShiftAlu : Bool := false
  /-- `true` when single-use `lshr`/`ashr` feeding a `shiftAlu` consumer may be deferred. -/
  deferShiftAlu : Bool := false
  /-- Fused shifted-register comparison `lhs <o> rhs` (`lhsShift` picks which side is shifted). -/
  shiftCmp : (o : CmpOp) → (w : Nat) → Reg → Reg → AluShift → Nat → Bool →
    PDst Reg VReg Cond .bool → Option (List Directive × FlagMask) :=
    fun _ _ _ _ _ _ _ _ => none
  /-- Operand-order flag-reuse oracle (`some (!lhsShift)`) for `shiftCmp`. -/
  shiftCmpFlagsOut? : CmpOp → Nat → Bool → PDst Reg VReg Cond .bool → Option Bool :=
    fun _ _ _ _ => none
  /-- `true` when `op` writes a single `.gpr rd` output in canonical `AbiGprHolds` form. -/
  zeroExtOp : {sig rs : List Ty} → OpCode sig rs → Tup (PArg Reg VReg Cond) sig →
    Tup (PDst Reg VReg Cond) rs → Bool := fun _ _ _ => false
  /-- `true` when `testOp`/`cmpMem`/`testMem`/`shiftCmp` write `.gpr rd` in canonical
    `AbiGprHolds` form. -/
  zeroExtBoolCmp : Bool := false
  /-- `true` when `setcc` writes `rd` in canonical `AbiGprHolds` form. -/
  zeroExtSetcc : Bool := false
  /-- Prefer a live GPR over an immediate for `op`'s `n`-bit immediate operand (`c64`). -/
  preferRegImm? : Option ({sig rs : List Ty} → OpCode sig rs → Nat → BitVec 64 → Bool) := none
  /-- Prefer a live GPR over an immediate for `store` of an `n`-bit immediate operand (`c64`). -/
  preferStoreRegImm : Nat → BitVec 64 → Bool := fun _ _ => false
  /-- High-half-only lowering for `umulw`/`smulw` when low output is dead. -/
  mulHi? : Option ((isSigned : Bool) → (n : Nat) → PArg Reg VReg Cond (.bits n) →
    PArg Reg VReg Cond (.bits n) → Reg → Option (List Directive × FlagMask)) := none
  /-- Scratch-constant-tracking store lowering. -/
  storeScr? : Option (List (Reg × BitVec 64) → (t : Ty) → PArg Reg VReg Cond t → AddrArg Reg →
    Option (List Directive × FlagMask × List (Reg × BitVec 64))) := none
  /-- Scratch-constant-tracking zero-extended indexed store lowering. -/
  storeZextIdxScr? : Option (List (Reg × BitVec 64) → (t : Ty) → PArg Reg VReg Cond t →
    Reg → Reg → AddrScale → Int64 → Option (List Directive × FlagMask × List (Reg × BitVec 64))) :=
    none
  /-- Scratch-constant-tracking load lowering. -/
  loadScr? : Option (List (Reg × BitVec 64) → Ty → Reg → AddrArg Reg →
    Option (List Directive × FlagMask × List (Reg × BitVec 64))) := none
  /-- Scratch-constant-tracking zero-extended indexed load lowering. -/
  loadZextIdxScr? : Option (List (Reg × BitVec 64) → Ty → Reg → Reg → Reg → AddrScale → Int64 →
    Option (List Directive × FlagMask × List (Reg × BitVec 64))) := none
  /-- Scratch-constant-tracking scalar `op` lowering. -/
  opScr? : Option (List (Reg × BitVec 64) → {sig rs : List Ty} → OpCode sig rs →
    Tup (PArg Reg VReg Cond) sig → Tup (PDst Reg VReg Cond) rs → VariantHint →
    Option (List Directive × FlagMask × List (Reg × BitVec 64))) := none
  /-- Optional conditional-compare lowering for short-circuit `CCMP`/`CCMN` flag chains:
  given `prevCond` (already in flags), `isOr`, `co`, `n`, `pa`, `pb`, returns
  `some (dstCond, code, clob)` setting flags so `dstCond` holds iff
  `(if isOr then prevCond || co.evalBits va vb else prevCond && co.evalBits va vb)`. -/
  ccmp? : Option (Cond → Bool → CmpOp → (n : Nat) →
    PArg Reg VReg Cond (.bits n) → PArg Reg VReg Cond (.bits n) →
    Option (Cond × List Directive × FlagMask)) := none
  /-- Optional conditional-negate lowering for `select pc x (-x)` / `select pc (-x) x` (`CSNEG`):
  given width `n`, condition arg `pc`, source GPR `rx`, `negFirst` (`true` = `if pc then -rx
  else rx`, `false` = `if pc then rx else -rx`), and destination `rd`, returns `(code, clob)`. -/
  selectNeg? : Option ((n : Nat) → PArg Reg VReg Cond .bool → Reg → Bool → Reg →
    Option (List Directive × FlagMask)) := none
  /-- `true` when `selectNeg?` at `n = 32` zeroes bits `32..63` of `rd`. -/
  zeroUpper32SelectNeg : Bool := false
  /-- Optional fused multiply-add / multiply-subtract lowering (`rd := ra ± rn * rm`) for
  `w ∈ {32, 64}` (`isSub = false` -> `MADD`, `isSub = true` -> `MSUB`). -/
  mulAdd? : Option ((w : Nat) → (isSub : Bool) → Reg → Reg → Reg → Reg →
    Option (List Directive × FlagMask)) := none
  /-- `true` when `mulAdd?` at `w = 32` zeroes bits `32..63` of `rd`. -/
  zeroUpper32MulAdd : Bool := false
  /-- Scratch-constant + scratch-address tracking store lowering (`OPT-3b`). -/
  storeAddrScr? : Option (List (Reg × BitVec 64) → Option (ScrAddr Reg) → (t : Ty) →
    PArg Reg VReg Cond t → AddrArg Reg →
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) := none
  /-- Scratch-constant + scratch-address tracking zext-indexed store lowering. -/
  storeZextIdxAddrScr? : Option (List (Reg × BitVec 64) → Option (ScrAddr Reg) → (t : Ty) →
    PArg Reg VReg Cond t → Reg → Reg → AddrScale → Int64 →
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) := none
  /-- Scratch-constant + scratch-address tracking load lowering. -/
  loadAddrScr? : Option (List (Reg × BitVec 64) → Option (ScrAddr Reg) → Ty → Reg → AddrArg Reg →
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) := none
  /-- Scratch-constant + scratch-address tracking zext-indexed load lowering. -/
  loadZextIdxAddrScr? : Option (List (Reg × BitVec 64) → Option (ScrAddr Reg) → Ty → Reg →
    Reg → Reg → AddrScale → Int64 →
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) := none
  /-- Scratch-constant + scratch-address tracking scalar `op` lowering. -/
  opAddrScr? : Option (List (Reg × BitVec 64) → Option (ScrAddr Reg) → {sig rs : List Ty} →
    OpCode sig rs → Tup (PArg Reg VReg Cond) sig → Tup (PDst Reg VReg Cond) rs → VariantHint →
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) := none
  /-- Scratch-address tracking `leaArith` lowering. -/
  leaArithScr? : Option (Option (ScrAddr Reg) → (w : Nat) → Option Reg → Reg → AddrScale →
    Int64 → Reg → Option (List Directive × FlagMask × Option (ScrAddr Reg))) := none
  /-- Scratch-address tracking `leaArithZext` lowering. -/
  leaArithZextScr? : Option (Option (ScrAddr Reg) → Option Reg → Reg → Nat → Int64 → Reg →
    Option (List Directive × FlagMask × Option (ScrAddr Reg))) := none
  /-- Scratch register holding the cached `ScrAddr` expression (e.g. `.X16` on Arm64). -/
  scrAddrReg? : Option Reg := none
  /-- Scratch-constant + scratch-address tracking `cmpMem` lowering. -/
  cmpMemAddrScr? : Option (List (Reg × BitVec 64) → Option (ScrAddr Reg) → CmpOp →
    (w : Nat) → AddrArg Reg → PArg Reg VReg Cond (.bits w) → PDst Reg VReg Cond .bool →
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) := none
  /-- Scratch-constant + scratch-address tracking `cmpMemZextIdx` lowering. -/
  cmpMemZextIdxAddrScr? : Option (List (Reg × BitVec 64) → Option (ScrAddr Reg) → CmpOp →
    (w : Nat) → Reg → Reg → AddrScale → Int64 → PArg Reg VReg Cond (.bits w) →
    PDst Reg VReg Cond .bool →
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) := none
  /-- Scratch-constant + scratch-address tracking `loadSext` lowering. -/
  loadSextAddrScr? : Option (List (Reg × BitVec 64) → Option (ScrAddr Reg) →
    (m n : Nat) → Reg → AddrArg Reg →
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) := none
  /-- Scratch-constant + scratch-address tracking `loadSextZextIdx` lowering. -/
  loadSextZextIdxAddrScr? : Option (List (Reg × BitVec 64) → Option (ScrAddr Reg) →
    (m n : Nat) → Reg → Reg → Reg → AddrScale → Int64 →
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) := none
  /-- Optional fused `zext 32 64` scaled-index memory bit-test
  `(load (.bits w) a &&& pb) ==/!= 0`. -/
  testMemZextIdx? : Option ((w : Nat) → (neg : Bool) → Reg → Reg → AddrScale → Int64 →
    PArg Reg VReg Cond (.bits w) → PDst Reg VReg Cond .bool →
    Option (List Directive × FlagMask)) := none
  /-- Optional zero-extended-operand scalar `op` lowering (`E1`):
  `isZ r = true` indicates register `r` is guaranteed to satisfy `AbiGprHolds`. -/
  opZ? : Option ((Reg → Bool) → {sig rs : List Ty} → OpCode sig rs →
    Tup (PArg Reg VReg Cond) sig → Tup (PDst Reg VReg Cond) rs → VariantHint →
    Option (List Directive × FlagMask)) := none
  /-- Scratch-constant-tracking fused `(va &&& vb) ==/!= 0` bit-test lowering. -/
  testOpScr? : Option (List (Reg × BitVec 64) → (w : Nat) → (neg : Bool) →
    PArg Reg VReg Cond (.bits w) → PArg Reg VReg Cond (.bits w) → PDst Reg VReg Cond .bool →
    Option (List Directive × FlagMask × List (Reg × BitVec 64))) := none
  /-- Scratch-constant-tracking fused `(load (.bits w) addr &&& vb) ==/!= 0` bit-test lowering. -/
  testMemScr? : Option (List (Reg × BitVec 64) → (w : Nat) → (neg : Bool) → AddrArg Reg →
    PArg Reg VReg Cond (.bits w) → PDst Reg VReg Cond .bool →
    Option (List Directive × FlagMask × List (Reg × BitVec 64))) := none
  /-- Optional fused load + compare-against-zero branch: jump to `l` iff
  `co.evalBits (load (.bits w) a) 0#w` (e.g. `ldrb` + `tbz`, no compare into flags). -/
  cmpZeroMemJcc? : Option (CmpOp → (w : Nat) → AddrArg Reg → Sym →
    Option (List Directive × FlagMask)) := none
  /-- `zext 32 64` scaled-index form of `cmpZeroMemJcc?` at address
  `base + ((zext 32 64 idx) <<< sc) + disp`. -/
  cmpZeroMemZextIdxJcc? : Option (CmpOp → (w : Nat) → Reg → Reg → AddrScale → Int64 → Sym →
    Option (List Directive × FlagMask)) := none
  /-- Operand-position-aware `preferRegImm?` (`code`, argument index, width `n`, `c64`), consulted
  instead of `preferRegImm?` when present. -/
  preferRegImmArg? :
    Option ({sig rs : List Ty} → OpCode sig rs → Nat → Nat → BitVec 64 → Bool) := none
  /-- Predicate certifying `opZ?` produces `PDstHoldsZ` (zero-extended `.gprZ`) on all GPR
  destinations (e.g. `addc`/`subb` sum and `.bool` carry-out). -/
  zeroExtOpZ : {sig rs : List Ty} → OpCode sig rs → Tup (PArg Reg VReg Cond) sig →
    Tup (PDst Reg VReg Cond) rs → Bool := fun _ _ _ => false
  /-- Optional unary bitfield extract/insert lowering (`UBFX`/`SBFX`/`UBFIZ`). -/
  bitfield? : Option (BitfieldOp → (w : Nat) → Reg → (lsb width : Nat) → Reg →
    Option (List Directive × FlagMask)) := none
  zeroUpper32Bitfield : Bool := false
  /-- Optional conditional select with increment (`isInv = false`: `rb + 1`) or bitwise NOT
  (`isInv = true`: `~~~rb`), selecting `op(rb)` vs `ra` (`CSINC`/`CINC`/`CSINV`/`CINV`). -/
  selectExt? : Option ((isInv : Bool) → (n : Nat) → PArg Reg VReg Cond .bool →
    Reg → Reg → (opFirst : Bool) → Reg → Option (List Directive × FlagMask)) := none
  zeroUpper32SelectExt : Bool := false
  /-- Optional shifted inverted-second-operand bitwise lowering (`ra <op> ~~~(rb <sh> #k)`). -/
  shiftInvAlu? : Option ((w : Nat) → OpCode [.bits w, .bits w] [.bits w] → Reg → Reg →
    AluShift → Nat → Reg → Option (List Directive × FlagMask)) := none
  zeroUpper32ShiftInvAlu : Bool := false
  /-- Optional shifted register bit-test `(lhs &&& rhs) ==/!= 0` (`TST` with shifted operand). -/
  shiftTest? : Option ((neg : Bool) → (w : Nat) → Reg → Reg → AluShift → Nat →
    (lhsShift : Bool) → PDst Reg VReg Cond .bool → Option (List Directive × FlagMask)) := none
  /-- Optional shifted sum-against-zero compare `(lhs + rhs) <o> 0` (`CMN` shifted). -/
  shiftCmnZero? : Option (CmpOp → (w : Nat) → Reg → Reg → AluShift → Nat →
    (lhsShift : Bool) → PDst Reg VReg Cond .bool → Option (List Directive × FlagMask)) := none
  /-- Optional immediate sum-against-zero compare `(ra + c) <o> 0` (`CMN` immediate). -/
  cmnImmZero? : Option (CmpOp → (w : Nat) → Reg → BitVec w → PDst Reg VReg Cond .bool →
    Option (List Directive × FlagMask)) := none
  /-- Optional shifted negated-operand equality compare (`o ∈ {.eq, .ne}`: `ra ==/!= -(rb <sh> #k)`
  or `-(ra <sh> #k) ==/!= rb` via `CMN`). -/
  shiftCmnNegEqNe? : Option (CmpOp → (w : Nat) → Reg → Reg → AluShift → Nat →
    (lhsShiftNeg : Bool) → PDst Reg VReg Cond .bool → Option (List Directive × FlagMask)) := none

/-- Live-GPR preference for the `n`-bit immediate `c64` at argument `idx` of `code`
(`preferRegImmArg?`, falling back to the position-independent `preferRegImm?`). -/
def GprIsa.prefersRegImm {Reg VReg Cond Directive : Type}
    (g : GprIsa Reg VReg Cond Directive) {sig rs : List Ty} (code : OpCode sig rs)
    (idx n : Nat) (c64 : BitVec 64) : Bool :=
  Option.casesOn g.preferRegImmArg?
    (Option.casesOn g.preferRegImm? false fun fn => fn code n c64)
    (fun fn => fn code idx n c64)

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
  vop : {sig rs : List Ty} → OpCode sig rs → Tup (PArg Reg VReg Cond) sig →
    Tup (PDst Reg VReg Cond) rs → VariantHint → Option (List Directive × FlagMask)
  vload : Ty → VReg → AddrArg Reg → Option (List Directive × FlagMask)
  vstore : Ty → VReg → AddrArg Reg → Option (List Directive × FlagMask)
  supportsVecOp : {sig rs : List Ty} → (c : OpCode sig rs) →
    Tup (Arg (fun _ => Unit)) sig → Bool
  /-- Optional fused memory-operand vector/scalar FMA (`vfmadd231pd`/`vfmadd231sd`). -/
  vffmaMem? : Option ((t : Ty) → VReg → PArg Reg VReg Cond t → AddrArg Reg →
    PArg Reg VReg Cond t → Option (List Directive × FlagMask)) := none
  /-- Optional fused memory-operand packed float conversion (`vcvtps2pd ymm, [mem]`). -/
  vfcvtMem? : Option ((s d : Ty) → VReg → AddrArg Reg → Option (List Directive × FlagMask)) := none
  /-- Optional fused float-compare-and-branch (`vucomisd; jp l; jne l` for `.ne`/inverted `.eq`). -/
  fcmpJcc? : Option ((o : FCmpOp) → (f : Fmt) → PArg Reg VReg Cond (.float f) →
    PArg Reg VReg Cond (.float f) → (inv : Bool) → Sym → Option (List Directive × FlagMask)) := none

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

/-- Mandatory core scalar GPR lowering specifications (`12` required fields). -/
structure GprTargetCore {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (scratch : List R) : Prop where
  negCond_reads : ∀ c, g.condReads (g.negCond c) = g.condReads c
  negCond_eval : ∀ s c, M.evalCond s (g.negCond c) = !M.evalCond s c
  clearFlags_spec : ∀ {h k s post},
    M.FallsTo g.condReads h k g.clearFlags scratch [] FlagMask.all s
      (fun s' => (∀ c ∈ g.zeroFlags, M.evalCond s' c = false) ∧ M.mem s' = M.mem s) post
  mov_spec : ∀ {h k rd rs s post},
    M.FallsTo g.condReads h k (g.mov rd rs) [rd] [] FlagMask.none s
      (fun s' => M.getGpr s' rd = M.getGpr s rs ∧ M.mem s' = M.mem s) post
  movi_spec : ∀ {h k rd c s post},
    M.FallsTo g.condReads h k (g.movi rd c) (rd :: scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = c ∧ M.mem s' = M.mem s) post
  setcc_spec : ∀ {h k rd c s post}, rd ∉ scratch →
    M.FallsTo g.condReads h k (g.setcc rd c) (rd :: scratch) [] FlagMask.none s
      (fun s' => GprHolds (M.getGpr s' rd) .bool (M.evalCond s c) ∧ M.mem s' = M.mem s) post
  jmp_spec : ∀ {h k j l s post},
    (g.jmp l).IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    (∀ s', M.Frame g.condReads s s' scratch [] FlagMask.none →
      M.mem s' = M.mem s → M.Run h j s' post) →
    M.Run h k s post
  jcc_spec : ∀ {h k j c l s post},
    (g.jcc c l).IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    (∀ s', M.Frame g.condReads s s' scratch [] FlagMask.none → M.mem s' = M.mem s →
      (M.evalCond s c = true → M.Run h j s' post) ∧
      (M.evalCond s c = false → M.Run h (k + (g.jcc c l).length) s' post)) →
    M.Run h k s post
  jnzGpr_spec : ∀ {h k j r l b s post},
    (g.jnzGpr r l).1.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    r ∉ scratch → GprHolds (M.getGpr s r) .bool b →
    (∀ s', M.Frame g.condReads s s' scratch [] (g.jnzGpr r l).2 → M.mem s' = M.mem s →
      (b = true → M.Run h j s' post) ∧
      (b = false → M.Run h (k + (g.jnzGpr r l).1.length) s' post)) →
    M.Run h k s post
  op_spec : ∀ {h k sig rs} {code : OpCode sig rs} {pas dsts vh c clob vs P s post},
    g.op code pas dsts vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs) ∧ M.mem s' = M.mem s) post
  load_spec : ∀ {h k t rd a c clob v s post},
    g.load t rd a = some (c, clob) → rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) t (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) t v ∧ M.mem s' = M.mem s) post
  store_spec : ∀ {h k t pa a c clob v s post},
    g.store t pa a = some (c, clob) → (∀ r ∈ pa.gprs ++ a.regs, r ∉ scratch) →
    M.PArgHolds s t pa v → storeOk (M.mem s) t (a.eval (M.getGpr s)) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' = storeMem (M.mem s) t (a.eval (M.getGpr s)) v) post

/-- Optional optimization/extension scalar GPR lowering specifications (`E1` `opZ_spec` +
flag/zext/scratch/branch hooks), factored cleanly out of `GprTargetCore`. -/
structure GprTargetHooks {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (scratch : List R) : Prop where
  opZ_spec : ∀ {fn h k isZ sig rs} {code : OpCode sig rs}
      {pas : Tup (PArg R V C) sig} {dsts : Tup (PDst R V C) rs} {vh c clob vs P s post},
    g.opZ? = some fn → fn isZ code pas dsts vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    TRel (M.PArgHoldsZ isZ s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs) ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  load_zero32 : g.zeroUpper32Load = true →
    ∀ {h k rd a c clob s post} {v : BitVec 32},
    g.load (.bits 32) rd a = some (c, clob) → rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) (.bits 32) (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.setWidth 64 ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  load_zext : g.zeroExtLoad = true →
    ∀ {h k t rd a c clob v s post},
    g.load t rd a = some (c, clob) → rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) t (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) t v ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  op_zero32 : ∀ {h k sig} {code : OpCode sig [.bits 32]} {pas dsts rd vh c clob vs P s post},
    g.zeroUpper32Op code pas dsts = true →
    g.op code pas dsts vh = some (c, clob) →
    dsts = (.gpr rd, ()) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → rd ∉ scratch →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => (∃ rv : BitVec 32, P (rv, ()) ∧ M.getGpr s' rd = rv.setWidth 64) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  testOp_spec : ∀ {h k w neg pa pb pd c clob va vb s post},
    g.testOp w neg pa pb pd = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' =>
        M.PDstHolds s' .bool pd ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  cmpMem_spec : ∀ {h k co w a pb pd c clob va vb s post},
    g.cmpMem co w a pb pd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb) ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  testMem_spec : ∀ {h k w neg a pb pd c clob va vb s post},
    g.testMem w neg a pb pd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' =>
        M.PDstHolds s' .bool pd ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  loadSext_spec : ∀ {h k m n rd a c clob v s post},
    g.loadSext m n rd a = some (c, clob) → rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) (.bits m) (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.signExtend 64 ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  cmpZeroJcc_spec : ∀ {h k j co w r l c clob} {v : BitVec w} {s post},
    g.cmpZeroJcc co w r l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    r ∉ scratch → GprHolds (M.getGpr s r) (.bits w) v →
    (∀ s', M.Frame g.condReads s s' scratch [] clob → M.mem s' = M.mem s →
      (co.evalBits v 0#w = true → M.Run h j s' post) ∧
      (co.evalBits v 0#w = false → M.Run h (k + c.length) s' post)) →
    M.Run h k s post := by intros; contradiction
  testJcc_spec : ∀ {h k j neg w r mask l c clob} {v : BitVec w} {s post},
    g.testJcc neg w r mask l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    r ∉ scratch → GprHolds (M.getGpr s r) (.bits w) v →
    (∀ s', M.Frame g.condReads s s' scratch [] clob → M.mem s' = M.mem s →
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#w = true → M.Run h j s' post) ∧
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#w = false →
        M.Run h (k + c.length) s' post)) →
    M.Run h k s post := by intros; contradiction
  aluMem_spec : ∀ {h k w memRhs} {code : OpCode [.bits w, .bits w] [.bits w]}
      {a : AddrArg R} {pb : PArg R V C (.bits w)} {rd : R} {c : List D} {clob : FlagMask}
      {va vb : BitVec w} {P : Tup Val [.bits w] → Prop} {s : M.MData} {post : M.State → Prop},
    g.aluMem w code memRhs a pb rd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    code.wp (if memRhs then (vb, va, ()) else (va, vb, ())) P →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ GprHolds (M.getGpr s' rd) (.bits w) rv) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  aluMem_zero32 : g.zeroUpper32AluMem = true →
    ∀ {h k memRhs} {code : OpCode [.bits 32, .bits 32] [.bits 32]}
      {a : AddrArg R} {pb : PArg R V C (.bits 32)} {rd : R} {c : List D} {clob : FlagMask}
      {va vb : BitVec 32} {P : Tup Val [.bits 32] → Prop} {s : M.MData} {post : M.State → Prop},
    g.aluMem 32 code memRhs a pb rd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    loadVal (M.mem s) (.bits 32) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits 32) pb vb →
    code.wp (if memRhs then (vb, va, ()) else (va, vb, ())) P →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => (∃ rv : BitVec 32, P (rv, ()) ∧ M.getGpr s' rd = rv.setWidth 64) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  jnzMem_spec : ∀ {h k j a inv l c clob} {v8 : BitVec 8} {b : Bool}
      {s : M.MData} {post : M.State → Prop},
    g.jnzMem a inv l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) (.bits 8) (a.eval (M.getGpr s)) = some v8 →
    v8 = BitVec.ofNat 8 b.toNat →
    (∀ s', M.Frame g.condReads s s' scratch [] clob → M.mem s' = M.mem s →
      ((if inv then !b else b) = true → M.Run h j s' post) ∧
      ((if inv then !b else b) = false → M.Run h (k + c.length) s' post)) →
    M.Run h k s post :=
    by intros; contradiction
  rmwMem_spec : ∀ {h k w} {code : OpCode [.bits w, .bits w] [.bits w]}
      {a : AddrArg R} {pb : PArg R V C (.bits w)} {c : List D} {clob : FlagMask}
      {va vb : BitVec w} {P : Tup Val [.bits w] → Prop} {s : M.MData} {post : M.State → Prop},
    g.rmwMem w code a pb = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    storeOk (M.mem s) (.bits w) (a.eval (M.getGpr s)) →
    M.PArgHolds s (.bits w) pb vb →
    code.wp (va, vb, ()) P →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => ∃ rv : BitVec w, P (rv, ()) ∧
        M.mem s' = storeMem (M.mem s) (.bits w) (a.eval (M.getGpr s)) rv) post :=
    by intros; contradiction
  leaArith_spec : ∀ {h k w base? idx sc disp rd c clob vb vi s post},
    g.leaArith w base? idx sc disp rd = some (c, clob) →
    (∀ r, base? = some r → r ∉ scratch) → idx ∉ scratch → rd ∉ scratch →
    (∀ r, base? = some r → GprHolds (M.getGpr s r) (.bits w) vb) →
    GprHolds (M.getGpr s idx) (.bits w) vi →
    let res : BitVec w :=
      (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits w) res ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  leaArith_zero32 : g.zeroUpper32LeaArith = true →
    ∀ {h k base? idx sc disp rd c clob vb vi s post},
    g.leaArith 32 base? idx sc disp rd = some (c, clob) →
    (∀ r, base? = some r → r ∉ scratch) → idx ∉ scratch → rd ∉ scratch →
    (∀ r, base? = some r → GprHolds (M.getGpr s r) (.bits 32) vb) →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    let res : BitVec 32 :=
      (if base?.isSome then vb else 0#32) + (vi <<< sc.shift) + disp.toBitVec.setWidth 32
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = res.setWidth 64 ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  jnzGprInv_spec : ∀ {fn h k j r inv l b s post},
    g.jnzGprInv? = some fn →
    (fn r inv l).1.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    r ∉ scratch → GprHolds (M.getGpr s r) .bool b →
    (∀ s', M.Frame g.condReads s s' scratch [] (fn r inv l).2 → M.mem s' = M.mem s →
      ((if inv then !b else b) = true → M.Run h j s' post) ∧
      ((if inv then !b else b) = false → M.Run h (k + (fn r inv l).1.length) s' post)) →
    M.Run h k s post :=
    by intros; contradiction
  op_boolFlag_spec : ∀ {h k sig} {code : OpCode sig [.bool]} {pas pd cc vh c clob vs P s post},
    g.boolFlagOut? code pas pd = some cc →
    g.op code pas (pd, ()) vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => (∃ b : Bool, P (b, ()) ∧ M.PDstHolds s' .bool pd b ∧
          M.evalCond s' cc = b) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  op_cmpFlags_spec : ∀ {h k co w pa pb pd lhsFirst vh c clob va vb s post},
    g.cmpFlagsOut? co w pa pb pd = some lhsFirst →
    g.op (.cmp co (.bits w) .bool rfl) (pa, pb, ()) (pd, ()) vh = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk M g s' (if lhsFirst then va else vb) (if lhsFirst then vb else va) false ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  op_aluZero_spec : ∀ {h k sig w} {code : OpCode sig [.bits w]} {pas pd eqNe vh c clob vs P s post},
    g.aluZeroOut? w code pd = some eqNe →
    clob ≠ FlagMask.none →
    g.op code pas (pd, ()) vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ M.PDstHolds s' (.bits w) pd rv ∧
          (∀ rd, w = 32 → pd = .gpr rd → g.zeroUpper32Op code pas (.gpr rd, ()) = true →
            M.getGpr s' rd = rv.setWidth 64) ∧
          FlagCmpOk M g s' rv 0#w eqNe) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  testOp_boolFlag_spec : g.hasTestFlags = true →
    ∀ {h k w neg pa pb pd c clob va vb cc s post},
    clob ≠ FlagMask.none →
    g.condOfCmp? (if neg then .ne else .eq) = some cc →
    g.testOp w neg pa pb pd = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
        M.PDstHolds s' .bool pd res ∧ M.evalCond s' cc = res ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  testMem_boolFlag_spec : g.hasTestFlags = true →
    ∀ {h k w neg a pb pd c clob va vb cc s post},
    clob ≠ FlagMask.none →
    g.condOfCmp? (if neg then .ne else .eq) = some cc →
    g.testMem w neg a pb pd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
        M.PDstHolds s' .bool pd res ∧ M.evalCond s' cc = res ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  cmpMem_flags_spec : ∀ {h k co w a pb pd lhsFirst c clob va vb s post},
    g.cmpMemFlagsOut? co pd = some lhsFirst →
    g.cmpMem co w a pb pd = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk M g s' (if lhsFirst then va else vb) (if lhsFirst then vb else va) false ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction

/-- Additional optional scalar GPR hooks (`zext`-index addressing, shifted ALU/CMP, scratch
constants, `ccmp`, `selectNeg`), split out of `GprTargetHooks` to keep declarations concise. -/
structure GprTargetHooksExt {R V C D : Type} (M : Machine R V C D) (g : GprIsa R V C D)
    (scratch : List R) : Prop where
  loadZextIdx_spec : ∀ {h k t rd base idx sc disp c clob v vb vi s post},
    g.loadZextIdx t rd base idx sc disp = some (c, clob) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    GprHolds (M.getGpr s base) (.bits 64) vb →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) t v ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  loadZextIdx_zero32 : g.zeroUpper32Load = true →
    ∀ {h k rd base idx sc disp c clob} {v : BitVec 32} {vb : BitVec 64} {vi : BitVec 32}
      {s post},
    g.loadZextIdx (.bits 32) rd base idx sc disp = some (c, clob) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    GprHolds (M.getGpr s base) (.bits 64) vb →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) (.bits 32) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.setWidth 64 ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  loadZextIdx_zext : g.zeroExtLoad = true →
    ∀ {h k t rd base idx sc disp c clob v vb vi s post},
    g.loadZextIdx t rd base idx sc disp = some (c, clob) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    GprHolds (M.getGpr s base) (.bits 64) vb →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) t v ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  loadSextZextIdx_spec : ∀ {h k m n rd base idx sc disp c clob v vb vi s post},
    g.loadSextZextIdx m n rd base idx sc disp = some (c, clob) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    GprHolds (M.getGpr s base) (.bits 64) vb →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) (.bits m) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.signExtend 64 ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  storeZextIdx_spec : ∀ {h k t pa base idx sc disp c clob v vb vi s post},
    g.storeZextIdx t pa base idx sc disp = some (c, clob) →
    (∀ r ∈ pa.gprs, r ∉ scratch) → base ∉ scratch → idx ∉ scratch →
    M.PArgHolds s t pa v →
    GprHolds (M.getGpr s base) (.bits 64) vb →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    storeOk (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' =
        storeMem (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) v) post :=
    by intros; contradiction
  leaArithZext_spec : ∀ {h k base? idx shift disp rd c clob vb vi s post},
    g.leaArithZext base? idx shift disp rd = some (c, clob) →
    (∀ r, base? = some r → r ∉ scratch) → idx ∉ scratch → rd ∉ scratch →
    (∀ r, base? = some r → GprHolds (M.getGpr s r) (.bits 64) vb) →
    GprHolds (M.getGpr s idx) (.bits 32) vi →
    let res : BitVec 64 :=
      (if base?.isSome then vb else 0#64) + (vi.setWidth 64 <<< shift) + disp.toBitVec
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits 64) res ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  moviDeadFlags?_spec : ∀ {fn h k rd c s post},
    g.moviDeadFlags? = some fn →
    M.FallsTo g.condReads h k (fn rd c).1 (rd :: scratch) [] (fn rd c).2 s
      (fun s' => M.getGpr s' rd = c ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  shiftAlu_spec : ∀ {h k w code ra rb sh n rd c clob va vb s post},
    g.shiftAlu w code ra rb sh n rd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => code.wp (va, sh.eval vb n, ()) (fun (res, ()) =>
        GprHolds (M.getGpr s' rd) (.bits w) res) ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  shiftAlu_zero32 : g.zeroUpper32ShiftAlu = true →
    ∀ {h k code ra rb sh n rd c clob va vb s post},
    g.shiftAlu 32 code ra rb sh n rd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits 32) va → GprHolds (M.getGpr s rb) (.bits 32) vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => code.wp (va, sh.eval vb n, ()) (fun (res, ()) =>
        M.getGpr s' rd = res.setWidth 64) ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  shiftCmp_spec : ∀ {h k o w ra rb sh n lhsShift pd c clob va vb s post},
    g.shiftCmp o w ra rb sh n lhsShift pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (o.evalBits lhs rhs) ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  shiftCmp_flags_spec : ∀ {h k o w ra rb sh n lhsShift pd lf c clob va vb s post},
    g.shiftCmpFlagsOut? o w lhsShift pd = some lf →
    g.shiftCmp o w ra rb sh n lhsShift pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (o.evalBits lhs rhs) ∧
        FlagCmpOk M g s' (if lf then lhs else rhs) (if lf then rhs else lhs) false ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  setcc_zext : g.zeroExtSetcc = true →
    ∀ {h k rd c s post}, rd ∉ scratch →
    M.FallsTo g.condReads h k (g.setcc rd c) (rd :: scratch) [] FlagMask.none s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool (M.evalCond s c) ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  op_zext : ∀ {h k sig t0} {code : OpCode sig [t0]} {pas rd vh c clob vs P s post},
    g.zeroExtOp code pas (.gpr rd, ()) = true →
    g.op code pas (.gpr rd, ()) vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → rd ∉ scratch →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => (∃ rv : Val t0, P (rv, ()) ∧ AbiGprHolds (M.getGpr s' rd) t0 rv) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  testOp_zext : g.zeroExtBoolCmp = true →
    ∀ {h k w neg pa pb rd c clob va vb s post},
    g.testOp w neg pa pb (.gpr rd) = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
        AbiGprHolds (M.getGpr s' rd) .bool ((if neg then CmpOp.ne else CmpOp.eq).evalBits
          (va &&& vb) 0#w) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  cmpMem_zext : g.zeroExtBoolCmp = true →
    ∀ {h k co w a pb rd c clob va vb s post},
    g.cmpMem co w a pb (.gpr rd) = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool (co.evalBits va vb) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  testMem_zext : g.zeroExtBoolCmp = true →
    ∀ {h k w neg a pb rd c clob va vb s post},
    g.testMem w neg a pb (.gpr rd) = some (c, clob) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
        AbiGprHolds (M.getGpr s' rd) .bool ((if neg then CmpOp.ne else CmpOp.eq).evalBits
          (va &&& vb) 0#w) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  shiftCmp_zext : g.zeroExtBoolCmp = true →
    ∀ {h k o w ra rb sh n lhsShift rd c clob va vb s post},
    g.shiftCmp o w ra rb sh n lhsShift (.gpr rd) = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool (o.evalBits lhs rhs) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  mulHi_spec : ∀ {fn h k isSigned n pa pb rd c clob va vb s post},
    g.mulHi? = some fn → fn isSigned n pa pb rd = some (c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    M.PArgHolds s (.bits n) pa va → M.PArgHolds s (.bits n) pb vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
        let hi : BitVec n :=
          if isSigned then (BitVec.ofInt (n + n) (va.toInt * vb.toInt)).extractLsb' n n
          else BitVec.ofNat n (va.toNat * vb.toNat / 2 ^ n)
        GprHolds (M.getGpr s' rd) (.bits n) hi ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  storeScr_spec : ∀ {fn h k scr t pa a c clob scrOut v s post},
    g.storeScr? = some fn → fn scr t pa a = some (c, clob, scrOut) →
    (∀ r ∈ pa.gprs ++ a.regs, r ∉ scratch) →
    ScrOk M scratch scr s → M.PArgHolds s t pa v → storeOk (M.mem s) t (a.eval (M.getGpr s)) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' = storeMem (M.mem s) t (a.eval (M.getGpr s)) v ∧
        ScrOk M scratch scrOut s') post :=
    by intros; contradiction
  storeZextIdxScr_spec : ∀ {fn h k scr t pa base idx sc disp c clob scrOut v vb vi s post},
    g.storeZextIdxScr? = some fn → fn scr t pa base idx sc disp = some (c, clob, scrOut) →
    (∀ r ∈ pa.gprs, r ∉ scratch) → base ∉ scratch → idx ∉ scratch →
    ScrOk M scratch scr s → M.PArgHolds s t pa v →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    storeOk (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' =
          storeMem (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) v ∧
        ScrOk M scratch scrOut s') post :=
    by intros; contradiction
  loadScr_spec : ∀ {fn h k scr t rd a c clob scrOut v s post},
    g.loadScr? = some fn → fn scr t rd a = some (c, clob, scrOut) →
    rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) → ScrOk M scratch scr s →
    loadVal (M.mem s) t (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
        (if g.zeroExtLoad then AbiGprHolds (M.getGpr s' rd) t v
         else GprHolds (M.getGpr s' rd) t v) ∧
        (g.zeroUpper32Load = true → ∀ (ht : t = .bits 32), M.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post :=
    by intros; contradiction
  loadZextIdxScr_spec : ∀ {fn h k scr t rd base idx sc disp c clob scrOut v vb vi s post},
    g.loadZextIdxScr? = some fn →
    fn scr t rd base idx sc disp = some (c, clob, scrOut) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch → ScrOk M scratch scr s →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
        (if g.zeroExtLoad then AbiGprHolds (M.getGpr s' rd) t v
         else GprHolds (M.getGpr s' rd) t v) ∧
        (g.zeroUpper32Load = true → ∀ (ht : t = .bits 32), M.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post :=
    by intros; contradiction
  opScr_spec : ∀ {fn h k scr sig rs} {code : OpCode sig rs}
      {pas : Tup (PArg R V C) sig} {dsts : Tup (PDst R V C) rs} {vh c clob scrOut vs P s post},
    g.opScr? = some fn → fn scr code pas dsts vh = some (c, clob, scrOut) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    ScrOk M scratch scr s → TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            g.zeroExtOp code pas dsts = true →
            AbiGprHolds (M.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            g.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk M g s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post :=
    by intros; contradiction
  ccmp_spec : ∀ {fn h k prevCond isOr co n pa pb dstCond c clob va vb s post},
    g.ccmp? = some fn →
    fn prevCond isOr co n pa pb = some (dstCond, c, clob) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) →
    M.PArgHolds s (.bits n) pa va → M.PArgHolds s (.bits n) pb vb →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' =>
        M.evalCond s' dstCond =
          (if isOr then M.evalCond s prevCond || co.evalBits va vb
           else M.evalCond s prevCond && co.evalBits va vb) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  selectNeg_spec : ∀ {fn h k n pc rx negFirst rd c clob vc vx s post},
    g.selectNeg? = some fn → fn n pc rx negFirst rd = some (c, clob) →
    (∀ r ∈ pc.gprs, r ∉ scratch) → rx ∉ scratch → rd ∉ scratch →
    M.PArgHolds s .bool pc vc → GprHolds (M.getGpr s rx) (.bits n) vx →
    let res : BitVec n :=
      if vc then (if negFirst then -vx else vx) else (if negFirst then vx else -vx)
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits n) res ∧
        (n = 32 → g.zeroUpper32SelectNeg = true → M.getGpr s' rd = res.setWidth 64) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  cmpZeroMemJcc_spec : ∀ {fn h k j co w a l c clob va s post},
    g.cmpZeroMemJcc? = some fn → fn co w a l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    (∀ s', M.Frame g.condReads s s' scratch [] clob → M.mem s' = M.mem s →
      (co.evalBits va 0#w = true → M.Run h j s' post) ∧
      (co.evalBits va 0#w = false → M.Run h (k + c.length) s' post)) →
    M.Run h k s post := by intros; contradiction
  cmpZeroMemZextIdxJcc_spec : ∀ {fn h k j co w rb ri sc disp l c clob va vb vi s post},
    g.cmpZeroMemZextIdxJcc? = some fn → fn co w rb ri sc disp l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    rb ∉ scratch → ri ∉ scratch →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    (∀ s', M.Frame g.condReads s s' scratch [] clob → M.mem s' = M.mem s →
      (co.evalBits va 0#w = true → M.Run h j s' post) ∧
      (co.evalBits va 0#w = false → M.Run h (k + c.length) s' post)) →
    M.Run h k s post := by intros; contradiction
  opZ_zext : ∀ {fn h k isZ sig rs} {code : OpCode sig rs}
      {pas : Tup (PArg R V C) sig} {dsts : Tup (PDst R V C) rs} {vh c clob vs P s post},
    g.zeroExtOpZ code pas dsts = true →
    g.opZ? = some fn → fn isZ code pas dsts vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    TRel (M.PArgHoldsZ isZ s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHoldsZ s') dsts rvs) ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  bitfield_spec : ∀ {fn h k op w rn lsb width rd c clob vx s post},
    g.bitfield? = some fn → fn op w rn lsb width rd = some (c, clob) →
    rn ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s rn) (.bits w) vx →
    let res : BitVec w := op.eval vx lsb width
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits w) res ∧
        (w = 32 → g.zeroUpper32Bitfield = true → M.getGpr s' rd = res.setWidth 64) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  selectExt_spec : ∀ {fn h k isInv n pc ra rb opFirst rd c clob vc va vb s post},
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
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  shiftInvAlu_spec : ∀ {fn h k w code ra rb sh n rd c clob va vb s post},
    g.shiftInvAlu? = some fn → fn w code ra rb sh n rd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => code.wp (va, ~~~(sh.eval vb n), ()) (fun (res, ()) =>
        GprHolds (M.getGpr s' rd) (.bits w) res ∧
        (w = 32 → g.zeroUpper32ShiftInvAlu = true → M.getGpr s' rd = res.setWidth 64)) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  shiftTest_spec : ∀ {fn h k neg w ra rb sh n lhsShift pd c clob va vb s post},
    g.shiftTest? = some fn → fn neg w ra rb sh n lhsShift pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (lhs &&& rhs) 0#w
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd res ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        FlagCmpOk M g s' (lhs &&& rhs) 0#w true ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  shiftCmnZero_spec : ∀ {fn h k o w ra rb sh n lhsShift pd c clob va vb s post},
    g.shiftCmnZero? = some fn → fn o w ra rb sh n lhsShift pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    let res := o.evalBits (lhs + rhs) 0#w
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd res ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        FlagCmpOk M g s' (lhs + rhs) 0#w true ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  cmnImmZero_spec : ∀ {fn h k o w ra imm pd c clob va s post},
    g.cmnImmZero? = some fn → fn o w ra imm pd = some (c, clob) →
    ra ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va →
    let res := o.evalBits (va + imm) 0#w
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd res ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        FlagCmpOk M g s' (va + imm) 0#w true ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  shiftCmnNegEqNe_spec : ∀ {fn h k o w ra rb sh n lhsShiftNeg pd c clob va vb s post},
    (o = .eq ∨ o = .ne) →
    g.shiftCmnNegEqNe? = some fn → fn o w ra rb sh n lhsShiftNeg pd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    let lhs := if lhsShiftNeg then -(sh.eval va n) else va
    let rhs := if lhsShiftNeg then vb else -(sh.eval vb n)
    let res := o.evalBits lhs rhs
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd res ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction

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
  labelAddr_eq : ∀ {h} {k : Nat} {l},
    (M.prog h)[k]? = some (f.label l) →
    (∀ j < k, (M.prog h)[j]? ≠ some (f.label l)) → M.labelAddr h l = M.addrOf h k
  label_spec : ∀ {h} {k : Nat} {l s post},
    (M.prog h)[k]? = some (f.label l) → M.Run h (k + 1) s post → M.Run h k s post
  prologue_spec : ∀ {h k ns s ra G post},
    P.raReg s ra → P.spEntry (M.getGpr s f.sp) → f.frameSize ns + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ P.RetAddr (M.getGpr s f.sp) ra ⋆
      region (M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize ns)) (f.frameSize ns) ⋆ G) →
    M.FallsTo condReads h k (f.prologue ns).1 (f.sp :: f.raRegs ++ f.scratch) [] (f.prologue ns).2 s
      (fun s' => M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize ns) ∧
        (M.mem s' =⋆ P.Saved (M.getGpr s f.sp) ra ns ⋆
          region (M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize ns)) (8 * ns) ⋆ G)) post
  epilogue_spec : ∀ {h k ns s ra G post},
    P.spOk (M.getGpr s f.sp) → f.frameSize ns + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ P.Saved (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize ns)) ra ns ⋆ G) →
    M.FallsTo condReads h k (f.epilogue ns).1 (f.sp :: f.raRegs ++ f.scratch) [] (f.epilogue ns).2 s
      (fun s' => M.getGpr s' f.sp = M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize ns) ∧
        P.raReg s' ra ∧
        (M.mem s' =⋆ P.RetAddr (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize ns)) ra ⋆
          region (M.getGpr s f.sp + BitVec.ofNat 64 (8 * ns))
            (f.frameSize ns - 8 * ns) ⋆ G)) post
  slotSt_spec : ∀ {h k i r s G post},
    r ∉ f.scratch → P.spOk (M.getGpr s f.sp) →
    (M.mem s =⋆ region (M.getGpr s f.sp + BitVec.ofNat 64 (8 * i)) 8 ⋆ G) →
    M.FallsTo condReads h k (f.slotSt i r) f.scratch [] FlagMask.none s
      (fun s' => M.mem s' =⋆
        cell64 (M.getGpr s f.sp + BitVec.ofNat 64 (8 * i)) (M.getGpr s r) ⋆ G) post
  slotLd_spec : ∀ {h k i rd v s G post},
    rd ∉ f.scratch → P.spOk (M.getGpr s f.sp) →
    (M.mem s =⋆ cell64 (M.getGpr s f.sp + BitVec.ofNat 64 (8 * i)) v ⋆ G) →
    M.FallsTo condReads h k (f.slotLd rd i) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = v ∧ M.mem s' = M.mem s) post
  canonAbi_spec : ∀ {h k t r v s post},
    (t = .bool ∨ ∃ n ∈ f.bitWidths, t = .bits n) → r ∉ f.scratch →
    GprHolds (M.getGpr s r) t v →
    M.FallsTo condReads h k (f.canonAbi t r).1 (r :: f.scratch) [] (f.canonAbi t r).2 s
      (fun s' => AbiGprHolds (M.getGpr s' r) t v ∧ M.mem s' = M.mem s) post
  call_spec : ∀ {h k sym s G post},
    (f.call sym).IsInfixAt (M.prog h) k →
    (M.mem s =⋆ region (M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes) f.raBytes ⋆ G) →
    (∀ s', M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes →
      M.Frame condReads s s' (f.sp :: f.raRegs ++ f.scratch) [] FlagMask.all →
      P.raReg s' (M.addrOf h (k + (f.call sym).length)) →
      (M.mem s' =⋆
        P.RetAddr (M.getGpr s' f.sp) (M.addrOf h (k + (f.call sym).length)) ⋆ G) →
      Eventually (M.step h) post (M.mkState s' (M.labelAddr h sym))) →
    M.Run h k s post
  exitJmp_spec : ∀ {h k sym s post},
    (f.exitJmp sym).IsInfixAt (M.prog h) k →
    (∀ s', M.Frame condReads s s' f.scratch [] FlagMask.none → M.mem s' = M.mem s →
      Eventually (M.step h) post (M.mkState s' (M.labelAddr h sym))) →
    M.Run h k s post
  ret_spec : ∀ {h k s ra R post},
    f.ret.IsInfixAt (M.prog h) k → P.raReg s ra →
    (M.mem s =⋆ P.RetAddr (M.getGpr s f.sp) ra ⋆ R) →
    (∀ s', M.KeepsGpr s s' (f.sp :: f.scratch) → M.KeepsVec s s' [] →
      M.getGpr s' f.sp = M.getGpr s f.sp + BitVec.ofNat 64 f.raBytes →
      M.mem s' = M.mem s → Eventually (M.step h) post (M.mkState s' ra)) →
    M.Run h k s post
  enterFn_spec : ∀ {fn h k nslots saved s ra G post},
    f.enterFn? = some fn →
    P.raReg s ra → P.spEntry (M.getGpr s f.sp) →
    saved.Nodup → (∀ r ∈ saved, r ∈ f.calleeSaved) →
    f.frameSize (nslots + saved.length) + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ P.RetAddr (M.getGpr s f.sp) ra ⋆
      region (M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize (nslots + saved.length)))
        (f.frameSize (nslots + saved.length)) ⋆ G) →
    M.FallsTo condReads h k (fn nslots saved).1 (f.sp :: f.raRegs ++ f.scratch) []
      (fn nslots saved).2 s
      (fun s' => M.getGpr s' f.sp =
          M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize (nslots + saved.length)) ∧
        (M.mem s' =⋆ region (M.getGpr s' f.sp) (8 * nslots) ⋆
          P.CsFrame (M.getGpr s f.sp) ra nslots (saved.map (M.getGpr s)) ⋆ G)) post :=
    by intros; contradiction
  leaveFn_spec : ∀ {fn h k nslots saved s₀ s ra G post},
    f.leaveFn? = some fn →
    saved.Nodup → (∀ r ∈ saved, r ∈ f.calleeSaved) →
    P.spOk (M.getGpr s f.sp) →
    f.frameSize (nslots + saved.length) + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ region (M.getGpr s f.sp) (8 * nslots) ⋆
      P.CsFrame (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize (nslots + saved.length)))
        ra nslots (saved.map (M.getGpr s₀)) ⋆ G) →
    M.FallsTo condReads h k (fn nslots saved).1
      (saved ++ (f.sp :: f.raRegs ++ f.scratch)) [] (fn nslots saved).2 s
      (fun s' => M.getGpr s' f.sp =
          M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize (nslots + saved.length)) ∧
        P.raReg s' ra ∧
        (∀ r ∈ saved, M.getGpr s' r = M.getGpr s₀ r) ∧
        (M.mem s' =⋆
          P.RetAddr (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize (nslots + saved.length)))
            ra ⋆
          region (M.getGpr s f.sp) (f.frameSize (nslots + saved.length)) ⋆ G)) post :=
    by intros; contradiction
  callIdxReg_disj : ∀ {r}, f.callIdxReg? = some r →
    r ∈ f.allocatable ∧ r ∉ f.argRegs ∧ r ∉ f.scratch ∧ r ∉ f.calleeSaved ∧
    r ∉ f.raRegs ∧ r ≠ f.sp :=
    by intros; contradiction
  callTable_spec : ∀ {h k tblName r} {idx : BitVec 32} {s G post},
    f.callIdxReg? = some r →
    (f.callTable tblName r).IsInfixAt (M.prog h) k →
    AbiGprHolds (M.getGpr s r) i32 idx →
    (M.mem s =⋆ region (M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes) f.raBytes ⋆ G) →
    (∀ s', M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes →
      M.Frame condReads s s' (f.sp :: f.raRegs ++ f.scratch) [] FlagMask.all →
      P.raReg s' (M.addrOf h (k + (f.callTable tblName r).length)) →
      (M.mem s' =⋆
        P.RetAddr (M.getGpr s' f.sp) (M.addrOf h (k + (f.callTable tblName r).length)) ⋆ G) →
      Eventually (M.step h) post
        (M.mkState s' (M.ofBits
          (M.addrBits (M.labelAddr h tblName) +
            BitVec.ofNat 64 (f.tableStride * idx.toNat))))) →
    M.Run h k s post :=
    by intros; contradiction
  preCallVzero_spec : ∀ {vz},
    f.preCallVzero? = some vz →
    ∃ vClob : List V, ∀ {h k s post},
      M.FallsTo condReads h k vz [] vClob FlagMask.none s
        (fun s' => (∀ vr, (M.getVec s' vr).setWidth 128 = (M.getVec s vr).setWidth 128) ∧
          M.mem s' = M.mem s) post :=
    by intros; contradiction
  epilogueVzero_spec : ∀ {vz},
    f.epilogueVzero? = some vz →
    ∃ vClob : List V, ∀ {h k s post},
      M.FallsTo condReads h k vz [] vClob FlagMask.none s
        (fun s' => (∀ vr, (M.getVec s' vr).setWidth 128 = (M.getVec s vr).setWidth 128) ∧
          M.mem s' = M.mem s) post :=
    by intros; contradiction
  roAddr_spec : ∀ {fn h k rd sym s post},
    f.roAddr? = some fn → rd ∉ f.scratch → rd ≠ f.sp →
    M.FallsTo condReads h k (fn rd sym) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = M.addrBits (M.labelAddr h sym) ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  spOff_spec : ∀ {fn h k rd off s post},
    f.spOff? = some fn → rd ∉ f.scratch → rd ≠ f.sp →
    M.FallsTo condReads h k (fn rd off) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = M.getGpr s f.sp + BitVec.ofNat 64 off ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  spFrame_aligned : f.spOff?.isSome = true →
    ∀ sp ns, P.spEntry sp → (sp - BitVec.ofNat 64 (f.frameSize ns)).toNat % 16 = 0 :=
    by intros; contradiction
  callIndReg_disj : ∀ {r}, f.callIndReg? = some r →
    r ∈ f.allocatable ∧ r ∉ f.argRegs ∧ r ∉ f.scratch ∧ r ∉ f.calleeSaved ∧
    r ∉ f.raRegs ∧ r ≠ f.sp :=
    by intros; contradiction
  callInd_spec : ∀ {fn h k r s G post},
    f.callIndReg? = some r → f.callInd? = some fn →
    (fn r).IsInfixAt (M.prog h) k →
    (M.mem s =⋆ region (M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes) f.raBytes ⋆ G) →
    (∀ s', M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes →
      M.Frame condReads s s' (f.sp :: f.raRegs ++ f.scratch) [] FlagMask.all →
      P.raReg s' (M.addrOf h (k + (fn r).length)) →
      (M.mem s' =⋆ P.RetAddr (M.getGpr s' f.sp) (M.addrOf h (k + (fn r).length)) ⋆ G) →
      Eventually (M.step h) post (M.mkState s' (M.ofBits (M.getGpr s r)))) →
    M.Run h k s post :=
    by intros; contradiction
  fnAddr_spec : ∀ {fn h k rd sym s post},
    f.fnAddr? = some fn → rd ∉ f.scratch → rd ≠ f.sp →
    M.FallsTo condReads h k (fn rd sym) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = M.addrBits (M.labelAddr h sym) ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction

structure FrameTarget {R V C D : Type} (M : Machine R V C D) (f : FrameIsa R D)
    (condReads : C → FlagMask) : Type extends FramePreds M where
  spec : FrameSpec M f condReads toFramePreds

structure VecTarget {R V C D : Type} (M : Machine R V C D) (v : VecIsa R V C D)
    (condReads : C → FlagMask) (sp : R) (scratch : List R) (spOk : BitVec 64 → Prop) : Prop where
  vecScratch_disj : ∀ r ∈ v.vecScratch,
    r ∉ v.vecAllocatable ∧ r ∉ v.vecArgRegs ∧ r ∉ v.vecRetRegs
  vecArgRegs_nodup : v.vecArgRegs.Nodup
  vecRetRegs_nodup : v.vecRetRegs.Nodup
  abiVec_slot : ∀ t, v.isAbiVec t = true → (v.vecSlotWidth t).isSome = true
  vmov_spec : ∀ {h k w vd vs s post},
    M.FallsTo condReads h k (v.vmov w vd vs) [] [vd] FlagMask.none s
      (fun s' => (M.getVec s' vd).setWidth w.bits = (M.getVec s vs).setWidth w.bits ∧
        M.mem s' = M.mem s) post
  vmovi_spec : ∀ {h k w vd c code s post},
    v.vmovi w vd c = some code → vd ∉ v.vecScratch →
    M.FallsTo condReads h k code scratch (vd :: v.vecScratch) FlagMask.none s
      (fun s' => (M.getVec s' vd).setWidth w.bits = c.setWidth w.bits ∧ M.mem s' = M.mem s) post
  vslotSt_spec : ∀ {h k w i vr s G post}, vr ∉ v.vecScratch → spOk (M.getGpr s sp) →
    (M.mem s =⋆ region (M.getGpr s sp + BitVec.ofNat 64 (8 * i)) (8 * w.slots) ⋆ G) →
    M.FallsTo condReads h k (v.vslotSt w i vr) scratch v.vecScratch FlagMask.none s
      (fun s' => M.mem s' =⋆ array64 (M.getGpr s sp + BitVec.ofNat 64 (8 * i))
        (unpackSlotWords w (M.getVec s vr)) ⋆ G) post
  vslotLd_spec : ∀ {h k w i vd bv s G post}, vd ∉ v.vecScratch → spOk (M.getGpr s sp) →
    (M.mem s =⋆ array64 (M.getGpr s sp + BitVec.ofNat 64 (8 * i)) (unpackSlotWords w bv) ⋆ G) →
    M.FallsTo condReads h k (v.vslotLd w vd i) scratch (vd :: v.vecScratch) FlagMask.none s
      (fun s' => (M.getVec s' vd).setWidth w.bits = bv.setWidth w.bits ∧ M.mem s' = M.mem s) post
  vop_spec : ∀ {h k sig rs} {code : OpCode sig rs} {pas dsts vh c clob vs P s post},
    v.vop code pas dsts vh = some (c, clob) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ vr ∈ tupArgVecs pas, vr ∉ v.vecScratch) →
    (∀ r ∈ tupDstGprs dsts, r ∉ scratch) → (∀ vr ∈ tupDstVecs dsts, vr ∉ v.vecScratch) →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo condReads h k c (tupDstGprs dsts ++ scratch) (tupDstVecs dsts ++ v.vecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs) ∧ M.mem s' = M.mem s) post
  vload_spec : ∀ {h k t vd a c clob val s post},
    v.vload t vd a = some (c, clob) → vd ∉ v.vecScratch → (∀ r ∈ a.regs, r ∉ scratch) →
    loadVal (M.mem s) t (a.eval (M.getGpr s)) = some val →
    M.FallsTo condReads h k c scratch (vd :: v.vecScratch) clob s
      (fun s' => VecHolds (M.getVec s' vd) t val ∧ M.mem s' = M.mem s) post
  vstore_spec : ∀ {h k t vs a c clob val s post},
    v.vstore t vs a = some (c, clob) → (∀ r ∈ a.regs, r ∉ scratch) → vs ∉ v.vecScratch →
    VecHolds (M.getVec s vs) t val → storeOk (M.mem s) t (a.eval (M.getGpr s)) →
    M.FallsTo condReads h k c scratch v.vecScratch clob s
      (fun s' => M.mem s' = storeMem (M.mem s) t (a.eval (M.getGpr s)) val) post
  vffmaMem_spec : ∀ {fn h k t vd pa addrB pc c clob a vB cv P s post},
    v.vffmaMem? = some fn → fn t vd pa addrB pc = some (c, clob) →
    (∀ r ∈ addrB.regs, r ∉ scratch) → (∀ r ∈ pa.gprs ++ pc.gprs, r ∉ scratch) →
    vd ∉ v.vecScratch → (∀ vr ∈ pa.vecs ++ pc.vecs, vr ∉ v.vecScratch) →
    M.PArgHolds s t pa a → loadVal (M.mem s) t (addrB.eval (M.getGpr s)) = some vB →
    M.PArgHolds s t pc cv → OpCode.wp (.ffma t) (a, vB, cv, ()) P →
    M.FallsTo condReads h k c scratch (vd :: v.vecScratch) clob s
      (fun s' => (∃ r, P r ∧ M.PDstHolds s' t (.vec vd) r.1) ∧ M.mem s' = M.mem s) post := by
    intros; contradiction
  vfcvtMem_spec : ∀ {fn h k sTy dTy vd addr c clob vSrc P s post},
    v.vfcvtMem? = some fn → fn sTy dTy vd addr = some (c, clob) →
    (∀ r ∈ addr.regs, r ∉ scratch) → vd ∉ v.vecScratch →
    loadVal (M.mem s) sTy (addr.eval (M.getGpr s)) = some vSrc →
    OpCode.wp (.vfcvt sTy dTy) (vSrc, ()) P →
    M.FallsTo condReads h k c scratch (vd :: v.vecScratch) clob s
      (fun s' => (∃ r, P r ∧ M.PDstHolds s' dTy (.vec vd) r.1) ∧ M.mem s' = M.mem s) post := by
    intros; contradiction
  fcmpJcc_spec : ∀ {fn h k j o f pa pb inv l c clob va vb s post},
    v.fcmpJcc? = some fn → fn o f pa pb inv l = some (c, clob) →
    c.IsInfixAt (M.prog h) k → M.labelAddr h l = M.addrOf h j →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ vr ∈ pa.vecs ++ pb.vecs, vr ∉ v.vecScratch) →
    M.PArgHolds s (.float f) pa va → M.PArgHolds s (.float f) pb vb →
    (∀ s', M.Frame condReads s s' scratch v.vecScratch clob → M.mem s' = M.mem s →
      ((if inv then !(fcmpLeaf o f va vb) else fcmpLeaf o f va vb) = true → M.Run h j s' post) ∧
      ((if inv then !(fcmpLeaf o f va vb) else fcmpLeaf o f va vb) = false →
        M.Run h (k + c.length) s' post)) → M.Run h k s post := by intros; contradiction

theorem VecTarget.empty {R C D : Type} (M : Machine R Empty C D) (condReads : C → FlagMask)
    (sp : R) (scratch : List R) (spOk : BitVec 64 → Prop) :
    VecTarget M (VecIsa.empty R C D) condReads sp scratch spOk :=
  ⟨fun r => r.elim, List.nodup_nil, List.nodup_nil, (fun _ h => nomatch h),
   fun {_ _ _ vd} => vd.elim, fun {_ _ _ vd} => vd.elim, fun {_ _ _ _ vr} => vr.elim,
   fun {_ _ _ _ vd} => vd.elim, (fun h => nomatch h), fun {_ _ _ vd} => vd.elim,
   fun {_ _ _ vs} => vs.elim, by intros; contradiction, by intros; contradiction,
   by intros; contradiction⟩

/-- Extended `GprTarget` soundness specifications for `OPT-3b` (`ScrAddr`) and `OPT-13`
(`cmpMemZextIdx`, narrow `sub` widening). -/
structure GprTargetExt {R V C D : Type} [DecidableEq R] (M : Machine R V C D)
    (g : GprIsa R V C D) (scratch : List R) : Prop where
  cmpMemZextIdx_spec : ∀ {h k co w rb ri sc disp pb pd c clob va vb vi vb_arg s post},
    g.cmpMemZextIdx co w rb ri sc disp pb pd = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) →
    (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  cmpMemZextIdx_flags_spec :
    ∀ {h k co w rb ri sc disp pb pd lhsFirst c clob va vb vi vb_arg s post},
    g.cmpMemFlagsOut? co pd = some lhsFirst →
    g.cmpMemZextIdx co w rb ri sc disp pb pd = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) →
    (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧
        FlagCmpOk M g s' (if lhsFirst then va else vb_arg) (if lhsFirst then vb_arg else va)
          false ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  cmpMemZextIdx_zext : g.zeroExtBoolCmp = true →
    ∀ {h k co w rb ri sc disp pb rd c clob va vb vi vb_arg s post},
    g.cmpMemZextIdx co w rb ri sc disp pb (.gpr rd) = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool (co.evalBits va vb_arg) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  widenZextCmp_aluMem_none : g.widenZextCmp = true →
    ∀ w code memRhs a pb rd, (w = 8 ∨ w = 16) → g.aluMem w code memRhs a pb rd = none :=
    by intros; contradiction
  op_sub_zext32 : g.widenZextCmp = true →
    ∀ {h k m rx c rd vh code clob vx s post},
    (m = 8 ∨ m = 16) → c.toNat < 4096 → rx ∉ scratch → rd ∉ scratch →
    g.op (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh = some (code, clob) →
    GprHolds (M.getGpr s rx) (.bits m) vx →
    M.FallsTo g.condReads h k code (rd :: scratch) [] clob s
      (fun s' => (M.getGpr s' rd).setWidth 32 = (M.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  opScr_sub_zext32 : g.widenZextCmp = true →
    ∀ {fn h k scr m rx c rd vh code clob scrOut vx s post},
    g.opScr? = some fn → (m = 8 ∨ m = 16) → c.toNat < 4096 → rx ∉ scratch → rd ∉ scratch →
    fn scr (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh = some (code, clob, scrOut) →
    ScrOk M scratch scr s → GprHolds (M.getGpr s rx) (.bits m) vx →
    M.FallsTo g.condReads h k code (rd :: scratch) [] clob s
      (fun s' => (M.getGpr s' rd).setWidth 32 = (M.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post :=
    by intros; contradiction
  opAddrScr_sub_zext32 : g.widenZextCmp = true →
    ∀ {fn h k scr sa m rx c rd vh code clob scrOut saOut vx s post},
    g.opAddrScr? = some fn → (m = 8 ∨ m = 16) → c.toNat < 4096 → rx ∉ scratch → rd ∉ scratch →
    fn scr sa (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh =
      some (code, clob, scrOut, saOut) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    GprHolds (M.getGpr s rx) (.bits m) vx →
    M.FallsTo g.condReads h k code (rd :: scratch) [] clob s
      (fun s' => (M.getGpr s' rd).setWidth 32 = (M.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post :=
    by intros; contradiction
  storeAddrScr_spec : ∀ {fn h k scr sa t pa a c clob scrOut saOut v s post},
    g.storeAddrScr? = some fn → fn scr sa t pa a = some (c, clob, scrOut, saOut) →
    (∀ r ∈ pa.gprs ++ a.regs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    M.PArgHolds s t pa v → storeOk (M.mem s) t (a.eval (M.getGpr s)) →
    M.FallsTo g.condReads h k c scratch [] clob s
      (fun s' => M.mem s' = storeMem (M.mem s) t (a.eval (M.getGpr s)) v ∧
        ScrOk M scratch scrOut s' ∧ ScrAddrOk M scratch g.scrAddrReg? saOut s') post :=
    by intros; contradiction
  storeZextIdxAddrScr_spec :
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
        ScrOk M scratch scrOut s' ∧ ScrAddrOk M scratch g.scrAddrReg? saOut s') post :=
    by intros; contradiction
  loadAddrScr_spec : ∀ {fn h k scr sa t rd a c clob scrOut saOut v s post},
    g.loadAddrScr? = some fn → fn scr sa t rd a = some (c, clob, scrOut, saOut) →
    rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    loadVal (M.mem s) t (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
        (if g.zeroExtLoad then AbiGprHolds (M.getGpr s' rd) t v
         else GprHolds (M.getGpr s' rd) t v) ∧
        (g.zeroUpper32Load = true → ∀ (ht : t = .bits 32), M.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post :=
    by intros; contradiction
  loadZextIdxAddrScr_spec :
    ∀ {fn h k scr sa t rd base idx sc disp c clob scrOut saOut v vb vi s post},
    g.loadZextIdxAddrScr? = some fn →
    fn scr sa t rd base idx sc disp = some (c, clob, scrOut, saOut) →
    rd ∉ scratch → base ∉ scratch → idx ∉ scratch →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    GprHolds (M.getGpr s base) (.bits 64) vb → GprHolds (M.getGpr s idx) (.bits 32) vi →
    loadVal (M.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' =>
        (if g.zeroExtLoad then AbiGprHolds (M.getGpr s' rd) t v
         else GprHolds (M.getGpr s' rd) t v) ∧
        (g.zeroUpper32Load = true → ∀ (ht : t = .bits 32), M.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post :=
    by intros; contradiction
  opAddrScr_spec : ∀ {fn h k scr sa sig rs} {code : OpCode sig rs}
      {pas : Tup (PArg R V C) sig} {dsts : Tup (PDst R V C) rs}
      {vh c clob scrOut saOut vs P s post},
    g.opAddrScr? = some fn → fn scr sa code pas dsts vh = some (c, clob, scrOut, saOut) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ tupDstGprs dsts, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (tupDstGprs dsts ++ scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (M.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            g.zeroExtOp code pas dsts = true →
            AbiGprHolds (M.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            g.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk M g s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr (tupDstGprs dsts) saOut) s') post :=
    by intros; contradiction
  leaArithScr_spec : ∀ {fn h k sa w base? idx sc disp rd c clob saOut vb vi s post},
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
        M.mem s' = M.mem s ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post :=
    by intros; contradiction
  leaArithZextScr_spec :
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
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post :=
    by intros; contradiction
  shiftAlu_scrReg_spec : ∀ {sr h k w code ra rb sh n rd c clob va vb s post},
    g.scrAddrReg? = some sr → g.shiftAlu w code ra rb sh n rd = some (c, clob) →
    ra ∉ scratch → rb ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s ra) (.bits w) va → GprHolds (M.getGpr s rb) (.bits w) vb →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => code.wp (va, sh.eval vb n, ()) (fun (res, ()) =>
        GprHolds (M.getGpr s' rd) (.bits w) res ∧
        (w = 32 → g.zeroUpper32ShiftAlu = true → M.getGpr s' rd = res.setWidth 64)) ∧
        M.mem s' = M.mem s ∧ M.getGpr s' sr = M.getGpr s sr) post :=
    by intros; contradiction
  opAddrScr_aluZero_spec : ∀ {fn h k scr sa sig w} {code : OpCode sig [.bits w]}
      {pas : Tup (PArg R V C) sig} {pd : PDst R V C (.bits w)}
      {eqNe vh c clob scrOut saOut vs P s post},
    g.opAddrScr? = some fn →
    g.aluZeroOut? w code pd = some eqNe →
    clob ≠ FlagMask.none →
    fn scr sa code pas (pd, ()) vh = some (c, clob, scrOut, saOut) →
    (∀ r ∈ tupArgGprs pas, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    TRel (M.PArgHolds s) pas vs → code.wp vs P →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ M.PDstHolds s' (.bits w) pd rv ∧
          (∀ rd, w = 32 → pd = .gpr rd → g.zeroUpper32Op code pas (.gpr rd, ()) = true →
            M.getGpr s' rd = rv.setWidth 64) ∧
          FlagCmpOk M g s' rv 0#w eqNe) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr pd.gprs saOut) s') post :=
    by intros; contradiction
  cmpMemAddrScr_spec :
    ∀ {fn h k scr sa co w a pb pd c clob scrOut saOut va vb s post},
    g.cmpMemAddrScr? = some fn →
    fn scr sa co w a pb pd = some (c, clob, scrOut, saOut) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (M.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        (∀ lf, g.cmpMemFlagsOut? co pd = some lf →
          FlagCmpOk M g s' (if lf then va else vb) (if lf then vb else va) false) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr pd.gprs saOut) s') post :=
    by intros; contradiction
  cmpMemZextIdxAddrScr_spec :
    ∀ {fn h k scr sa co w rb ri sc disp pb pd c clob scrOut saOut va vb vi vb_arg s post},
    g.cmpMemZextIdxAddrScr? = some fn →
    fn scr sa co w rb ri sc disp pb pd = some (c, clob, scrOut, saOut) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) →
    (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (M.getGpr s' rd) .bool (co.evalBits va vb_arg)) ∧
        (∀ lf, g.cmpMemFlagsOut? co pd = some lf →
          FlagCmpOk M g s' (if lf then va else vb_arg) (if lf then vb_arg else va) false) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr pd.gprs saOut) s') post :=
    by intros; contradiction
  loadSextAddrScr_spec :
    ∀ {fn h k scr sa m n rd a c clob scrOut saOut v s post},
    g.loadSextAddrScr? = some fn →
    fn scr sa m n rd a = some (c, clob, scrOut, saOut) →
    rd ∉ scratch → (∀ r ∈ a.regs, r ∉ scratch) →
    ScrOk M scratch scr s → ScrAddrOk M scratch g.scrAddrReg? sa s →
    loadVal (M.mem s) (.bits m) (a.eval (M.getGpr s)) = some v →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => M.getGpr s' rd = v.signExtend 64 ∧ M.mem s' = M.mem s ∧
        ScrOk M scratch scrOut s' ∧
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post :=
    by intros; contradiction
  loadSextZextIdxAddrScr_spec :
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
        ScrAddrOk M scratch g.scrAddrReg? (killScrAddr [rd] saOut) s') post :=
    by intros; contradiction
  mulAdd_spec : ∀ {fn h k w isSub rn rm ra rd c clob vn vm va s post},
    g.mulAdd? = some fn → fn w isSub rn rm ra rd = some (c, clob) →
    rn ∉ scratch → rm ∉ scratch → ra ∉ scratch → rd ∉ scratch →
    GprHolds (M.getGpr s rn) (.bits w) vn →
    GprHolds (M.getGpr s rm) (.bits w) vm →
    GprHolds (M.getGpr s ra) (.bits w) va →
    let res : BitVec w := if isSub then va - vn * vm else va + vn * vm
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => GprHolds (M.getGpr s' rd) (.bits w) res ∧
        (w = 32 → g.zeroUpper32MulAdd = true → M.getGpr s' rd = res.setWidth 64) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  testMemZextIdx_spec : ∀ {fn h k w neg rb ri sc disp pb pd c clob va vb vi vb_arg s post},
    g.testMemZextIdx? = some fn →
    fn w neg rb ri sc disp pb pd = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) →
    (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' => M.PDstHolds s' .bool pd
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#w) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  testMemZextIdx_boolFlag_spec : g.hasTestFlags = true →
    ∀ {fn h k w neg rb ri sc disp pb pd c clob va vb vi vb_arg cc s post},
    g.testMemZextIdx? = some fn →
    clob ≠ FlagMask.none →
    g.condOfCmp? (if neg then .ne else .eq) = some cc →
    fn w neg rb ri sc disp pb pd = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) →
    (∀ r ∈ pd.gprs, r ∉ scratch) →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#w
        M.PDstHolds s' .bool pd res ∧ M.evalCond s' cc = res ∧ M.mem s' = M.mem s) post :=
    by intros; contradiction
  testMemZextIdx_zext : g.zeroExtBoolCmp = true →
    ∀ {fn h k w neg rb ri sc disp pb rd c clob va vb vi vb_arg s post},
    g.testMemZextIdx? = some fn →
    fn w neg rb ri sc disp pb (.gpr rd) = some (c, clob) →
    rb ∉ scratch → ri ∉ scratch → (∀ r ∈ pb.gprs, r ∉ scratch) → rd ∉ scratch →
    GprHolds (M.getGpr s rb) (.bits 64) vb → GprHolds (M.getGpr s ri) (.bits 32) vi →
    loadVal (M.mem s) (.bits w) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va →
    M.PArgHolds s (.bits w) pb vb_arg →
    M.FallsTo g.condReads h k c (rd :: scratch) [] clob s
      (fun s' => AbiGprHolds (M.getGpr s' rd) .bool
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#w) ∧
        M.mem s' = M.mem s) post :=
    by intros; contradiction
  testOpScr_spec :
    ∀ {fn h k scr w neg pa pb pd c clob scrOut va vb s post},
    g.testOpScr? = some fn →
    fn scr w neg pa pb pd = some (c, clob, scrOut) →
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s →
    M.PArgHolds s (.bits w) pa va → M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
        M.PDstHolds s' .bool pd res ∧
        (g.hasTestFlags = true → clob ≠ FlagMask.none →
          ∀ cc, g.condOfCmp? (if neg then .ne else .eq) = some cc → M.evalCond s' cc = res) ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post :=
    by intros; contradiction
  testMemScr_spec :
    ∀ {fn h k scr w neg a pb pd c clob scrOut va vb s post},
    g.testMemScr? = some fn →
    fn scr w neg a pb pd = some (c, clob, scrOut) →
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ scratch) → (∀ r ∈ pd.gprs, r ∉ scratch) →
    ScrOk M scratch scr s →
    loadVal (M.mem s) (.bits w) (a.eval (M.getGpr s)) = some va →
    M.PArgHolds s (.bits w) pb vb →
    M.FallsTo g.condReads h k c (pd.gprs ++ scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
        M.PDstHolds s' .bool pd res ∧
        (g.hasTestFlags = true → clob ≠ FlagMask.none →
          ∀ cc, g.condOfCmp? (if neg then .ne else .eq) = some cc → M.evalCond s' cc = res) ∧
        (g.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd → AbiGprHolds (M.getGpr s' rd) .bool res) ∧
        M.mem s' = M.mem s ∧ ScrOk M scratch scrOut s') post :=
    by intros; contradiction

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
