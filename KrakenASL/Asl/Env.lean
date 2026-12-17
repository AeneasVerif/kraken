module

public import KrakenASL.Asl.Runtime
public import Kraken.Mem

/-!
# The machine the generated code runs on

Hand-written and trusted (`KrakenASL/TRUST.md`). The generated code (`KrakenASL/Generated/`)
defines the state `St` (one field per global `var` and `config` of the slice, one per oracle, and
`mem`) and the exception type `Exn`; this file gives the monad they run in, and Kraken's data memory,
which replaces the spec's translated memory access (`translate/asl/replacements.asl`).
-/

@[expose] public section

namespace KrakenASL.Asl

/-- The monad of the generated code: state `σ`; ASL exceptions of type `ε`, which carry the state
at the `throw` (ASL does not undo side effects when an exception propagates); model failures; and
`ARBITRARY`. -/
abbrev M (σ ε : Type) := StateT σ (Outcome (ε × σ))

/-- `throw e`. -/
def throwExn {σ ε α} (e : ε) : M σ ε α := fun s => .exc (e, s)

/-- `try x catch ...`: the handler runs in the state at the `throw`. -/
def tryCatchExn {σ ε α} (x : M σ ε α) (h : ε → M σ ε α) : M σ ε α :=
  fun s => (x s).handle (fun (e, s') => h e s')

/-- The most iterations of a `while` or `repeat` loop without its own limit; a loop that has not
ended by then is a model failure, so a proof must show it ends sooner. -/
def loopFuel : Int := 64

/-- The deepest recursion within a group of the spec's subprograms that call each other; running
out is a model failure, so a proof must show the recursion ends sooner. -/
def recFuel : Nat := 16

/-- Kraken's data memory: bytes by address; a missing byte is not mapped. -/
abbrev Mem := _root_.Mem 64

/-- Whether all `n` bytes from `a` are mapped. -/
def Mem.mapped (m : Mem) (a : BitVec 64) (n : Nat) : Bool :=
  (List.range n).all fun i => (m.get? (a + BitVec.ofNat 64 i)).isSome

/-- `KrakenMemMapped(address, bytes)`: whether the `bytes` bytes at `address` are mapped. -/
def memMapped {σ ε} (get : σ → Mem) (a : Bits) (n : Int) : M σ ε Bool := do
  return Mem.mapped (get (← MonadStateOf.get)) (a.v.setWidth 64) n.toNat

/-- `KrakenMemRead{size}(address)`: the `size` bits at `address`, little-endian. Reading an
unmapped byte is a model failure: the ASL caller checks `KrakenMemMapped` first. -/
def memRead {σ ε} (get : σ → Mem) (n : Int) (a : Bits) : M σ ε Bits := do
  let m := get (← MonadStateOf.get)
  match m.loadBytes (a.v.setWidth 64) (n / 8).toNat with
  | some bs =>
    let v : Nat := bs.foldr (fun b acc => acc * 256 + b.toNat) 0
    return ⟨n.toNat, BitVec.ofNat n.toNat v⟩
  | none => fail "read of unmapped memory"

/-- `KrakenMemWrite{size}(address, value)`: store `value` at `address`, little-endian. Writing an
unmapped byte is a model failure: the ASL caller checks `KrakenMemMapped` first. -/
def memWrite {σ ε} (get : σ → Mem) (put : σ → Mem → σ) (n : Int) (a v : Bits) : M σ ε Unit := do
  let s ← MonadStateOf.get
  let addr := a.v.setWidth 64
  let k := (n / 8).toNat
  if Mem.mapped (get s) addr k then
    let bs := (List.range k).map fun i => UInt8.ofNat ((v.v.toNat >>> (8 * i)) % 256)
    MonadStateOf.set (put s ((get s).storeBytes addr bs))
  else fail "write to unmapped memory"

end KrakenASL.Asl
