module

public import WordLoopMem
public import LeanQbe.T.Module
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Universal Lowering of Memory-Extended WordLoop to `LeanQbe.T` (`WordLoopMemQbe`)

Lowers any well-formed `WordLoopMem` module (including `letconst`, `letmemUninit`, `letmemLiteral`,
`letfn`, `export_`, `load`/`store`/`load8`/`store8`, `loop`, `call`, and internally
nondeterministic `shl`/`lshr`) to a `LeanQbe.T.Module` with **zero per-module side conditions**:

- Single-pass `Module.layout` computes static global addresses, initial global bytes, function
  signatures, and exported symbol names (`TUnit`, zero `Prop` in computable lowering).
- Every `letmemUninit` / `letmemLiteral` is laid out contiguously from `0#64` into `globBytes mod`
  and materialized via `copy i64 (.imm addr)` (zero `.roAddr`, zero `.stackalloc`, 100% inside the
  `FastInterp` `RB64S`/`Pack64VM` supported fragment).
- Functions are named injectively (`"wl_fn_0"`, `"wl_fn_1"`, ...), yielding universal `namesNodup`,
  `fn.Wf`, and `callsOk` acyclicity directly from `mod.Wf`.
- `toT_ok_of_moduleWp` proves `LeanQbe.T.ModuleOk` and concrete `ExportOk` (`Func.wp`) for arbitrary
  signatures `sig : List FnTy`; `toT_ok_of_callSpec` specializes it to 3-ByteArray `CallSpec` at
  base-0 flat memory `globBytes mod ++ bs₁ ++ bs₂ ++ bs₃` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

@[expose] public section

namespace WordLoopMem

open LeanQbe.T
  (Ty Val Tup Expr Blocks Arg Sym i8 i64 Cont Post XPost Env Fn Func ModuleOk
   op1 op2 OpCode vals Ctx TRel ArgRel OpRel SigEntry)

/-! ## 1. Canonical Function Naming & Type Mapping -/

/-- Exposed decimal digit character (`0..9`), kernel-reducible under Lean's `module` system. -/
def digitChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- Exposed decimal character list of `n` (kernel-reducible under `module`). -/
def natToChars (n : Nat) : List Char :=
  if n < 10 then [digitChar n]
  else natToChars (n / 10) ++ [digitChar (n % 10)]
termination_by n

private def charsToNatAux (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => charsToNatAux (acc * 10 + (c.toNat - '0'.toNat)) cs

private theorem charsToNatAux_append (acc : Nat) (xs ys : List Char) :
    charsToNatAux acc (xs ++ ys) = charsToNatAux (charsToNatAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem digitChar_roundtrip {d : Nat} (hd : d < 10) :
    (digitChar d).toNat - '0'.toNat = d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem charsToNatAux_natToChars (n : Nat) :
    charsToNatAux 0 (natToChars n) = n := by
  rw [natToChars]
  split
  · next hlt =>
    dsimp only [charsToNatAux]
    rw [Nat.zero_mul, Nat.zero_add, digitChar_roundtrip hlt]
  · rw [charsToNatAux_append, charsToNatAux_natToChars (n / 10)]
    dsimp only [charsToNatAux]
    rw [digitChar_roundtrip (Nat.mod_lt n (by decide))]
    omega
termination_by n

/-- Canonical injective symbol name for `letfn` number `i` (`"wl_fn_0"`, `"wl_fn_1"`, ...). -/
def fnSym (i : Nat) : Sym := "wl_fn_" ++ String.ofList (natToChars i)

theorem fnSym_inj {i j : Nat} (h : fnSym i = fnSym j) : i = j := by
  unfold fnSym at h
  have hl := congrArg String.toList h
  simp only [String.toList_append, String.toList_ofList] at hl
  have hp := congrArg (charsToNatAux 0) (List.append_cancel_left hl)
  rwa [charsToNatAux_natToChars, charsToNatAux_natToChars] at hp

@[reducible] def type.ty : WordLoopMem.type → Ty
  | .word => i64

@[reducible] def tys (ts : List WordLoopMem.type) : List Ty := ts.map type.ty

abbrev TVar (V : Ty → Type) : WordLoopMem.type → Type := fun t => V t.ty
abbrev TLabel (L : List Ty → Type) : List WordLoopMem.type → Type := fun ts => L (tys ts)
abbrev TUnit : List WordLoopMem.type → Type := fun _ => Unit
abbrev TFn : List WordLoopMem.type → WordLoopMem.type → Type := fun _ _ => Sym

def toArgs {V : Ty → Type} :
    (ts : List WordLoopMem.type) → vars (TVar V) ts → Tup (Arg V) (tys ts)
  | [], () => ()
  | _ :: ts, (x, xs) => (.var x, toArgs ts xs)

def ofTup {V : Ty → Type} :
    (ts : List WordLoopMem.type) → Tup V (tys ts) → vars (TVar V) ts
  | [], () => ()
  | _ :: ts, (x, xs) => (x, ofTup ts xs)

def toTup (ts : List WordLoopMem.type) (a : vars type.Interp ts) : Tup Val (tys ts) :=
  vals (toArgs ts a)

/-! ## 2. Operation, Body, and Single-Pass Module Lowering -/

/-- Exact value `Op.toT` computes in `LeanQbe.T` (shift amounts masked mod 64). -/
def Op.evalT {t : WordLoopMem.type} :
    (argts : List WordLoopMem.type) → Op argts t → vars type.Interp argts → t.Interp
  | _, .const c, () => c
  | _, .add, (a, b, ()) => a + b
  | _, .ceq, (a, b, ()) => if a = b then 1 else 0
  | _, .cult, (a, b, ()) => if a < b then 1 else 0
  | _, .shl, (a, b, ()) => a <<< (b.toNat % 64)
  | _, .lshr, (a, b, ()) => a >>> (b.toNat % 64)

def Op.toT {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : WordLoopMem.type} :
    (argts : List WordLoopMem.type) → Op argts t → vars (TVar V) argts →
    (TVar V t → Expr V L rs) → Expr V L rs
  | _, .const c, (), k => .let_ (op1 (.copy i64) (.imm c)) fun r => k r.1
  | _, .add, (a, b, ()), k => .let_ (op2 (.add i64) (.var a) (.var b)) fun r => k r.1
  | _, .ceq, (a, b, ()), k =>
      .let_ (op2 (.eq i64) (.var a) (.var b)) fun c =>
      .let_ (op1 (.ofBool 64) (.var c.1)) fun r => k r.1
  | _, .cult, (a, b, ()), k =>
      .let_ (op2 (.ult i64) (.var a) (.var b)) fun c =>
      .let_ (op1 (.ofBool 64) (.var c.1)) fun r => k r.1
  | _, .shl, (a, b, ()), k => .let_ (op2 (.shl i64) (.var a) (.var b)) fun r => k r.1
  | _, .lshr, (a, b, ()), k => .let_ (op2 (.lshr i64) (.var a) (.var b)) fun r => k r.1

def MemOp.toT {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {ts : List WordLoopMem.type} :
    (argts : List WordLoopMem.type) → MemOp argts ts → vars (TVar V) argts →
    (vars (TVar V) ts → Expr V L rs) → Expr V L rs
  | _, .load, (a, ()), k => .load i64 (.var a) fun v => k (v, ())
  | _, .store, (a, v, ()), k => .store (t := i64) (.var v) (.var a) (k ())
  | _, .load8, (a, ()), k =>
      .load i8 (.var a) fun b =>
      .let_ (op1 (.zext 8 64) (.var b)) fun v => k (v.1, ())
  | _, .store8, (a, v, ()), k =>
      .let_ (op1 (.trunc 64 8) (.var v)) fun b =>
      .store (t := i8) (.var b.1) (.var a) (k ())

def Body.toT {V : Ty → Type} {L : List Ty → Type} {t : WordLoopMem.type} :
    Body (TVar V) (TLabel L) TFn t → Expr V L [t.ty]
  | .ret v => .ret (.var v, ())
  | .call (l_d := l_d) (t' := t') f x k =>
      .call f (as := tys l_d) (bs := [t'.ty]) (toArgs l_d x) fun r => Body.toT (k r.1)
  | .letin argts args op k => Op.toT argts op args fun r => Body.toT (k r)
  | .memop argts args op k => MemOp.toT argts op args fun r => Body.toT (k r)
  | .ifnz c e_t e_f =>
      .let_ (op2 (.ne i64) (.var c) (.imm (0 : BitVec 64))) fun nz =>
      .jnz (.var nz.1) (Body.toT e_t) (Body.toT e_f)
  | .goto (t' := ts) arg l => .jump l (toArgs ts arg)
  | .loop (t_c := t_c) (t_b := t_b) init body after =>
      .group (sig := [tys t_c, tys t_b])
        (fun Js => .cons (fun xs => Body.toT (body Js.1 Js.2.1 (ofTup t_c xs)))
          (.cons (fun xs => Body.toT (after (ofTup t_b xs))) .nil))
        (fun Js => .jump Js.1 (toArgs t_c init))
  | .unreach => .hlt

section ModuleLayout
variable {sig : List FnTy}

/-- Single-pass static layout of a `WordLoopMem` module: global addresses, concatenated initial
global bytes, function signatures, and exported symbol names. -/
structure Layout (sig : List FnTy) where
  addrs : List (BitVec 64)
  bytes : List UInt8
  sigs : List FnTy
  exports : fns TFn sig

def Module.layout {L : List WordLoopMem.type → Type} :
    Nat → Nat → Module (TVar Val) L TFn sig → Layout sig
  | used, j, .letconst argts args op k =>
      Module.layout used j (k (Op.evalT argts op args))
  | used, j, .letmemUninit size k =>
      let a := BitVec.ofNat 64 used
      let r := Module.layout (used + size.toNat) j (k a)
      { r with addrs := a :: r.addrs, bytes := List.replicate size.toNat 0 ++ r.bytes }
  | used, j, .letmemLiteral b k =>
      let a := BitVec.ofNat 64 used
      let r := Module.layout (used + b.size) j (k a)
      { r with addrs := a :: r.addrs, bytes := b.data.toList ++ r.bytes }
  | used, j, .letfn (t_r := t_r) argts _ k =>
      let r := Module.layout used (j + 1) (k (fnSym j))
      { r with sigs := (argts, t_r) :: r.sigs }
  | _, _, .export_ fs => { addrs := [], bytes := [], sigs := [], exports := fs }

/-- Translated IR body of function index `i`, materializing enclosing `letconst` ops and
precomputed static global addresses `addrs`. -/
def Module.fnBody {V : Ty → Type} {L : List Ty → Type}
    (as : List WordLoopMem.type) (t : WordLoopMem.type) (xs : Tup V (tys as)) (i : Nat) :
    Nat → List (BitVec 64) → Module (TVar V) (TLabel L) TFn sig → Expr V L [t.ty]
  | j, addrs, .letconst argts args op k =>
      Op.toT argts op args fun r => Module.fnBody as t xs i j addrs (k r)
  | j, a :: addrs, .letmemUninit _ k =>
      .let_ (op1 (.copy i64) (.imm a)) fun r => Module.fnBody as t xs i j addrs (k r.1)
  | _, [], .letmemUninit _ _ => .hlt
  | j, a :: addrs, .letmemLiteral _ k =>
      .let_ (op1 (.copy i64) (.imm a)) fun r => Module.fnBody as t xs i j addrs (k r.1)
  | _, [], .letmemLiteral _ _ => .hlt
  | j, addrs, .letfn (t_r := t_r) argts f k =>
      if j = i then
        if h : argts = as ∧ t_r = t then h.2 ▸ Body.toT (f (ofTup argts (h.1 ▸ xs))) else .hlt
      else Module.fnBody as t xs i (j + 1) addrs (k (fnSym j))
  | _, _, .export_ _ => .hlt

/-- Lower a closed parametric `WordLoopMem` module to `LeanQbe.T.Module`. -/
def toT (m : PModuleTy sig) : LeanQbe.T.Module :=
  let lay := Module.layout 0 0 (m (TVar Val) TUnit TFn)
  { fns := lay.sigs.zipIdx.map fun ((as, t), i) =>
      ⟨fnSym i, tys as, [t.ty],
        fun V L xs => Module.fnBody as t xs i 0 lay.addrs (m (TVar V) (TLabel L) TFn)⟩ }

/-- Initial global memory `ByteArray` for `m` (contiguously laid out from address `0#64`). -/
def globBytes (m : PModuleTy sig) : ByteArray :=
  ByteArray.mk (Module.layout 0 0 (m (TVar Val) TUnit TFn)).bytes.toArray

/-- Exported entry symbol name for a 3-ByteArray module. -/
def entrySym (m : PModuleTy byteArraySig) : Sym :=
  (Module.layout 0 0 (m (TVar Val) TUnit TFn)).exports.1

end ModuleLayout

/-! ## 3. Memory & Byte Bridge Lemmas (`WordLoopMem` ↔ `Kraken`/`LeanQbe.T`) -/

theorem ofBytes_eq (bs : List UInt8) : WordLoopMem.ofBytes bs = Int.ofBytes bs := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [WordLoopMem.ofBytes_cons, Int.ofBytes_cons, ih]

theorem toBytes_eq (n : Nat) (v : Int) : WordLoopMem.toBytes n v = Int.toBytes n v := by
  induction n generalizing v with
  | zero => rfl
  | succ _ ih => simp only [WordLoopMem.toBytes, Int.toBytes, WordLoopMem.intTake, Int.take, ih]

theorem atBytes_eq {w : Nat} (bs : List UInt8) (a : BitVec w) (hw : bs.length ≤ 2 ^ w) :
    WordLoopMem.atBytes bs a = bs.At a := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [WordLoopMem.get?_atBytes bs a k hw, get?_At bs a k hw]

theorem loadBytes_eq (m : Mem 64) (a : BitVec 64) (n : Nat) :
    WordLoopMem.loadBytes m a n = _root_.Mem.loadBytes m a n := by
  rw [LeanQbe.T.mem_loadBytes_def]; rfl

theorem loadInt_eq (m : Mem 64) (a : BitVec 64) (n : Nat) :
    WordLoopMem.loadInt m a n = _root_.Mem.loadInt m a n := by
  rw [LeanQbe.T.mem_loadInt_def, ← loadBytes_eq]
  unfold WordLoopMem.loadInt
  cases WordLoopMem.loadBytes m a n with
  | none => rfl
  | some _ => simp [ofBytes_eq]

theorem storeInt_eq (m : Mem 64) (a : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 64) (v : Int) :
    WordLoopMem.storeInt m a n v = _root_.Mem.storeInt m a n v := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def, ← toBytes_eq,
    ← atBytes_eq _ _ (by rw [WordLoopMem.toBytes_length]; exact hn)]
  rfl

theorem loadVal_i64_of_loadInt {m : Mem 64} {a : BitVec 64} {x : Int}
    (h : WordLoopMem.loadInt m a 8 = some x) :
    LeanQbe.T.loadVal m i64 a = some (BitVec.ofInt 64 x) := by
  rw [loadInt_eq] at h
  dsimp only [LeanQbe.T.loadVal, Ty.bytes, Ty.size]
  change (_root_.Mem.loadInt m a 8).bind _ = _; rw [h]; rfl

theorem loadVal_i8_of_loadInt {m : Mem 64} {a : BitVec 64} {x : Int}
    (h : WordLoopMem.loadInt m a 1 = some x) :
    LeanQbe.T.loadVal m i8 a = some (BitVec.ofInt 8 x) := by
  rw [loadInt_eq] at h
  dsimp only [LeanQbe.T.loadVal, Ty.bytes, Ty.size]
  change (_root_.Mem.loadInt m a 1).bind _ = _; rw [h]; rfl

theorem zext_ofInt_8_64_of_loadInt {m : Mem 64} {a : BitVec 64} {x : Int}
    (h : WordLoopMem.loadInt m a 1 = some x) :
    (BitVec.ofInt 8 x).setWidth 64 = BitVec.ofInt 64 x := by
  unfold WordLoopMem.loadInt at h
  cases hb : WordLoopMem.loadBytes m a 1 with
  | none => rw [hb] at h; cases h
  | some bs =>
    rw [hb] at h; cases h
    have hlen := WordLoopMem.loadBytes_length hb
    rcases bs with _ | ⟨b, _ | _⟩
    · cases hlen
    · rw [WordLoopMem.ofBytes_singleton]
      apply BitVec.eq_of_toNat_eq
      have hblt : b.toNat < 256 := b.toBitVec.isLt
      simp [BitVec.toNat_setWidth]
    · cases hlen

theorem storeMem_i64_eq (m : Mem 64) (a v : BitVec 64) :
    LeanQbe.T.storeMem m i64 a v = WordLoopMem.storeInt m a 8 v.toInt := by
  rw [storeInt_eq m a 8 (by decide)]
  dsimp only [LeanQbe.T.storeMem, Ty.bytes, Ty.size, LeanQbe.T.toBits]
  change _root_.Mem.storeInt m a 8 (v.setWidth 64).toInt = _
  rw [BitVec.setWidth_eq]

theorem storeMem_i8_eq (m : Mem 64) (a v : BitVec 64) :
    LeanQbe.T.storeMem m i8 a (v.setWidth 8) = WordLoopMem.storeInt m a 1 v.toInt := by
  rw [storeInt_eq m a 1 (by decide)]
  dsimp only [LeanQbe.T.storeMem, Ty.bytes, Ty.size, LeanQbe.T.toBits]
  change _root_.Mem.storeInt m a 1 ((v.setWidth 8).setWidth 8).toInt = _
  rw [BitVec.setWidth_eq, LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeInt_def,
    ← toBytes_eq, ← toBytes_eq, WordLoopMem.toBytes_one_trunc]

/-! ## 4. Universal `LeanQbe.T.Wf`, `callsOk`, and `namesNodup` from `mod.Wf` -/

section UniversalWf

private theorem forall_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ p ∈ xs, P p) : ∀ p ∈ x :: xs, P p :=
  fun _ hp => (List.mem_cons.mp hp).elim (· ▸ hx) (hxs _)

private theorem forall_append {α : Type} {P : α → Prop} {xs ys : List α}
    (hxs : ∀ p ∈ xs, P p) (hys : ∀ p ∈ ys, P p) : ∀ p ∈ xs ++ ys, P p :=
  fun _ hp => (List.mem_append.mp hp).elim (hxs _) (hys _)

private theorem toArgs_argRel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {Gv : VarCtx (TVar V₁) (TVar V₂)}
    (hGv : ∀ p ∈ Gv, ⟨p.1.ty, p.2.1, p.2.2⟩ ∈ G) :
    ∀ {ts : List WordLoopMem.type} {xs₁ : vars (TVar V₁) ts} {xs₂ : vars (TVar V₂) ts},
      VarsInCtx Gv ts xs₁ xs₂ → TRel (ArgRel G) (toArgs ts xs₁) (toArgs ts xs₂)
  | [], (), (), _ => .nil
  | _ :: _, (_, _), (_, _), ⟨hx, hxs⟩ => .cons (.var (hGv _ hx)) (toArgs_argRel hGv hxs)

private theorem zipVars_ofTup_mem {V₁ V₂ : Ty → Type} :
    ∀ {ts : List WordLoopMem.type} (xs₁ : Tup V₁ (tys ts)) (xs₂ : Tup V₂ (tys ts)) p,
      p ∈ zipVars ts (ofTup ts xs₁) (ofTup ts xs₂) →
      ⟨p.1.ty, p.2.1, p.2.2⟩ ∈ LeanQbe.T.Tup.zip xs₁ xs₂
  | [], (), (), _, hp => nomatch hp
  | _ :: _, (_, xs₁), (_, xs₂), p, hp =>
      (List.mem_cons.mp hp).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (zipVars_ofTup_mem xs₁ xs₂ p h))

private theorem op_toT_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {Gv : VarCtx (TVar V₁) (TVar V₂)}
    (hGv : ∀ p ∈ Gv, ⟨p.1.ty, p.2.1, p.2.2⟩ ∈ G)
    {t' : WordLoopMem.type} {argts : List WordLoopMem.type} (op : Op argts t')
    {args₁ : vars (TVar V₁) argts} {args₂ : vars (TVar V₂) argts}
    (hargs : VarsInCtx Gv argts args₁ args₂)
    {k₁ : TVar V₁ t' → Expr V₁ L₁ rs} {k₂ : TVar V₂ t' → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} (r₁ : TVar V₁ t') (r₂ : TVar V₂ t'),
      (∀ q ∈ G, q ∈ G') → ⟨t'.ty, r₁, r₂⟩ ∈ G' → LeanQbe.T.Wf G' D (k₁ r₁) (k₂ r₂)) :
    LeanQbe.T.Wf G D (Op.toT argts op args₁ k₁) (Op.toT argts op args₂ k₂) := by
  cases op with
  | const c =>
    rcases args₁ with ⟨⟩; rcases args₂ with ⟨⟩
    exact .let_ (.mk _ (.cons (.imm (t := i64) c) .nil)) fun r₁ r₂ =>
      hk r₁.1 r₂.1 (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self
  | add | shl | lshr =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    obtain ⟨ha, hb, _⟩ := hargs
    exact .let_ (.mk _ (.cons (.var (hGv _ ha)) (.cons (.var (hGv _ hb)) .nil))) fun r₁ r₂ =>
      hk r₁.1 r₂.1 (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self
  | ceq | cult =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    obtain ⟨ha, hb, _⟩ := hargs
    refine .let_ (.mk _ (.cons (.var (hGv _ ha)) (.cons (.var (hGv _ hb)) .nil))) fun _ _ => ?_
    exact .let_ (.mk _ (.cons (.var List.mem_cons_self) .nil)) fun r₁ r₂ =>
      hk r₁.1 r₂.1 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) List.mem_cons_self

private theorem memOp_toT_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {Gv : VarCtx (TVar V₁) (TVar V₂)}
    (hGv : ∀ p ∈ Gv, ⟨p.1.ty, p.2.1, p.2.2⟩ ∈ G)
    {ts argts : List WordLoopMem.type} (op : MemOp argts ts)
    {args₁ : vars (TVar V₁) argts} {args₂ : vars (TVar V₂) argts}
    (hargs : VarsInCtx Gv argts args₁ args₂)
    {k₁ : vars (TVar V₁) ts → Expr V₁ L₁ rs} {k₂ : vars (TVar V₂) ts → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} (r₁ : vars (TVar V₁) ts) (r₂ : vars (TVar V₂) ts),
      (∀ q ∈ G, q ∈ G') →
      (∀ p ∈ zipVars ts r₁ r₂, ⟨p.1.ty, p.2.1, p.2.2⟩ ∈ G') →
      LeanQbe.T.Wf G' D (k₁ r₁) (k₂ r₂)) :
    LeanQbe.T.Wf G D (MemOp.toT argts op args₁ k₁) (MemOp.toT argts op args₂ k₂) := by
  cases op with
  | load =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; obtain ⟨ha, _⟩ := hargs
    exact .load i64 (.var (hGv _ ha)) fun v₁ v₂ =>
      hk (v₁, ()) (v₂, ()) (fun _ h => List.mem_cons_of_mem _ h)
        (forall_cons List.mem_cons_self fun _ hp => nomatch hp)
  | store =>
    rcases args₁ with ⟨a₁, v₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, v₂, ⟨⟩⟩; obtain ⟨ha, hv, _⟩ := hargs
    exact .store (.var (hGv _ hv)) (.var (hGv _ ha))
      (hk () () (fun _ h => h) (fun _ hp => nomatch hp))
  | load8 =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; obtain ⟨ha, _⟩ := hargs
    refine .load i8 (.var (hGv _ ha)) fun _ _ => ?_
    exact .let_ (.mk _ (.cons (.var List.mem_cons_self) .nil)) fun v₁ v₂ =>
      hk (v₁.1, ()) (v₂.1, ()) (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (forall_cons List.mem_cons_self fun _ hp => nomatch hp)
  | store8 =>
    rcases args₁ with ⟨a₁, v₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, v₂, ⟨⟩⟩; obtain ⟨ha, hv, _⟩ := hargs
    refine .let_ (.mk _ (.cons (.var (hGv _ hv)) .nil)) fun _ _ => ?_
    exact .store (.var List.mem_cons_self) (.var (List.mem_cons_of_mem _ (hGv _ ha)))
      (hk () () (fun _ h => List.mem_cons_of_mem _ h) (fun _ hp => nomatch hp))

theorem Body.Wf.toT_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {t : WordLoopMem.type}
    {Gv : VarCtx (TVar V₁) (TVar V₂)} {Gl : LblCtx (TLabel L₁) (TLabel L₂)}
    {Gf : FnCtx TFn TFn}
    {b₁ : Body (TVar V₁) (TLabel L₁) TFn t} {b₂ : Body (TVar V₂) (TLabel L₂) TFn t}
    (hwf : Body.Wf Gv Gl Gf b₁ b₂) :
    ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂},
      (∀ p ∈ Gv, ⟨p.1.ty, p.2.1, p.2.2⟩ ∈ G) →
      (∀ p ∈ Gl, ⟨tys p.1, p.2.1, p.2.2⟩ ∈ D) →
      (∀ p ∈ Gf, p.2.2.1 = p.2.2.2) →
      LeanQbe.T.Wf G D (Body.toT b₁) (Body.toT b₂) := by
  induction hwf with
  | ret hv => exact fun hGv _ _ => .ret (.cons (.var (hGv _ hv)) .nil)
  | call hf hx _ ih =>
    intro G D hGv hGl hGf
    cases hGf _ hf
    exact .call _ (toArgs_argRel hGv hx) fun r₁ r₂ =>
      ih r₁.1 r₂.1 (forall_cons List.mem_cons_self fun p hp => List.mem_cons_of_mem _ (hGv p hp))
        hGl hGf
  | letin hx _ ih =>
    intro G D hGv hGl hGf
    exact op_toT_wf hGv _ hx fun r₁ r₂ hsub hr =>
      ih r₁ r₂ (forall_cons hr fun p hp => hsub _ (hGv p hp)) hGl hGf
  | memop hx _ ih =>
    intro G D hGv hGl hGf
    exact memOp_toT_wf hGv _ hx fun r₁ r₂ hsub hr =>
      ih r₁ r₂ (forall_append hr fun p hp => hsub _ (hGv p hp)) hGl hGf
  | ifnz hc _ _ iha ihb =>
    intro G D hGv hGl hGf
    refine .let_ (.mk _ (.cons (.var (hGv _ hc)) (.cons (.imm (t := i64) 0#64) .nil)))
      fun _ _ => .jnz (.var List.mem_cons_self)
        (iha (fun p hp => List.mem_cons_of_mem _ (hGv p hp)) hGl hGf)
        (ihb (fun p hp => List.mem_cons_of_mem _ (hGv p hp)) hGl hGf)
  | goto hx hl => exact fun hGv hGl _ => .jump (hGl _ hl) (toArgs_argRel hGv hx)
  | loop hx _ _ ihb iha =>
    intro G D hGv hGl hGf
    refine .group (fun Js₁ Js₂ => .cons (fun xs₁ xs₂ => ?_) (.cons (fun xs₁ xs₂ => ?_) .nil))
      (fun _ _ => .jump List.mem_cons_self (toArgs_argRel hGv hx))
    · exact ihb Js₁.1 Js₂.1 Js₁.2.1 Js₂.2.1 (ofTup _ xs₁) (ofTup _ xs₂)
        (forall_append (fun p hp => List.mem_append_left _ (zipVars_ofTup_mem xs₁ xs₂ p hp))
          (fun p hp => List.mem_append_right _ (hGv p hp)))
        (forall_cons List.mem_cons_self (forall_cons (List.mem_cons_of_mem _ List.mem_cons_self)
          fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hGl p hp)))) hGf
    · exact iha (ofTup _ xs₁) (ofTup _ xs₂)
        (forall_append (fun p hp => List.mem_append_left _ (zipVars_ofTup_mem xs₁ xs₂ p hp))
          (fun p hp => List.mem_append_right _ (hGv p hp)))
        (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hGl p hp))) hGf
  | unreach => exact fun _ _ _ => .hlt

theorem Module.Wf.fnBody_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {sig : List FnTy}
    {Gv : VarCtx (TVar V₁) (TVar V₂)} {Gf : FnCtx TFn TFn}
    {m₁ : Module (TVar V₁) (TLabel L₁) TFn sig}
    {m₂ : Module (TVar V₂) (TLabel L₂) TFn sig}
    (hwf : Module.Wf Gv Gf m₁ m₂) :
    ∀ {as t} {xs₁ : Tup V₁ (tys as)} {xs₂ : Tup V₂ (tys as)}
      {G : Ctx V₁ V₂} (i j : Nat) (addrs : List (BitVec 64)),
      (∀ p ∈ Gv, ⟨p.1.ty, p.2.1, p.2.2⟩ ∈ G) →
      (∀ p ∈ Gf, p.2.2.1 = p.2.2.2) →
      (∀ p ∈ LeanQbe.T.Tup.zip xs₁ xs₂, p ∈ G) →
      LeanQbe.T.Wf G []
        (Module.fnBody as t xs₁ i j addrs m₁)
        (Module.fnBody as t xs₂ i j addrs m₂) := by
  induction hwf with
  | letconst hx _ ih =>
    intro as t xs₁ xs₂ G i j addrs hGv hGf hxs
    exact op_toT_wf hGv _ hx fun r₁ r₂ hsub hr =>
      ih r₁ r₂ i j addrs (forall_cons hr fun p hp => hsub _ (hGv p hp)) hGf
        (fun p hp => hsub p (hxs p hp))
  | letmemUninit _ _ ih =>
    intro as t xs₁ xs₂ G i j addrs hGv hGf hxs
    cases addrs with
    | nil => exact .hlt
    | cons a rest =>
      exact .let_ (.mk _ (.cons (.imm (t := i64) a) .nil)) fun r₁ r₂ =>
        ih r₁.1 r₂.1 i j rest
          (forall_cons List.mem_cons_self fun p hp => List.mem_cons_of_mem _ (hGv p hp))
          hGf (fun p hp => List.mem_cons_of_mem _ (hxs p hp))
  | letmemLiteral _ ih =>
    intro as t xs₁ xs₂ G i j addrs hGv hGf hxs
    cases addrs with
    | nil => exact .hlt
    | cons a rest =>
      exact .let_ (.mk _ (.cons (.imm (t := i64) a) .nil)) fun r₁ r₂ =>
        ih r₁.1 r₂.1 i j rest
          (forall_cons List.mem_cons_self fun p hp => List.mem_cons_of_mem _ (hGv p hp))
          hGf (fun p hp => List.mem_cons_of_mem _ (hxs p hp))
  | @letfn _ _ t_r argts _ _ _ _ hf _ ih =>
    intro as t xs₁ xs₂ G i j addrs hGv hGf hxs
    dsimp only [Module.fnBody]
    split
    · split
      · next heq =>
        rcases heq with ⟨rfl, rfl⟩
        exact (hf (ofTup argts xs₁) (ofTup argts xs₂)).toT_wf
          (forall_append (fun p hp => hxs _ (zipVars_ofTup_mem xs₁ xs₂ p hp)) hGv)
          (fun _ hp => nomatch hp) hGf
      · exact .hlt
    · exact ih (fnSym j) (fnSym j) i (j + 1) addrs hGv
        (fun p hp => (List.mem_cons.mp hp).elim (· ▸ rfl) (hGf p)) hxs
  | export_ _ => exact fun _ _ _ _ _ _ => .hlt

/-- Every function in `toT m` is well-formed (`LeanQbe.T.Fn.Wf`) whenever `m.Wf`. -/
theorem toT_wf {sig : List FnTy} {m : PModuleTy sig} (hwf : m.Wf) :
    ∀ fn ∈ (toT m).fns, fn.Wf := by
  intro fn hfn
  simp only [toT, List.mem_map] at hfn
  obtain ⟨⟨⟨as, t⟩, i⟩, _, rfl⟩ := hfn
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  exact (hwf (TVar V₁) (TVar V₂) (TLabel L₁) (TLabel L₂) TFn TFn).fnBody_wf
    i 0 _ (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => hp)

/-! ### Universal `callsOk` Acyclicity and `namesNodup` -/

private theorem op_toT_callsOk {rs : List Ty} {allowed : List SigEntry}
    {t' : WordLoopMem.type} {argts : List WordLoopMem.type} (op : Op argts t')
    (args : vars (TVar (fun _ => Unit)) argts)
    (k : TVar (fun _ => Unit) t' → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : (k ()).callsOk allowed []) :
    (Op.toT argts op args k).callsOk allowed [] := by
  cases op with
  | const => rcases args with ⟨⟩; exact hk
  | add | ceq | cult | shl | lshr => rcases args with ⟨_, _, ⟨⟩⟩; exact hk

private theorem memOp_toT_callsOk {rs : List Ty} {allowed : List SigEntry}
    {ts argts : List WordLoopMem.type} (op : MemOp argts ts)
    (args : vars (TVar (fun _ => Unit)) argts)
    (k : vars (TVar (fun _ => Unit)) ts → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ u, (k u).callsOk allowed []) :
    (MemOp.toT argts op args k).callsOk allowed [] := by
  cases op with
  | load | load8 => rcases args with ⟨_, ⟨⟩⟩; exact hk _
  | store | store8 => rcases args with ⟨_, _, ⟨⟩⟩; exact hk ()

private theorem Body.Wf.toT_callsOk {t : WordLoopMem.type} {allowed : List SigEntry}
    {Gv : VarCtx (TVar (fun _ => Unit)) (TVar Val)}
    {Gl : LblCtx (TLabel (fun _ => Unit)) TUnit}
    {Gf : FnCtx TFn TFn}
    {b₁ : Body (TVar (fun _ => Unit)) (TLabel (fun _ => Unit)) TFn t}
    {b₂ : Body (TVar Val) TUnit TFn t}
    (hwf : Body.Wf Gv Gl Gf b₁ b₂)
    (hGf : ∀ p ∈ Gf, (p.2.2.1, tys p.1, [p.2.1.ty]) ∈ allowed) :
    (Body.toT b₁).callsOk allowed [] := by
  induction hwf with
  | ret _ | goto _ _ | unreach => trivial
  | call hf _ _ ih => exact ⟨hGf _ hf, ih () 0#64 hGf⟩
  | letin _ _ ih => exact op_toT_callsOk _ _ _ (ih () 0#64 hGf)
  | memop _ _ ih => exact memOp_toT_callsOk _ _ _ (fun u => ih u (defaultVars _) hGf)
  | ifnz _ _ _ iha ihb => exact ⟨iha hGf, ihb hGf⟩
  | loop _ _ _ ihb iha =>
    exact ⟨⟨ihb () () () () (ofTup _ (Tup.units _)) (defaultVars _) hGf,
      iha (ofTup _ (Tup.units _)) (defaultVars _) hGf, trivial⟩, trivial⟩
where
  defaultVars : (ts : List WordLoopMem.type) → vars (TVar Val) ts
    | [] => ()
    | .word :: ts => (0#64, defaultVars ts)

private theorem fnBody_hlt_of_lt {sig : List FnTy} {allowed : List SigEntry}
    {as t} {xs : Tup (fun _ => Unit) (tys as)} {i : Nat}
    (m : Module (TVar (fun _ => Unit)) (TLabel (fun _ => Unit)) TFn sig) :
    ∀ {j : Nat} {addrs : List (BitVec 64)},
      i < j → (Module.fnBody as t xs i j addrs m).callsOk allowed [] := by
  induction m with
  | letconst _ args op _ ih => exact fun hlt => op_toT_callsOk op args _ (ih () hlt)
  | letmemUninit _ _ ih =>
    intro j addrs hlt; cases addrs with | nil => trivial | cons _ _ => exact ih () hlt
  | letmemLiteral _ _ ih =>
    intro j addrs hlt; cases addrs with | nil => trivial | cons _ _ => exact ih () hlt
  | letfn _ _ _ ih =>
    intro j addrs hlt
    dsimp only [Module.fnBody]; rw [ite_eq_right (by omega)]; exact ih (fnSym j) (by omega)
  | export_ _ => exact fun _ => trivial

private theorem Module.Wf.fnBody_callsOk {sig : List FnTy} {allowed : List SigEntry}
    {Gv : VarCtx (TVar (fun _ => Unit)) (TVar Val)} {Gf : FnCtx TFn TFn}
    {m₁ : Module (TVar (fun _ => Unit)) (TLabel (fun _ => Unit)) TFn sig}
    {m₂ : Module (TVar Val) TUnit TFn sig}
    (hwf : Module.Wf Gv Gf m₁ m₂) :
    ∀ {as t} (xs : Tup (fun _ => Unit) (tys as)) (i used j : Nat) (addrs : List (BitVec 64)),
      (∀ p ∈ Gf, (p.2.2.1, tys p.1, [p.2.1.ty]) ∈ allowed) →
      (∀ k s, j + k < i → (Module.layout used j m₂).sigs[k]? = some s →
        (fnSym (j + k), tys s.1, [s.2.ty]) ∈ allowed) →
      (Module.fnBody as t xs i j addrs m₁).callsOk allowed [] := by
  induction hwf with
  | @letconst _ _ _ argts _ args₂ op _ _ _ _ ih =>
    intro as t xs i used j addrs hGf hs
    exact op_toT_callsOk _ _ _ (ih () (Op.evalT argts op args₂) xs i used j addrs hGf hs)
  | @letmemUninit _ _ _ size _ _ _ _ ih =>
    intro as t xs i used j addrs hGf hs
    cases addrs with
    | nil => trivial
    | cons _ rest => exact ih () (BitVec.ofNat 64 used) xs i (used + size.toNat) j rest hGf hs
  | @letmemLiteral _ _ b _ _ _ ih =>
    intro as t xs i used j addrs hGf hs
    cases addrs with
    | nil => trivial
    | cons _ rest => exact ih () (BitVec.ofNat 64 used) xs i (used + b.size) j rest hGf hs
  | @letfn _ _ t_r argts _ _ _ _ hf _ ih =>
    intro as t xs i used j addrs hGf hs
    dsimp only [Module.fnBody]
    by_cases hji : j = i
    · rw [ite_eq_left hji]
      split
      · next heq =>
        rcases heq with ⟨rfl, rfl⟩
        exact (hf (ofTup argts xs) (Body.Wf.toT_callsOk.defaultVars argts)).toT_callsOk hGf
      · trivial
    · rw [ite_eq_right hji]
      by_cases hlt : j < i
      · refine ih (fnSym j) (fnSym j) xs i used (j + 1) addrs
          (forall_cons (by simpa only [Nat.add_zero] using hs 0 (argts, t_r) (by omega) rfl) hGf)
          fun k s hk hget => ?_
        have h1 := hs (k + 1) s (by omega) hget
        rwa [show j + (k + 1) = j + 1 + k by omega] at h1
      · exact fnBody_hlt_of_lt _ (by omega)
  | export_ _ => exact fun _ _ _ _ _ _ _ => trivial

private theorem getElem?_zipIdx_of_some {α : Type} {xs : List α} {k : Nat} {a : α}
    (h : xs[k]? = some a) : xs.zipIdx[k]? = some (a, k) := by
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have ha : xs[k] = a := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h)
  rw [List.getElem?_eq_getElem (by simpa using hlt)]
  simp [ha]

private theorem toT_fn_callsOk {sig : List FnTy} {m : PModuleTy sig} (hwf : m.Wf)
    {pre : List Fn} {fn : Fn} {post : List Fn} (hsplit : (toT m).fns = pre ++ fn :: post) :
    fn.callsOk (pre.map Fn.sig) [] := by
  let lay := Module.layout 0 0 (m (TVar Val) TUnit TFn)
  have hget : (toT m).fns[pre.length]? = some fn := by
    rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hfn_eq : (toT m).fns[pre.length]? =
      (lay.sigs.zipIdx[pre.length]?).map fun ((as, t), i) =>
        ⟨fnSym i, tys as, [t.ty],
          fun V L xs => Module.fnBody as t xs i 0 lay.addrs (m (TVar V) (TLabel L) TFn)⟩ := by
    simp [toT, lay]
  rw [hfn_eq] at hget
  cases hs : lay.sigs[pre.length]? with
  | none =>
    have hnone : lay.sigs.zipIdx[pre.length]? = none := by
      rw [List.getElem?_eq_none_iff] at hs ⊢; simpa using hs
    rw [hnone] at hget; cases hget
  | some s =>
    rw [getElem?_zipIdx_of_some hs] at hget; cases hget
    refine (hwf (TVar (fun _ => Unit)) (TVar Val)
      (TLabel (fun _ => Unit)) TUnit TFn TFn).fnBody_callsOk
      (Tup.units _) pre.length 0 0 lay.addrs (fun _ hp => nomatch hp) fun k sk hk hsk => ?_
    rw [Nat.zero_add] at hk ⊢
    have hfnk : (toT m).fns[k]? =
        some ⟨fnSym k, tys sk.1, [sk.2.ty],
          fun V L xs => Module.fnBody sk.1 sk.2 xs k 0 lay.addrs (m (TVar V) (TLabel L) TFn)⟩ := by
      simp [toT, lay, getElem?_zipIdx_of_some hsk]
    rw [hsplit, List.getElem?_append_left hk] at hfnk
    exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hfnk, rfl⟩

theorem toT_externs {sig : List FnTy} (m : PModuleTy sig) : (toT m).externs = [] := rfl

theorem toT_nodup {sig : List FnTy} (m : PModuleTy sig) : (toT m).namesNodup := by
  dsimp only [LeanQbe.T.Module.namesNodup, LeanQbe.T.Module.names, toT]
  rw [List.map_nil, List.append_nil, List.map_map]
  have hmap : ((Module.layout 0 0 (m (TVar Val) TUnit TFn)).sigs.zipIdx.map
      (Fn.name ∘ fun ((as, t), i) =>
        (⟨fnSym i, tys as, [t.ty],
          fun V L xs => Module.fnBody as t xs i 0
            (Module.layout 0 0 (m (TVar Val) TUnit TFn)).addrs
            (m (TVar V) (TLabel L) TFn)⟩ : Fn))) =
      (List.range (Module.layout 0 0 (m (TVar Val) TUnit TFn)).sigs.length).map fnSym := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_map, Function.comp_def, List.getElem_zipIdx, List.getElem_range]
    simp
  rw [hmap]
  exact List.Pairwise.map fnSym (fun _ _ hne h => hne (fnSym_inj h)) List.nodup_range

end UniversalWf

/-! ## 5. WP Translation Correctness (`Body.toT_wp`, `toT_ok_of_moduleWp`, `toT_ok_of_callSpec`) -/

section Correctness

theorem ofTup_toTup : ∀ (ts : List WordLoopMem.type) (a : vars type.Interp ts),
    ofTup ts (toTup ts a) = a
  | [], () => rfl
  | _ :: ts, (x, xs) => congrArg (Prod.mk x) (ofTup_toTup ts xs)

theorem lshr64_eq (a b : BitVec 64) : WordLoopMem.lshr64 a b = a >>> b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a.isLt)

theorem ofNat_decide (p : Prop) [Decidable p] :
    BitVec.ofNat 64 (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem Op.Wp_evalT {t : WordLoopMem.type} {argts : List WordLoopMem.type} (op : Op argts t)
    (args : vars type.Interp argts) (Q : t.Interp → Prop) (h : op.Wp argts args Q) :
    Q (Op.evalT argts op args) := by
  cases op with
  | const => rcases args with ⟨⟩; exact h
  | add | ceq | cult => rcases args with ⟨_, _, ⟨⟩⟩; exact h
  | shl =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact h _ fun hlt => by dsimp only [Op.evalT]; rw [Nat.mod_eq_of_lt hlt]; rfl
  | lshr =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact h _ fun hlt => by dsimp only [Op.evalT]; rw [Nat.mod_eq_of_lt hlt, lshr64_eq]; rfl

theorem Op.toT_evalT_wp {Γ : Env} {X : XPost} {rs : List Ty} {R : Post rs} {m : Mem 64}
    {t : WordLoopMem.type} {argts : List WordLoopMem.type} (op : Op argts t)
    (args : vars type.Interp argts) {k : TVar Val t → Expr Val Cont rs}
    (hk : LeanQbe.T.wp Γ R X (k (Op.evalT argts op args)) m) :
    LeanQbe.T.wp Γ R X (Op.toT argts op args k) m := by
  cases op with
  | const => rcases args with ⟨⟩; exact hk
  | add | shl | lshr => rcases args with ⟨_, _, ⟨⟩⟩; exact hk
  | ceq =>
    rcases args with ⟨a, b, ⟨⟩⟩
    show LeanQbe.T.wp Γ R X (k (BitVec.ofNat 64 (decide (a = b)).toNat)) m
    rw [ofNat_decide]; exact hk
  | cult =>
    rcases args with ⟨a, b, ⟨⟩⟩
    show LeanQbe.T.wp Γ R X (k (BitVec.ofNat 64 (a.ult b).toNat)) m
    rw [show a.ult b = decide (a < b) from rfl, ofNat_decide]; exact hk

theorem Op.toT_wp {Γ : Env} {X : XPost} {rs : List Ty} {R : Post rs} {m : Mem 64}
    {t : WordLoopMem.type} {argts : List WordLoopMem.type} (op : Op argts t)
    (args : vars type.Interp argts) {Q' : t.Interp → Prop}
    {k : TVar Val t → Expr Val Cont rs} (hop : op.Wp argts args Q')
    (hk : ∀ r, Q' r → LeanQbe.T.wp Γ R X (k r) m) :
    LeanQbe.T.wp Γ R X (Op.toT argts op args k) m :=
  Op.toT_evalT_wp op args (hk _ (Op.Wp_evalT op args Q' hop))

theorem MemOp.toT_wp {Γ : Env} {X : XPost} {rs : List Ty} {R : Post rs} {m : Mem 64}
    {ts argts : List WordLoopMem.type} (op : MemOp argts ts) (args : vars type.Interp argts)
    {Q' : Mem 64 → vars type.Interp ts → Prop}
    {k : vars (TVar Val) ts → Expr Val Cont rs}
    (hop : op.Wp m argts args Q')
    (hk : ∀ m' r, Q' m' r → LeanQbe.T.wp Γ R X (k r) m') :
    LeanQbe.T.wp Γ R X (MemOp.toT argts op args k) m := by
  cases op with
  | load =>
    rcases args with ⟨a, ⟨⟩⟩; obtain ⟨x, hx, hq⟩ := hop
    exact ⟨BitVec.ofInt 64 x, loadVal_i64_of_loadInt hx, hk m _ hq⟩
  | store =>
    rcases args with ⟨a, v, ⟨⟩⟩; obtain ⟨⟨i, hi⟩, hq⟩ := hop
    rw [loadInt_eq] at hi
    exact ⟨⟨i, hi⟩, by rw [storeMem_i64_eq]; exact hk _ () hq⟩
  | load8 =>
    rcases args with ⟨a, ⟨⟩⟩; obtain ⟨x, hx, hq⟩ := hop
    refine ⟨BitVec.ofInt 8 x, loadVal_i8_of_loadInt hx, ?_⟩
    show LeanQbe.T.wp Γ R X (k ((BitVec.ofInt 8 x).setWidth 64, ())) m
    rw [zext_ofInt_8_64_of_loadInt hx]; exact hk m _ hq
  | store8 =>
    rcases args with ⟨a, v, ⟨⟩⟩; obtain ⟨⟨i, hi⟩, hq⟩ := hop
    rw [loadInt_eq] at hi
    refine ⟨⟨i, hi⟩, ?_⟩
    show LeanQbe.T.wp Γ R X (k ()) (LeanQbe.T.storeMem m i8 a (v.setWidth 8))
    rw [storeMem_i8_eq]; exact hk _ () hq

/-- Label soundness invariant: IR continuation `J` accepts every `(a, m)` admitted by `P m a`. -/
def LabelOk : ∀ ts, Pre ts → Cont (tys ts) → Prop :=
  fun ts P J => ∀ m a, P m a → J (toTup ts a) m

structure AnySpec where
  as : List WordLoopMem.type
  t : WordLoopMem.type
  F : FnWp as t

/-- Contract environment giving `fnSym i` its specification `Fs[i]`. -/
def envOf (Fs : List AnySpec) : Env :=
  fun f as bs xs m Q _ =>
    ∃ (i : Nat) (S : AnySpec) (args : vars type.Interp S.as)
      (Q' : Mem 64 → S.t.Interp → Prop),
      Fs[i]? = some S ∧ f = fnSym i ∧ S.F m args Q' ∧
      (⟨as, bs, xs, Q⟩ : (as : List Ty) × (bs : List Ty) × (Tup Val as × Post bs)) =
        ⟨tys S.as, [S.t.ty], toTup S.as args, fun r m' => Q' m' r.1⟩

/-- Function binding soundness: symbol `f` is `fnSym i` with specification `Fs[i] = ⟨as, t, F⟩`. -/
def FnOk (Fs : List AnySpec) : ∀ as t, FnWp as t → Sym → Prop :=
  fun as t F f => ∃ i, Fs[i]? = some ⟨as, t, F⟩ ∧ f = fnSym i

/-- Concrete exported-function witness: `f` is defined in `M.fns` with signature `(tys as, [t.ty])`
and implements `F` under `Env.ofModule M Γ` with zero abnormal exits. -/
def ExportOk (M : LeanQbe.T.Module) (Γ : Env) : ∀ as t, FnWp as t → Sym → Prop :=
  fun as t F f =>
    ∃ fn ∈ M.fns, fn.name = f ∧
      ∃ hsig : fn.as = tys as ∧ fn.rs = [t.ty],
        ∀ m args (Q : Mem 64 → t.Interp → Prop), F m args Q →
          Func.wp (Env.ofModule M Γ) fn.body (hsig.1 ▸ toTup as args) m
            (fun r m' => Q m' (hsig.2 ▸ r).1) (fun _ _ _ _ => False)

theorem Body.toT_wp {Fs : List AnySpec} {X : XPost} {t : WordLoopMem.type}
    {Q : Mem 64 → t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body (TVar Val) (TLabel Cont) TFn t}
    (h : Body.Sim LabelOk (FnOk Fs) b₁ b₂) {m : Mem 64} (hw : Body.Wp m b₁ Q) :
    LeanQbe.T.wp (envOf Fs) (fun (r : Tup Val [t.ty]) m' => Q m' r.1) X (Body.toT b₂) m := by
  induction h generalizing m with
  | ret => cases hw with | ret hq => exact hq
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    obtain ⟨i, hi, rfl⟩ := hf
    exact ⟨_, fun _ _ _ _ => False, ⟨i, _, _, _, hi, rfl, hfx, rfl⟩,
      fun r m' hr => ih r.1 (hk m' r.1 hr), fun _ _ _ _ h => h.elim⟩
  | letin _ ih => cases hw with | letin hop hk => exact Op.toT_wp _ _ hop fun r hr => ih r (hk r hr)
  | memop _ ih =>
    cases hw with | memop hop hk => exact MemOp.toT_wp _ _ hop fun m' r hr => ih r (hk m' r hr)
  | ifnz _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    exact ⟨fun hc => iha (ht (of_decide_eq_true hc)),
      fun hc => ihb (hf (Decidable.of_not_not (of_decide_eq_false hc)))⟩
  | goto hl => cases hw with | goto hp => exact hl m _ hp
  | @loop t_c t_b _ _ body₂ _ after₂ _ _ ihbody ihafter =>
    intro Js ⟨hc, hb, _⟩
    refine Body.Wp.loop_induction (motive := fun m_cur a => Js.1 (toTup t_c a) m_cur) ?_ hw
    intro P_c P_b m_cur a hbody ih hafter
    have hbreak : LabelOk t_b P_b Js.2.1 := fun m_b b hb' => hb _ m_b (by
      show LeanQbe.T.wp (envOf Fs) _ X (Body.toT (after₂ (ofTup t_b (toTup t_b b)))) m_b
      rw [ofTup_toTup]; exact ihafter b (hafter m_b b hb'))
    refine hc _ m_cur ?_
    show LeanQbe.T.wp (envOf Fs) _ X (Body.toT (body₂ Js.1 Js.2.1 (ofTup t_c (toTup t_c a)))) m_cur
    rw [ofTup_toTup]; exact ihbody _ _ _ _ ih hbreak a hbody
  | unreach => cases hw

private theorem fnsRel_eq {F : List WordLoopMem.type → WordLoopMem.type → Type} :
    ∀ {sig : List FnTy} {fs₁ fs₂ : fns F sig},
      FnsRel (fun _ _ f₁ f₂ => f₁ = f₂) sig fs₁ fs₂ → fs₁ = fs₂
  | [], (), (), .nil => rfl
  | (_, _) :: _, (_, _), (_, _), .cons h hf => Prod.ext h (fnsRel_eq hf)

private theorem fnsRel_mono {F₁ F₂ : List WordLoopMem.type → WordLoopMem.type → Type}
    {R₁ R₂ : ∀ as t, F₁ as t → F₂ as t → Prop} (himp : ∀ as t a b, R₁ as t a b → R₂ as t a b) :
    ∀ {sig : List FnTy} {fs₁ : fns F₁ sig} {fs₂ : fns F₂ sig},
      FnsRel R₁ sig fs₁ fs₂ → FnsRel R₂ sig fs₁ fs₂
  | [], (), (), .nil => .nil
  | (_, _) :: _, (_, _), (_, _), .cons h hf => .cons (himp _ _ _ _ h) (fnsRel_mono himp hf)

theorem Module.Sim.layout_eq {L₁ L₂ : List WordLoopMem.type → Type} {sig : List FnTy}
    {m₁ : Module (TVar Val) L₁ TFn sig} {m₂ : Module (TVar Val) L₂ TFn sig}
    (h : Module.Sim (fun _ _ f₁ f₂ => f₁ = f₂) m₁ m₂) :
    ∀ used j, Module.layout used j m₁ = Module.layout used j m₂ := by
  induction h with
  | letconst _ ih => exact fun used j => ih _ used j
  | letmemUninit _ ih => intro used j; dsimp only [Module.layout]; rw [ih _ (used + _) j]
  | letmemLiteral _ ih => intro used j; dsimp only [Module.layout]; rw [ih _ (used + _) j]
  | letfn _ _ ih => intro used j; dsimp only [Module.layout]; rw [ih _ _ rfl used (j + 1)]
  | export_ hfs => intro _ _; dsimp only [Module.layout]; rw [fnsRel_eq hfs]

/-- `Module.Wp` specialized to the concrete `Op.evalT` + base-0 contiguous global layout,
recording the list `Fs` of `letfn` specifications in order. -/
def Module.WpWith {sig : List FnTy} (Q : Nat → Mem 64 → fns FnWp sig → Prop) :
    Nat → Mem 64 → List AnySpec → Module type.Interp Pre FnWp sig → Prop
  | used, mem, Fs, .letconst argts args op k =>
      Module.WpWith Q used mem Fs (k (Op.evalT argts op args))
  | used, mem, Fs, .letmemUninit size k =>
      let a := BitVec.ofNat 64 used
      used + size.toNat < 2 ^ 64 ∧
      Module.WpWith Q (used + size.toNat)
        (mem.union (WordLoopMem.atBytes (List.replicate size.toNat 0) a)) Fs (k a)
  | used, mem, Fs, .letmemLiteral b k =>
      let a := BitVec.ofNat 64 used
      used + b.size < 2 ^ 64 ∧
      Module.WpWith Q (used + b.size) (mem.union (WordLoopMem.atBytes b.data.toList a)) Fs (k a)
  | used, mem, S :: Fs, .letfn (t_r := t_r) argts f k =>
      ∃ F : FnWp argts t_r, S = ⟨argts, t_r, F⟩ ∧
        (∀ m' args Q', F m' args Q' → Body.Wp m' (f args) Q') ∧
        Module.WpWith Q used mem Fs (k F)
  | used, mem, [], .export_ funcs => Q used mem funcs
  | _, _, _, _ => False

theorem Module.Wp.exists_with {sig : List FnTy} {Q : Nat → Mem 64 → fns FnWp sig → Prop}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module (TVar Val) (TLabel Cont) TFn sig}
    (h : Module.Sim (fun _ _ _ _ => True) m₁ m₂) :
    ∀ (used : Nat) (mem : Mem 64) (_j : Nat),
      WordLoopMem.DomBelow used mem →
      Module.Wp used mem m₁ Q →
      ∃ Fs, Module.WpWith Q used mem Fs m₁ := by
  induction h with
  | @letconst _ argts args op _ _ _ ih =>
    intro used mem j hdom ⟨Q', hop, hk⟩
    exact ih (Op.evalT argts op args) used mem j hdom (hk _ (Op.Wp_evalT op args Q' hop))
  | @letmemUninit size _ _ _ ih =>
    intro used mem j hdom ⟨hfit, hall⟩
    let bs : ByteArray := ByteArray.mk (Array.replicate size.toNat 0)
    have hbsSz : bs.size = size.toNat := by simp [bs, ByteArray.size]
    have hbsList : bs.data.toList = List.replicate size.toNat 0 := by simp [bs]
    obtain ⟨hwrap, hdisj, hdom'⟩ := WordLoopMem.domBelow_adjoin_ba hdom bs (by omega)
    have hstep := hall (BitVec.ofNat 64 used) bs hbsSz hwrap hdisj
    rw [hbsSz] at hdom'
    obtain ⟨Fs, hFs⟩ := ih (BitVec.ofNat 64 used) (used + size.toNat) _ j hdom' hstep
    rw [hbsList] at hFs
    exact ⟨Fs, hfit, hFs⟩
  | @letmemLiteral b _ _ _ ih =>
    intro used mem j hdom ⟨hfit, hall⟩
    obtain ⟨hwrap, hdisj, hdom'⟩ := WordLoopMem.domBelow_adjoin_ba hdom b hfit
    obtain ⟨Fs, hFs⟩ :=
      ih (BitVec.ofNat 64 used) (used + b.size) _ j hdom' (hall (BitVec.ofNat 64 used) hwrap hdisj)
    exact ⟨Fs, hfit, hFs⟩
  | letfn _ _ ih =>
    intro used mem j hdom ⟨F, hF, hk⟩
    obtain ⟨Fs, hFs⟩ := ih F (fnSym j) trivial used mem (j + 1) hdom hk
    exact ⟨⟨_, _, F⟩ :: Fs, F, rfl, hF, hFs⟩
  | export_ => exact fun _ _ _ _ hw => ⟨[], hw⟩

private theorem union_atBytes_append {used : Nat} {mem : Mem 64} {bs₁ bs₂ : List UInt8}
    (hfit : bs₁.length + bs₂.length ≤ 2 ^ 64) :
    (mem.union (WordLoopMem.atBytes bs₁ (BitVec.ofNat 64 used))).union
        (WordLoopMem.atBytes bs₂ (BitVec.ofNat 64 (used + bs₁.length))) =
      mem.union (WordLoopMem.atBytes (bs₁ ++ bs₂) (BitVec.ofNat 64 used)) := by
  rw [WordLoopMem.mem_union_assoc, WordLoopMem.atBytes_append bs₁ bs₂ _ hfit, ← BitVec.ofNat_add]

/-- Walk `Module.Sim` along `Module.WpWith`, proving layout agreement, per-function body WP,
final global memory `mem.union (atBytes lay.bytes (ofNat 64 used))`, and exported `FnOk`. -/
theorem Module.toT_walk {sig : List FnTy} {Q : Nat → Mem 64 → fns FnWp sig → Prop}
    {FsAll : List AnySpec}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module (TVar Val) (TLabel Cont) TFn sig}
    (h : Module.Sim (FnOk FsAll) m₁ m₂) :
    ∀ (used : Nat) (mem : Mem 64) (j : Nat) (Fs : List AnySpec),
      (∀ k S, Fs[k]? = some S → FsAll[j + k]? = some S) →
      used < 2 ^ 64 →
      WordLoopMem.DomBelow used mem →
      Module.WpWith Q used mem Fs m₁ →
      let lay := Module.layout used j m₂
      lay.sigs = Fs.map (fun S => (S.as, S.t)) ∧
      (∀ k S, Fs[k]? = some S →
        ∀ (m : Mem 64) (args : vars type.Interp S.as) (Q' : Mem 64 → S.t.Interp → Prop)
          (X : XPost), S.F m args Q' →
          LeanQbe.T.wp (envOf FsAll) (fun (r : Tup Val [S.t.ty]) m' => Q' m' r.1) X
            (Module.fnBody S.as S.t (toTup S.as args) (j + k) j lay.addrs m₂) m) ∧
      ∃ fs₁ : fns FnWp sig,
        used + lay.bytes.length < 2 ^ 64 ∧
        let memEnd := mem.union (WordLoopMem.atBytes lay.bytes (BitVec.ofNat 64 used))
        Q (used + lay.bytes.length) memEnd fs₁ ∧
        FnsRel (FnOk FsAll) sig fs₁ lay.exports := by
  induction h with
  | @letconst _ argts args op _ _ _ ih =>
    intro used mem j Fs hsuf hused hdom hw
    obtain ⟨hs, hb, fs₁, hfit, hQ, hrel⟩ :=
      ih (Op.evalT argts op args) used mem j Fs hsuf hused hdom hw
    exact ⟨hs, fun k S hk m fArgs Q' X hq => Op.toT_evalT_wp op args (hb k S hk m fArgs Q' X hq),
      fs₁, hfit, hQ, hrel⟩
  | @letmemUninit size _ k₂ _ ih =>
    intro used mem j Fs hsuf hused hdom ⟨hfitStep, hw⟩
    let chunk : List UInt8 := List.replicate size.toNat 0
    have hclen : chunk.length = size.toNat := List.length_replicate
    obtain ⟨_, _, hdom1⟩ := WordLoopMem.domBelow_adjoin hdom chunk (by omega)
    rw [hclen] at hdom1
    obtain ⟨hs, hb, fs₁, hfit, hQ, hrel⟩ :=
      ih (BitVec.ofNat 64 used) (used + size.toNat) _ j Fs hsuf hfitStep hdom1 hw
    refine ⟨hs, fun k S hk m fArgs Q' X hq => hb k S hk m fArgs Q' X hq, fs₁, ?_, ?_, hrel⟩
    · simp only [Module.layout, List.length_append, List.length_replicate]; omega
    · simp only [Module.layout, List.length_append, List.length_replicate]
      rw [← union_atBytes_append (bs₁ := chunk) (by omega), hclen, ← Nat.add_assoc]
      exact hQ
  | @letmemLiteral b _ k₂ _ ih =>
    intro used mem j Fs hsuf hused hdom ⟨hfitStep, hw⟩
    have hclen : b.data.toList.length = b.size := Array.length_toList
    obtain ⟨_, _, hdom1⟩ := WordLoopMem.domBelow_adjoin_ba hdom b hfitStep
    obtain ⟨hs, hb, fs₁, hfit, hQ, hrel⟩ :=
      ih (BitVec.ofNat 64 used) (used + b.size) _ j Fs hsuf hfitStep hdom1 hw
    refine ⟨hs, fun k S hk m fArgs Q' X hq => hb k S hk m fArgs Q' X hq, fs₁, ?_, ?_, hrel⟩
    · simp only [Module.layout, List.length_append, hclen]; omega
    · simp only [Module.layout, List.length_append, hclen]
      rw [← union_atBytes_append (bs₁ := b.data.toList) (by omega), hclen, ← Nat.add_assoc]
      exact hQ
  | @letfn t_r argts _ _ _ _ hbody _ ih =>
    intro used mem j Fs hsuf hused hdom hw
    cases Fs with
    | nil => exact hw.elim
    | cons S Fs =>
      obtain ⟨F, rfl, hF, hw⟩ := hw
      obtain ⟨hs, hb, fs₁, hfit, hQ, hrel⟩ :=
        ih F (fnSym j) ⟨j, hsuf 0 _ rfl, rfl⟩ used mem (j + 1) Fs
          (fun k S hk => by
            have := hsuf (k + 1) S hk
            rwa [show j + (k + 1) = j + 1 + k by omega] at this)
          hused hdom hw
      refine ⟨congrArg ((argts, t_r) :: ·) hs, fun k S hk m args Q' X hq => ?_,
        fs₁, hfit, hQ, hrel⟩
      cases k with
      | zero =>
        cases hk
        have hwp := Body.toT_wp (X := X) (hbody LabelOk args) (hF m args Q' hq)
        rw [← ofTup_toTup argts args] at hwp
        simpa [Module.fnBody] using hwp
      | succ k =>
        have hrec := hb k S hk m args Q' X hq
        rw [show j + 1 + k = j + (k + 1) by omega] at hrec
        simpa [Module.fnBody, Module.layout, show j ≠ j + (k + 1) by omega] using hrec
  | export_ hfs =>
    intro used mem j Fs _ hused _ hw
    cases Fs with
    | cons => exact hw.elim
    | nil =>
      have hemp : mem.union (WordLoopMem.atBytes [] (BitVec.ofNat 64 used)) = mem := by
        apply Std.ExtHashMap.ext_getElem?; intro k
        simp [WordLoopMem.atBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
      refine ⟨rfl, fun _ _ hk => absurd hk (by simp), _,
        by simpa [Module.layout] using hused, ?_, hfs⟩
      dsimp only [Module.WpWith] at hw
      dsimp only [Module.layout]
      rw [List.length_nil, Nat.add_zero, hemp]
      exact hw

/-- Canonical 6-word call arguments for base-0 layout `globBytes ++ bs₁ ++ bs₂ ++ bs₃`. -/
def callArgsBase0 (g l₁ l₂ l₃ : Nat) : Tup Val [i64, i64, i64, i64, i64, i64] :=
  (BitVec.ofNat 64 g, BitVec.ofNat 64 l₁,
   BitVec.ofNat 64 (g + l₁), BitVec.ofNat 64 l₂,
   BitVec.ofNat 64 (g + l₁ + l₂), BitVec.ofNat 64 l₃, ())

/-- Initial contiguous base-0 flat memory `globBytes mod ++ bs₁ ++ bs₂ ++ bs₃`. -/
def callMemBase0 (mod : PModuleTy byteArraySig) (bs₁ bs₂ bs₃ : ByteArray) : ByteArray :=
  globBytes mod ++ bs₁ ++ bs₂ ++ bs₃

theorem callMemBase0_size (mod : PModuleTy byteArraySig) (bs₁ bs₂ bs₃ : ByteArray) :
    (callMemBase0 mod bs₁ bs₂ bs₃).size =
      (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size := by
  simp [callMemBase0, ByteArray.size_append, Nat.add_assoc]

theorem callMemBase0_data_toList (mod : PModuleTy byteArraySig) (bs₁ bs₂ bs₃ : ByteArray) :
    (callMemBase0 mod bs₁ bs₂ bs₃).data.toList =
      (globBytes mod).data.toList ++ bs₁.data.toList ++ bs₂.data.toList ++ bs₃.data.toList := by
  simp [callMemBase0, ByteArray.data_append, Array.toList_append, List.append_assoc]

/-- **General-signature `WordLoopMem → LeanQbe.T` Soundness Theorem (arbitrary `sig : List FnTy`):**
For ANY well-formed `WordLoopMem` module `mod : PModuleTy sig` satisfying `Module.Wp 0 ∅ mod Q`,
there exists a contract environment `Γ` such that `ModuleOk Γ (toT mod)` holds,
`(globBytes mod).size < 2 ^ 64`, `Q` holds at `((globBytes mod).size, (globBytes mod).At 0#64)`
for exported specs `fs₁`, and every exported symbol satisfies `ExportOk (toT mod) Γ`
(concrete `fn ∈ (toT mod).fns` with `Func.wp` under `Env.ofModule (toT mod) Γ`). -/
theorem toT_ok_of_moduleWp {sig : List FnTy} {mod : PModuleTy sig} (hwf : mod.Wf)
    {Q : Nat → Mem 64 → fns FnWp sig → Prop}
    (hwp : Module.Wp 0 ∅ (mod type.Interp Pre FnWp) Q) :
    ∃ (Γ : Env) (fs₁ : fns FnWp sig),
      ModuleOk Γ (toT mod) ∧
      (globBytes mod).size < 2 ^ 64 ∧
      Q (globBytes mod).size ((globBytes mod).data.toList.At 0#64) fs₁ ∧
      FnsRel (ExportOk (toT mod) Γ) sig fs₁
        (Module.layout 0 0 (mod (TVar Val) TUnit TFn)).exports := by
  have hpar : mod.Parametric := hwf.toParametric
  have hlayEq : Module.layout 0 0 (mod (TVar Val) (TLabel Cont) TFn) =
      Module.layout 0 0 (mod (TVar Val) TUnit TFn) :=
    Module.Sim.layout_eq
      (hpar (L₁ := TLabel Cont) (L₂ := TUnit) (F₁ := TFn) (F₂ := TFn) (fun _ _ f₁ f₂ => f₁ = f₂))
      0 0
  obtain ⟨Fs, hWpWith⟩ := Module.Wp.exists_with
    (hpar (L₁ := Pre) (L₂ := TLabel Cont) (F₁ := FnWp) (F₂ := TFn) (fun _ _ _ _ => True))
    0 ∅ 0 WordLoopMem.domBelow_empty hwp
  obtain ⟨hsigs, hbodies, fs₁, hfitG, hQ, hrel⟩ :=
    Module.toT_walk (FsAll := Fs)
      (hpar (L₁ := Pre) (L₂ := TLabel Cont) (F₁ := FnWp) (F₂ := TFn) (FnOk Fs))
      0 ∅ 0 Fs (fun k S h => by rwa [Nat.zero_add]) (by decide) WordLoopMem.domBelow_empty hWpWith
  rw [hlayEq] at hsigs hbodies hfitG hQ hrel
  let lay := Module.layout 0 0 (mod (TVar Val) TUnit TFn)
  have hModOk : ModuleOk (envOf Fs) (toT mod) := by
    refine ⟨toT_nodup mod, fun pre fn post hsplit => ?_⟩
    have hfnMem : fn ∈ (toT mod).fns := hsplit ▸ List.mem_append_right _ List.mem_cons_self
    refine ⟨toT_wf hwf fn hfnMem, ?_, ?_⟩
    · change fn.callsOk (pre.map Fn.sig ++ [].map _) []
      simpa only [List.map_nil, List.append_nil] using toT_fn_callsOk hwf hsplit
    · intro xs m Q' X hΓ
      simp only [toT, List.mem_map] at hfnMem
      obtain ⟨⟨⟨as, t⟩, i⟩, hmemZip, rfl⟩ := hfnMem
      have hi := List.mem_zipIdx_iff_getElem?.mp hmemZip
      rw [hsigs, List.getElem?_map] at hi
      obtain ⟨S, hS, hSeq⟩ := Option.map_eq_some_iff.mp hi; cases hSeq
      obtain ⟨i', S', args, Qw, hS', hname, hF, heq⟩ := hΓ
      have hii : i' = i := (fnSym_inj hname).symm; subst hii
      cases Option.some.inj (hS'.symm.trans hS)
      dsimp only at xs Q' heq ⊢
      obtain ⟨rfl, rfl⟩ : xs = toTup S.as args ∧ Q' = fun r m' => Qw m' r.1 := by simpa using heq
      have hbody := hbodies i' S hS m args Qw X hF
      rwa [Nat.zero_add] at hbody
  have hFnToExp : ∀ as t F f, FnOk Fs as t F f → ExportOk (toT mod) (envOf Fs) as t F f := by
    rintro as t F f ⟨i, hS, rfl⟩
    have hsig_i : lay.sigs[i]? = some (as, t) := by rw [hsigs, List.getElem?_map, hS]; rfl
    have hzip_i : lay.sigs.zipIdx[i]? = some ((as, t), i) := getElem?_zipIdx_of_some hsig_i
    let fn : Fn := ⟨fnSym i, tys as, [t.ty],
      fun V L xs => Module.fnBody as t xs i 0 lay.addrs (mod (TVar V) (TLabel L) TFn)⟩
    have hfnMem : fn ∈ (toT mod).fns := by
      simp only [toT, List.mem_map]; exact ⟨((as, t), i), List.mem_of_getElem? hzip_i, rfl⟩
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfnMem
    refine ⟨fn, hfnMem, rfl, ⟨rfl, rfl⟩, fun m args Q' hF => ?_⟩
    exact (hModOk.ofModule.fnsOk pre fn post hsplit).2.2 _ _ _ _
      ⟨List.mem_append_left _ (List.mem_map_of_mem hfnMem), ⟨i, _, args, Q', hS, rfl, hF, rfl⟩⟩
  have hgSize : (globBytes mod).size = lay.bytes.length := by simp [globBytes, lay, ByteArray.size]
  have hgList : (globBytes mod).data.toList = lay.bytes := by simp [globBytes, lay]
  rw [Nat.zero_add] at hfitG hQ
  rw [WordLoopMem.mem_union_empty_left] at hQ
  have hmem0Eq : WordLoopMem.atBytes lay.bytes 0#64 = (globBytes mod).data.toList.At 0#64 := by
    rw [hgList]; exact atBytes_eq lay.bytes 0#64 (Nat.le_of_lt hfitG)
  rw [← hgSize, hmem0Eq] at hQ
  exact ⟨envOf Fs, fs₁, hModOk, hgSize ▸ hfitG, hQ, fnsRel_mono hFnToExp hrel⟩

/-- **Master `WordLoopMem → LeanQbe.T` Bridge Theorem:**
Specializes `toT_ok_of_moduleWp` to 3-ByteArray `CallSpec mod bs₁ bs₂ bs₃ Q`, giving `ModuleOk`,
exported `entryFn ∈ (toT mod).fns`, and `Func.wp` on base-0 flat memory
`globBytes mod ++ bs₁ ++ bs₂ ++ bs₃` with in-place `loadBytes` read-back postcondition `Q`. -/
theorem toT_ok_of_callSpec {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} {Q : ByteArrayRetTy → Prop}
    (hspec : CallSpec mod bs₁ bs₂ bs₃ Q) :
    ∃ (Γ : Env) (entryFn : Fn),
      ModuleOk Γ (toT mod) ∧
      entryFn ∈ (toT mod).fns ∧
      entryFn.name = entrySym mod ∧
      ∃ (hsig : entryFn.as = [i64, i64, i64, i64, i64, i64] ∧ entryFn.rs = [i64]),
        (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64 ∧
        let g := (globBytes mod).size
        Func.wp (Env.ofModule (toT mod) Γ) entryFn.body
          (hsig.1 ▸ callArgsBase0 g bs₁.size bs₂.size bs₃.size)
          ((callMemBase0 mod bs₁ bs₂ bs₃).data.toList.At 0#64)
          (fun r m' =>
            ∃ bs₁' bs₂' bs₃' : ByteArray,
              m'.loadBytes (BitVec.ofNat 64 g) bs₁.size = some bs₁'.data.toList ∧
              m'.loadBytes (BitVec.ofNat 64 (g + bs₁.size)) bs₂.size = some bs₂'.data.toList ∧
              m'.loadBytes (BitVec.ofNat 64 (g + bs₁.size + bs₂.size)) bs₃.size =
                some bs₃'.data.toList ∧
              Q (bs₁', bs₂', bs₃', (hsig.2 ▸ r).1))
          (fun _ _ _ _ => False) := by
  obtain ⟨Γ, fs₁, hModOk, hfitG, ⟨hfitAll, hcall⟩, hrel⟩ := toT_ok_of_moduleWp hwf hspec
  have hgb : (globBytes mod).data.toList.length = (globBytes mod).size := Array.length_toList
  have hl1 : bs₁.data.toList.length = bs₁.size := Array.length_toList
  have hl2 : bs₂.data.toList.length = bs₂.size := Array.length_toList
  have hl3 : bs₃.data.toList.length = bs₃.size := Array.length_toList
  have hmemG : (globBytes mod).data.toList.At 0#64 =
      WordLoopMem.atBytes (globBytes mod).data.toList 0#64 := (atBytes_eq _ 0#64 (by omega)).symm
  have hdomG : WordLoopMem.DomBelow (globBytes mod).size ((globBytes mod).data.toList.At 0#64) := by
    rw [hmemG]; intro p hp
    obtain ⟨i, hi, rfl⟩ := (WordLoopMem.mem_atBytes_iff _ 0#64 p).mp hp
    rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨⟨hw1, hd1⟩, ⟨hw2, hd2⟩, ⟨hw3, hd3⟩⟩ :=
    WordLoopMem.domBelow_adjoin3_ba hdomG bs₁ bs₂ bs₃ hfitAll
  have hcall' := hcall _ hw1 hd1 _ hw2 hd2 _ hw3 hd3
  have hmem3Eq :
      ((((globBytes mod).data.toList.At 0#64).union
          (WordLoopMem.atBytes bs₁.data.toList (BitVec.ofNat 64 (globBytes mod).size))).union
          (WordLoopMem.atBytes bs₂.data.toList
            (BitVec.ofNat 64 ((globBytes mod).size + bs₁.size)))).union
          (WordLoopMem.atBytes bs₃.data.toList
            (BitVec.ofNat 64 ((globBytes mod).size + bs₁.size + bs₂.size))) =
      (callMemBase0 mod bs₁ bs₂ bs₃).data.toList.At 0#64 := by
    have htot : (callMemBase0 mod bs₁ bs₂ bs₃).data.toList.length =
        (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size :=
      Array.length_toList.trans (callMemBase0_size mod bs₁ bs₂ bs₃)
    rw [hmemG, ← atBytes_eq _ 0#64 (by omega), callMemBase0_data_toList]
    rw [WordLoopMem.atBytes_append _ _ 0#64 (by simp [hgb, hl1, hl2, hl3]; omega)]
    rw [WordLoopMem.atBytes_append _ _ 0#64 (by simp [hgb, hl1, hl2]; omega)]
    rw [WordLoopMem.atBytes_append _ _ 0#64 (by simp [hgb, hl1]; omega)]
    simp only [BitVec.zero_add, List.length_append, hgb, hl1, hl2]
  generalize hexpEq : (Module.layout 0 0 (mod (TVar Val) TUnit TFn)).exports = exps at hrel
  cases hrel with
  | cons hexp _ =>
    obtain ⟨entryFn, hmem, hname, hsig, hwp⟩ := hexp
    have hname' : entryFn.name = entrySym mod := hname.trans (by unfold entrySym; rw [hexpEq])
    have hwp0 := hwp _ _ _ hcall'
    rw [hmem3Eq] at hwp0
    refine ⟨Γ, entryFn, hModOk, hmem, hname', hsig, hfitAll, ?_⟩
    refine LeanQbe.T.wp_mono (fun r m' ⟨b₁', b₂', b₃', hr₁, hr₂, hr₃, hq⟩ => ?_)
      (fun _ _ _ _ hx => hx) _ _ hwp0
    unfold ReadsBytes at hr₁ hr₂ hr₃
    rw [loadBytes_eq] at hr₁ hr₂ hr₃
    exact ⟨b₁', b₂', b₃', hr₁, hr₂, hr₃, hq⟩

end Correctness

end WordLoopMem
