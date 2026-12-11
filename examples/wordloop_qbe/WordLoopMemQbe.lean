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

- Every `letmemUninit` / `letmemLiteral` is laid out contiguously from `0#64` into `globBytes mod`
  and materialized via `copy i64 (.imm addr)` (zero `.roAddr`, zero `.stackalloc`, 100% inside the
  `FastInterp` `RB64S`/`Pack64VM` supported fragment).
- Functions are named injectively (`"wl_fn_0"`, `"wl_fn_1"`, ...), yielding universal `namesNodup`,
  `fn.Wf`, and `callsOk` acyclicity directly from `mod.Wf`.
- `toT_ok_of_callSpec` lifts any `WordLoopMem.CallSpec mod bs₁ bs₂ bs₃ Q` to `LeanQbe.T.ModuleOk`
  and `Func.wp` of the exported entry function at contiguous base-0 flat memory
  `globBytes mod ++ bs₁ ++ bs₂ ++ bs₃` (`<= std3`, `0` sorry).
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
  | cons x xs ih => exact ih _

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
  · next hge =>
    rw [charsToNatAux_append, charsToNatAux_natToChars (n / 10)]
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
  have hchars : natToChars i = natToChars j := List.append_cancel_left hl
  have hp := congrArg (charsToNatAux 0) hchars
  rwa [charsToNatAux_natToChars, charsToNatAux_natToChars] at hp

@[reducible] def type.ty : WordLoopMem.type → Ty
  | .word => i64

@[reducible] def tys (ts : List WordLoopMem.type) : List Ty := ts.map type.ty

abbrev TVar (V : Ty → Type) : WordLoopMem.type → Type := fun t => V t.ty
abbrev TLabel (L : List Ty → Type) : List WordLoopMem.type → Type := fun ts => L (tys ts)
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

/-! ## 2. Operation, Body, and Module Lowering -/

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

/-- Concrete base-0 global addresses assigned to `letmemUninit` and `letmemLiteral` bindings. -/
def Module.globAddrs {L : List WordLoopMem.type → Type} :
    Nat → Nat → Module (TVar Val) L TFn sig → List (BitVec 64)
  | used, j, .letconst argts args op k => Module.globAddrs used j (k (Op.evalT argts op args))
  | used, j, .letmemUninit size k =>
      let a := BitVec.ofNat 64 used
      a :: Module.globAddrs (used + size.toNat) j (k a)
  | used, j, .letmemLiteral b k =>
      let a := BitVec.ofNat 64 used
      a :: Module.globAddrs (used + b.size) j (k a)
  | used, j, .letfn _ _ k => Module.globAddrs used (j + 1) (k (fnSym j))
  | _, _, .export_ _ => []

/-- Concrete initial global memory bytes concatenated in module allocation order. -/
def Module.globBytesList {L : List WordLoopMem.type → Type} :
    Nat → Nat → Module (TVar Val) L TFn sig → List UInt8
  | used, j, .letconst argts args op k =>
      Module.globBytesList used j (k (Op.evalT argts op args))
  | used, j, .letmemUninit size k =>
      List.replicate size.toNat 0 ++
        Module.globBytesList (used + size.toNat) j (k (BitVec.ofNat 64 used))
  | used, j, .letmemLiteral b k =>
      b.data.toList ++ Module.globBytesList (used + b.size) j (k (BitVec.ofNat 64 used))
  | used, j, .letfn _ _ k => Module.globBytesList used (j + 1) (k (fnSym j))
  | _, _, .export_ _ => []

/-- Signatures of the module's `letfn` functions in declaration order. -/
def Module.fnSigs {L : List WordLoopMem.type → Type} :
    Nat → Nat → Module (TVar Val) L TFn sig → List FnTy
  | used, j, .letconst argts args op k => Module.fnSigs used j (k (Op.evalT argts op args))
  | used, j, .letmemUninit size k =>
      Module.fnSigs (used + size.toNat) j (k (BitVec.ofNat 64 used))
  | used, j, .letmemLiteral b k =>
      Module.fnSigs (used + b.size) j (k (BitVec.ofNat 64 used))
  | used, j, .letfn (t_r := t_r) argts _ k =>
      (argts, t_r) :: Module.fnSigs used (j + 1) (k (fnSym j))
  | _, _, .export_ _ => []

/-- Exported symbol names of the module. -/
def Module.exportNames {L : List WordLoopMem.type → Type} :
    Nat → Nat → Module (TVar Val) L TFn sig → fns TFn sig
  | used, j, .letconst argts args op k =>
      Module.exportNames used j (k (Op.evalT argts op args))
  | used, j, .letmemUninit size k =>
      Module.exportNames (used + size.toNat) j (k (BitVec.ofNat 64 used))
  | used, j, .letmemLiteral b k =>
      Module.exportNames (used + b.size) j (k (BitVec.ofNat 64 used))
  | used, j, .letfn _ _ k => Module.exportNames used (j + 1) (k (fnSym j))
  | _, _, .export_ fs => fs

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
  let addrs := Module.globAddrs 0 0 (m (TVar Val) (TLabel Cont) TFn)
  let sigs := Module.fnSigs 0 0 (m (TVar Val) (TLabel Cont) TFn)
  { fns := sigs.zipIdx.map fun ((as, t), i) =>
      ⟨fnSym i, tys as, [t.ty],
        fun V L xs => Module.fnBody as t xs i 0 addrs (m (TVar V) (TLabel L) TFn)⟩ }

/-- Initial global memory `ByteArray` for `m` (contiguously laid out from address `0#64`). -/
def globBytes (m : PModuleTy sig) : ByteArray :=
  ByteArray.mk (Module.globBytesList 0 0 (m (TVar Val) (TLabel Cont) TFn)).toArray

/-- Exported entry symbol name for a 3-ByteArray module. -/
def entrySym (m : PModuleTy byteArraySig) : Sym :=
  (Module.exportNames 0 0 (m (TVar Val) (TLabel Cont) TFn)).1

end ModuleLayout

/-! ## 3. Memory & Byte Bridge Lemmas (`WordLoopMem` ↔ `Kraken`/`LeanQbe.T`) -/

theorem ofBytes_eq (bs : List UInt8) : WordLoopMem.ofBytes bs = Int.ofBytes bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [WordLoopMem.ofBytes_cons, Int.ofBytes_cons, ih]

theorem toBytes_eq (n : Nat) (v : Int) : WordLoopMem.toBytes n v = Int.toBytes n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [WordLoopMem.toBytes, Int.toBytes, WordLoopMem.intTake, Int.take, ih]

theorem atBytes_eq {w : Nat} (bs : List UInt8) (a : BitVec w) (hw : bs.length ≤ 2 ^ w) :
    WordLoopMem.atBytes bs a = bs.At a := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [WordLoopMem.get?_atBytes bs a k hw, get?_At bs a k hw]

theorem loadBytes_eq (m : Mem 64) (a : BitVec 64) (n : Nat) :
    WordLoopMem.loadBytes m a n = _root_.Mem.loadBytes m a n := by
  rw [LeanQbe.T.mem_loadBytes_def]
  rfl

theorem loadInt_eq (m : Mem 64) (a : BitVec 64) (n : Nat) :
    WordLoopMem.loadInt m a n = _root_.Mem.loadInt m a n := by
  rw [LeanQbe.T.mem_loadInt_def, ← loadBytes_eq]
  unfold WordLoopMem.loadInt
  cases WordLoopMem.loadBytes m a n with
  | none => rfl
  | some bs => simp [ofBytes_eq]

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
  change (_root_.Mem.loadInt m a 8).bind _ = _
  rw [h]
  rfl

theorem loadVal_i8_of_loadInt {m : Mem 64} {a : BitVec 64} {x : Int}
    (h : WordLoopMem.loadInt m a 1 = some x) :
    LeanQbe.T.loadVal m i8 a = some (BitVec.ofInt 8 x) := by
  rw [loadInt_eq] at h
  dsimp only [LeanQbe.T.loadVal, Ty.bytes, Ty.size]
  change (_root_.Mem.loadInt m a 1).bind _ = _
  rw [h]
  rfl

theorem zext_ofInt_8_64_of_loadInt {m : Mem 64} {a : BitVec 64} {x : Int}
    (h : WordLoopMem.loadInt m a 1 = some x) :
    (BitVec.ofInt 8 x).setWidth 64 = BitVec.ofInt 64 x := by
  unfold WordLoopMem.loadInt at h
  cases hb : WordLoopMem.loadBytes m a 1 with
  | none => rw [hb] at h; cases h
  | some bs =>
    rw [hb] at h
    cases h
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
  | _ :: _, (_, xs₁), (_, xs₂), p, hp => by
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (zipVars_ofTup_mem xs₁ xs₂ p hrest)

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
  | add =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    obtain ⟨ha, hb, _⟩ := hargs
    exact .let_ (.mk _ (.cons (.var (hGv _ ha)) (.cons (.var (hGv _ hb)) .nil))) fun r₁ r₂ =>
      hk r₁.1 r₂.1 (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self
  | ceq =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    obtain ⟨ha, hb, _⟩ := hargs
    refine .let_ (.mk _ (.cons (.var (hGv _ ha)) (.cons (.var (hGv _ hb)) .nil))) fun c₁ c₂ => ?_
    refine .let_ (.mk _ (.cons (.var List.mem_cons_self) .nil)) fun r₁ r₂ => ?_
    exact hk r₁.1 r₂.1 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      List.mem_cons_self
  | cult =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    obtain ⟨ha, hb, _⟩ := hargs
    refine .let_ (.mk _ (.cons (.var (hGv _ ha)) (.cons (.var (hGv _ hb)) .nil))) fun c₁ c₂ => ?_
    refine .let_ (.mk _ (.cons (.var List.mem_cons_self) .nil)) fun r₁ r₂ => ?_
    exact hk r₁.1 r₂.1 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      List.mem_cons_self
  | shl =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    obtain ⟨ha, hb, _⟩ := hargs
    exact .let_ (.mk _ (.cons (.var (hGv _ ha)) (.cons (.var (hGv _ hb)) .nil))) fun r₁ r₂ =>
      hk r₁.1 r₂.1 (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self
  | lshr =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    obtain ⟨ha, hb, _⟩ := hargs
    exact .let_ (.mk _ (.cons (.var (hGv _ ha)) (.cons (.var (hGv _ hb)) .nil))) fun r₁ r₂ =>
      hk r₁.1 r₂.1 (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self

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
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
    obtain ⟨ha, _⟩ := hargs
    refine .load i64 (.var (hGv _ ha)) fun v₁ v₂ => ?_
    refine hk (v₁, ()) (v₂, ()) (fun _ h => List.mem_cons_of_mem _ h) ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact List.mem_cons_self
    · cases hrest
  | store =>
    rcases args₁ with ⟨a₁, v₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, v₂, ⟨⟩⟩
    obtain ⟨ha, hv, _⟩ := hargs
    exact .store (.var (hGv _ hv)) (.var (hGv _ ha))
      (hk () () (fun _ h => h) (fun _ hp => nomatch hp))
  | load8 =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
    obtain ⟨ha, _⟩ := hargs
    refine .load i8 (.var (hGv _ ha)) fun b₁ b₂ => ?_
    refine .let_ (.mk _ (.cons (.var List.mem_cons_self) .nil)) fun v₁ v₂ => ?_
    refine hk (v₁.1, ()) (v₂.1, ())
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact List.mem_cons_self
    · cases hrest
  | store8 =>
    rcases args₁ with ⟨a₁, v₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, v₂, ⟨⟩⟩
    obtain ⟨ha, hv, _⟩ := hargs
    refine .let_ (.mk _ (.cons (.var (hGv _ hv)) .nil)) fun b₁ b₂ => ?_
    exact .store (.var List.mem_cons_self)
      (.var (List.mem_cons_of_mem _ (hGv _ ha)))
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
  | ret hv =>
    intro G D hGv _ _
    exact .ret (.cons (.var (hGv _ hv)) .nil)
  | call hf hx _ ih =>
    intro G D hGv hGl hGf
    have heq := hGf _ hf
    cases heq
    refine .call _ (toArgs_argRel hGv hx) fun r₁ r₂ => ih r₁.1 r₂.1 ?_ hGl hGf
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hGv p hrest)
  | letin hx _ ih =>
    intro G D hGv hGl hGf
    refine op_toT_wf hGv _ hx fun r₁ r₂ hsub hr => ih r₁ r₂ ?_ hGl hGf
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact hr
    · exact hsub _ (hGv p hrest)
  | memop hx _ ih =>
    intro G D hGv hGl hGf
    refine memOp_toT_wf hGv _ hx fun r₁ r₂ hsub hr => ih r₁ r₂ ?_ hGl hGf
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hr p h1
    · exact hsub _ (hGv p h2)
  | ifnz hc _ _ iha ihb =>
    intro G D hGv hGl hGf
    refine .let_ (.mk _ (.cons (.var (hGv _ hc)) (.cons (.imm (t := i64) 0#64) .nil)))
      fun nz₁ nz₂ => ?_
    exact .jnz (.var List.mem_cons_self)
      (iha (fun p hp => List.mem_cons_of_mem _ (hGv p hp)) hGl hGf)
      (ihb (fun p hp => List.mem_cons_of_mem _ (hGv p hp)) hGl hGf)
  | goto hx hl =>
    intro G D hGv hGl _
    exact .jump (hGl _ hl) (toArgs_argRel hGv hx)
  | loop hx _ _ ihb iha =>
    intro G D hGv hGl hGf
    refine .group (fun Js₁ Js₂ => ?_) (fun Js₁ Js₂ => ?_)
    · refine .cons (fun xs₁ xs₂ => ?_) (.cons (fun xs₁ xs₂ => ?_) .nil)
      · refine ihb Js₁.1 Js₂.1 Js₁.2.1 Js₂.2.1 (ofTup _ xs₁) (ofTup _ xs₂) ?_ ?_ hGf
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact List.mem_append_left _ (zipVars_ofTup_mem xs₁ xs₂ p h1)
          · exact List.mem_append_right _ (hGv p h2)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | h1
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hGl p h2))
      · refine iha (ofTup _ xs₁) (ofTup _ xs₂) ?_ ?_ hGf
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact List.mem_append_left _ (zipVars_ofTup_mem xs₁ xs₂ p h1)
          · exact List.mem_append_right _ (hGv p h2)
        · intro p hp
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hGl p hp))
    · exact .jump List.mem_cons_self (toArgs_argRel hGv hx)
  | unreach =>
    intro _ _ _ _ _
    exact .hlt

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
    refine op_toT_wf hGv _ hx fun r₁ r₂ hsub hr => ih r₁ r₂ i j addrs ?_ hGf
      (fun p hp => hsub p (hxs p hp))
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact hr
    · exact hsub _ (hGv p hrest)
  | letmemUninit _ _ ih =>
    intro as t xs₁ xs₂ G i j addrs hGv hGf hxs
    cases addrs with
    | nil => exact .hlt
    | cons a rest =>
      refine .let_ (.mk _ (.cons (.imm (t := i64) a) .nil)) fun r₁ r₂ =>
        ih r₁.1 r₂.1 i j rest ?_ hGf (fun p hp => List.mem_cons_of_mem _ (hxs p hp))
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hGv p hrest)
  | letmemLiteral _ ih =>
    intro as t xs₁ xs₂ G i j addrs hGv hGf hxs
    cases addrs with
    | nil => exact .hlt
    | cons a rest =>
      refine .let_ (.mk _ (.cons (.imm (t := i64) a) .nil)) fun r₁ r₂ =>
        ih r₁.1 r₂.1 i j rest ?_ hGf (fun p hp => List.mem_cons_of_mem _ (hxs p hp))
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hGv p hrest)
  | @letfn _ _ t_r argts _ _ _ _ hf _ ih =>
    intro as t xs₁ xs₂ G i j addrs hGv hGf hxs
    dsimp only [Module.fnBody]
    split
    · split
      · next heq =>
        rcases heq with ⟨rfl, rfl⟩
        refine (hf (ofTup argts xs₁) (ofTup argts xs₂)).toT_wf ?_ (fun _ hp => nomatch hp) hGf
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hxs _ (zipVars_ofTup_mem xs₁ xs₂ p h1)
        · exact hGv p h2
      · exact .hlt
    · refine ih (fnSym j) (fnSym j) i (j + 1) addrs hGv ?_ hxs
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · rfl
      · exact hGf p hrest
  | export_ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _
    exact .hlt

/-- Every function in `toT m` is well-formed (`LeanQbe.T.Fn.Wf`) whenever `m.Wf`. -/
theorem toT_wf {sig : List FnTy} {m : PModuleTy sig} (hwf : m.Wf) :
    ∀ fn ∈ (toT m).fns, fn.Wf := by
  intro fn hfn
  simp only [toT, List.mem_map] at hfn
  obtain ⟨⟨⟨as, t⟩, i⟩, _, rfl⟩ := hfn
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  exact (hwf (TVar V₁) (TVar V₂) (TLabel L₁) (TLabel L₂) TFn TFn).fnBody_wf
    i 0 _ (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => hp)

/-! ### Universal `callsOk` Acyclicity -/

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
    {Gl : LblCtx (TLabel (fun _ => Unit)) (TLabel Cont)}
    {Gf : FnCtx TFn TFn}
    {b₁ : Body (TVar (fun _ => Unit)) (TLabel (fun _ => Unit)) TFn t}
    {b₂ : Body (TVar Val) (TLabel Cont) TFn t}
    (hwf : Body.Wf Gv Gl Gf b₁ b₂)
    (hGf : ∀ p ∈ Gf, (p.2.2.1, tys p.1, [p.2.1.ty]) ∈ allowed) :
    (Body.toT b₁).callsOk allowed [] := by
  induction hwf with
  | ret _ | goto _ _ | unreach => trivial
  | call hf _ _ ih => exact ⟨hGf _ hf, ih () 0#64 hGf⟩
  | letin _ _ ih => exact op_toT_callsOk _ _ _ (ih () 0#64 hGf)
  | memop _ _ ih =>
    exact memOp_toT_callsOk _ _ _ (fun u => ih u (defaultVars _) hGf)
  | ifnz _ _ _ iha ihb => exact ⟨iha hGf, ihb hGf⟩
  | loop _ _ _ ihb iha =>
    exact ⟨⟨ihb () (fun _ _ => True) () (fun _ _ => True) (ofTup _ (Tup.units _))
      (defaultVars _) hGf, iha (ofTup _ (Tup.units _)) (defaultVars _) hGf, trivial⟩, trivial⟩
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
  | letconst argts args op k ih =>
    intro j addrs hlt
    exact op_toT_callsOk op args _ (ih () hlt)
  | letmemUninit _ k ih =>
    intro j addrs hlt
    cases addrs with
    | nil => trivial
    | cons _ rest => exact ih () hlt
  | letmemLiteral _ k ih =>
    intro j addrs hlt
    cases addrs with
    | nil => trivial
    | cons _ rest => exact ih () hlt
  | letfn _ _ k ih =>
    intro j addrs hlt
    dsimp only [Module.fnBody]
    rw [ite_eq_right (by omega)]
    exact ih (fnSym j) (by omega)
  | export_ _ =>
    intro _ _ _
    trivial

private theorem Module.Wf.fnBody_callsOk {sig : List FnTy} {allowed : List SigEntry}
    {Gv : VarCtx (TVar (fun _ => Unit)) (TVar Val)} {Gf : FnCtx TFn TFn}
    {m₁ : Module (TVar (fun _ => Unit)) (TLabel (fun _ => Unit)) TFn sig}
    {m₂ : Module (TVar Val) (TLabel Cont) TFn sig}
    (hwf : Module.Wf Gv Gf m₁ m₂) :
    ∀ {as t} (xs : Tup (fun _ => Unit) (tys as)) (i used j : Nat) (addrs : List (BitVec 64)),
      (∀ p ∈ Gf, (p.2.2.1, tys p.1, [p.2.1.ty]) ∈ allowed) →
      (∀ k s, j + k < i → (Module.fnSigs used j m₂)[k]? = some s →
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
    | cons _ rest =>
      exact ih () (BitVec.ofNat 64 used) xs i (used + size.toNat) j rest hGf hs
  | @letmemLiteral _ _ b _ _ _ ih =>
    intro as t xs i used j addrs hGf hs
    cases addrs with
    | nil => trivial
    | cons _ rest =>
      exact ih () (BitVec.ofNat 64 used) xs i (used + b.size) j rest hGf hs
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
      · refine ih (fnSym j) (fnSym j) xs i used (j + 1) addrs ?_ ?_
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hrest
          · have h0 := hs 0 (argts, t_r) (by omega) rfl
            simpa only [Nat.add_zero] using h0
          · exact hGf p hrest
        · intro k s hk hget
          have h1 := hs (k + 1) s (by omega) hget
          rwa [show j + (k + 1) = j + 1 + k by omega] at h1
      · exact fnBody_hlt_of_lt _ (by omega)
  | export_ _ =>
    intro _ _ _ _ _ _ _ _ _
    trivial

private theorem getElem?_zipIdx_of_some {α : Type} {xs : List α} {k : Nat} {a : α}
    (h : xs[k]? = some a) : xs.zipIdx[k]? = some (a, k) := by
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have ha : xs[k] = a := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h)
  rw [List.getElem?_eq_getElem (by simpa using hlt)]
  simp [ha]

private theorem toT_fn_callsOk {sig : List FnTy} {m : PModuleTy sig} (hwf : m.Wf)
    {pre : List Fn} {fn : Fn} {post : List Fn} (hsplit : (toT m).fns = pre ++ fn :: post) :
    fn.callsOk (pre.map Fn.sig) [] := by
  let sigs := Module.fnSigs 0 0 (m (TVar Val) (TLabel Cont) TFn)
  let addrs := Module.globAddrs 0 0 (m (TVar Val) (TLabel Cont) TFn)
  have hget : (toT m).fns[pre.length]? = some fn := by
    rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hfn_eq : (toT m).fns[pre.length]? =
      (sigs.zipIdx[pre.length]?).map fun ((as, t), i) =>
        ⟨fnSym i, tys as, [t.ty],
          fun V L xs => Module.fnBody as t xs i 0 addrs (m (TVar V) (TLabel L) TFn)⟩ := by
    simp [toT, sigs, addrs]
  rw [hfn_eq] at hget
  cases hs : sigs[pre.length]? with
  | none =>
    have hnone : sigs.zipIdx[pre.length]? = none := by
      rw [List.getElem?_eq_none_iff] at hs ⊢; simpa using hs
    rw [hnone] at hget; cases hget
  | some s =>
    have hzip : sigs.zipIdx[pre.length]? = some (s, pre.length) := getElem?_zipIdx_of_some hs
    rw [hzip] at hget
    cases hget
    dsimp only [Fn.callsOk]
    refine (hwf (TVar (fun _ => Unit)) (TVar Val)
      (TLabel (fun _ => Unit)) (TLabel Cont) TFn TFn).fnBody_callsOk
      (Tup.units _) pre.length 0 0 addrs (fun _ hp => nomatch hp) ?_
    intro k sk hk hsk
    rw [Nat.zero_add] at hk ⊢
    have hzipk : sigs.zipIdx[k]? = some (sk, k) := getElem?_zipIdx_of_some hsk
    have hfnk : (toT m).fns[k]? =
        some ⟨fnSym k, tys sk.1, [sk.2.ty],
          fun V L xs => Module.fnBody sk.1 sk.2 xs k 0 addrs (m (TVar V) (TLabel L) TFn)⟩ := by
      simp [toT, sigs, addrs, hzipk]
    rw [hsplit, List.getElem?_append_left hk] at hfnk
    have hmem : (⟨fnSym k, tys sk.1, [sk.2.ty],
        fun V L xs => Module.fnBody sk.1 sk.2 xs k 0 addrs
          (m (TVar V) (TLabel L) TFn)⟩ : Fn) ∈ pre :=
      List.mem_of_getElem? hfnk
    exact List.mem_map.mpr ⟨_, hmem, rfl⟩

theorem toT_externs {sig : List FnTy} (m : PModuleTy sig) : (toT m).externs = [] := rfl

theorem toT_nodup {sig : List FnTy} (m : PModuleTy sig) : (toT m).namesNodup := by
  dsimp only [LeanQbe.T.Module.namesNodup, LeanQbe.T.Module.names, toT]
  rw [List.map_nil, List.append_nil, List.map_map]
  have hmap : ((Module.fnSigs 0 0 (m (TVar Val) (TLabel Cont) TFn)).zipIdx.map
      (Fn.name ∘ fun ((as, t), i) =>
        (⟨fnSym i, tys as, [t.ty],
          fun V L xs => Module.fnBody as t xs i 0
            (Module.globAddrs 0 0 (m (TVar Val) (TLabel Cont) TFn))
            (m (TVar V) (TLabel L) TFn)⟩ : Fn))) =
      (List.range (Module.fnSigs 0 0 (m (TVar Val) (TLabel Cont) TFn)).length).map fnSym := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, Function.comp_def, List.getElem_zipIdx, List.getElem_range]
      simp
  rw [hmap]
  exact List.Pairwise.map fnSym (fun _ _ hne h => hne (fnSym_inj h)) List.nodup_range

end UniversalWf

/-! ## 5. WP Translation Correctness (`Body.toT_wp`, `Module.toT_walk`, `toT_ok_of_callSpec`) -/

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
    exact h _ fun hlt => by
      dsimp only [Op.evalT]; rw [Nat.mod_eq_of_lt hlt]; rfl
  | lshr =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact h _ fun hlt => by
      dsimp only [Op.evalT]; rw [Nat.mod_eq_of_lt hlt, lshr64_eq]; rfl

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
    rcases args with ⟨a, ⟨⟩⟩
    obtain ⟨x, hx, hq⟩ := hop
    exact ⟨BitVec.ofInt 64 x, loadVal_i64_of_loadInt hx, hk m _ hq⟩
  | store =>
    rcases args with ⟨a, v, ⟨⟩⟩
    obtain ⟨⟨i, hi⟩, hq⟩ := hop
    rw [loadInt_eq] at hi
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [storeMem_i64_eq]
    exact hk _ () hq
  | load8 =>
    rcases args with ⟨a, ⟨⟩⟩
    obtain ⟨x, hx, hq⟩ := hop
    refine ⟨BitVec.ofInt 8 x, loadVal_i8_of_loadInt hx, ?_⟩
    show LeanQbe.T.wp Γ R X (k ((BitVec.ofInt 8 x).setWidth 64, ())) m
    rw [zext_ofInt_8_64_of_loadInt hx]
    exact hk m _ hq
  | store8 =>
    rcases args with ⟨a, v, ⟨⟩⟩
    obtain ⟨⟨i, hi⟩, hq⟩ := hop
    rw [loadInt_eq] at hi
    refine ⟨⟨i, hi⟩, ?_⟩
    show LeanQbe.T.wp Γ R X (k ()) (LeanQbe.T.storeMem m i8 a (v.setWidth 8))
    rw [storeMem_i8_eq]
    exact hk _ () hq

/-- Label soundness invariant: IR continuation `J` accepts every `(a, m)` admitted by `P m a`. -/
def LabelOk : ∀ ts, Pre ts → Cont (tys ts) → Prop :=
  fun ts P J => ∀ m a, P m a → J (toTup ts a) m

/-- Function contract soundness: symbol `f` in `Γ` implements `F` with zero abnormal exits. -/
def FnOk (Γ : Env) : ∀ as t, FnWp as t → Sym → Prop :=
  fun as t F f => ∀ m args (Q : Mem 64 → t.Interp → Prop), F m args Q →
    Γ f (tys as) [t.ty] (toTup as args) m (fun r m' => Q m' r.1) (fun _ _ _ _ => False)

theorem Body.toT_wp {Γ : Env} {X : XPost} {t : WordLoopMem.type}
    {Q : Mem 64 → t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body (TVar Val) (TLabel Cont) TFn t}
    (h : Body.Sim LabelOk (FnOk Γ) b₁ b₂) {m : Mem 64} (hw : Body.Wp m b₁ Q) :
    LeanQbe.T.wp Γ (fun (r : Tup Val [t.ty]) m' => Q m' r.1) X (Body.toT b₂) m := by
  induction h generalizing m with
  | ret => cases hw with | ret hq => exact hq
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact ⟨_, _, hf m _ _ hfx, fun r m' hr => ih r.1 (hk m' r.1 hr), fun _ _ _ _ h => h.elim⟩
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact Op.toT_wp _ _ hop fun r hr => ih r (hk r hr)
  | memop _ ih =>
    cases hw with | memop hop hk =>
    exact MemOp.toT_wp _ _ hop fun m' r hr => ih r (hk m' r hr)
  | ifnz _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    exact ⟨fun hc => iha (ht (of_decide_eq_true hc)),
      fun hc => ihb (hf (Decidable.of_not_not (of_decide_eq_false hc)))⟩
  | goto hl => cases hw with | goto hp => exact hl m _ hp
  | @loop t_c t_b init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    intro Js ⟨hc, hb, _⟩
    refine Body.Wp.loop_induction (motive := fun m_cur a => Js.1 (toTup t_c a) m_cur) ?_ hw
    intro P_c P_b m_cur a hbody ih hafter
    have hbreak : LabelOk t_b P_b Js.2.1 := fun m_b b hb' => hb _ m_b (by
      show LeanQbe.T.wp Γ _ X (Body.toT (after₂ (ofTup t_b (toTup t_b b)))) m_b
      rw [ofTup_toTup]
      exact ihafter b (hafter m_b b hb'))
    refine hc _ m_cur ?_
    show LeanQbe.T.wp Γ _ X (Body.toT (body₂ Js.1 Js.2.1 (ofTup t_c (toTup t_c a)))) m_cur
    rw [ofTup_toTup]
    exact ihbody _ _ _ _ ih hbreak a hbody
  | unreach => cases hw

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

theorem envOf_fnOk {Fs : List AnySpec} {i : Nat} {as : List WordLoopMem.type}
    {t : WordLoopMem.type} {F : FnWp as t} (h : Fs[i]? = some ⟨as, t, F⟩) :
    FnOk (envOf Fs) as t F (fnSym i) :=
  fun _ args Q hq => ⟨i, _, args, Q, h, rfl, hq, rfl⟩

/-- `Module.Wp` specialized to the concrete `Op.evalT` + base-0 contiguous global layout,
recording the list `Fs` of `letfn` specifications in order. -/
def Module.WpWith {sig : List FnTy} (Q : Nat → Mem 64 → fns FnWp sig → Prop) :
    Nat → Mem 64 → List AnySpec → Module type.Interp Pre FnWp sig → Prop
  | used, mem, Fs, .letconst argts args op k =>
      Module.WpWith Q used mem Fs (k (Op.evalT argts op args))
  | used, mem, Fs, .letmemUninit size k =>
      let a := BitVec.ofNat 64 used
      let mb := WordLoopMem.atBytes (List.replicate size.toNat 0) a
      used + size.toNat < 2 ^ 64 ∧
      Module.WpWith Q (used + size.toNat) (mem.union mb) Fs (k a)
  | used, mem, Fs, .letmemLiteral b k =>
      let a := BitVec.ofNat 64 used
      let mb := WordLoopMem.atBytes b.data.toList a
      used + b.size < 2 ^ 64 ∧
      Module.WpWith Q (used + b.size) (mem.union mb) Fs (k a)
  | used, mem, S :: Fs, .letfn (t_r := t_r) argts f k =>
      ∃ F : FnWp argts t_r, S = ⟨argts, t_r, F⟩ ∧
        (∀ m' args Q', F m' args Q' → Body.Wp m' (f args) Q') ∧
        Module.WpWith Q used mem Fs (k F)
  | used, mem, [], .export_ funcs => Q used mem funcs
  | _, _, _, _ => False

/-- Extract the ordered list of `letfn` specifications `Fs` and `Module.WpWith` from any
`Module.Wp` on a parametric module (the accumulated memory equivalence is proved in
`Module.toT_walk`). -/
theorem Module.Wp.exists_with {sig : List FnTy} {Q : Nat → Mem 64 → fns FnWp sig → Prop}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module (TVar Val) (TLabel Cont) TFn sig}
    (h : Module.Sim (fun _ _ _ _ => True) m₁ m₂) :
    ∀ (used : Nat) (mem : Mem 64) (_j : Nat),
      WordLoopMem.DomBelow used mem →
      Module.Wp used mem m₁ Q →
      ∃ Fs, Module.WpWith Q used mem Fs m₁ := by
  induction h with
  | @letconst _ argts args op _ _ _ ih =>
    intro used mem _j hdom ⟨Q', hop, hk⟩
    exact ih (Op.evalT argts op args) used mem _j hdom (hk _ (Op.Wp_evalT op args Q' hop))
  | @letmemUninit size _ _ _ ih =>
    intro used mem j hdom ⟨hfit, hall⟩
    let bs : ByteArray := ByteArray.mk (Array.replicate size.toNat 0)
    have hbsLen : bs.data.toList.length = size.toNat := by simp [bs]
    have hbsSz : bs.size = size.toNat := (Array.length_toList (xs := bs.data)).symm.trans hbsLen
    have hbsList : bs.data.toList = List.replicate size.toNat 0 := by simp [bs]
    obtain ⟨hwrap, hdisj, hdom'⟩ := WordLoopMem.domBelow_adjoin hdom bs.data.toList (by omega)
    rw [hbsLen] at hdom'
    have hstep := hall (BitVec.ofNat 64 used) bs hbsSz (by rw [hbsSz]; omega) hdisj
    obtain ⟨Fs, hFs⟩ := ih (BitVec.ofNat 64 used) (used + size.toNat)
      (mem.union (WordLoopMem.atBytes bs.data.toList (BitVec.ofNat 64 used))) j hdom' hstep
    rw [hbsList] at hFs
    exact ⟨Fs, hfit, hFs⟩
  | @letmemLiteral b _ _ _ ih =>
    intro used mem j hdom ⟨hfit, hall⟩
    have hbsLen : b.data.toList.length = b.size := Array.length_toList
    obtain ⟨hwrap, hdisj, hdom'⟩ := WordLoopMem.domBelow_adjoin hdom b.data.toList (by omega)
    rw [hbsLen] at hdom'
    have hstep := hall (BitVec.ofNat 64 used) (by omega) hdisj
    obtain ⟨Fs, hFs⟩ := ih (BitVec.ofNat 64 used) (used + b.size)
      (mem.union (WordLoopMem.atBytes b.data.toList (BitVec.ofNat 64 used))) j hdom' hstep
    exact ⟨Fs, hfit, hFs⟩
  | letfn _ _ ih =>
    intro used mem j hdom ⟨F, hF, hk⟩
    obtain ⟨Fs, hFs⟩ := ih F (fnSym j) trivial used mem (j + 1) hdom hk
    exact ⟨⟨_, _, F⟩ :: Fs, F, rfl, hF, hFs⟩
  | export_ =>
    intro _ _ _ _ hw
    exact ⟨[], hw⟩

/-- Walk `Module.Sim` along `Module.WpWith`, proving:
1. `fnSigs` matches `Fs.map (fun S => (S.as, S.t))`.
2. Every function `j + k`'s translated `fnBody` (with precomputed `globAddrs`) satisfies `S.F`.
3. `Q` holds at the exact final `(used + globBytesList.length, mem.union (atBytes ...))`
   and exported functions satisfy `FnsRel (FnOk (envOf FsAll))`. -/
theorem Module.toT_walk {sig : List FnTy} {Q : Nat → Mem 64 → fns FnWp sig → Prop}
    {FsAll : List AnySpec}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module (TVar Val) (TLabel Cont) TFn sig}
    (h : Module.Sim (FnOk (envOf FsAll)) m₁ m₂) :
    ∀ (used : Nat) (mem : Mem 64) (j : Nat) (Fs : List AnySpec),
      (∀ k S, Fs[k]? = some S → FsAll[j + k]? = some S) →
      used < 2 ^ 64 →
      WordLoopMem.DomBelow used mem →
      Module.WpWith Q used mem Fs m₁ →
      Module.fnSigs used j m₂ = Fs.map (fun S => (S.as, S.t)) ∧
      (∀ k S, Fs[k]? = some S →
        ∀ (m : Mem 64) (args : vars type.Interp S.as) (Q' : Mem 64 → S.t.Interp → Prop)
          (X : XPost), S.F m args Q' →
          LeanQbe.T.wp (envOf FsAll) (fun (r : Tup Val [S.t.ty]) m' => Q' m' r.1) X
            (Module.fnBody S.as S.t (toTup S.as args) (j + k) j
              (Module.globAddrs used j m₂) m₂) m) ∧
      ∃ fs₁ : fns FnWp sig,
        used + (Module.globBytesList used j m₂).length < 2 ^ 64 ∧
        ∃ memEnd,
          memEnd = mem.union (WordLoopMem.atBytes (Module.globBytesList used j m₂)
            (BitVec.ofNat 64 used)) ∧
          WordLoopMem.DomBelow (used + (Module.globBytesList used j m₂).length) memEnd ∧
          Q (used + (Module.globBytesList used j m₂).length) memEnd fs₁ ∧
          FnsRel (FnOk (envOf FsAll)) sig fs₁ (Module.exportNames used j m₂) := by
  induction h with
  | @letconst _ argts args op _ _ _ ih =>
    intro used mem j Fs hsuf hused hdom hw
    obtain ⟨hs, hb, fs₁, hfit, memEnd, hmem, hdomEnd, hQ, hrel⟩ :=
      ih (Op.evalT argts op args) used mem j Fs hsuf hused hdom hw
    refine ⟨hs, ?_, fs₁, hfit, memEnd, hmem, hdomEnd, hQ, hrel⟩
    intro k S hk m fArgs Q' X hq
    exact Op.toT_evalT_wp op args (hb k S hk m fArgs Q' X hq)
  | @letmemUninit size _ k₂ _ ih =>
    intro used mem j Fs hsuf hused hdom ⟨hfitStep, hw⟩
    let chunk : List UInt8 := List.replicate size.toNat 0
    have hclen : chunk.length = size.toNat := List.length_replicate
    obtain ⟨_, _, hdom1⟩ := WordLoopMem.domBelow_adjoin hdom chunk (by omega)
    rw [hclen] at hdom1
    obtain ⟨hs, hb, fs₁, hfit, memEnd, hmem, hdomEnd, hQ, hrel⟩ :=
      ih (BitVec.ofNat 64 used) (used + size.toNat)
        (mem.union (WordLoopMem.atBytes chunk (BitVec.ofNat 64 used))) j Fs hsuf hfitStep hdom1 hw
    refine ⟨hs, ?_, fs₁, ?_, memEnd, ?_, ?_, ?_, hrel⟩
    · intro k S hk m fArgs Q' X hq
      exact hb k S hk m fArgs Q' X hq
    · simp only [Module.globBytesList, List.length_append, List.length_replicate]
      omega
    · simp only [Module.globBytesList]
      rw [hmem]
      let rest := Module.globBytesList (used + size.toNat) j (k₂ (BitVec.ofNat 64 used))
      have hrest : rest.length =
          (Module.globBytesList (used + size.toNat) j (k₂ (BitVec.ofNat 64 used))).length := rfl
      have hfitAll : chunk.length + rest.length ≤ 2 ^ 64 := by omega
      have hsub := List.At_append chunk rest (BitVec.ofNat 64 used) hfitAll
      have haddr : BitVec.ofNat 64 used + BitVec.ofNat 64 chunk.length =
          BitVec.ofNat 64 (used + size.toNat) := by
        rw [hclen, ← BitVec.ofNat_add]
      rw [haddr] at hsub
      rw [atBytes_eq chunk _ (by omega), atBytes_eq rest _ (by omega),
        atBytes_eq (chunk ++ rest) _ (by rw [List.length_append]; omega), hsub]
      apply Std.ExtHashMap.ext_getElem?; intro k
      simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Option.or_assoc]
    · simp only [Module.globBytesList, List.length_append, List.length_replicate]
      rwa [Nat.add_assoc] at hdomEnd
    · simp only [Module.globBytesList, List.length_append, List.length_replicate]
      rwa [Nat.add_assoc] at hQ
  | @letmemLiteral b _ k₂ _ ih =>
    intro used mem j Fs hsuf hused hdom ⟨hfitStep, hw⟩
    let chunk : List UInt8 := b.data.toList
    have hclen : chunk.length = b.size := Array.length_toList
    obtain ⟨_, _, hdom1⟩ := WordLoopMem.domBelow_adjoin hdom chunk (by omega)
    rw [hclen] at hdom1
    obtain ⟨hs, hb, fs₁, hfit, memEnd, hmem, hdomEnd, hQ, hrel⟩ :=
      ih (BitVec.ofNat 64 used) (used + b.size)
        (mem.union (WordLoopMem.atBytes chunk (BitVec.ofNat 64 used))) j Fs hsuf hfitStep hdom1 hw
    refine ⟨hs, ?_, fs₁, ?_, memEnd, ?_, ?_, ?_, hrel⟩
    · intro k S hk m fArgs Q' X hq
      exact hb k S hk m fArgs Q' X hq
    · simp only [Module.globBytesList, List.length_append]
      have hl : b.data.toList.length = b.size := Array.length_toList
      omega
    · simp only [Module.globBytesList]
      rw [hmem]
      let rest := Module.globBytesList (used + b.size) j (k₂ (BitVec.ofNat 64 used))
      have hrest : rest.length =
          (Module.globBytesList (used + b.size) j (k₂ (BitVec.ofNat 64 used))).length := rfl
      have hfitAll : chunk.length + rest.length ≤ 2 ^ 64 := by omega
      have hsub := List.At_append chunk rest (BitVec.ofNat 64 used) hfitAll
      have haddr : BitVec.ofNat 64 used + BitVec.ofNat 64 chunk.length =
          BitVec.ofNat 64 (used + b.size) := by
        rw [hclen, ← BitVec.ofNat_add]
      rw [haddr] at hsub
      rw [atBytes_eq chunk _ (by omega), atBytes_eq rest _ (by omega),
        atBytes_eq (chunk ++ rest) _ (by rw [List.length_append]; omega), hsub]
      apply Std.ExtHashMap.ext_getElem?; intro k
      simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Option.or_assoc]
    · simp only [Module.globBytesList, List.length_append]
      have hl : b.data.toList.length = b.size := Array.length_toList
      rw [hl, ← Nat.add_assoc]; exact hdomEnd
    · simp only [Module.globBytesList, List.length_append]
      have hl : b.data.toList.length = b.size := Array.length_toList
      rw [hl, ← Nat.add_assoc]; exact hQ
  | @letfn t_r argts _ _ _ _ hbody _ ih =>
    intro used mem j Fs hsuf hused hdom hw
    cases Fs with
    | nil => exact hw.elim
    | cons S Fs =>
      obtain ⟨F, rfl, hF, hw⟩ := hw
      have hok : FnOk (envOf FsAll) argts t_r F (fnSym j) := envOf_fnOk (hsuf 0 _ rfl)
      obtain ⟨hs, hb, fs₁, hfit, memEnd, hmem, hdomEnd, hQ, hrel⟩ :=
        ih F (fnSym j) hok used mem (j + 1) Fs
          (fun k S hk => by
            have := hsuf (k + 1) S hk
            rwa [show j + (k + 1) = j + 1 + k by omega] at this)
          hused hdom hw
      refine ⟨congrArg ((argts, t_r) :: ·) hs, ?_, fs₁, hfit, memEnd, hmem, hdomEnd, hQ, hrel⟩
      intro k S hk m args Q' X hq
      cases k with
      | zero =>
        cases hk
        have hwp := Body.toT_wp (X := X) (hbody LabelOk args) (hF m args Q' hq)
        rw [← ofTup_toTup argts args] at hwp
        simpa [Module.fnBody] using hwp
      | succ k =>
        have hrec := hb k S hk m args Q' X hq
        rw [show j + 1 + k = j + (k + 1) by omega] at hrec
        simpa [Module.fnBody, Module.globAddrs, show j ≠ j + (k + 1) by omega] using hrec
  | export_ hfs =>
    intro used mem j Fs _ hused hdom hw
    cases Fs with
    | cons => exact hw.elim
    | nil =>
      refine ⟨rfl, fun _ _ hk => absurd hk (by simp), _,
        by simpa [Module.globBytesList] using hused, mem, ?_, ?_, ?_, hfs⟩
      · apply Std.ExtHashMap.ext_getElem?; intro k
        simp [Module.globBytesList, WordLoopMem.atBytes, Std.ExtHashMap.union_eq,
          Std.ExtHashMap.getElem?_union]
      · simpa [Module.globBytesList] using hdom
      · dsimp only [Module.WpWith] at hw
        simpa [Module.globBytesList] using hw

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
there exists a contract environment `Γ` such that `ModuleOk Γ (toT mod)` holds, the global memory
footprint `(globBytes mod).size < 2 ^ 64`, `Q` holds at
`((globBytes mod).size, (globBytes mod).At 0#64)`
for exported specs `fs₁`, and every exported symbol in `Module.exportNames` implements its spec
in `Env.ofModule (toT mod) Γ`. -/
theorem toT_ok_of_moduleWp {sig : List FnTy} {mod : PModuleTy sig} (hwf : mod.Wf)
    {Q : Nat → Mem 64 → fns FnWp sig → Prop}
    (hwp : Module.Wp 0 ∅ (mod type.Interp Pre FnWp) Q) :
    ∃ (Γ : Env) (fs₁ : fns FnWp sig),
      ModuleOk Γ (toT mod) ∧
      (globBytes mod).size < 2 ^ 64 ∧
      Q (globBytes mod).size ((globBytes mod).data.toList.At 0#64) fs₁ ∧
      FnsRel (FnOk Γ) sig fs₁ (Module.exportNames 0 0 (mod (TVar Val) (TLabel Cont) TFn)) := by
  have hpar : mod.Parametric := hwf.toParametric
  have hsim1 : Module.Sim (fun _ _ _ _ => True)
      (mod type.Interp Pre FnWp) (mod (TVar Val) (TLabel Cont) TFn) :=
    hpar (L₁ := Pre) (L₂ := TLabel Cont) (F₁ := FnWp) (F₂ := TFn) (fun _ _ _ _ => True)
  obtain ⟨Fs, hWpWith⟩ :=
    Module.Wp.exists_with hsim1 0 ∅ 0 WordLoopMem.domBelow_empty hwp
  have hsim2 : Module.Sim (FnOk (envOf Fs))
      (mod type.Interp Pre FnWp) (mod (TVar Val) (TLabel Cont) TFn) :=
    hpar (L₁ := Pre) (L₂ := TLabel Cont) (F₁ := FnWp) (F₂ := TFn) (FnOk (envOf Fs))
  obtain ⟨hsigs, hbodies, fs₁, hfitG, memEnd, hmemEnd, _, hQ, hrel⟩ :=
    Module.toT_walk (FsAll := Fs) hsim2 0 ∅ 0 Fs
      (fun k S h => by rwa [Nat.zero_add]) (by decide) WordLoopMem.domBelow_empty hWpWith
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
      obtain ⟨S, hS, hSeq⟩ := Option.map_eq_some_iff.mp hi
      cases hSeq
      obtain ⟨i', S', args, Qw, hS', hname, hF, heq⟩ := hΓ
      have hii : i' = i := (fnSym_inj hname).symm
      subst hii
      cases Option.some.inj (hS'.symm.trans hS)
      dsimp only at xs Q' heq ⊢
      obtain ⟨rfl, rfl⟩ : xs = toTup S.as args ∧ Q' = fun r m' => Qw m' r.1 := by
        simpa using heq
      have hbody := hbodies i' S hS m args Qw X hF
      rwa [Nat.zero_add] at hbody
  have hgSize : (globBytes mod).size =
      (Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn)).length := by
    simp [globBytes, ByteArray.size]
  have hgList : (globBytes mod).data.toList =
      Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn) := by
    simp [globBytes]
  rw [Nat.zero_add] at hfitG hQ
  have hmem0Eq : memEnd = (globBytes mod).data.toList.At 0#64 := by
    have hgb : (globBytes mod).data.toList.length = (globBytes mod).size := Array.length_toList
    rw [hmemEnd, ← atBytes_eq _ 0#64 (by rw [hgb]; omega), hgList]
    apply Std.ExtHashMap.ext_getElem?; intro k
    change (Std.ExtHashMap.emptyWithCapacity.union _)[k]? = _
    simp [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, WordLoopMem.atBytes]
  rw [← hgSize, hmem0Eq] at hQ
  exact ⟨envOf Fs, fs₁, hModOk, by omega, hQ, hrel⟩

/-- **Master `WordLoopMem → LeanQbe.T` Bridge Theorem:**
For ANY well-formed 3-ByteArray `WordLoopMem` module `mod` satisfying `CallSpec mod bs₁ bs₂ bs₃ Q`,
its translation `toT mod` satisfies `LeanQbe.T.ModuleOk Γ (toT mod)` (with zero per-module
side conditions!), contains the exported entry function `entryFn` with signature `[i64×6] → [i64]`,
and `entryFn` satisfies `Func.wp (Env.ofModule (toT mod) Γ)` on base-0 flat memory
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
  have hpar : mod.Parametric := hwf.toParametric
  have hsim1 : Module.Sim (fun _ _ _ _ => True)
      (mod type.Interp Pre FnWp) (mod (TVar Val) (TLabel Cont) TFn) :=
    hpar (L₁ := Pre) (L₂ := TLabel Cont) (F₁ := FnWp) (F₂ := TFn) (fun _ _ _ _ => True)
  obtain ⟨Fs, hWpWith⟩ :=
    Module.Wp.exists_with hsim1 0 ∅ 0 WordLoopMem.domBelow_empty hspec
  have hsim2 : Module.Sim (FnOk (envOf Fs))
      (mod type.Interp Pre FnWp) (mod (TVar Val) (TLabel Cont) TFn) :=
    hpar (L₁ := Pre) (L₂ := TLabel Cont) (F₁ := FnWp) (F₂ := TFn) (FnOk (envOf Fs))
  obtain ⟨hsigs, hbodies, fs₁, hfitG, memEnd, hmemEnd, hdomEnd, ⟨hfitAll, hcall⟩, hrel⟩ :=
    Module.toT_walk (FsAll := Fs) hsim2 0 ∅ 0 Fs
      (fun k S h => by rwa [Nat.zero_add]) (by decide) WordLoopMem.domBelow_empty hWpWith
  -- 1. Prove `ModuleOk (envOf Fs) (toT mod)`.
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
      obtain ⟨S, hS, hSeq⟩ := Option.map_eq_some_iff.mp hi
      cases hSeq
      obtain ⟨i', S', args, Qw, hS', hname, hF, heq⟩ := hΓ
      have hii : i' = i := (fnSym_inj hname).symm
      subst hii
      cases Option.some.inj (hS'.symm.trans hS)
      dsimp only at xs Q' heq ⊢
      obtain ⟨rfl, rfl⟩ : xs = toTup S.as args ∧ Q' = fun r m' => Qw m' r.1 := by
        simpa using heq
      have hwp := hbodies i' S hS m args Qw X hF
      rwa [Nat.zero_add] at hwp
  -- 2. Unpack exported function contract from `hrel` and `hcall`.
  have hgSize : (globBytes mod).size =
      (Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn)).length := by
    simp [globBytes, ByteArray.size]
  have hgList : (globBytes mod).data.toList =
      Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn) := by
    simp [globBytes]
  rw [Nat.zero_add] at hfitG hdomEnd hfitAll
  have hfitTot : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64 := by
    omega
  have hl1 : bs₁.data.toList.length = bs₁.size := Array.length_toList
  have hl2 : bs₂.data.toList.length = bs₂.size := Array.length_toList
  have hl3 : bs₃.data.toList.length = bs₃.size := Array.length_toList
  obtain ⟨hw1, hd1, hdom1⟩ := WordLoopMem.domBelow_adjoin hdomEnd bs₁.data.toList (by omega)
  obtain ⟨hw2, hd2, hdom2⟩ := WordLoopMem.domBelow_adjoin hdom1 bs₂.data.toList (by omega)
  obtain ⟨hw3, hd3, _⟩ := WordLoopMem.domBelow_adjoin hdom2 bs₃.data.toList (by omega)
  rw [hl1] at hw1 hdom1 hw2 hd2 hdom2 hw3 hd3
  rw [hl2] at hw2 hdom2 hw3 hd3
  rw [hl3] at hw3
  have hcall' := hcall
    (BitVec.ofNat 64 (Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn)).length) hw1 hd1
    (BitVec.ofNat 64 ((Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn)).length +
      bs₁.size)) hw2 hd2
    (BitVec.ofNat 64 ((Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn)).length +
      bs₁.size + bs₂.size)) hw3 hd3
  let Q' : Mem 64 → BitVec 64 → Prop := fun mem' val =>
    ∃ bs₁' bs₂' bs₃' : ByteArray,
      ReadsBytes mem'
        (BitVec.ofNat 64 (Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn)).length)
        bs₁.size bs₁' ∧
      ReadsBytes mem'
        (BitVec.ofNat 64 ((Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn)).length +
          bs₁.size))
        bs₂.size bs₂' ∧
      ReadsBytes mem'
        (BitVec.ofNat 64 ((Module.globBytesList 0 0 (mod (TVar Val) (TLabel Cont) TFn)).length +
          bs₁.size + bs₂.size))
        bs₃.size bs₃' ∧
      Q (bs₁', bs₂', bs₃', val)
  generalize hexp : Module.exportNames 0 0 (mod (TVar Val) (TLabel Cont) TFn) = exps at hrel
  cases hrel with
  | @cons _ _ _ _ f_e _ _ hf _ =>
    have hexp1 : f_e = entrySym mod := by
      unfold entrySym; rw [hexp]
    have hΓentry := hf _ _ Q' hcall'
    obtain ⟨i_e, S_e, args_e, Qw_e, hS_e, hname_e, hF_e, heq_e⟩ := hΓentry
    have hname_e' : entrySym mod = fnSym i_e := hexp1 ▸ hname_e
    have hsig_i : (Module.fnSigs 0 0 (mod (TVar Val) (TLabel Cont) TFn))[i_e]? =
        some (S_e.as, S_e.t) := by
      rw [hsigs, List.getElem?_map, hS_e]; rfl
    have hzip_i : ((Module.fnSigs 0 0 (mod (TVar Val) (TLabel Cont) TFn)).zipIdx)[i_e]? =
        some ((S_e.as, S_e.t), i_e) := getElem?_zipIdx_of_some hsig_i
    let entryFn : Fn :=
      ⟨fnSym i_e, tys S_e.as, [S_e.t.ty],
        fun V L xs => Module.fnBody S_e.as S_e.t xs i_e 0
          (Module.globAddrs 0 0 (mod (TVar Val) (TLabel Cont) TFn))
          (mod (TVar V) (TLabel L) TFn)⟩
    have hentryMem : entryFn ∈ (toT mod).fns := by
      simp only [toT, List.mem_map]
      exact ⟨((S_e.as, S_e.t), i_e), List.mem_of_getElem? hzip_i, rfl⟩
    have hEqAs : entryFn.as = [i64, i64, i64, i64, i64, i64] := by
      have := congrArg Sigma.fst heq_e; exact this.symm
    have hEqRs : entryFn.rs = [i64] := by
      cases S_e.t; rfl
    have hnameEntry : entryFn.name = entrySym mod := hname_e'.symm
    have hmem0Eq : memEnd = WordLoopMem.atBytes (globBytes mod).data.toList 0#64 := by
      rw [hmemEnd, hgList]
      apply Std.ExtHashMap.ext_getElem?; intro k
      change (Std.ExtHashMap.emptyWithCapacity.union _)[k]? = _
      simp [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, WordLoopMem.atBytes]
    have hmem3Eq :
        (((memEnd.union
            (WordLoopMem.atBytes bs₁.data.toList
              (BitVec.ofNat 64 (Module.globBytesList 0 0
                (mod (TVar Val) (TLabel Cont) TFn)).length))).union
            (WordLoopMem.atBytes bs₂.data.toList
              (BitVec.ofNat 64 ((Module.globBytesList 0 0
                (mod (TVar Val) (TLabel Cont) TFn)).length + bs₁.size)))).union
            (WordLoopMem.atBytes bs₃.data.toList
              (BitVec.ofNat 64 ((Module.globBytesList 0 0
                (mod (TVar Val) (TLabel Cont) TFn)).length + bs₁.size + bs₂.size)))) =
        (callMemBase0 mod bs₁ bs₂ bs₃).data.toList.At 0#64 := by
      have hgb : (globBytes mod).data.toList.length = (globBytes mod).size := Array.length_toList
      have htotLen : (callMemBase0 mod bs₁ bs₂ bs₃).data.toList.length =
          (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size :=
        (Array.length_toList (xs := (callMemBase0 mod bs₁ bs₂ bs₃).data)).trans
          (callMemBase0_size mod bs₁ bs₂ bs₃)
      rw [← atBytes_eq _ 0#64 (by omega)]
      rw [callMemBase0_data_toList, hmem0Eq, ← hgSize]
      have h1 := WordLoopMem.atBytes_append_base0 (bs₁ := (globBytes mod).data.toList)
        (bs₂ := bs₁.data.toList) (by rw [hgb, hl1]; omega)
      have h2 := WordLoopMem.atBytes_append_base0
        (bs₁ := (globBytes mod).data.toList ++ bs₁.data.toList)
        (bs₂ := bs₂.data.toList)
        (by rw [List.length_append, hgb, hl1, hl2]; omega)
      have h3 := WordLoopMem.atBytes_append_base0
        (bs₁ := (globBytes mod).data.toList ++ bs₁.data.toList ++ bs₂.data.toList)
        (bs₂ := bs₃.data.toList)
        (by rw [List.length_append, List.length_append, hgb, hl1, hl2, hl3]; omega)
      simp only [List.length_append, hgb, hl1, hl2] at h1 h2 h3
      rw [h3, h2, h1]
    have hΓentry2 : envOf Fs entryFn.name entryFn.as entryFn.rs
        (hEqAs ▸ callArgsBase0 (globBytes mod).size bs₁.size bs₂.size bs₃.size)
        ((callMemBase0 mod bs₁ bs₂ bs₃).data.toList.At 0#64)
        (fun r m' => Q' m' (hEqRs ▸ r).1) (fun _ _ _ _ => False) := by
      have hG := hf _ _ Q' hcall'
      rw [hmem3Eq, ← hgSize] at hG
      dsimp only [entryFn] at hEqAs hEqRs ⊢
      rw [← hname_e', ← hexp1]
      have htys_inj : ∀ {l₁ l₂ : List WordLoopMem.type}, tys l₁ = tys l₂ → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => cases h
        | cons a l₁ ih =>
          intro l₂ h
          cases l₂ with
          | nil => cases h
          | cons b l₂ =>
            cases a; cases b
            exact congrArg (.word :: ·) (ih (List.cons.inj h).2)
      rcases S_e with ⟨as_e, t_e, F_e⟩
      dsimp only at hEqAs hEqRs ⊢
      have hAs : as_e = [.word, .word, .word, .word, .word, .word] := htys_inj hEqAs
      cases hAs
      cases t_e
      exact hG
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hentryMem
    have hwp0 : Func.wp (Env.ofModule (toT mod) (envOf Fs)) entryFn.body
        (hEqAs ▸ callArgsBase0 (globBytes mod).size bs₁.size bs₂.size bs₃.size)
        ((callMemBase0 mod bs₁ bs₂ bs₃).data.toList.At 0#64)
        (fun r m' => Q' m' (hEqRs ▸ r).1) (fun _ _ _ _ => False) :=
      (hModOk.ofModule.fnsOk pre entryFn post hsplit).2.2 _ _ _ _
        ⟨List.mem_append_left _ (List.mem_map_of_mem hentryMem), hΓentry2⟩
    refine ⟨envOf Fs, entryFn, hModOk, hentryMem, hnameEntry, ⟨hEqAs, hEqRs⟩, hfitTot, ?_⟩
    refine LeanQbe.T.wp_mono (fun r m' hq' => ?_) (fun _ _ _ _ hx => hx) _ _ hwp0
    obtain ⟨b₁', b₂', b₃', hr₁, hr₂, hr₃, hq⟩ := hq'
    rw [← hgSize] at hr₁ hr₂ hr₃
    unfold ReadsBytes at hr₁ hr₂ hr₃
    rw [loadBytes_eq] at hr₁ hr₂ hr₃
    exact ⟨b₁', b₂', b₃', hr₁, hr₂, hr₃, hq⟩

end Correctness

end WordLoopMem
