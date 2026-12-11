module

public import WordLoopMemBase

/-!
# Memory-Extended WordLoop Semantics, Determinism, and Reference Interpreter (`WordLoopMem`)

Refined memory-extended WordLoop language, weakest-precondition semantics, 3-ByteArray external
call specification (`CallSpec`), sound-interpreter determinism (**Goal 1**), and a crisp, total,
sound reference interpreter (**Goal 2**):

1. **Refined Memory Semantics**:
   - `Op` (`const`, `add`, `ceq`, `shl`, `lshr`, `cult`) retains internal nondeterminism on
     shifts `≥ 64`.
   - `MemOp` (`load`, `store`, `load8`, `store8`) operates on `WordLoopMem.Mem 64` (little-endian).
   - `Body.Wp` properly threads post-state memory `mem'` through `call`, `memop`, `goto`, and
     `loop` (`Pre ts := Mem 64 → vars type.Interp ts → Prop`), fixing stale-memory soundness holes.
   - `Module.Wp` tracks cumulative allocation size `used` (ruling out vacuous quantification over
     unsatisfiable disjoint placements), quantifies over all non-wrapping disjoint placements of
     `letmemUninit` (arbitrary initial bytes) and `letmemLiteral`, and passes `(used, mem, funcs)`
     to the continuation at `export_` so exported specs remain in scope of module global addresses.
   - `CallSpec` pins the three caller `ByteArray`s in-place at their exact input addresses and
     lengths via `ReadsBytes` (with `readsBytes_of_sep` bridge), passing the read-back postcondition
     directly to the exported function without an extra `∃ Q' ... ∀` consequence wrapper
     (`CallSpec.mono` follows from parametricity via `Module.Wp.sim_mono`).
2. **Goal 1 (Sound-Interpreter Determinism)**:
   - `SoundCallInterp`, `TotalSoundCallInterp`, `SoundFuelCallInterp`.
   - `soundCallInterp_det`, `totalSoundCallInterp_det`, `soundFuelCallInterp_det`,
     `soundOutcome_det`: all sound interpreters return equal `ByteArrayRetTy` results whenever
     `∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)`.
3. **Goal 2 (Reference Interpreter)**:
   - `Body.run`, `Module.run`, `refRunCall` (fuel-indexed) and `refEvalCall` (fuel-free via
     constructive `findFuel`), packaged as `refFuelCallInterp`, `refCallInterp`,
     `refTotalCallInterp`.
   - `refRunCall_sound`, `refRunCall_total`, `CallSpec.not_false`, `CallSpec.singleton_unique`,
     `refInterp_eq_soundCallInterp`, `refTotalInterp_eq_totalSoundCallInterp`, and
     `refRunCall_ok_eq_soundCallInterp`.
-/

set_option autoImplicit false

@[expose] public section

namespace WordLoopMem

open Std Std.ExtHashMap
open scoped WordLoopMem

def lshr64 (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (a.toNat >>> b.toNat)

inductive type : Type
  | word : type
  deriving Repr, BEq, DecidableEq

@[reducible]
def type.Interp (t : type) : Type :=
  match t with
  | .word => BitVec 64

section var
variable (var : type → Type)
variable (label : List type → Type)
variable (fn : List type → type → Type)

@[reducible]
def vars (l : List type) : Type :=
  match l with
  | .cons t ts => var t × vars ts
  | .nil => Unit

abbrev FnTy := List type × type

@[reducible]
def fns (l : List FnTy) : Type :=
  match l with
  | .cons (argts, t_r) ts => fn argts t_r × fns ts
  | .nil => Unit

def FnWp (argts : List type) (t_r : type) : Type :=
  Mem 64 → vars type.Interp argts → (Mem 64 → type.Interp t_r → Prop) → Prop

inductive Op : List type → type → Type
  | const : BitVec 64 → Op [] .word
  | add : Op [.word, .word] .word
  | ceq : Op [.word, .word] .word
  | shl : Op [.word, .word] .word
  | lshr : Op [.word, .word] .word
  | cult : Op [.word, .word] .word

inductive MemOp : List type → List type → Type
  | load : MemOp [.word] [.word]
  | store : MemOp [.word, .word] []
  | load8 : MemOp [.word] [.word]
  | store8 : MemOp [.word, .word] []

section body
variable (t : type)
inductive Body : Type
  | ret : var t → Body
  | call : ∀ {l_d t'}, fn l_d t' → vars var l_d → (var t' → Body) → Body
  | letin : ∀ {t'} (l : List type), vars var l → Op l t' → (var t' → Body) → Body
  | memop : ∀ {ts} (l : List type), vars var l → MemOp l ts → (vars var ts → Body) → Body
  | ifnz : var .word → Body → Body → Body
  | goto : ∀ {t'}, vars var t' → label t' → Body
  | loop : ∀ {t_c t_b : List type},
      vars var t_c →
      (label t_c → label t_b → vars var t_c → Body) →
      (vars var t_b → Body) →
      Body
  | unreach : Body
end body

section mod
variable (sig : List FnTy)
inductive Module : Type
  | letconst : ∀ {t'} (argts : List type), vars var argts → Op argts t' →
      (var t' → Module) → Module
  | letmemUninit (size : var .word) : (var .word → Module) → Module
  | letmemLiteral : ByteArray → (var .word → Module) → Module
  | letfn : ∀ {t_r} (argts : List type), (vars var argts → Body var label fn t_r) →
      (fn argts t_r → Module) → Module
  | export_ : fns fn sig → Module
end mod

/-! ## 1. Weakest-Precondition Semantics (`Op.Wp`, `MemOp.Wp`, `Body.Wp`, `Module.Wp`) -/

def Op.Wp {t : type} : (argts : List type) → (op : Op argts t) →
    (args : vars type.Interp argts) → (Q : type.Interp t → Prop) → Prop
  | _, .const c, (), Q => Q c
  | _, .add, (a, b, ()), Q => Q (a + b)
  | _, .ceq, (a, b, ()), Q => Q (if a = b then 1 else 0)
  | _, .shl, (a, b, ()), Q => ∀ r, (b.toNat < 64 → r = a <<< b) → Q r
  | _, .lshr, (a, b, ()), Q => ∀ r, (b.toNat < 64 → r = lshr64 a b) → Q r
  | _, .cult, (a, b, ()), Q => Q (if a < b then 1 else 0)

def MemOp.Wp {ts : List type} : Mem 64 → (argts : List type) → MemOp argts ts →
    vars type.Interp argts → (Mem 64 → vars type.Interp ts → Prop) → Prop
  | m, _, .load, (a, ()), Q =>
      ∃ x, loadInt m a 8 = some x ∧ Q m (BitVec.ofInt 64 x, ())
  | m, _, .store, (a, v, ()), Q =>
      (∃ i, loadInt m a 8 = some i) ∧ Q (storeInt m a 8 v.toInt) ()
  | m, _, .load8, (a, ()), Q =>
      ∃ x, loadInt m a 1 = some x ∧ Q m (BitVec.ofInt 64 x, ())
  | m, _, .store8, (a, v, ()), Q =>
      (∃ i, loadInt m a 1 = some i) ∧ Q (storeInt m a 1 v.toInt) ()

abbrev Pre : List type → Type := fun ts => Mem 64 → vars type.Interp ts → Prop

inductive Body.Wp {t : type} :
    Mem 64 → Body type.Interp Pre FnWp t → (Mem 64 → type.Interp t → Prop) → Prop
  | ret {mem Q v} :
      Q mem v →
      Wp mem (.ret v) Q
  | call {mem l_d t' f x k Q} {Q' : Mem 64 → type.Interp t' → Prop} :
      f mem x Q' →
      (∀ mem' r, Q' mem' r → Wp mem' (k r) Q) →
      Wp mem (.call (l_d := l_d) (t' := t') f x k) Q
  | letin {mem t' k Q} {Q' : type.Interp t' → Prop} {argts args op} :
      op.Wp argts args Q' →
      (∀ x, Q' x → Wp mem (k x) Q) →
      Wp mem (.letin argts args op k) Q
  | memop {mem ts k Q} {Q' : Mem 64 → vars type.Interp ts → Prop} {argts args op} :
      op.Wp mem argts args Q' →
      (∀ mem' x, Q' mem' x → Wp mem' (k x) Q) →
      Wp mem (.memop argts args op k) Q
  | ifnz {mem c Q e_t e_f} :
      (c ≠ 0 → Wp mem e_t Q) →
      (c = 0 → Wp mem e_f Q) →
      Wp mem (.ifnz c e_t e_f) Q
  | goto {mem t' l Q arg} :
      l mem arg →
      Wp mem (.goto (t' := t') arg l) Q
  | loop {mem Q t_c t_b arg body after} (P_c : Pre t_c) (P_b : Pre t_b) :
      Wp mem (body P_c P_b arg) Q →
      (∀ mem_c arg_c, P_c mem_c arg_c →
        Wp mem_c (@Body.loop type.Interp Pre FnWp t t_c t_b arg_c body after) Q) →
      (∀ mem_b arg_b, P_b mem_b arg_b → Wp mem_b (after arg_b) Q) →
      Wp mem (@Body.loop type.Interp Pre FnWp t t_c t_b arg body after) Q

/-- Adjoin a non-wrapping byte slice `b` at address `a` disjoint from `mem`. -/
def AdjoinAt (mem : Mem 64) (a : BitVec 64) (b : ByteArray) (Q : Mem 64 → Prop) : Prop :=
  a.toNat + b.size < 2 ^ 64 →
  let mb := atBytes b.data.toList a
  mem.inter mb = ∅ →
  Q (mem.union mb)

/-- Adjoin `b` at every disjoint non-wrapping 64-bit address `a`. -/
def AdjoinBytes (mem : Mem 64) (b : ByteArray) (Q : BitVec 64 → Mem 64 → Prop) : Prop :=
  ∀ a : BitVec 64, AdjoinAt mem a b (Q a)

/-- Module-level WP: tracks total static allocation size `used` (ruling out vacuous memory
exhaustion) and global memory `mem`, universally quantifying over all disjoint non-wrapping
placements (and arbitrary initial bytes for `letmemUninit`), and passing `(used, mem, funcs)`
to `Q` at `export_` so exported specs remain in scope of module global addresses. -/
def Module.Wp (used : Nat) (mem : Mem 64) {sig : List FnTy}
    (mod : Module type.Interp Pre FnWp sig)
    (Q : Nat → Mem 64 → fns FnWp sig → Prop) : Prop :=
  match mod with
  | .letconst argts args op k =>
      ∃ Q' : _ → Prop, op.Wp argts args Q' ∧ ∀ x, Q' x → Wp used mem (k x) Q
  | .letmemUninit size k =>
      used + size.toNat < 2 ^ 64 ∧
      ∀ (a : BitVec 64) (b : ByteArray),
        b.size = size.toNat →
        AdjoinAt mem a b fun mem' => Wp (used + size.toNat) mem' (k a) Q
  | .letmemLiteral b k =>
      used + b.size < 2 ^ 64 ∧
      AdjoinBytes mem b fun a mem' => Wp (used + b.size) mem' (k a) Q
  | .letfn argts f k =>
      ∃ F : FnWp argts _,
        (∀ mem' args Q', F mem' args Q' → Body.Wp mem' (f args) Q') ∧
        Wp used mem (k F) Q
  | .export_ funcs => Q used mem funcs

theorem Body.Wp.mono {t : type} {mem : Mem 64} {b : Body type.Interp Pre FnWp t}
    {Q₁ Q₂ : Mem 64 → type.Interp t → Prop}
    (himp : ∀ m v, Q₁ m v → Q₂ m v) (hw : Body.Wp mem b Q₁) : Body.Wp mem b Q₂ := by
  induction hw with
  | ret hq => exact .ret (himp _ _ hq)
  | call hf _ ih => exact .call hf fun m' r hr => ih m' r hr himp
  | letin hop _ ih => exact .letin hop fun x hx => ih x hx himp
  | memop hop _ ih => exact .memop hop fun m' x hx => ih m' x hx himp
  | ifnz _ _ iht ihf => exact .ifnz (fun h => iht h himp) (fun h => ihf h himp)
  | goto hl => exact .goto hl
  | loop P_c P_b _ _ _ ihb ihc iha =>
    exact .loop P_c P_b (ihb himp) (fun m c h => ihc m c h himp) (fun m b h => iha m b h himp)

theorem Body.Wp.loop_induction {t : type} {t_c t_b : List type}
    {body : Pre t_c → Pre t_b → vars type.Interp t_c → Body type.Interp Pre FnWp t}
    {after : vars type.Interp t_b → Body type.Interp Pre FnWp t}
    {Q : Mem 64 → type.Interp t → Prop}
    {motive : Mem 64 → vars type.Interp t_c → Prop}
    (step : ∀ (P_c : Pre t_c) (P_b : Pre t_b) m a,
      Body.Wp m (body P_c P_b a) Q →
      (∀ m' a', P_c m' a' → motive m' a') →
      (∀ m' b, P_b m' b → Body.Wp m' (after b) Q) →
      motive m a)
    {m : Mem 64} {a : vars type.Interp t_c}
    (h : Body.Wp m (.loop a body after) Q) : motive m a := by
  generalize hl : Body.loop a body after = l at h
  induction h generalizing a with
  | loop P_c P_b hbody _ hafter _ ih _ =>
    cases hl
    exact step P_c P_b _ a hbody (fun m' a' ha' => ih m' a' ha' step rfl) hafter
  | _ => cases hl

theorem Module.Wp.mono {sig : List FnTy} {used : Nat} {mem : Mem 64}
    {mod : Module type.Interp Pre FnWp sig}
    {Q₁ Q₂ : Nat → Mem 64 → fns FnWp sig → Prop}
    (himp : ∀ u m fs, Q₁ u m fs → Q₂ u m fs)
    (hw : Module.Wp used mem mod Q₁) : Module.Wp used mem mod Q₂ := by
  induction mod generalizing used mem with
  | letconst argts args op k ih =>
    obtain ⟨Q', hop, hk⟩ := hw
    exact ⟨Q', hop, fun x hx => ih x (hk x hx)⟩
  | letmemUninit size k ih =>
    obtain ⟨hfit, hall⟩ := hw
    exact ⟨hfit, fun a b hlen hwrap hdisj => ih a (hall a b hlen hwrap hdisj)⟩
  | letmemLiteral b k ih =>
    obtain ⟨hfit, hall⟩ := hw
    exact ⟨hfit, fun a hwrap hdisj => ih a (hall a hwrap hdisj)⟩
  | letfn argts f k ih =>
    obtain ⟨F, hF, hk⟩ := hw
    exact ⟨F, hF, ih F hk⟩
  | export_ funcs =>
    exact himp used mem funcs hw

end var

/-! ## 2. External 3-ByteArray Call API (`CallSpec`, `CallSafe`) -/

abbrev PModuleTy (sig : List FnTy) : Type 1 :=
  ∀ (var : type → Type) (label : List type → Type) (fn : List type → type → Type),
    Module var label fn sig

abbrev byteArraySig : List FnTy :=
  [([.word, .word, .word, .word, .word, .word], .word)]

abbrev ByteArrayRetTy : Type :=
  ByteArray × ByteArray × ByteArray × BitVec 64

/-- `ReadsBytes m a len bs`: reading `len` bytes from `m` starting at `a` yields exactly `bs`. -/
def ReadsBytes (m : Mem 64) (a : BitVec 64) (len : Nat) (bs : ByteArray) : Prop :=
  loadBytes m a len = some bs.data.toList

theorem ReadsBytes.unique {m : Mem 64} {a : BitVec 64} {len : Nat} {b₁ b₂ : ByteArray}
    (h₁ : ReadsBytes m a len b₁) (h₂ : ReadsBytes m a len b₂) : b₁ = b₂ := by
  unfold ReadsBytes at h₁ h₂
  have hl : b₁.data.toList = b₂.data.toList := Option.some.inj (h₁.symm.trans h₂)
  apply ByteArray.ext
  exact Array.toList_inj.mp hl

theorem ReadsBytes.size_eq {m : Mem 64} {a : BitVec 64} {len : Nat} {bs : ByteArray}
    (h : ReadsBytes m a len bs) : bs.size = len := by
  have hl := loadBytes_length h
  exact (Array.length_toList (xs := bs.data)).symm.trans hl

theorem readsBytes_of_sep {m : Mem 64} {a : BitVec 64} {len : Nat} {bs : ByteArray}
    {R : Mem 64 → Prop} (hsz : bs.size = len) (hfit : len ≤ 2 ^ 64)
    (hsep : (Eq (atBytes bs.data.toList a) ⋆ R) m) : ReadsBytes m a len bs := by
  have hlen : bs.data.toList.length = len := (Array.length_toList (xs := bs.data)).trans hsz
  rw [ReadsBytes, ← hlen]
  exact loadBytes_sep_left (by omega) (fun _ h => h.symm) hsep

/-- Top-level 3-ByteArray external call specification (`CallSpec`).

Single-shot semantics: each top-level call runs with fresh module initialization from `(0, ∅)`
(no state is persisted across separate external calls); `letmemLiteral` behaves as mutable
initialized `.data`, and `0#64` is a valid allocation address.

A module `mod` satisfies `CallSpec mod bs₁ bs₂ bs₃ Q` iff:
1. Initializing module globals (`letconst`, `letmemUninit`, `letmemLiteral`) at all disjoint
   non-wrapping placements leaves total static footprint `used` with
   `used + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64`.
2. Adjoining `bs₁`, `bs₂`, `bs₃` at ANY three disjoint non-wrapping addresses `addr₁, addr₂, addr₃`
   and calling the exported function on `(addr₁, bs₁.size, addr₂, bs₂.size, addr₃, bs₃.size)`
   terminates safely in `(mem', val)`.
3. Reading back the three caller buffers in-place at `(addr₁, bs₁.size)`, `(addr₂, bs₂.size)`,
   `(addr₃, bs₃.size)` yields `(bs₁', bs₂', bs₃')` such that `Q (bs₁', bs₂', bs₃', val)`. -/
def CallSpec (mod : PModuleTy byteArraySig) (bs₁ bs₂ bs₃ : ByteArray)
    (Q : ByteArrayRetTy → Prop) : Prop :=
  Module.Wp 0 ∅ (mod type.Interp Pre FnWp) fun used mem funcs =>
    used + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64 ∧
    AdjoinBytes mem bs₁ fun addr₁ mem₁ =>
    AdjoinBytes mem₁ bs₂ fun addr₂ mem₂ =>
    AdjoinBytes mem₂ bs₃ fun addr₃ mem₃ =>
      funcs.1 mem₃
        (addr₁, BitVec.ofNat 64 bs₁.size,
         addr₂, BitVec.ofNat 64 bs₂.size,
         addr₃, BitVec.ofNat 64 bs₃.size, ())
        (fun mem' val =>
          ∃ bs₁' bs₂' bs₃' : ByteArray,
            ReadsBytes mem' addr₁ bs₁.size bs₁' ∧
            ReadsBytes mem' addr₂ bs₂.size bs₂' ∧
            ReadsBytes mem' addr₃ bs₃.size bs₃' ∧
            Q (bs₁', bs₂', bs₃', val))

/-- Alias for `CallSpec`. -/
abbrev CallWp := CallSpec

/-- Safety & termination witness for a 3-ByteArray call (independent of any specific `Q`). -/
def CallSafe (mod : PModuleTy byteArraySig) (bs₁ bs₂ bs₃ : ByteArray) : Prop :=
  CallSpec mod bs₁ bs₂ bs₃ (fun _ => True)

/-! ## 3. Relational Well-Formedness (`Wf`) and Parametricity (`Sim`) -/

section WfAndSim

abbrev VarCtx (V₁ V₂ : type → Type) : Type := List ((t : type) × V₁ t × V₂ t)
abbrev LblCtx (L₁ L₂ : List type → Type) : Type := List ((ts : List type) × L₁ ts × L₂ ts)
abbrev FnCtx (F₁ F₂ : List type → type → Type) : Type :=
  List ((as : List type) × (r : type) × F₁ as r × F₂ as r)

def VarsInCtx {V₁ V₂ : type → Type} (Gv : VarCtx V₁ V₂) :
    (ts : List type) → vars V₁ ts → vars V₂ ts → Prop
  | [], (), () => True
  | t :: ts, (x₁, xs₁), (x₂, xs₂) => ⟨t, x₁, x₂⟩ ∈ Gv ∧ VarsInCtx Gv ts xs₁ xs₂

def zipVars {V₁ V₂ : type → Type} :
    (ts : List type) → vars V₁ ts → vars V₂ ts → VarCtx V₁ V₂
  | [], (), () => []
  | t :: ts, (x₁, xs₁), (x₂, xs₂) => ⟨t, x₁, x₂⟩ :: zipVars ts xs₁ xs₂

def FnsInCtx {F₁ F₂ : List type → type → Type} (Gf : FnCtx F₁ F₂) :
    (sig : List FnTy) → fns F₁ sig → fns F₂ sig → Prop
  | [], (), () => True
  | (as, r) :: ts, (f₁, fs₁), (f₂, fs₂) =>
      ⟨as, r, f₁, f₂⟩ ∈ Gf ∧ FnsInCtx Gf ts fs₁ fs₂

inductive Body.Wf {V₁ V₂ : type → Type} {L₁ L₂ : List type → Type}
    {F₁ F₂ : List type → type → Type} {t : type} :
    VarCtx V₁ V₂ → LblCtx L₁ L₂ → FnCtx F₁ F₂ →
    Body V₁ L₁ F₁ t → Body V₂ L₂ F₂ t → Prop
  | ret {Gv Gl Gf v₁ v₂} :
      ⟨t, v₁, v₂⟩ ∈ Gv → Wf Gv Gl Gf (.ret v₁) (.ret v₂)
  | call {Gv Gl Gf l_d t' f₁ f₂ x₁ x₂ k₁ k₂} :
      ⟨l_d, t', f₁, f₂⟩ ∈ Gf →
      VarsInCtx Gv l_d x₁ x₂ →
      (∀ r₁ r₂, Wf (⟨t', r₁, r₂⟩ :: Gv) Gl Gf (k₁ r₁) (k₂ r₂)) →
      Wf Gv Gl Gf (.call f₁ x₁ k₁) (.call f₂ x₂ k₂)
  | letin {Gv Gl Gf t' l args₁ args₂ op k₁ k₂} :
      VarsInCtx Gv l args₁ args₂ →
      (∀ r₁ r₂, Wf (⟨t', r₁, r₂⟩ :: Gv) Gl Gf (k₁ r₁) (k₂ r₂)) →
      Wf Gv Gl Gf (.letin l args₁ op k₁) (.letin l args₂ op k₂)
  | memop {Gv Gl Gf ts l args₁ args₂ op k₁ k₂} :
      VarsInCtx Gv l args₁ args₂ →
      (∀ r₁ r₂, Wf (zipVars ts r₁ r₂ ++ Gv) Gl Gf (k₁ r₁) (k₂ r₂)) →
      Wf Gv Gl Gf (.memop l args₁ op k₁) (.memop l args₂ op k₂)
  | ifnz {Gv Gl Gf c₁ c₂ a₁ b₁ a₂ b₂} :
      ⟨.word, c₁, c₂⟩ ∈ Gv →
      Wf Gv Gl Gf a₁ a₂ →
      Wf Gv Gl Gf b₁ b₂ →
      Wf Gv Gl Gf (.ifnz c₁ a₁ b₁) (.ifnz c₂ a₂ b₂)
  | goto {Gv Gl Gf ts arg₁ arg₂ l₁ l₂} :
      VarsInCtx Gv ts arg₁ arg₂ →
      ⟨ts, l₁, l₂⟩ ∈ Gl →
      Wf Gv Gl Gf (.goto arg₁ l₁) (.goto arg₂ l₂)
  | loop {Gv Gl Gf t_c t_b init₁ init₂}
      {body₁ : L₁ t_c → L₁ t_b → vars V₁ t_c → Body V₁ L₁ F₁ t}
      {body₂ : L₂ t_c → L₂ t_b → vars V₂ t_c → Body V₂ L₂ F₂ t}
      {after₁ : vars V₁ t_b → Body V₁ L₁ F₁ t}
      {after₂ : vars V₂ t_b → Body V₂ L₂ F₂ t} :
      VarsInCtx Gv t_c init₁ init₂ →
      (∀ c₁ c₂ b₁ b₂ a₁ a₂,
        Wf (zipVars t_c a₁ a₂ ++ Gv) (⟨t_c, c₁, c₂⟩ :: ⟨t_b, b₁, b₂⟩ :: Gl) Gf
          (body₁ c₁ b₁ a₁) (body₂ c₂ b₂ a₂)) →
      (∀ b₁ b₂, Wf (zipVars t_b b₁ b₂ ++ Gv) Gl Gf (after₁ b₁) (after₂ b₂)) →
      Wf Gv Gl Gf (.loop init₁ body₁ after₁) (.loop init₂ body₂ after₂)
  | unreach {Gv Gl Gf} : Wf Gv Gl Gf .unreach .unreach

inductive Module.Wf {V₁ V₂ : type → Type} {L₁ L₂ : List type → Type}
    {F₁ F₂ : List type → type → Type} {sig : List FnTy} :
    VarCtx V₁ V₂ → FnCtx F₁ F₂ →
    Module V₁ L₁ F₁ sig → Module V₂ L₂ F₂ sig → Prop
  | letconst {Gv Gf t' argts args₁ args₂ op k₁ k₂} :
      VarsInCtx Gv argts args₁ args₂ →
      (∀ r₁ r₂, Wf (⟨t', r₁, r₂⟩ :: Gv) Gf (k₁ r₁) (k₂ r₂)) →
      Wf Gv Gf (.letconst argts args₁ op k₁) (.letconst argts args₂ op k₂)
  | letmemUninit {Gv Gf s₁ s₂ k₁ k₂} :
      ⟨.word, s₁, s₂⟩ ∈ Gv →
      (∀ a₁ a₂, Wf (⟨.word, a₁, a₂⟩ :: Gv) Gf (k₁ a₁) (k₂ a₂)) →
      Wf Gv Gf (.letmemUninit s₁ k₁) (.letmemUninit s₂ k₂)
  | letmemLiteral {Gv Gf b k₁ k₂} :
      (∀ a₁ a₂, Wf (⟨.word, a₁, a₂⟩ :: Gv) Gf (k₁ a₁) (k₂ a₂)) →
      Wf Gv Gf (.letmemLiteral b k₁) (.letmemLiteral b k₂)
  | letfn {Gv Gf t_r argts f₁ f₂ k₁ k₂} :
      (∀ xs₁ xs₂, Body.Wf (zipVars argts xs₁ xs₂ ++ Gv) [] Gf (f₁ xs₁) (f₂ xs₂)) →
      (∀ g₁ g₂, Wf Gv (⟨argts, t_r, g₁, g₂⟩ :: Gf) (k₁ g₁) (k₂ g₂)) →
      Wf Gv Gf (.letfn argts f₁ k₁) (.letfn argts f₂ k₂)
  | export_ {Gv Gf fs₁ fs₂} :
      FnsInCtx Gf sig fs₁ fs₂ →
      Wf Gv Gf (.export_ fs₁) (.export_ fs₂)

/-- Full PHOAS well-formedness of a closed module across all `(V, L, F)` instantiations. -/
def PModuleTy.Wf {sig : List FnTy} (m : PModuleTy sig) : Prop :=
  ∀ (V₁ V₂ : type → Type) (L₁ L₂ : List type → Type) (F₁ F₂ : List type → type → Type),
    Module.Wf [] [] (m V₁ L₁ F₁) (m V₂ L₂ F₂)

/-! ### Value-fixed Simulation (`Body.Sim`, `Module.Sim`, `PModuleTy.Parametric`) -/

section Simulation
variable {var : type → Type} {L₁ L₂ : List type → Type} {F₁ F₂ : List type → type → Type}

inductive Body.Sim (RL : ∀ ts, L₁ ts → L₂ ts → Prop) (RF : ∀ as t, F₁ as t → F₂ as t → Prop)
    {t : type} : Body var L₁ F₁ t → Body var L₂ F₂ t → Prop
  | ret {v : var t} : Sim RL RF (.ret v) (.ret v)
  | call {l_d t' f₁ f₂} {x : vars var l_d} {k₁ k₂} :
      RF l_d t' f₁ f₂ → (∀ r, Sim RL RF (k₁ r) (k₂ r)) →
      Sim RL RF (.call f₁ x k₁) (.call f₂ x k₂)
  | letin {t' l} {args : vars var l} {op : Op l t'} {k₁ k₂} :
      (∀ r, Sim RL RF (k₁ r) (k₂ r)) →
      Sim RL RF (.letin l args op k₁) (.letin l args op k₂)
  | memop {ts l} {args : vars var l} {op : MemOp l ts} {k₁ k₂} :
      (∀ r, Sim RL RF (k₁ r) (k₂ r)) →
      Sim RL RF (.memop l args op k₁) (.memop l args op k₂)
  | ifnz {c : var .word} {a₁ b₁ a₂ b₂} :
      Sim RL RF a₁ a₂ → Sim RL RF b₁ b₂ → Sim RL RF (.ifnz c a₁ b₁) (.ifnz c a₂ b₂)
  | goto {ts} {arg : vars var ts} {l₁ l₂} :
      RL ts l₁ l₂ → Sim RL RF (.goto arg l₁) (.goto arg l₂)
  | loop {t_c t_b} {init : vars var t_c} {body₁ body₂ after₁ after₂} :
      (∀ c₁ c₂ b₁ b₂, RL t_c c₁ c₂ → RL t_b b₁ b₂ →
        ∀ a, Sim RL RF (body₁ c₁ b₁ a) (body₂ c₂ b₂ a)) →
      (∀ a, Sim RL RF (after₁ a) (after₂ a)) →
      Sim RL RF (.loop init body₁ after₁) (.loop init body₂ after₂)
  | unreach : Sim RL RF .unreach .unreach

inductive FnsRel (RF : ∀ as t, F₁ as t → F₂ as t → Prop) :
    ∀ sig : List FnTy, fns F₁ sig → fns F₂ sig → Prop
  | nil : FnsRel RF [] () ()
  | cons {as r ts a b la lb} :
      RF as r a b → FnsRel RF ts la lb → FnsRel RF ((as, r) :: ts) (a, la) (b, lb)

inductive Module.Sim (RF : ∀ as t, F₁ as t → F₂ as t → Prop) {sig : List FnTy} :
    Module var L₁ F₁ sig → Module var L₂ F₂ sig → Prop
  | letconst {t' argts} {args : vars var argts} {op : Op argts t'} {k₁ k₂} :
      (∀ r, Sim RF (k₁ r) (k₂ r)) →
      Sim RF (.letconst argts args op k₁) (.letconst argts args op k₂)
  | letmemUninit {size : var .word} {k₁ k₂} :
      (∀ a, Sim RF (k₁ a) (k₂ a)) →
      Sim RF (.letmemUninit size k₁) (.letmemUninit size k₂)
  | letmemLiteral {b : ByteArray} {k₁ k₂} :
      (∀ a, Sim RF (k₁ a) (k₂ a)) →
      Sim RF (.letmemLiteral b k₁) (.letmemLiteral b k₂)
  | letfn {t_r argts f₁ f₂ k₁ k₂} :
      (∀ (RL : ∀ ts, L₁ ts → L₂ ts → Prop) args, Body.Sim RL RF (f₁ args) (f₂ args)) →
      (∀ g₁ g₂, RF argts t_r g₁ g₂ → Sim RF (k₁ g₁) (k₂ g₂)) →
      Sim RF (.letfn argts f₁ k₁) (.letfn argts f₂ k₂)
  | export_ {fs₁ fs₂} :
      FnsRel RF sig fs₁ fs₂ → Sim RF (.export_ fs₁) (.export_ fs₂)

end Simulation

def PModuleTy.Parametric {sig : List FnTy} (m : PModuleTy sig) : Prop :=
  ∀ {L₁ L₂ : List type → Type} {F₁ F₂ : List type → type → Type}
    (RF : ∀ as t, F₁ as t → F₂ as t → Prop),
    Module.Sim RF (m type.Interp L₁ F₁) (m type.Interp L₂ F₂)

/-! ### Universal Bridge `Wf → Sim` -/

private theorem varsInCtx_eq {V : type → Type} {Gv : VarCtx V V}
    (hGv : ∀ p ∈ Gv, p.2.1 = p.2.2) :
    ∀ {ts : List type} {xs₁ xs₂ : vars V ts}, VarsInCtx Gv ts xs₁ xs₂ → xs₁ = xs₂
  | [], (), (), _ => rfl
  | _ :: _, (_, _), (_, _), ⟨hx, hxs⟩ =>
      Prod.ext (hGv _ hx) (varsInCtx_eq hGv hxs)

private theorem zipVars_self_eq {V : type → Type} :
    ∀ {ts : List type} (xs : vars V ts) p, p ∈ zipVars ts xs xs → p.2.1 = p.2.2
  | [], (), _, hp => nomatch hp
  | _ :: _, (_, xs), p, hp => by
      rcases List.mem_cons.mp hp with rfl | hrest
      · rfl
      · exact zipVars_self_eq xs p hrest

private theorem fnsInCtx_rel {F₁ F₂ : List type → type → Type}
    {RF : ∀ as t, F₁ as t → F₂ as t → Prop} {Gf : FnCtx F₁ F₂}
    (hGf : ∀ p ∈ Gf, RF p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ∀ {sig : List FnTy} {fs₁ : fns F₁ sig} {fs₂ : fns F₂ sig},
      FnsInCtx Gf sig fs₁ fs₂ → FnsRel RF sig fs₁ fs₂
  | [], (), (), _ => .nil
  | (_, _) :: _, (_, _), (_, _), ⟨hf, hfs⟩ =>
      .cons (hGf _ hf) (fnsInCtx_rel hGf hfs)

theorem Body.Wf.toSim {V : type → Type} {L₁ L₂ : List type → Type}
    {F₁ F₂ : List type → type → Type}
    {RL : ∀ ts, L₁ ts → L₂ ts → Prop} {RF : ∀ as t, F₁ as t → F₂ as t → Prop}
    {t : type} {Gv : VarCtx V V} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {b₁ : Body V L₁ F₁ t} {b₂ : Body V L₂ F₂ t}
    (hwf : Body.Wf Gv Gl Gf b₁ b₂)
    (hGv : ∀ p ∈ Gv, p.2.1 = p.2.2)
    (hGl : ∀ p ∈ Gl, RL p.1 p.2.1 p.2.2)
    (hGf : ∀ p ∈ Gf, RF p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Body.Sim RL RF b₁ b₂ := by
  induction hwf with
  | ret hv =>
    have heq := hGv _ hv
    cases heq
    exact .ret
  | call hf hx _ ih =>
    have heq := varsInCtx_eq hGv hx
    cases heq
    refine .call (hGf _ hf) fun r => ih r r ?_ hGl hGf
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · rfl
    · exact hGv p hrest
  | letin hx _ ih =>
    have heq := varsInCtx_eq hGv hx
    cases heq
    refine .letin fun r => ih r r ?_ hGl hGf
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · rfl
    · exact hGv p hrest
  | memop hx _ ih =>
    have heq := varsInCtx_eq hGv hx
    cases heq
    refine .memop fun r => ih r r ?_ hGl hGf
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact zipVars_self_eq r p h1
    · exact hGv p h2
  | ifnz hc _ _ iha ihb =>
    have heq := hGv _ hc
    cases heq
    exact .ifnz (iha hGv hGl hGf) (ihb hGv hGl hGf)
  | goto hx hl =>
    have heq := varsInCtx_eq hGv hx
    cases heq
    exact .goto (hGl _ hl)
  | loop hx _ _ ihb iha =>
    have heq := varsInCtx_eq hGv hx
    cases heq
    refine .loop (fun c₁ c₂ b₁ b₂ hc hb a => ihb c₁ c₂ b₁ b₂ a a ?_ ?_ hGf)
      (fun b => iha b b ?_ hGl hGf)
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact zipVars_self_eq a p h1
      · exact hGv p h2
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | h1
      · exact hc
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hb
        · exact hGl p h2
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact zipVars_self_eq b p h1
      · exact hGv p h2
  | unreach => exact .unreach

theorem Module.Wf.toSim {V : type → Type} {L₁ L₂ : List type → Type}
    {F₁ F₂ : List type → type → Type} {sig : List FnTy}
    {RF : ∀ as t, F₁ as t → F₂ as t → Prop}
    {Gv : VarCtx V V} {Gf : FnCtx F₁ F₂}
    {m₁ : Module V L₁ F₁ sig} {m₂ : Module V L₂ F₂ sig}
    (hwf : Module.Wf Gv Gf m₁ m₂)
    (hGv : ∀ p ∈ Gv, p.2.1 = p.2.2)
    (hGf : ∀ p ∈ Gf, RF p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Module.Sim RF m₁ m₂ := by
  induction hwf with
  | letconst hx _ ih =>
    have heq := varsInCtx_eq hGv hx
    cases heq
    refine .letconst fun r => ih r r ?_ hGf
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · rfl
    · exact hGv p hrest
  | letmemUninit hs _ ih =>
    have heq := hGv _ hs
    cases heq
    refine .letmemUninit fun a => ih a a ?_ hGf
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · rfl
    · exact hGv p hrest
  | letmemLiteral _ ih =>
    refine .letmemLiteral fun a => ih a a ?_ hGf
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · rfl
    · exact hGv p hrest
  | letfn hf _ ih =>
    refine .letfn (fun RL args => (hf args args).toSim ?_ (fun _ hp => nomatch hp) hGf)
      (fun g₁ g₂ hg => ih g₁ g₂ hGv ?_)
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact zipVars_self_eq args p h1
      · exact hGv p h2
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact hg
      · exact hGf p hrest
  | export_ hfs =>
    exact .export_ (fnsInCtx_rel hGf hfs)

theorem PModuleTy.Wf.toParametric {sig : List FnTy} {m : PModuleTy sig}
    (hwf : m.Wf) : m.Parametric :=
  fun _ => (hwf type.Interp type.Interp _ _ _ _).toSim
    (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)

def PreLe : ∀ ts, Pre ts → Pre ts → Prop :=
  fun _ P₁ P₂ => ∀ m a, P₁ m a → P₂ m a

def FnWpLe : ∀ as t, FnWp as t → FnWp as t → Prop :=
  fun _ _ F₁ F₂ => ∀ m a Q₁ Q₂, (∀ m' v, Q₁ m' v → Q₂ m' v) → F₁ m a Q₁ → F₂ m a Q₂

theorem Body.Wp.sim_mono {t : type} {mem : Mem 64}
    {b₁ b₂ : Body type.Interp Pre FnWp t} {Q₁ Q₂ : Mem 64 → type.Interp t → Prop}
    (hsim : Body.Sim PreLe FnWpLe b₁ b₂)
    (himp : ∀ m' v, Q₁ m' v → Q₂ m' v)
    (hw : Body.Wp mem b₁ Q₁) : Body.Wp mem b₂ Q₂ := by
  induction hsim generalizing mem Q₁ Q₂ with
  | ret => cases hw with | ret hq => exact .ret (himp _ _ hq)
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact .call (hf _ _ _ _ (fun _ _ h => h) hfx)
      fun m' r hr => ih r himp (hk m' r hr)
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact .letin hop fun x hx => ih x himp (hk x hx)
  | memop _ ih =>
    cases hw with | memop hop hk =>
    exact .memop hop fun m' x hx => ih x himp (hk m' x hx)
  | ifnz _ _ iht ihf =>
    cases hw with | ifnz ht hf =>
    exact .ifnz (fun h => iht himp (ht h)) (fun h => ihf himp (hf h))
  | goto hl =>
    cases hw with | goto hp => exact .goto (hl _ _ hp)
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihb iha =>
    refine Body.Wp.loop_induction
      (motive := fun m a => Body.Wp m (.loop a body₂ after₂) Q₂) ?_ hw
    intro P_c P_b m a hbody ihc hafter
    exact .loop P_c P_b
      (ihb P_c P_c P_b P_b (fun _ _ h => h) (fun _ _ h => h) a himp hbody)
      ihc
      (fun m' b hb => iha b himp (hafter m' b hb))
  | unreach => cases hw

theorem Module.Wp.sim_mono {sig : List FnTy} {used : Nat} {mem : Mem 64}
    {m₁ m₂ : Module type.Interp Pre FnWp sig}
    {Q₁ Q₂ : Nat → Mem 64 → fns FnWp sig → Prop}
    (hsim : Module.Sim FnWpLe m₁ m₂)
    (himp : ∀ u m fs₁ fs₂, FnsRel FnWpLe sig fs₁ fs₂ → Q₁ u m fs₁ → Q₂ u m fs₂)
    (hw : Module.Wp used mem m₁ Q₁) : Module.Wp used mem m₂ Q₂ := by
  induction hsim generalizing used mem with
  | letconst _ ih =>
    obtain ⟨Q', hop, hk⟩ := hw
    exact ⟨Q', hop, fun x hx => ih x (hk x hx)⟩
  | letmemUninit _ ih =>
    obtain ⟨hfit, hall⟩ := hw
    exact ⟨hfit, fun a b hlen hwrap hdisj => ih a (hall a b hlen hwrap hdisj)⟩
  | letmemLiteral _ ih =>
    obtain ⟨hfit, hall⟩ := hw
    exact ⟨hfit, fun a hwrap hdisj => ih a (hall a hwrap hdisj)⟩
  | letfn hf _ ih =>
    obtain ⟨F₁, hF₁, hk⟩ := hw
    let F₂ : FnWp _ _ := fun m a Q => ∃ Q₀, F₁ m a Q₀ ∧ ∀ m' v, Q₀ m' v → Q m' v
    refine ⟨F₂, ?_, ih F₁ F₂ (fun m a Q₁ Q₂ h12 h0 => ⟨Q₁, h0, h12⟩) hk⟩
    rintro m a Q ⟨Q₀, h0, h0Q⟩
    exact Body.Wp.sim_mono (hf PreLe a) h0Q (hF₁ m a Q₀ h0)
  | export_ hfs =>
    exact himp used mem _ _ hfs hw

theorem CallSpec.mono {mod : PModuleTy byteArraySig} (hpar : mod.Parametric)
    {bs₁ bs₂ bs₃ : ByteArray} {Q₁ Q₂ : ByteArrayRetTy → Prop}
    (himp : ∀ r, Q₁ r → Q₂ r)
    (h : CallSpec mod bs₁ bs₂ bs₃ Q₁) : CallSpec mod bs₁ bs₂ bs₃ Q₂ :=
  Module.Wp.sim_mono (hpar FnWpLe)
    (fun _ _ _ _ hfs ⟨hfit, hcall⟩ =>
      ⟨hfit, fun a₁ hw₁ hd₁ a₂ hw₂ hd₂ a₃ hw₃ hd₃ =>
        match hfs with
        | .cons hf _ =>
          hf _ _ _ _ (fun _ _ ⟨b₁', b₂', b₃', hr₁, hr₂, hr₃, hq₁⟩ =>
            ⟨b₁', b₂', b₃', hr₁, hr₂, hr₃, himp _ hq₁⟩)
            (hcall a₁ hw₁ hd₁ a₂ hw₂ hd₂ a₃ hw₃ hd₃)⟩)
    h

theorem CallSpec.toSafe {mod : PModuleTy byteArraySig} (hpar : mod.Parametric)
    {bs₁ bs₂ bs₃ : ByteArray} {Q : ByteArrayRetTy → Prop}
    (h : CallSpec mod bs₁ bs₂ bs₃ Q) : CallSafe mod bs₁ bs₂ bs₃ :=
  h.mono hpar fun _ _ => trivial

theorem CallSafe.ofSingleton {mod : PModuleTy byteArraySig} (hpar : mod.Parametric)
    {bs₁ bs₂ bs₃ : ByteArray}
    (h : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) : CallSafe mod bs₁ bs₂ bs₃ :=
  let ⟨_, hy⟩ := h
  hy.toSafe hpar

end WfAndSim

macro "sim_auto" : tactic => `(tactic| repeat (first | assumption | intro _ | constructor))
macro "wf_auto" : tactic =>
  `(tactic| repeat (first | (simp [VarsInCtx, FnsInCtx, zipVars]) | intro _ | constructor!))

/-! ## 4. Goal 1: All Sound Interpreters Are Deterministic on Singleton `CallSpec` -/

section Goal1

/-- A sound interpreter for the 3-ByteArray external call API over a supported domain `Dom`
(e.g., `Dom := fun _ _ _ _ => True` for the reference interpreter, or
`compile = .ok ∧ totalMem < USize.size` for `FastInterp`).
Crucially, `run` receives ONLY `(mod, hwf, bs₁, bs₂, bs₃, hsafe, hdom)` — never any
postcondition `Q` or expected output `y`. -/
structure SoundCallInterp where
  Dom : PModuleTy byteArraySig → ByteArray → ByteArray → ByteArray → Prop :=
    fun _ _ _ _ => True
  run : (mod : PModuleTy byteArraySig) → mod.Wf →
        (bs₁ bs₂ bs₃ : ByteArray) →
        CallSafe mod bs₁ bs₂ bs₃ →
        Dom mod bs₁ bs₂ bs₃ →
        ByteArrayRetTy
  sound : ∀ (mod : PModuleTy byteArraySig) (hwf : mod.Wf)
            (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
            (hdom : Dom mod bs₁ bs₂ bs₃)
            (Q : ByteArrayRetTy → Prop),
            CallSpec mod bs₁ bs₂ bs₃ Q →
            Q (run mod hwf bs₁ bs₂ bs₃ hsafe hdom)

/-- A total sound interpreter (`Dom = True`) over all well-formed safe 3-ByteArray calls. -/
structure TotalSoundCallInterp where
  eval : (mod : PModuleTy byteArraySig) → mod.Wf →
         (bs₁ bs₂ bs₃ : ByteArray) →
         CallSafe mod bs₁ bs₂ bs₃ →
         ByteArrayRetTy
  sound : ∀ (mod : PModuleTy byteArraySig) (hwf : mod.Wf)
            (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
            (Q : ByteArrayRetTy → Prop),
            CallSpec mod bs₁ bs₂ bs₃ Q →
            Q (eval mod hwf bs₁ bs₂ bs₃ hsafe)

def TotalSoundCallInterp.toSoundCallInterp (I : TotalSoundCallInterp) : SoundCallInterp where
  Dom := fun _ _ _ _ => True
  run mod hwf bs₁ bs₂ bs₃ hsafe _ := I.eval mod hwf bs₁ bs₂ bs₃ hsafe
  sound mod hwf bs₁ bs₂ bs₃ hsafe _ Q hspec := I.sound mod hwf bs₁ bs₂ bs₃ hsafe Q hspec

/-- **Goal 1a (Singleton pinning):** Any sound interpreter returns `y` whenever
`CallSpec mod bs₁ bs₂ bs₃ (Eq y)` holds. -/
theorem soundCallInterp_eq_singleton (I : SoundCallInterp)
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    (hdom : I.Dom mod bs₁ bs₂ bs₃)
    {y : ByteArrayRetTy} (hy : CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    I.run mod hwf bs₁ bs₂ bs₃ hsafe hdom = y :=
  (I.sound mod hwf bs₁ bs₂ bs₃ hsafe hdom (Eq y) hy).symm

/-- **Goal 1b (Master Determinism Theorem for ALL Sound Interpreters):**
Whenever the 3-ByteArray call `CallSpec` postcondition is a singleton set `Eq y`,
ANY two sound interpreters of the internally nondeterministic WordLoop language MUST return
equal `ByteArrayRetTy` results. -/
theorem soundCallInterp_det (I₁ I₂ : SoundCallInterp)
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray)
    (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    (hd₁ : I₁.Dom mod bs₁ bs₂ bs₃) (hd₂ : I₂.Dom mod bs₁ bs₂ bs₃)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    I₁.run mod hwf bs₁ bs₂ bs₃ hsafe hd₁ = I₂.run mod hwf bs₁ bs₂ bs₃ hsafe hd₂ := by
  obtain ⟨y, hy⟩ := hsingle
  have h1 := soundCallInterp_eq_singleton I₁ hwf hsafe hd₁ hy
  have h2 := soundCallInterp_eq_singleton I₂ hwf hsafe hd₂ hy
  exact h1.trans h2.symm

/-- **Goal 1c (Total Sound Interpreter Determinism):** Any two total sound interpreters agree
identically on every singleton-postcondition 3-ByteArray call. -/
theorem totalSoundCallInterp_det (I₁ I₂ : TotalSoundCallInterp)
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    I₁.eval mod hwf bs₁ bs₂ bs₃ (CallSafe.ofSingleton hwf.toParametric hsingle) =
    I₂.eval mod hwf bs₁ bs₂ bs₃ (CallSafe.ofSingleton hwf.toParametric hsingle) :=
  soundCallInterp_det I₁.toSoundCallInterp I₂.toSoundCallInterp hwf bs₁ bs₂ bs₃
    (CallSafe.ofSingleton hwf.toParametric hsingle) trivial trivial hsingle

/-- **Goal 1d (General Subsingleton Postcondition Determinism):** Any two sound interpreters
agree whenever `CallSpec mod bs₁ bs₂ bs₃ Q` holds for ANY subsingleton predicate `Q` (not only
syntactic `Eq y`). -/
theorem soundCallInterp_det_subsingleton (I₁ I₂ : SoundCallInterp)
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray)
    (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    (hd₁ : I₁.Dom mod bs₁ bs₂ bs₃) (hd₂ : I₂.Dom mod bs₁ bs₂ bs₃)
    {Q : ByteArrayRetTy → Prop} (hsub : ∀ a b, Q a → Q b → a = b)
    (hQ : CallSpec mod bs₁ bs₂ bs₃ Q) :
    I₁.run mod hwf bs₁ bs₂ bs₃ hsafe hd₁ = I₂.run mod hwf bs₁ bs₂ bs₃ hsafe hd₂ :=
  hsub _ _
    (I₁.sound mod hwf bs₁ bs₂ bs₃ hsafe hd₁ Q hQ)
    (I₂.sound mod hwf bs₁ bs₂ bs₃ hsafe hd₂ Q hQ)

/-- **Goal 1e (Relational / General Sound-Outcome Determinism):** Even for arbitrary sound
relational or partial evaluators (not packaged as `SoundCallInterp`), any two sound outcomes of
a singleton-postcondition call are equal. -/
theorem soundOutcome_det {mod : PModuleTy byteArraySig} {bs₁ bs₂ bs₃ : ByteArray}
    {out₁ out₂ : ByteArrayRetTy}
    (hs₁ : ∀ Q, CallSpec mod bs₁ bs₂ bs₃ Q → Q out₁)
    (hs₂ : ∀ Q, CallSpec mod bs₁ bs₂ bs₃ Q → Q out₂)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    out₁ = out₂ := by
  obtain ⟨y, hy⟩ := hsingle
  exact (hs₁ (Eq y) hy).symm.trans (hs₂ (Eq y) hy)

end Goal1

/-! ## 5. Goal 2: Crisp, Readable Reference Interpreter (`refInterp`) -/

section Interpreter

inductive Res (α : Type) : Type
  | ok (v : α)
  | stuck
  | outOfFuel
  deriving DecidableEq, Repr

def Res.bind {α β : Type} (x : Res α) (f : α → Res β) : Res β :=
  match x with
  | .ok v => f v
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel

def Res.Sat {α : Type} (Q : α → Prop) : Res α → Prop
  | .ok v => Q v
  | .stuck => False
  | .outOfFuel => True

theorem Res.Sat.bind {α β : Type} {x : Res α} {f : α → Res β} {P : α → Prop} {Q : β → Prop}
    (hx : x.Sat P) (hf : ∀ v, P v → (f v).Sat Q) : (x.bind f).Sat Q := by
  cases x with
  | ok v => exact hf v hx
  | stuck => exact hx
  | outOfFuel => exact hx

/-- `r.Le r'`: `r'` equals `r`, unless `r` ran out of fuel. More fuel only refines `outOfFuel`. -/
def Res.Le {α : Type} (r r' : Res α) : Prop := r = .outOfFuel ∨ r = r'

theorem Res.Le.refl {α : Type} (r : Res α) : r.Le r := .inr rfl

theorem Res.Le.bind {α β : Type} {x x' : Res α} {f f' : α → Res β}
    (hx : x.Le x') (hf : ∀ v, (f v).Le (f' v)) : (x.bind f).Le (x'.bind f') := by
  cases hx with
  | inl h => subst h; exact .inl rfl
  | inr h =>
    subst h
    cases x with
    | ok v => exact hf v
    | stuck => exact .inr rfl
    | outOfFuel => exact .inl rfl

theorem Res.Le.eq_ok {α : Type} {v : α} {r : Res α} (h : (Res.ok v).Le r) : r = .ok v := by
  cases h with
  | inl h => cases h
  | inr h => exact h.symm

def Res.isOk {α : Type} : Res α → Bool
  | .ok _ => true
  | .stuck => false
  | .outOfFuel => false

def Res.getOk {α : Type} : (r : Res α) → r.isOk = true → α
  | .ok v, _ => v

theorem Res.eq_ok_getOk {α : Type} : (r : Res α) → (h : r.isOk = true) → r = .ok (r.getOk h)
  | .ok _, _ => rfl

abbrev AnyVal : Type := (t : type) × t.Interp

def AnyVal.get (t : type) (x : AnyVal) : Res t.Interp :=
  if h : x.1 = t then .ok (h ▸ x.2) else .stuck

theorem AnyVal.get_mk (t : type) (v : t.Interp) : AnyVal.get t ⟨t, v⟩ = .ok v :=
  dite_eq_left rfl

/-- A label closure: remaining loop fuel, current memory, label arguments → final result. -/
abbrev XLabel (ts : List type) : Type :=
  Nat → Mem 64 → vars type.Interp ts → Res (Mem 64 × AnyVal)

/-- A function closure: remaining loop fuel, current memory, arguments → final result. -/
abbrev XFn (argts : List type) (t_r : type) : Type :=
  Nat → Mem 64 → vars type.Interp argts → Res (Mem 64 × t_r.Interp)

def Op.eval {t : type} : (argts : List type) → Op argts t → vars type.Interp argts → t.Interp
  | _, .const c, () => c
  | _, .add, (a, b, ()) => a + b
  | _, .ceq, (a, b, ()) => if a = b then 1 else 0
  | _, .cult, (a, b, ()) => if a < b then 1 else 0
  | _, .shl, (a, b, ()) => if b.toNat < 64 then a <<< b else 0#64
  | _, .lshr, (a, b, ()) => if b.toNat < 64 then lshr64 a b else 0#64

def MemOp.eval {ts : List type} (m : Mem 64) :
    (argts : List type) → MemOp argts ts → vars type.Interp argts →
      Res (Mem 64 × vars type.Interp ts)
  | _, .load, (a, ()) =>
      match loadInt m a 8 with
      | some x => .ok (m, (BitVec.ofInt 64 x, ()))
      | none => .stuck
  | _, .store, (a, v, ()) =>
      match loadInt m a 8 with
      | some _ => .ok (storeInt m a 8 v.toInt, ())
      | none => .stuck
  | _, .load8, (a, ()) =>
      match loadInt m a 1 with
      | some x => .ok (m, (BitVec.ofInt 64 x, ()))
      | none => .stuck
  | _, .store8, (a, v, ()) =>
      match loadInt m a 1 with
      | some _ => .ok (storeInt m a 1 v.toInt, ())
      | none => .stuck

/-- Each loop round costs one unit of fuel. -/
def runLoop {α : Type}
    (step : (Nat → Mem 64 → α → Res (Mem 64 × AnyVal)) →
      Nat → Mem 64 → α → Res (Mem 64 × AnyVal)) :
    Nat → Mem 64 → α → Res (Mem 64 × AnyVal)
  | 0, _, _ => .outOfFuel
  | fuel + 1, m, a => step (fun _ => runLoop step fuel) fuel m a

/-- Reference body interpreter: directly extends `WordLoop.Body.run` with `Mem 64`. -/
def Body.run {t : type} : Nat → Mem 64 → Body type.Interp XLabel XFn t → Res (Mem 64 × AnyVal)
  | _, m, .ret v => .ok (m, ⟨t, v⟩)
  | fuel, m, .call f x k => (f fuel m x).bind fun (m', r) => run fuel m' (k r)
  | fuel, m, .letin argts args op k => run fuel m (k (op.eval argts args))
  | fuel, m, .memop argts args op k =>
      (op.eval m argts args).bind fun (m', r) => run fuel m' (k r)
  | fuel, m, .ifnz c e_t e_f => if c = 0 then run fuel m e_f else run fuel m e_t
  | fuel, m, .goto arg l => l fuel m arg
  | fuel, m, .loop init body after =>
      runLoop (fun continue_ f m' a =>
        run f m' (body continue_ (fun f' m'' b => run f' m'' (after b)) a))
        fuel m init
  | _, _, .unreach => .stuck

/-- Reference module initializer: places `letmemUninit` (zero-filled) and `letmemLiteral`
contiguously from `used` (starting at `0#64`), returning `(finalUsed, globalMem, exportedFns)`. -/
def Module.run {sig : List FnTy} (used : Nat) (mem : Mem 64) :
    Module type.Interp XLabel XFn sig → Nat × Mem 64 × fns XFn sig
  | .letconst argts args op k => run used mem (k (op.eval argts args))
  | .letmemUninit size k =>
      let a := BitVec.ofNat 64 used
      let mb := atBytes (List.replicate size.toNat 0) a
      run (used + size.toNat) (mem.union mb) (k a)
  | .letmemLiteral b k =>
      let a := BitVec.ofNat 64 used
      let mb := atBytes b.data.toList a
      run (used + b.size) (mem.union mb) (k a)
  | .letfn (t_r := t_r) _ f k =>
      run used mem (k fun fuel m args =>
        (Body.run fuel m (f args)).bind fun (m', av) =>
          (AnyVal.get t_r av).bind fun v => .ok (m', v))
  | .export_ funcs => (used, mem, funcs)

/-- Reference 3-ByteArray external call interpreter (fuel-indexed):
1. Initializes module globals contiguously in `[0, used)`.
2. Places `bs₁`, `bs₂`, `bs₃` contiguously at `used`, `used + bs₁.size`,
   and `used + bs₁.size + bs₂.size`.
3. Runs the exported function and reads back `(bs₁', bs₂', bs₃')` in-place. -/
def refRunCall (mod : PModuleTy byteArraySig) (fuel : Nat)
    (bs₁ bs₂ bs₃ : ByteArray) : Res ByteArrayRetTy :=
  let (used, mem0, funcs) := Module.run 0 ∅ (mod type.Interp XLabel XFn)
  let a₁ := BitVec.ofNat 64 used
  let a₂ := BitVec.ofNat 64 (used + bs₁.size)
  let a₃ := BitVec.ofNat 64 (used + bs₁.size + bs₂.size)
  let mem1 := mem0.union (atBytes bs₁.data.toList a₁)
  let mem2 := mem1.union (atBytes bs₂.data.toList a₂)
  let mem3 := mem2.union (atBytes bs₃.data.toList a₃)
  (funcs.1 fuel mem3
    (a₁, BitVec.ofNat 64 bs₁.size,
     a₂, BitVec.ofNat 64 bs₂.size,
     a₃, BitVec.ofNat 64 bs₃.size, ())).bind fun (mem', val) =>
    match loadBytes mem' a₁ bs₁.size, loadBytes mem' a₂ bs₂.size, loadBytes mem' a₃ bs₃.size with
    | some l₁, some l₂, some l₃ =>
        .ok (ByteArray.mk l₁.toArray, ByteArray.mk l₂.toArray, ByteArray.mk l₃.toArray, val)
    | _, _, _ => .stuck

end Interpreter

/-! ## 6. Soundness, Fuel Monotonicity, and Total Correctness of the Reference Interpreter -/

section RefSoundness

theorem Op.Wp_eval {t : type} {argts : List type} (op : Op argts t)
    (args : vars type.Interp argts) (Q : type.Interp t → Prop) (h : op.Wp argts args Q) :
    Q (op.eval argts args) := by
  cases op with
  | const | add | ceq | cult => exact h
  | shl =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact h _ fun hlt => ite_eq_left hlt
  | lshr =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact h _ fun hlt => ite_eq_left hlt

theorem MemOp.Wp_eval {ts : List type} {argts : List type} (m : Mem 64) (op : MemOp argts ts)
    (args : vars type.Interp argts) (Q : Mem 64 → vars type.Interp ts → Prop)
    (h : op.Wp m argts args Q) :
    ∃ m' r, op.eval m argts args = .ok (m', r) ∧ Q m' r := by
  cases op with
  | load =>
    rcases args with ⟨a, ⟨⟩⟩
    obtain ⟨x, hx, hq⟩ := h
    exact ⟨m, (BitVec.ofInt 64 x, ()), by simp [MemOp.eval, hx], hq⟩
  | store =>
    rcases args with ⟨a, v, ⟨⟩⟩
    obtain ⟨⟨i, hi⟩, hq⟩ := h
    exact ⟨storeInt m a 8 v.toInt, (), by simp [MemOp.eval, hi], hq⟩
  | load8 =>
    rcases args with ⟨a, ⟨⟩⟩
    obtain ⟨x, hx, hq⟩ := h
    exact ⟨m, (BitVec.ofInt 64 x, ()), by simp [MemOp.eval, hx], hq⟩
  | store8 =>
    rcases args with ⟨a, v, ⟨⟩⟩
    obtain ⟨⟨i, hi⟩, hq⟩ := h
    exact ⟨storeInt m a 1 v.toInt, (), by simp [MemOp.eval, hi], hq⟩

/-! ### Inversion of `Sim` -/

section Inversion
variable {L₁ L₂ : List type → Type} {F₁ F₂ : List type → type → Type}
  {RL : ∀ ts, L₁ ts → L₂ ts → Prop} {RF : ∀ as t, F₁ as t → F₂ as t → Prop} {t : type}

theorem Body.Sim.call_k {l_d t' f₁ f₂} {x : vars type.Interp l_d}
    {k₁ : type.Interp t' → Body type.Interp L₁ F₁ t}
    {k₂ : type.Interp t' → Body type.Interp L₂ F₂ t}
    (h : Body.Sim RL RF (.call f₁ x k₁) (.call f₂ x k₂)) (r : type.Interp t') :
    Body.Sim RL RF (k₁ r) (k₂ r) := by
  cases h with | call _ hk => exact hk r

theorem Body.Sim.letin_k {t' l} {args : vars type.Interp l} {op : Op l t'}
    {k₁ : type.Interp t' → Body type.Interp L₁ F₁ t}
    {k₂ : type.Interp t' → Body type.Interp L₂ F₂ t}
    (h : Body.Sim RL RF (.letin l args op k₁) (.letin l args op k₂)) (r : type.Interp t') :
    Body.Sim RL RF (k₁ r) (k₂ r) := by
  cases h with | letin hk => exact hk r

theorem Body.Sim.memop_k {ts l} {args : vars type.Interp l} {op : MemOp l ts}
    {k₁ : vars type.Interp ts → Body type.Interp L₁ F₁ t}
    {k₂ : vars type.Interp ts → Body type.Interp L₂ F₂ t}
    (h : Body.Sim RL RF (.memop l args op k₁) (.memop l args op k₂)) (r : vars type.Interp ts) :
    Body.Sim RL RF (k₁ r) (k₂ r) := by
  cases h with | memop hk => exact hk r

theorem Body.Sim.ifnz_t {c : type.Interp .word} {a₁ b₁ : Body type.Interp L₁ F₁ t}
    {a₂ b₂ : Body type.Interp L₂ F₂ t} (h : Body.Sim RL RF (.ifnz c a₁ b₁) (.ifnz c a₂ b₂)) :
    Body.Sim RL RF a₁ a₂ := by
  cases h with | ifnz ha _ => exact ha

theorem Body.Sim.ifnz_f {c : type.Interp .word} {a₁ b₁ : Body type.Interp L₁ F₁ t}
    {a₂ b₂ : Body type.Interp L₂ F₂ t} (h : Body.Sim RL RF (.ifnz c a₁ b₁) (.ifnz c a₂ b₂)) :
    Body.Sim RL RF b₁ b₂ := by
  cases h with | ifnz _ hb => exact hb

theorem Body.Sim.loop_body {t_c t_b} {init : vars type.Interp t_c}
    {body₁ : L₁ t_c → L₁ t_b → vars type.Interp t_c → Body type.Interp L₁ F₁ t}
    {body₂ : L₂ t_c → L₂ t_b → vars type.Interp t_c → Body type.Interp L₂ F₂ t}
    {after₁ : vars type.Interp t_b → Body type.Interp L₁ F₁ t}
    {after₂ : vars type.Interp t_b → Body type.Interp L₂ F₂ t}
    (h : Body.Sim RL RF (.loop init body₁ after₁) (.loop init body₂ after₂)) :
    ∀ c₁ c₂ b₁ b₂, RL t_c c₁ c₂ → RL t_b b₁ b₂ →
      ∀ a, Body.Sim RL RF (body₁ c₁ b₁ a) (body₂ c₂ b₂ a) := by
  cases h with | loop hb _ => exact hb

theorem Body.Sim.loop_after {t_c t_b} {init : vars type.Interp t_c}
    {body₁ : L₁ t_c → L₁ t_b → vars type.Interp t_c → Body type.Interp L₁ F₁ t}
    {body₂ : L₂ t_c → L₂ t_b → vars type.Interp t_c → Body type.Interp L₂ F₂ t}
    {after₁ : vars type.Interp t_b → Body type.Interp L₁ F₁ t}
    {after₂ : vars type.Interp t_b → Body type.Interp L₂ F₂ t}
    (h : Body.Sim RL RF (.loop init body₁ after₁) (.loop init body₂ after₂)) :
    ∀ b, Body.Sim RL RF (after₁ b) (after₂ b) := by
  cases h with | loop _ ha => exact ha

variable {sig : List FnTy}

theorem Module.Sim.letconst_k {t' argts} {args : vars type.Interp argts} {op : Op argts t'}
    {k₁ : type.Interp t' → Module type.Interp L₁ F₁ sig}
    {k₂ : type.Interp t' → Module type.Interp L₂ F₂ sig}
    (h : Module.Sim RF (.letconst argts args op k₁) (.letconst argts args op k₂))
    (r : type.Interp t') : Module.Sim RF (k₁ r) (k₂ r) := by
  cases h with | letconst hk => exact hk r

theorem Module.Sim.letmemUninit_k {size : type.Interp .word}
    {k₁ : type.Interp .word → Module type.Interp L₁ F₁ sig}
    {k₂ : type.Interp .word → Module type.Interp L₂ F₂ sig}
    (h : Module.Sim RF (.letmemUninit size k₁) (.letmemUninit size k₂))
    (a : type.Interp .word) : Module.Sim RF (k₁ a) (k₂ a) := by
  cases h with | letmemUninit hk => exact hk a

theorem Module.Sim.letmemLiteral_k {b : ByteArray}
    {k₁ : type.Interp .word → Module type.Interp L₁ F₁ sig}
    {k₂ : type.Interp .word → Module type.Interp L₂ F₂ sig}
    (h : Module.Sim RF (.letmemLiteral b k₁) (.letmemLiteral b k₂))
    (a : type.Interp .word) : Module.Sim RF (k₁ a) (k₂ a) := by
  cases h with | letmemLiteral hk => exact hk a

theorem Module.Sim.letfn_body {t_r argts}
    {f₁ : vars type.Interp argts → Body type.Interp L₁ F₁ t_r}
    {f₂ : vars type.Interp argts → Body type.Interp L₂ F₂ t_r}
    {k₁ : F₁ argts t_r → Module type.Interp L₁ F₁ sig}
    {k₂ : F₂ argts t_r → Module type.Interp L₂ F₂ sig}
    (h : Module.Sim RF (.letfn argts f₁ k₁) (.letfn argts f₂ k₂)) :
    ∀ (RL : ∀ ts, L₁ ts → L₂ ts → Prop) args, Body.Sim RL RF (f₁ args) (f₂ args) := by
  cases h with | letfn hf _ => exact hf

theorem Module.Sim.letfn_k {t_r argts}
    {f₁ : vars type.Interp argts → Body type.Interp L₁ F₁ t_r}
    {f₂ : vars type.Interp argts → Body type.Interp L₂ F₂ t_r}
    {k₁ : F₁ argts t_r → Module type.Interp L₁ F₁ sig}
    {k₂ : F₂ argts t_r → Module type.Interp L₂ F₂ sig}
    (h : Module.Sim RF (.letfn argts f₁ k₁) (.letfn argts f₂ k₂)) :
    ∀ g₁ g₂, RF argts t_r g₁ g₂ → Module.Sim RF (k₁ g₁) (k₂ g₂) := by
  cases h with | letfn _ hk => exact hk

end Inversion

/-! ### Partial Correctness -/

def LabelSound {t : type} (Q : Mem 64 → t.Interp → Prop) : ∀ ts, Pre ts → XLabel ts → Prop :=
  fun _ P l => ∀ fuel m a, P m a → (l fuel m a).Sat fun (m', r) => ∃ v, r = ⟨t, v⟩ ∧ Q m' v

def FnSound : ∀ as t, FnWp as t → XFn as t → Prop :=
  fun _ _ F f => ∀ m args Q, F m args Q → ∀ fuel, (f fuel m args).Sat fun (m', v) => Q m' v

theorem Body.sound (fuel : Nat) {t : type} {Q : Mem 64 → t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body type.Interp XLabel XFn t}
    (h : Body.Sim (LabelSound Q) FnSound b₁ b₂) {m : Mem 64} (hw : Body.Wp m b₁ Q) :
    (Body.run fuel m b₂).Sat fun (m', r) => ∃ v, r = ⟨t, v⟩ ∧ Q m' v := by
  induction h generalizing fuel m with
  | ret =>
    cases hw with | ret hq => exact ⟨_, rfl, hq⟩
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact (hf m _ _ hfx fuel).bind fun (m', v) hv => ih v fuel (hk m' v hv)
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact ih _ fuel (hk _ (Op.Wp_eval _ _ _ hop))
  | memop _ ih =>
    cases hw with | memop hop hk =>
    obtain ⟨m', r, heval, hr⟩ := MemOp.Wp_eval m _ _ _ hop
    change ((MemOp.eval m _ _ _).bind _).Sat _
    rw [heval]
    exact ih r fuel (hk m' r hr)
  | @ifnz c _ _ a₂ b₂ _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    by_cases hc : c = 0
    · rw [show Body.run fuel m (.ifnz c a₂ b₂) = Body.run fuel m b₂ from ite_eq_left hc]
      exact ihb fuel (hf hc)
    · rw [show Body.run fuel m (.ifnz c a₂ b₂) = Body.run fuel m a₂ from ite_eq_right hc]
      exact iha fuel (ht hc)
  | goto hl =>
    cases hw with | goto hp => exact hl fuel m _ hp
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    have hrounds : ∀ n m' a, Body.Wp m' (.loop a body₁ after₁) Q →
        (runLoop (fun continue_ f m'' a' =>
          Body.run f m'' (body₂ continue_ (fun f' m''' b => Body.run f' m''' (after₂ b)) a'))
          n m' a).Sat fun (m_out, r) => ∃ v, r = ⟨t, v⟩ ∧ Q m_out v := by
      intro n
      induction n with
      | zero => exact fun _ _ _ => trivial
      | succ n ihn =>
        intro m' a hw
        cases hw with | loop P_c P_b hbody hcontinue hafter =>
        exact ihbody _ _ _ _ (fun _ m_c a' ha' => ihn m_c a' (hcontinue m_c a' ha'))
          (fun f m_b b hb => ihafter b f (hafter m_b b hb)) a n hbody
    exact hrounds fuel m init hw
  | unreach => cases hw

theorem Module.sound {sig : List FnTy}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module type.Interp XLabel XFn sig}
    {Q : Nat → Mem 64 → fns FnWp sig → Prop}
    (h : Module.Sim FnSound m₁ m₂) :
    ∀ {used : Nat} {mem : Mem 64}, DomBelow used mem →
      Module.Wp used mem m₁ Q →
      let res := Module.run used mem m₂
      ∃ fs₁ : fns FnWp sig,
        Q res.1 res.2.1 fs₁ ∧
        DomBelow res.1 res.2.1 ∧
        FnsRel FnSound sig fs₁ res.2.2 := by
  induction h with
  | letconst _ ih =>
    intro used mem hdom ⟨Q', hop, hk⟩
    exact ih _ hdom (hk _ (Op.Wp_eval _ _ _ hop))
  | @letmemUninit size _ _ _ ih =>
    intro used mem hdom ⟨hfit, hall⟩
    let bs : ByteArray := ByteArray.mk (Array.replicate size.toNat 0)
    have hbsLen : bs.data.toList.length = size.toNat := by simp [bs]
    have hbsSz : bs.size = size.toNat := (Array.length_toList (xs := bs.data)).symm.trans hbsLen
    have hbsList : bs.data.toList = List.replicate size.toNat 0 := by simp [bs]
    obtain ⟨hwrap, hdisj, hdom'⟩ := domBelow_adjoin hdom bs.data.toList (by omega)
    rw [hbsLen] at hdom'
    have hstep := hall (BitVec.ofNat 64 used) bs hbsSz (by rw [hbsSz]; omega) hdisj
    have hrec := ih (BitVec.ofNat 64 used) hdom' hstep
    simpa only [Module.run, hbsList] using hrec
  | @letmemLiteral b _ _ _ ih =>
    intro used mem hdom ⟨hfit, hall⟩
    have hbsLen : b.data.toList.length = b.size := Array.length_toList
    obtain ⟨hwrap, hdisj, hdom'⟩ := domBelow_adjoin hdom b.data.toList (by omega)
    rw [hbsLen] at hdom'
    have hstep := hall (BitVec.ofNat 64 used) (by omega) hdisj
    exact ih (BitVec.ofNat 64 used) hdom' hstep
  | @letfn t_r argts _ f₂ _ _ hf _ ih =>
    intro used mem hdom ⟨F, hF, hk⟩
    refine ih F _ (fun m args Q' hq fuel => ?_) hdom hk
    refine (Body.sound fuel (hf (LabelSound Q') args) (hF m args Q' hq)).bind ?_
    rintro ⟨m', _⟩ ⟨v, rfl, hv⟩
    dsimp only
    rw [AnyVal.get_mk]
    exact hv
  | export_ hfs =>
    intro used mem hdom hw
    exact ⟨_, hw, hdom, hfs⟩

/-! ### Fuel Monotonicity -/

def LabelMono (M : Nat) : ∀ ts, XLabel ts → XLabel ts → Prop :=
  fun _ l₁ l₂ => ∀ m₁ m₂ mem a, m₁ ≤ m₂ → m₁ ≤ M → (l₁ m₁ mem a).Le (l₂ m₂ mem a)

def FnMono (M : Nat) : ∀ as t, XFn as t → XFn as t → Prop :=
  fun _ _ f₁ f₂ => ∀ m₁ m₂ mem a, m₁ ≤ m₂ → m₁ ≤ M → (f₁ m₁ mem a).Le (f₂ m₂ mem a)

theorem Body.mono (M : Nat) {t : type} {b₁ b₂ : Body type.Interp XLabel XFn t}
    (h : Body.Sim (LabelMono M) (FnMono M) b₁ b₂) :
    ∀ m₁ m₂ mem, m₁ ≤ m₂ → m₁ ≤ M → (Body.run m₁ mem b₁).Le (Body.run m₂ mem b₂) := by
  induction h with
  | ret => exact fun _ _ _ _ _ => .refl _
  | call hf _ ih =>
    exact fun m₁ m₂ mem h12 h1 =>
      Res.Le.bind (hf m₁ m₂ mem _ h12 h1) fun (m', r) => ih r m₁ m₂ m' h12 h1
  | letin _ ih => exact fun m₁ m₂ mem h12 h1 => ih _ m₁ m₂ mem h12 h1
  | memop _ ih =>
    exact fun m₁ m₂ mem h12 h1 =>
      Res.Le.bind (.refl _) fun (m', r) => ih r m₁ m₂ m' h12 h1
  | @ifnz c a₁ b₁ a₂ b₂ _ _ iha ihb =>
    intro m₁ m₂ mem h12 h1
    by_cases hc : c = 0
    · rw [show Body.run m₁ mem (.ifnz c a₁ b₁) = Body.run m₁ mem b₁ from ite_eq_left hc,
        show Body.run m₂ mem (.ifnz c a₂ b₂) = Body.run m₂ mem b₂ from ite_eq_left hc]
      exact ihb m₁ m₂ mem h12 h1
    · rw [show Body.run m₁ mem (.ifnz c a₁ b₁) = Body.run m₁ mem a₁ from ite_eq_right hc,
        show Body.run m₂ mem (.ifnz c a₂ b₂) = Body.run m₂ mem a₂ from ite_eq_right hc]
      exact iha m₁ m₂ mem h12 h1
  | goto hl => exact fun m₁ m₂ mem h12 h1 => hl m₁ m₂ mem _ h12 h1
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    have hrounds : ∀ n₁ n₂ mem a, n₁ ≤ n₂ → n₁ ≤ M →
        (runLoop (fun continue_ f m' a' =>
          Body.run f m' (body₁ continue_ (fun f' m'' b => Body.run f' m'' (after₁ b)) a'))
          n₁ mem a).Le
        (runLoop (fun continue_ f m' a' =>
          Body.run f m' (body₂ continue_ (fun f' m'' b => Body.run f' m'' (after₂ b)) a'))
          n₂ mem a) := by
      intro n₁
      induction n₁ with
      | zero => exact fun _ _ _ _ _ => .inl rfl
      | succ k ihk =>
        intro n₂ mem a h12 h1
        cases n₂ with
        | zero => exact absurd h12 (Nat.not_succ_le_zero k)
        | succ j =>
          have hkj : k ≤ j := Nat.le_of_succ_le_succ h12
          have hkM : k ≤ M := Nat.le_trans (Nat.le_succ k) h1
          exact ihbody _ _ _ _ (fun _ _ m' a' _ _ => ihk j m' a' hkj hkM)
            (fun m₁ m₂ m' b h12' h1' => ihafter b m₁ m₂ m' h12' h1') a k j mem hkj hkM
    exact fun m₁ m₂ mem h12 h1 => hrounds m₁ m₂ mem init h12 h1
  | unreach => exact fun _ _ _ _ _ => .refl _

/-! ### Total Correctness -/

def LabelTotal {t : type} (Q : Mem 64 → t.Interp → Prop) : ∀ ts, Pre ts → XLabel ts → Prop :=
  fun _ P l => ∀ m a, P m a →
    ∃ m' v, Q m' v ∧ ∃ N, ∀ fuel, N ≤ fuel → l fuel m a = .ok (m', ⟨t, v⟩)

def FnTotal : ∀ as t, FnWp as t → XFn as t → Prop :=
  fun _ _ F f => ∀ m args Q, F m args Q →
    ∃ m' v, Q m' v ∧ ∃ N, ∀ fuel, N ≤ fuel → f fuel m args = .ok (m', v)

theorem Body.sound_total {t : type} {Q : Mem 64 → t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body type.Interp XLabel XFn t}
    (h : Body.Sim (LabelTotal Q) FnTotal b₁ b₂)
    (hm : ∀ M, Body.Sim (LabelMono M) (FnMono M) b₂ b₂)
    {m : Mem 64} (hw : Body.Wp m b₁ Q) :
    ∃ m' v, Q m' v ∧ ∃ N, ∀ fuel, N ≤ fuel → Body.run fuel m b₂ = .ok (m', ⟨t, v⟩) := by
  induction h generalizing m with
  | ret =>
    cases hw with | ret hq => exact ⟨m, _, hq, 0, fun _ _ => rfl⟩
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    obtain ⟨m₁, r, hr, N₁, hN₁⟩ := hf m _ _ hfx
    obtain ⟨m₂, v, hv, N₂, hN₂⟩ := ih r (fun M => (hm M).call_k r) (hk m₁ r hr)
    refine ⟨m₂, v, hv, N₁ + N₂, fun fuel hfuel => ?_⟩
    show Res.bind _ _ = _
    rw [hN₁ fuel (Nat.le_trans (Nat.le_add_right N₁ N₂) hfuel)]
    exact hN₂ fuel (Nat.le_trans (Nat.le_add_left N₂ N₁) hfuel)
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact ih _ (fun M => (hm M).letin_k _) (hk _ (Op.Wp_eval _ _ _ hop))
  | memop _ ih =>
    cases hw with | memop hop hk =>
    obtain ⟨m₁, r, heval, hr⟩ := MemOp.Wp_eval m _ _ _ hop
    obtain ⟨m₂, v, hv, N, hN⟩ := ih r (fun M => (hm M).memop_k r) (hk m₁ r hr)
    refine ⟨m₂, v, hv, N, fun fuel hfuel => ?_⟩
    show (MemOp.eval m _ _ _).bind _ = _
    rw [heval]
    exact hN fuel hfuel
  | @ifnz c _ _ a₂ b₂ _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    by_cases hc : c = 0
    · obtain ⟨m', v, hv, N, hN⟩ := ihb (fun M => (hm M).ifnz_f) (hf hc)
      refine ⟨m', v, hv, N, fun fuel hfuel => ?_⟩
      rw [show Body.run fuel m (.ifnz c a₂ b₂) = Body.run fuel m b₂ from ite_eq_left hc]
      exact hN fuel hfuel
    · obtain ⟨m', v, hv, N, hN⟩ := iha (fun M => (hm M).ifnz_t) (ht hc)
      refine ⟨m', v, hv, N, fun fuel hfuel => ?_⟩
      rw [show Body.run fuel m (.ifnz c a₂ b₂) = Body.run fuel m a₂ from ite_eq_right hc]
      exact hN fuel hfuel
  | goto hl =>
    cases hw with | goto hp => exact hl m _ hp
  | @loop t_c t_b init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    let B : XLabel t_b := fun f' m' b => Body.run f' m' (after₂ b)
    let step : XLabel t_c → Nat → Mem 64 → vars type.Interp t_c → Res (Mem 64 × AnyVal) :=
      fun continue_ f m' a => Body.run f m' (body₂ continue_ B a)
    let D : XLabel t_c := fun f m' a => runLoop step f m' a
    have hmB : ∀ M, LabelMono M t_b B B := fun M m₁ m₂ m' b h12 h1 =>
      Body.mono M ((hm M).loop_after b) m₁ m₂ m' h12 h1
    have hmD : ∀ M, LabelMono M t_c D D := fun M m₁ m₂ m' a h12 h1 =>
      Body.mono M (.loop ((hm M).loop_body) ((hm M).loop_after) (init := a)) m₁ m₂ m' h12 h1
    refine Body.Wp.loop_induction (motive := fun m_cur a =>
      ∃ m' v, Q m' v ∧ ∃ N, ∀ fuel, N ≤ fuel → runLoop step fuel m_cur a = .ok (m', ⟨t, v⟩)) ?_ hw
    intro P_c P_b m_cur a hbody hcont hafter
    obtain ⟨m', v, hv, N, hN⟩ := ihbody P_c D P_b B hcont
      (fun m_b b hb => ihafter b (fun M => (hm M).loop_after b) (hafter m_b b hb)) a
      (fun M => (hm M).loop_body D D B B (hmD M) (hmB M) a) hbody
    refine ⟨m', v, hv, N + 1, fun fuel hfuel => ?_⟩
    cases fuel with
    | zero => exact absurd hfuel (Nat.not_succ_le_zero N)
    | succ j =>
      have hDC : LabelMono j t_c D (fun _ => runLoop step j) := fun m₁ _ m'' a' _ h1 =>
        hmD j m₁ j m'' a' h1 h1
      have hle := Body.mono j ((hm j).loop_body D (fun _ => runLoop step j) B B hDC (hmB j) a)
        j j m_cur (Nat.le_refl j) (Nat.le_refl j)
      rw [hN j (Nat.le_of_succ_le_succ hfuel)] at hle
      exact hle.eq_ok
  | unreach => cases hw

theorem Module.sound_total {sig : List FnTy}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module type.Interp XLabel XFn sig}
    {Q : Nat → Mem 64 → fns FnWp sig → Prop}
    (h : Module.Sim FnTotal m₁ m₂)
    (hm : ∀ M, Module.Sim (FnMono M) m₂ m₂) :
    ∀ {used : Nat} {mem : Mem 64}, DomBelow used mem →
      Module.Wp used mem m₁ Q →
      let res := Module.run used mem m₂
      ∃ fs₁ : fns FnWp sig,
        Q res.1 res.2.1 fs₁ ∧
        DomBelow res.1 res.2.1 ∧
        FnsRel FnTotal sig fs₁ res.2.2 := by
  induction h with
  | letconst _ ih =>
    intro used mem hdom ⟨Q', hop, hk⟩
    exact ih _ (fun M => (hm M).letconst_k _) hdom (hk _ (Op.Wp_eval _ _ _ hop))
  | @letmemUninit size _ _ _ ih =>
    intro used mem hdom ⟨hfit, hall⟩
    let bs : ByteArray := ByteArray.mk (Array.replicate size.toNat 0)
    have hbsLen : bs.data.toList.length = size.toNat := by simp [bs]
    have hbsSz : bs.size = size.toNat := (Array.length_toList (xs := bs.data)).symm.trans hbsLen
    have hbsList : bs.data.toList = List.replicate size.toNat 0 := by simp [bs]
    obtain ⟨hwrap, hdisj, hdom'⟩ := domBelow_adjoin hdom bs.data.toList (by omega)
    rw [hbsLen] at hdom'
    have hstep := hall (BitVec.ofNat 64 used) bs hbsSz (by rw [hbsSz]; omega) hdisj
    have hrec := ih (BitVec.ofNat 64 used) (fun M => (hm M).letmemUninit_k _) hdom' hstep
    simpa only [Module.run, hbsList] using hrec
  | @letmemLiteral b _ _ _ ih =>
    intro used mem hdom ⟨hfit, hall⟩
    have hbsLen : b.data.toList.length = b.size := Array.length_toList
    obtain ⟨hwrap, hdisj, hdom'⟩ := domBelow_adjoin hdom b.data.toList (by omega)
    rw [hbsLen] at hdom'
    have hstep := hall (BitVec.ofNat 64 used) (by omega) hdisj
    exact ih (BitVec.ofNat 64 used) (fun M => (hm M).letmemLiteral_k _) hdom' hstep
  | @letfn t_r argts _ f₂ _ _ hf _ ih =>
    intro used mem hdom ⟨F, hF, hk⟩
    let g : XFn argts t_r := fun fuel m args =>
      (Body.run fuel m (f₂ args)).bind fun (m', av) =>
        (AnyVal.get t_r av).bind fun v => .ok (m', v)
    have hg : FnTotal argts t_r F g := fun m args Q' hq => by
      obtain ⟨m', v, hv, N, hN⟩ := Body.sound_total (hf (LabelTotal Q') args)
        (fun M => (hm M).letfn_body (LabelMono M) args) (hF m args Q' hq)
      refine ⟨m', v, hv, N, fun fuel hfuel => ?_⟩
      show Res.bind _ _ = _
      rw [hN fuel hfuel]
      dsimp only [Res.bind]
      rw [AnyVal.get_mk]
    have hmg : ∀ M, FnMono M argts t_r g g := fun M m₁ m₂ m args h12 h1 =>
      Res.Le.bind (Body.mono M ((hm M).letfn_body (LabelMono M) args) m₁ m₂ m h12 h1)
        fun _ => .refl _
    exact ih F g hg (fun M => (hm M).letfn_k g g (hmg M)) hdom hk
  | export_ hfs =>
    intro used mem hdom hw
    exact ⟨_, hw, hdom, hfs⟩

/-! ### Top-Level 3-ByteArray Call Soundness and Total Correctness -/

theorem refRunCall_sat {mod : PModuleTy byteArraySig} (hpar : mod.Parametric)
    {bs₁ bs₂ bs₃ : ByteArray} {Q : ByteArrayRetTy → Prop}
    (hspec : CallSpec mod bs₁ bs₂ bs₃ Q) (fuel : Nat) :
    (refRunCall mod fuel bs₁ bs₂ bs₃).Sat Q := by
  have hms := Module.sound (hpar FnSound) domBelow_empty hspec
  dsimp only [refRunCall]
  generalize Module.run 0 ∅ (mod type.Interp XLabel XFn) = mres at hms ⊢
  obtain ⟨used, mem0, funcs⟩ := mres
  dsimp only at hms ⊢
  obtain ⟨fs₁, ⟨hfit, hcall⟩, hdom0, hrel⟩ := hms
  have hl1 : bs₁.data.toList.length = bs₁.size := Array.length_toList
  have hl2 : bs₂.data.toList.length = bs₂.size := Array.length_toList
  have hl3 : bs₃.data.toList.length = bs₃.size := Array.length_toList
  obtain ⟨hw1, hd1, hdom1⟩ := domBelow_adjoin hdom0 bs₁.data.toList (by omega)
  obtain ⟨hw2, hd2, hdom2⟩ := domBelow_adjoin hdom1 bs₂.data.toList (by omega)
  obtain ⟨hw3, hd3, _⟩ := domBelow_adjoin hdom2 bs₃.data.toList (by omega)
  rw [hl1] at hw1 hdom1 hw2 hd2 hdom2 hw3 hd3
  rw [hl2] at hw2 hdom2 hw3 hd3
  rw [hl3] at hw3
  have hcall' := hcall
    (BitVec.ofNat 64 used) hw1 hd1
    (BitVec.ofNat 64 (used + bs₁.size)) hw2 hd2
    (BitVec.ofNat 64 (used + bs₁.size + bs₂.size)) hw3 hd3
  cases hrel with
  | cons hf _ =>
    refine (hf _ _ _ hcall' fuel).bind ?_
    rintro ⟨mem', val⟩ ⟨b₁', b₂', b₃', hr₁, hr₂, hr₃, hq⟩
    unfold ReadsBytes at hr₁ hr₂ hr₃
    dsimp only
    rw [hr₁, hr₂, hr₃]
    have e1 : ByteArray.mk b₁'.data.toList.toArray = b₁' := by apply ByteArray.ext; simp
    have e2 : ByteArray.mk b₂'.data.toList.toArray = b₂' := by apply ByteArray.ext; simp
    have e3 : ByteArray.mk b₃'.data.toList.toArray = b₃' := by apply ByteArray.ext; simp
    dsimp only [Res.Sat]
    rw [e1, e2, e3]
    exact hq

theorem refRunCall_sound {mod : PModuleTy byteArraySig} (hpar : mod.Parametric)
    {bs₁ bs₂ bs₃ : ByteArray} {Q : ByteArrayRetTy → Prop}
    (hspec : CallSpec mod bs₁ bs₂ bs₃ Q) {fuel : Nat} {out : ByteArrayRetTy}
    (hrun : refRunCall mod fuel bs₁ bs₂ bs₃ = .ok out) : Q out := by
  have h := refRunCall_sat hpar hspec fuel
  rw [hrun] at h
  exact h

theorem refRunCall_total {mod : PModuleTy byteArraySig} (hpar : mod.Parametric)
    {bs₁ bs₂ bs₃ : ByteArray} {Q : ByteArrayRetTy → Prop}
    (hspec : CallSpec mod bs₁ bs₂ bs₃ Q) :
    ∃ out, Q out ∧ ∃ fuel₀, ∀ fuel, fuel₀ ≤ fuel →
      refRunCall mod fuel bs₁ bs₂ bs₃ = .ok out := by
  have hms := Module.sound_total (hpar FnTotal) (fun M => hpar (FnMono M)) domBelow_empty hspec
  dsimp only [refRunCall]
  generalize Module.run 0 ∅ (mod type.Interp XLabel XFn) = mres at hms ⊢
  obtain ⟨used, mem0, funcs⟩ := mres
  dsimp only at hms ⊢
  obtain ⟨fs₁, ⟨hfit, hcall⟩, hdom0, hrel⟩ := hms
  have hl1 : bs₁.data.toList.length = bs₁.size := Array.length_toList
  have hl2 : bs₂.data.toList.length = bs₂.size := Array.length_toList
  have hl3 : bs₃.data.toList.length = bs₃.size := Array.length_toList
  obtain ⟨hw1, hd1, hdom1⟩ := domBelow_adjoin hdom0 bs₁.data.toList (by omega)
  obtain ⟨hw2, hd2, hdom2⟩ := domBelow_adjoin hdom1 bs₂.data.toList (by omega)
  obtain ⟨hw3, hd3, _⟩ := domBelow_adjoin hdom2 bs₃.data.toList (by omega)
  rw [hl1] at hw1 hdom1 hw2 hd2 hdom2 hw3 hd3
  rw [hl2] at hw2 hdom2 hw3 hd3
  rw [hl3] at hw3
  have hcall' := hcall
    (BitVec.ofNat 64 used) hw1 hd1
    (BitVec.ofNat 64 (used + bs₁.size)) hw2 hd2
    (BitVec.ofNat 64 (used + bs₁.size + bs₂.size)) hw3 hd3
  cases hrel with
  | cons hf _ =>
    obtain ⟨mem', val, ⟨b₁', b₂', b₃', hr₁, hr₂, hr₃, hq⟩, N, hN⟩ := hf _ _ _ hcall'
    refine ⟨(b₁', b₂', b₃', val), hq, N, fun fuel hfuel => ?_⟩
    dsimp only
    rw [hN fuel hfuel]
    dsimp only [Res.bind]
    unfold ReadsBytes at hr₁ hr₂ hr₃
    rw [hr₁, hr₂, hr₃]

/-- **Non-vacuity of `CallSpec`:** no parametric module can satisfy the `False` postcondition. -/
theorem CallSpec.not_false {mod : PModuleTy byteArraySig} (hpar : mod.Parametric)
    {bs₁ bs₂ bs₃ : ByteArray} : ¬ CallSpec mod bs₁ bs₂ bs₃ (fun _ => False) := by
  intro h
  obtain ⟨_, hfalse, _⟩ := refRunCall_total hpar h
  exact hfalse

/-- **Uniqueness of singleton `CallSpec`:** if `CallSpec` holds for `Eq y₁` and `Eq y₂`,
then `y₁ = y₂`. -/
theorem CallSpec.singleton_unique {mod : PModuleTy byteArraySig} (hpar : mod.Parametric)
    {bs₁ bs₂ bs₃ : ByteArray} {y₁ y₂ : ByteArrayRetTy}
    (h₁ : CallSpec mod bs₁ bs₂ bs₃ (Eq y₁)) (h₂ : CallSpec mod bs₁ bs₂ bs₃ (Eq y₂)) :
    y₁ = y₂ := by
  obtain ⟨out, hout1, f₀, hf⟩ := refRunCall_total hpar h₁
  have hout2 := refRunCall_sound hpar h₂ (hf f₀ (Nat.le_refl f₀))
  exact hout1.trans hout2.symm

/-! ### Constructive Fuel-Free Search (`findFuel`) and Packaged Reference Interpreter -/

def fuelStepRel (P : Nat → Bool) (m n : Nat) : Prop :=
  m = n + 1 ∧ P n = false

theorem fuelAcc_aux (P : Nat → Bool) :
    ∀ k n, P (n + k) = true → Acc (fuelStepRel P) n
  | 0, n, h => Acc.intro n fun _ ⟨_, hfalse⟩ => by
    change P n = true at h
    rw [h] at hfalse
    exact Bool.noConfusion hfalse
  | k + 1, n, h => Acc.intro n fun m ⟨hm, _⟩ => by
    subst hm
    exact fuelAcc_aux P k (n + 1) (by rw [Nat.succ_add]; exact h)

def findFuelAux (P : Nat → Bool) : (n : Nat) → Acc (fuelStepRel P) n → {m : Nat // P m = true} :=
  fun _ hacc => Acc.rec (motive := fun _ _ => {m : Nat // P m = true})
    (fun k _ ih =>
      match h : P k with
      | true => ⟨k, h⟩
      | false => ih (k + 1) ⟨rfl, h⟩)
    hacc

def findFuel (P : Nat → Bool) (h : ∃ n, P n = true) : {n : Nat // P n = true} :=
  findFuelAux P 0 (by
    obtain ⟨n, hn⟩ := h
    exact fuelAcc_aux P n 0 (by rw [Nat.zero_add]; exact hn))

/-- Fuel-free total reference evaluator for 3-ByteArray calls (constructively searches for a
terminating fuel via `findFuel`, never touching any postcondition `Q`). -/
def refEvalCall (mod : PModuleTy byteArraySig) (hpar : mod.Parametric)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃) : ByteArrayRetTy :=
  let res := findFuel (fun fuel => (refRunCall mod fuel bs₁ bs₂ bs₃).isOk) (by
    obtain ⟨_, _, fuel₀, hok⟩ := refRunCall_total hpar hsafe
    refine ⟨fuel₀, ?_⟩
    rw [hok fuel₀ (Nat.le_refl fuel₀)]
    rfl)
  (refRunCall mod res.1 bs₁ bs₂ bs₃).getOk res.2

theorem refEvalCall_sound {mod : PModuleTy byteArraySig} (hpar : mod.Parametric)
    {bs₁ bs₂ bs₃ : ByteArray} (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {Q : ByteArrayRetTy → Prop} (hspec : CallSpec mod bs₁ bs₂ bs₃ Q) :
    Q (refEvalCall mod hpar bs₁ bs₂ bs₃ hsafe) :=
  refRunCall_sound hpar hspec (Res.eq_ok_getOk _ _)

/-- A proof-free fuel-indexed sound interpreter for 3-ByteArray calls. -/
structure SoundFuelCallInterp where
  run : PModuleTy byteArraySig → Nat → ByteArray → ByteArray → ByteArray → Res ByteArrayRetTy
  sound : ∀ (mod : PModuleTy byteArraySig), mod.Wf →
            ∀ (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArrayRetTy → Prop),
            CallSpec mod bs₁ bs₂ bs₃ Q →
            ∀ fuel out, run mod fuel bs₁ bs₂ bs₃ = .ok out → Q out
  total : ∀ (mod : PModuleTy byteArraySig), mod.Wf →
            ∀ (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArrayRetTy → Prop),
            CallSpec mod bs₁ bs₂ bs₃ Q →
            ∃ fuel₀, ∀ fuel, fuel₀ ≤ fuel → ∃ out, run mod fuel bs₁ bs₂ bs₃ = .ok out ∧ Q out

def SoundFuelCallInterp.toTotalCallInterp (I : SoundFuelCallInterp) : TotalSoundCallInterp where
  eval mod hwf bs₁ bs₂ bs₃ hsafe :=
    let res := findFuel (fun fuel => (I.run mod fuel bs₁ bs₂ bs₃).isOk) (by
      obtain ⟨fuel₀, hok⟩ := I.total mod hwf bs₁ bs₂ bs₃ _ hsafe
      obtain ⟨_, hrun, _⟩ := hok fuel₀ (Nat.le_refl fuel₀)
      exact ⟨fuel₀, by rw [hrun]; rfl⟩)
    (I.run mod res.1 bs₁ bs₂ bs₃).getOk res.2
  sound := fun mod hwf bs₁ bs₂ bs₃ hsafe Q hspec =>
    I.sound mod hwf bs₁ bs₂ bs₃ Q hspec _ _ (Res.eq_ok_getOk _ _)

/-- **Goal 1e (Fuel-indexed sound interpreter determinism):** Any two fuel-indexed sound
interpreters produce equal `.ok` outputs on every singleton-postcondition call, regardless of
their fuel choices. -/
theorem soundFuelCallInterp_det (I₁ I₂ : SoundFuelCallInterp)
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} {f₁ f₂ : Nat} {out₁ out₂ : ByteArrayRetTy}
    (h₁ : I₁.run mod f₁ bs₁ bs₂ bs₃ = .ok out₁)
    (h₂ : I₂.run mod f₂ bs₁ bs₂ bs₃ = .ok out₂)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    out₁ = out₂ :=
  soundOutcome_det
    (fun Q hQ => I₁.sound mod hwf bs₁ bs₂ bs₃ Q hQ f₁ out₁ h₁)
    (fun Q hQ => I₂.sound mod hwf bs₁ bs₂ bs₃ Q hQ f₂ out₂ h₂)
    hsingle

/-- The reference interpreter packaged as a `SoundFuelCallInterp`. -/
def refFuelCallInterp : SoundFuelCallInterp where
  run := refRunCall
  sound _ hwf _ _ _ _ hspec _ _ hrun := refRunCall_sound hwf.toParametric hspec hrun
  total _ hwf _ _ _ _ hspec :=
    let ⟨out, hq, fuel₀, hok⟩ := refRunCall_total hwf.toParametric hspec
    ⟨fuel₀, fun fuel hf => ⟨out, hok fuel hf, hq⟩⟩

/-- The reference interpreter packaged as a `TotalSoundCallInterp`. -/
def refTotalCallInterp : TotalSoundCallInterp where
  eval mod hwf bs₁ bs₂ bs₃ hsafe := refEvalCall mod hwf.toParametric bs₁ bs₂ bs₃ hsafe
  sound _ hwf _ _ _ hsafe _ hspec := refEvalCall_sound hwf.toParametric hsafe hspec

/-- The reference interpreter packaged as a `SoundCallInterp` (universal `Dom = True`). -/
def refCallInterp : SoundCallInterp :=
  refTotalCallInterp.toSoundCallInterp

/-- **Goal 2a (Reference Interpreter Determinism against ANY Sound Interpreter):**
For any sound interpreter `I`, the reference interpreter `refEvalCall` returns the exact same
`ByteArrayRetTy` as `I` on every singleton-postcondition 3-ByteArray call. -/
theorem refInterp_eq_soundCallInterp (I : SoundCallInterp)
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray)
    (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    (hdom : I.Dom mod bs₁ bs₂ bs₃)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    refEvalCall mod hwf.toParametric bs₁ bs₂ bs₃ hsafe =
    I.run mod hwf bs₁ bs₂ bs₃ hsafe hdom :=
  soundCallInterp_det refCallInterp I hwf bs₁ bs₂ bs₃ hsafe trivial hdom hsingle

/-- **Goal 2b (Reference Interpreter Determinism against ANY Total Sound Interpreter).** -/
theorem refTotalInterp_eq_totalSoundCallInterp (I : TotalSoundCallInterp)
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    refEvalCall mod hwf.toParametric bs₁ bs₂ bs₃ (CallSafe.ofSingleton hwf.toParametric hsingle) =
    I.eval mod hwf bs₁ bs₂ bs₃ (CallSafe.ofSingleton hwf.toParametric hsingle) :=
  totalSoundCallInterp_det refTotalCallInterp I hwf bs₁ bs₂ bs₃ hsingle

/-- **Goal 2c (Fuel-indexed Reference Run Agreement):** Any terminating `refRunCall` output
equals ANY sound interpreter's output on a singleton-postcondition call. -/
theorem refRunCall_ok_eq_soundCallInterp (I : SoundCallInterp)
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} {fuel : Nat} {out : ByteArrayRetTy}
    (hrun : refRunCall mod fuel bs₁ bs₂ bs₃ = .ok out)
    (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    (hdom : I.Dom mod bs₁ bs₂ bs₃)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    out = I.run mod hwf bs₁ bs₂ bs₃ hsafe hdom :=
  soundOutcome_det
    (fun _ hQ => refRunCall_sound hwf.toParametric hQ hrun)
    (fun Q hQ => I.sound mod hwf bs₁ bs₂ bs₃ hsafe hdom Q hQ)
    hsingle

end RefSoundness

/-! ## 7. Proof Rules & Derived Helpers -/

section ProofRules

theorem Body.Wp.letin' {t t' : type} {mem : Mem 64} {argts : List type}
    {args : vars type.Interp argts} {op : Op argts t'}
    {k : type.Interp t' → Body type.Interp Pre FnWp t} {Q : Mem 64 → type.Interp t → Prop}
    (h : op.Wp argts args (fun x => Body.Wp mem (k x) Q)) :
    Body.Wp mem (.letin argts args op k) Q :=
  .letin h (fun _ hx => hx)

theorem Body.Wp.memop' {t : type} {ts : List type} {mem : Mem 64} {argts : List type}
    {args : vars type.Interp argts} {op : MemOp argts ts}
    {k : vars type.Interp ts → Body type.Interp Pre FnWp t} {Q : Mem 64 → type.Interp t → Prop}
    (h : op.Wp mem argts args (fun m' x => Body.Wp m' (k x) Q)) :
    Body.Wp mem (.memop argts args op k) Q :=
  .memop h (fun _ _ hx => hx)

theorem Body.Wp.loop_measure {t : type} {t_c t_b : List type}
    {body : Pre t_c → Pre t_b → vars type.Interp t_c → Body type.Interp Pre FnWp t}
    {after : vars type.Interp t_b → Body type.Interp Pre FnWp t}
    {Q : Mem 64 → type.Interp t → Prop}
    (I : Nat → Pre t_c) (P_b : Pre t_b) {n : Nat} {mem : Mem 64} {arg : vars type.Interp t_c}
    (hinit : I n mem arg)
    (hbody : ∀ n m a, I n m a →
      Body.Wp m (body (fun m' a' => ∃ k, k < n ∧ I k m' a') P_b a) Q)
    (hafter : ∀ m b, P_b m b → Body.Wp m (after b) Q) :
    Body.Wp mem (.loop arg body after) Q :=
  .loop _ P_b (hbody n mem arg hinit)
    (fun _ _ ⟨_, _, ha⟩ => loop_measure I P_b ha hbody hafter) hafter
termination_by n

macro "wlm_let" : tactic => `(tactic| (refine Body.Wp.letin' ?_; dsimp only [Op.Wp]))
macro "wlm_mem" : tactic => `(tactic| (refine Body.Wp.memop' ?_; dsimp only [MemOp.Wp]))

theorem flag_ne_zero {p : Prop} [Decidable p] : (if p then (1 : BitVec 64) else 0) ≠ 0 ↔ p := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => by decide⟩
  · rw [ite_eq_right h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

theorem flag_eq_zero {p : Prop} [Decidable p] : (if p then (1 : BitVec 64) else 0) = 0 ↔ ¬ p :=
  ⟨fun h hp => flag_ne_zero.mpr hp h, fun h => Decidable.byContradiction fun h' =>
    h (flag_ne_zero.mp h')⟩

end ProofRules

/-! ## 8. Axiom Audit (`<= std3`, `0` sorry, `0` custom axioms) -/

/-- info:
'WordLoopMem.soundCallInterp_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.soundCallInterp_det

/-- info:
'WordLoopMem.soundCallInterp_det_subsingleton'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.soundCallInterp_det_subsingleton

/-- info:
'WordLoopMem.CallSpec.not_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.CallSpec.not_false

/-- info:
'WordLoopMem.refRunCall_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.refRunCall_sound

/-- info:
'WordLoopMem.refRunCall_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.refRunCall_total

/-- info:
'WordLoopMem.refInterp_eq_soundCallInterp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.refInterp_eq_soundCallInterp

end WordLoopMem
