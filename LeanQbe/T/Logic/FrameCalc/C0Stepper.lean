module

public import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.Std
public meta import Lean.Meta.Sym.Simp
public import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore
public import LeanQbe.T.Logic.FrameCalc.Std.Loop
public import Kraken.SeparationMem

/-!
# `framecalc` hybrid C0 stepper

`fstep` looks at the head of the program in a `wp Γ Q X e m` goal:

* `.load t a k` and `.store v a k` are stepped in one framecalc session: frame the footprint first,
  then apply `wp_load_of` / `wp_store_of` (or `wp_store_bits_of`). When a load frames bytes spelled
  `Int.toBytes k x.toInt` (`x : BitVec n`), it returns `x` directly without adding `ld`; otherwise
  it adds `ld := BitVec.ofInt n (Int.ofBytes bs)`. For byte-aligned `.bits n` stores (`n = 8 * k`),
  `m' := Mem.storeInt m a k v.toInt` and the stored integer is `v.toInt` (justified by
  `storeMem_bits_eq`); other types keep `storeMem`. For **every** hypothesis about `m` that frames
  the footprint, `stepStore` adds the repacked hypothesis about `m'`, with carved payloads named as
  `let`s / `pk` atoms.
* Anything else is one `c0_hstep` (pure operations, groups, branches, returns).

`fsteps` repeats `fstep` on all goals until none is a `wp` goal it can step. Both are `sym =>`
tactics: every goal carries its E-graph, so a step adds only its own declarations. Stores name the
updated buffer (`FC.atomizeHyp`: opaque `pk` with `hpk : pk.length = …`), so heap terms and
side goals stay over atoms and every memory step costs about the same.

`set_option trace.fstep true`: one trace node per step (program head, number of goals), with the
resulting goals and the session's traces (e.g. `trace.framecalc.solver`) nested under it.
-/

set_option autoImplicit false

@[expose] public section

namespace FC.C0Stepper

open Std Std.ExtHashMap LeanQbe.T

theorem wp_load_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (t : Ty) (a : Arg Val i64)
    (k : Val t → Expr Val Cont rs) (m : Mem 64) (v : Val t)
    (hl : loadVal m t a.val = some v) (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t a k) m :=
  ⟨v, hl, hk⟩

theorem fc_ite_pos {α : Sort _} (c : Prop) (dec : Decidable c) (t e : α) (hc : c) :
    @ite α c dec t e = t := by
  haveI := dec; simp [hc]

theorem fc_ite_neg {α : Sort _} (c : Prop) (dec : Decidable c) (t e : α) (hnc : ¬c) :
    @ite α c dec t e = e := by
  haveI := dec; simp [hnc]

theorem wp_store_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (t : Ty) (v : Arg Val t)
    (a : Arg Val i64) (k : Expr Val Cont rs) (m : Mem 64)
    (hok : storeOk m t a.val) (hk : wp Γ Q X k (storeMem m t a.val v.val)) :
    wp Γ Q X (.store v a k) m :=
  ⟨hok, hk⟩

theorem loadVal_bits_of_sep {n : Nat} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m) (hl : bs.length = (Ty.bits n).bytes)
    (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some (BitVec.ofInt n (Int.ofBytes bs)) := by
  unfold loadVal
  rw [Mem.loadInt_sep bs a _ R m h hl hw]
  rfl

theorem loadVal_toBytes_bv_of_sep {n : Nat} {m : Mem 64} {a : BitVec 64} {x : BitVec n}
    {R : Mem 64 → Prop} (h : (Eq ((Int.toBytes (Ty.bits n).bytes x.toInt).At a) ⋆ R) m)
    (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some x := by
  rw [loadVal_toBytes_bits hw h, BitVec.ofInt_toInt]

theorem loadVal_toBytes_bv_of_sep_eq {n : Nat} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec n} {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m)
    (heq : bs = Int.toBytes (Ty.bits n).bytes x.toInt) (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some x := by
  rw [heq] at h
  exact loadVal_toBytes_bv_of_sep h hw

theorem loadVal_float_of_sep {f : Fmt} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m) (hl : bs.length = (Ty.float f).bytes)
    (hw : (Ty.float f).bytes ≤ 2 ^ 64) :
    loadVal m (.float f) a = some (BitVec.ofInt f.width (Int.ofBytes bs)) := by
  unfold loadVal
  rw [Mem.loadInt_sep bs a _ R m h hl hw]
  cases f <;> rfl

theorem loadVal_toBytes_float_of_sep {f : Fmt} {m : Mem 64} {a : BitVec 64} {x : BitVec f.width}
    {R : Mem 64 → Prop} (h : (Eq ((Int.toBytes (Ty.float f).bytes x.toInt).At a) ⋆ R) m)
    (hw : (Ty.float f).bytes ≤ 2 ^ 64) :
    loadVal m (.float f) a = some x := by
  rw [loadVal_float_of_sep h (Int.toBytes_length _ _) hw]
  exact congrArg some
    (BitVec.ofInt_ofBytes_toBytes f.width (Ty.float f).bytes (by cases f <;> rfl) x)

theorem loadVal_toBytes_float_of_sep_eq {f : Fmt} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec f.width} {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m)
    (heq : bs = Int.toBytes (Ty.float f).bytes x.toInt) (hw : (Ty.float f).bytes ≤ 2 ^ 64) :
    loadVal m (.float f) a = some x := by
  rw [heq] at h
  exact loadVal_toBytes_float_of_sep h hw

theorem storeOk_of_sep {t : Ty} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m) (hl : bs.length = t.bytes)
    (hw : t.bytes ≤ 2 ^ 64) : storeOk m t a :=
  ⟨_, Mem.loadInt_sep bs a t.bytes R m h hl hw⟩

theorem storeMem_bits_eq {m : Mem 64} {n k : Nat} {a : BitVec 64} {v : BitVec n}
    (hn : n = 8 * k) :
    storeMem m (.bits n) a v = Mem.storeInt m a k v.toInt := by
  subst hn
  have hk : (Ty.bits (8 * k)).bytes = k := by simp only [Ty.bytes, Ty.size]; omega
  simp only [storeMem, toBits]
  rw [hk, BitVec.setWidth_eq]

theorem storeMem_float_eq {m : Mem 64} {f : Fmt} {k : Nat} {a : BitVec 64} {v : BitVec f.width}
    (hf : f.width = 8 * k) :
    storeMem m (.float f) a v = Mem.storeInt m a k v.toInt := by
  have hk : (Ty.float f).bytes = k := by
    cases f <;> simp only [Fmt.width, Ty.bytes, Ty.size] at hf ⊢ <;> omega
  simp only [storeMem, toBits]
  rw [hk, ← hf, BitVec.setWidth_eq]

theorem wp_store_bits_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (n k : Nat)
    (v : Arg Val (.bits n)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (hn : n = 8 * k) (hok : storeOk m (.bits n) a.val)
    (hk : wp Γ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  ⟨hok, (storeMem_bits_eq hn) ▸ hk⟩

theorem wp_store_float_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (f : Fmt) (k : Nat)
    (v : Arg Val (.float f)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (hf : f.width = 8 * k) (hok : storeOk m (.float f) a.val)
    (hk : wp Γ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  ⟨hok, (storeMem_float_eq hf) ▸ hk⟩

theorem normIdx_toNat_shiftLeft_nat {w : Nat} (x : BitVec w) (n : Nat) :
    (x <<< n).toNat = (2 ^ n * x.toNat) % 2 ^ w := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem normIdx_toNat_shiftLeft_bv {w w' : Nat} (x : BitVec w) (y : BitVec w') :
    (x <<< y).toNat = (2 ^ y.toNat * x.toNat) % 2 ^ w := by
  rw [BitVec.shiftLeft_eq', normIdx_toNat_shiftLeft_nat]

theorem normIdx_toNat_ushiftRight_nat {w : Nat} (x : BitVec w) (n : Nat) :
    (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem normIdx_toNat_ushiftRight_bv {w w' : Nat} (x : BitVec w) (y : BitVec w') :
    (x >>> y).toNat = x.toNat / 2 ^ y.toNat := by
  rw [BitVec.ushiftRight_eq', normIdx_toNat_ushiftRight_nat]

theorem normIdx_toNat_OfNat (w a : Nat) :
    (OfNat.ofNat a : BitVec w).toNat = a % 2 ^ w := by
  change (BitVec.ofNat w a).toNat = a % 2 ^ w
  exact BitVec.toNat_ofNat a w

theorem normIdx_toNat_zeroExtend {w v : Nat} (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat % 2 ^ v := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]

theorem normIdx_bv32_setWidth64_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem normIdx_bv32_shr1_nat_toNat (x : BitVec 32) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem normIdx_bv32_shr1_toNat (x : BitVec 32) :
    (x >>> 1#32).toNat = x.toNat / 2 := by
  rw [BitVec.ushiftRight_eq', show (1#32).toNat = 1 from rfl]
  exact normIdx_bv32_shr1_nat_toNat x

theorem normIdx_bv32_and_7fffffff_toNat (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem normIdx_nat_not_le (a b : Nat) : (¬a ≤ b) = (b < a) :=
  propext Nat.not_le

theorem normIdx_nat_not_lt (a b : Nat) : (¬a < b) = (b ≤ a) :=
  propext Nat.not_lt

theorem normIdx_not_not_lt (a b : Nat) : (¬¬a < b) = (a < b) :=
  propext Classical.not_not

theorem normIdx_not_not_le (a b : Nat) : (¬¬a ≤ b) = (a ≤ b) :=
  propext Classical.not_not

theorem normIdx_bv_lt {w : Nat} (x y : BitVec w) : (x < y) = (x.toNat < y.toNat) :=
  propext BitVec.lt_def

theorem normIdx_bv_le {w : Nat} (x y : BitVec w) : (x ≤ y) = (x.toNat ≤ y.toNat) :=
  propext BitVec.le_def

theorem normIdx_wrap_elim {t m : Nat} (h : t < m) : t % m = t :=
  Nat.mod_eq_of_lt h

theorem normIdx_multi_wrap_elim {t r k m : Nat} (heq : t = r + m * k) (hlt : r < m) :
    t % m = r := by
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem normIdx_mul_div_cancel_left {c t : Nat} (hc : 0 < c) : c * t / c = t :=
  Nat.mul_div_cancel_left t hc

theorem normIdx_mul_div_cancel_right {c t : Nat} (hc : 0 < c) : t * c / c = t :=
  Nat.mul_div_cancel t hc

theorem normIdx_mod_add_mod (a m b : Nat) : (a % m + b) % m = (a + b) % m := by
  simp [Nat.add_mod]

theorem normIdx_add_mod_mod (a b m : Nat) : (a + b % m) % m = (a + b) % m := by
  simp [Nat.add_mod]

theorem normIdx_mod_mul_mod (a m b : Nat) : (a % m * b) % m = (a * b) % m := by
  simp [Nat.mul_mod]

theorem normIdx_mul_mod_mod (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  simp [Nat.mul_mod]

theorem normIdx_mod_mod (a m : Nat) : a % m % m = a % m :=
  Nat.mod_mod a m

theorem normIdx_mod_2pow32_mod_32 (a : Nat) : a % 2 ^ 32 % 32 = a % 32 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 27, by decide⟩
theorem normIdx_mod_2pow64_mod_64 (a : Nat) : a % 2 ^ 64 % 64 = a % 64 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 58, by decide⟩
theorem normIdx_mod_2pow32_mod_64 (a : Nat) : a % 2 ^ 32 % 64 = a % 64 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 26, by decide⟩
theorem normIdx_mod_2pow16_mod_16 (a : Nat) : a % 2 ^ 16 % 16 = a % 16 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 12, by decide⟩
theorem normIdx_mod_2pow8_mod_8 (a : Nat) : a % 2 ^ 8 % 8 = a % 8 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 5, by decide⟩
theorem normIdx_mod_256_mod_8 (a : Nat) : a % 256 % 8 = a % 8 :=
  Nat.mod_mod_of_dvd a ⟨32, by decide⟩
theorem normIdx_mod_2pow16_mod_2pow32 (a : Nat) : a % 2 ^ 16 % 2 ^ 32 = a % 2 ^ 16 :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt a (by decide)) (by decide))
theorem normIdx_mod_256_mod_2pow32 (a : Nat) : a % 256 % 2 ^ 32 = a % 256 :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt a (by decide)) (by decide))
theorem normIdx_mod_2pow16_mod_32 (a : Nat) : a % 2 ^ 16 % 32 = a % 32 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 11, by decide⟩
theorem normIdx_mod_256_mod_32 (a : Nat) : a % 256 % 32 = a % 32 :=
  Nat.mod_mod_of_dvd a ⟨8, by decide⟩
theorem normIdx_ofNat32_toNat_mod_32 (n : Nat) : (BitVec.ofNat 32 n).toNat % 32 = n % 32 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow32_mod_32 n
theorem normIdx_ofNat64_toNat_mod_64 (n : Nat) : (BitVec.ofNat 64 n).toNat % 64 = n % 64 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow64_mod_64 n
theorem normIdx_ofNat32_toNat_mod_64 (n : Nat) : (BitVec.ofNat 32 n).toNat % 64 = n % 64 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow32_mod_64 n
theorem normIdx_ofNat16_toNat_mod_16 (n : Nat) : (BitVec.ofNat 16 n).toNat % 16 = n % 16 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow16_mod_16 n
theorem normIdx_ofNat8_toNat_mod_8 (n : Nat) : (BitVec.ofNat 8 n).toNat % 8 = n % 8 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow8_mod_8 n
theorem normIdx_bv64_mul4_toNat (k : BitVec 64) : (k * 4#64).toNat = (4 * k.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mul_comm]
theorem normIdx_bv64_mul8_toNat (k : BitVec 64) : (k * 8#64).toNat = (8 * k.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, show (8#64).toNat = 8 from rfl, Nat.mul_comm]

theorem fc_forall_eq {α : Sort _} {p q : α → Prop} (h : ∀ x, p x = q x) :
    (∀ x, p x) = (∀ x, q x) :=
  propext ⟨fun hp x => (h x) ▸ hp x, fun hq x => (h x) ▸ hq x⟩

theorem fc_imp_eq {p₁ p₂ q₁ q₂ : Prop} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (p₁ → q₁) = (p₂ → q₂) := by
  rw [hp, hq]

theorem fc_exists_eq {α : Sort _} {p q : α → Prop} (h : ∀ x, p x = q x) :
    (∃ x, p x) = (∃ x, q x) :=
  propext ⟨fun ⟨x, hx⟩ => ⟨x, (h x) ▸ hx⟩, fun ⟨x, hx⟩ => ⟨x, (h x) ▸ hx⟩⟩

theorem fc_ite_eq {α : Sort _} (c : Prop) (dec : Decidable c) {t₁ t₂ e₁ e₂ : α}
    (ht : t₁ = t₂) (he : e₁ = e₂) :
    @ite α c dec t₁ e₁ = @ite α c dec t₂ e₂ := by
  rw [ht, he]

theorem fc_dite_eq {α : Sort _} (c : Prop) (dec : Decidable c)
    {t₁ t₂ : c → α} {e₁ e₂ : ¬c → α}
    (ht : ∀ h, t₁ h = t₂ h) (he : ∀ h, e₁ h = e₂ h) :
    @dite α c dec t₁ e₁ = @dite α c dec t₂ e₂ := by
  have ht' : t₁ = t₂ := funext ht
  have he' : e₁ = e₂ := funext he
  rw [ht', he']

end FC.C0Stepper

end

public meta section

namespace FC.C0Stepper

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

initialize registerTraceClass `fstep

/-- Regression gate: the heartbeat budget (thousands) of a single `fstep`; `0` is off. A step over
budget means per-step cost is growing with the program (terms or contexts blowing up). -/
register_option fstep.stepBudget : Nat := {
  defValue := 0
  descr := "fsteps: fail when a single step uses more than this many thousand heartbeats (0 = off)"
}

register_option framecalc.fcall.v2 : Bool := {
  defValue := false
  descr :=
    "framecalc: enable fcall v2 (*Mem unfold, ExtraFrame inference, ArrSet merge repack)"
}

/-- Alias to `FC.protectedSpatialHeadHookRef` (initialized in `Repack`). -/
def protectedSpatialHeadHookRef : IO.Ref (Name → Bool) :=
  FC.protectedSpatialHeadHookRef

/-- Register an additional predicate recognizing protected spatial head constants. -/
def registerProtectedSpatialHead (p : Name → Bool) : IO Unit :=
  FC.registerProtectedSpatialHead p

/-- Alias to `FC.fcallPureCloserHookRef` (initialized in `Repack`). -/
def fcallPureCloserHookRef : IO.Ref (Expr → FC.GrindContextM (Option Expr)) :=
  FC.fcallPureCloserHookRef

/-- Register a fallback structural closer for pure side-goals in `fcall!`. -/
def registerFcallPureCloser (f : Expr → FC.GrindContextM (Option Expr)) : IO Unit :=
  FC.registerFcallPureCloser f

/-- The value of an argument: `Arg.var x` / `Arg.imm v` with tuple projections reduced. -/
def argVal (a : Expr) : Sym.SymM Expr := do
  let v ← if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
    pure a.appArg!
  else withDefault do
    let v ← mkAppM ``LeanQbe.T.Arg.val #[a]
    let v ← withReducible (whnf v)
    match ← unfoldDefinition? v with
    | some v' => whnfCore v'
    | none => pure v
  FC.normMemSym v

def natVal (e : Expr) : MetaM Nat := do
  let e ← whnf e
  match e.nat? <|> e.rawNatLit? with
  | some n => return n
  | none => throwError "fstep: not a numeral{indentExpr e}"

/-- Matches `bs = Int.toBytes n (BitVec.toInt x)` with `x : BitVec w` and returns `some x`. -/
private def toBytesBv? (bs : Expr) (n : Nat) (w : Expr) : MetaM (Option Expr) := do
  let bs := bs.consumeMData
  unless bs.isAppOfArity ``Int.toBytes 2 do return none
  unless FC.natLit? (bs.getArg! 0) == some n do return none
  let xInt := bs.getArg! 1
  unless xInt.isAppOfArity ``BitVec.toInt 2 do return none
  unless ← withNewMCtxDepth (withReducible (isDefEq (xInt.getArg! 0) w)) do return none
  return some (xInt.getArg! 1)

/-- One load step in the session; returns the root's proof skeleton. -/
def stepLoad (wpArgs : Array Expr) (t a k : Expr) (using? : Option Expr) :
    FC.GrindContextM Expr := do
  let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
  let (addr, n, w, canonT, isFloat) ← FC.withCtx do
    let t' ← whnfR t
    let (w, canonT, isFloat) ←
      if t'.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
        let w := t'.appArg!
        pure (w, mkApp (mkConst ``LeanQbe.T.Ty.bits) w, false)
      else if t'.isAppOfArity ``LeanQbe.T.Ty.float 1 then
        let fmt := t'.appArg!
        let w := mkApp (mkConst ``LeanQbe.T.Fmt.width) fmt
        pure (w, mkApp (mkConst ``LeanQbe.T.Ty.float) fmt, true)
      else
        throwError "fstep: load of unsupported non-scalar type {t}"
    let addr ← Elab.Tactic.Grind.liftGrindM (argVal a)
    pure (addr, ← natVal (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t), w, canonT, isFloat)
  let (toBytesEqThm, toBytesThm, rawLoadThm) :=
    if isFloat then
      (``loadVal_toBytes_float_of_sep_eq, ``loadVal_toBytes_float_of_sep, ``loadVal_float_of_sep)
    else
      (``loadVal_toBytes_bv_of_sep_eq, ``loadVal_toBytes_bv_of_sep, ``loadVal_bits_of_sep)
  let f ← FC.Store.frameAccess m addr (mkNatLit n) using?
  FC.Store.keepOpening f
  let bytesT := mkApp (mkConst ``LeanQbe.T.Ty.bytes) canonT
  let hw ← FC.withCtx do
    let u64Bound ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let pf ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, u64Bound])
    mkExpectedTypeHint pf (← mkAppM ``LE.le #[bytesT, u64Bound])
  let (hl, v, decoded) ← match ← FC.withCtx (toBytesBv? f.bs n w) with
    | some x =>
      let (hl, x') ← FC.withCtx do
        match ← FC.reduceRecordProjChainProof? x (unfoldAfterStep := true) with
        | some (x', hx) =>
          let bs0 := f.bs.consumeMData
          let hInt ← mkCongrArg (bs0.getArg! 1).appFn! hx
          let hToB ← mkCongrArg bs0.appFn! hInt
          let toB' ← mkAppM ``Int.toBytes #[bytesT, ← mkAppM ``BitVec.toInt #[x']]
          let heq' ← mkExpectedTypeHint hToB (← mkEq f.bs toB')
          let hl ← mkAppM toBytesEqThm #[f.hmem, heq', hw]
          pure (hl, x')
        | none =>
          let toB ← mkAppM ``Int.toBytes #[bytesT, ← mkAppM ``BitVec.toInt #[x]]
          let at_ ← mkAppM ``List.At #[toB, addr]
          let eqAtom := mkApp2 (mkConst ``Eq [1]) (← inferType m) at_
          let sepE ← mkAppM ``Std.ExtHashMap.sep #[eqAtom, f.R]
          let hmem' ← mkExpectedTypeHint f.hmem (mkApp sepE m)
          let hl ← mkAppM toBytesThm #[hmem', hw]
          pure (hl, x)
      pure (hl, x', false)
    | none =>
      let whole? ← FC.withCtx do
        let some (mid, hmid) ← Elab.Tactic.Grind.liftGrindM (FC.Bytes.rewriteWholeSliceSym? f.bs)
          | return none
        let some x ← toBytesBv? mid n w | return none
        let (x', hmid') ← match ← FC.reduceRecordProjChainProof? x (unfoldAfterStep := true) with
          | some (x', hx) =>
            let mid0 := mid.consumeMData
            let hInt ← mkCongrArg (mid0.getArg! 1).appFn! hx
            let hToB ← mkCongrArg mid0.appFn! hInt
            pure (x', ← mkEqTrans hmid hToB)
          | none => pure (x, hmid)
        let toB ← mkAppM ``Int.toBytes #[bytesT, ← mkAppM ``BitVec.toInt #[x']]
        let heq' ← mkExpectedTypeHint hmid' (← mkEq f.bs toB)
        let hl ← mkAppM toBytesEqThm #[f.hmem, heq', hw]
        return some (hl, x')
      match whole? with
      | some (hl, x) => pure (hl, x, false)
      | none =>
        let (hl, v) ← FC.withCtx do
          let hlen' ← mkExpectedTypeHint f.hlen (← mkEq (← mkAppM ``List.length #[f.bs]) bytesT)
          let hl ← mkAppM rawLoadThm #[f.hmem, hlen', hw]
          let some (_, _, rhs) := (← inferType hl).eq? | throwError "fstep: unexpected load lemma"
          pure (hl, rhs.appArg!)
        pure (hl, v, true)
  let ld ← if decoded then
      FC.addLet (← MonadQuotation.addMacroScope `ld) (← FC.withCtx (inferType v)) v
    else pure v
  let cont ← FC.newCont (← FC.withCtx do
    return mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k ld).headBeta m)
  FC.withCtx do
    let lhs ← mkAppM ``LeanQbe.T.loadVal #[m, t, ← mkAppM ``LeanQbe.T.Arg.val #[a]]
    let hl' ← mkExpectedTypeHint hl (← mkEq lhs (← mkAppM ``Option.some #[v]))
    return mkAppN (mkConst ``wp_load_of) #[rs, Γ, Q, X, t, a, k, m, v, hl', cont]

/-- One store step: transport every framing hypothesis about `m` to `m'`. For byte-aligned
`.bits n` / `.float f` (`width = 8 * k`), `m' := Mem.storeInt m a k v.toInt` and the stored
integer is `v.toInt`; other types keep `storeMem`. -/
def stepStore (wpArgs : Array Expr) (t v a k : Expr) (using? : Option Expr) :
    FC.GrindContextM Expr := do
  let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
  let (addr, val, n, bvStoreInfo?) ← FC.withCtx do
    let t' ← whnfR t
    let n ← natVal (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t)
    let bvStoreInfo? ←
      if t'.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
        let w := t'.appArg!
        let wN ← natVal w
        pure (if wN == 8 * n then some (false, w, w, wN) else none)
      else if t'.isAppOfArity ``LeanQbe.T.Ty.float 1 then
        let fmt := t'.appArg!
        let w := mkApp (mkConst ``LeanQbe.T.Fmt.width) fmt
        let wN ← natVal w
        pure (if wN == 8 * n then some (true, fmt, w, wN) else none)
      else pure none
    let addr ← Elab.Tactic.Grind.liftGrindM (argVal a)
    let val ← Elab.Tactic.Grind.liftGrindM (argVal v)
    pure (addr, val, n, bvStoreInfo?)
  let (newMem, vInt) ← FC.withCtx do
    if bvStoreInfo?.isSome then
      let vInt ← mkAppM ``BitVec.toInt #[val]
      let newMem ← mkAppM ``Mem.storeInt #[m, addr, mkNatLit n, vInt]
      pure (newMem, vInt)
    else
      let newMem ← mkAppM ``LeanQbe.T.storeMem #[m, t, addr, val]
      let some unf ← unfoldDefinition? newMem | throwError "fstep: cannot unfold storeMem"
      pure (newMem, unf.appArg!)
  let framed ← FC.Store.frameAccessAll m addr (mkNatLit n) using?
  let some f0 := framed[0]? |
    throwError "fstep: no hypothesis about the heap frames the store at {addr}"
  let hok ← FC.withCtx do
    let u64Bound ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hw ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, u64Bound])
    let hlen' ← mkExpectedTypeHint f0.hlen
      (← mkEq (← mkAppM ``List.length #[f0.bs]) (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t))
    let hw' ← mkExpectedTypeHint hw
      (← mkAppM ``LE.le #[mkApp (mkConst ``LeanQbe.T.Ty.bytes) t, u64Bound])
    mkAppM ``storeOk_of_sep #[f0.hmem, hlen', hw']
  let memTy ← FC.withCtx (inferType m)
  let m' ← FC.addLet (← MonadQuotation.addMacroScope `m') memTy newMem
  FC.Store.addPostFacts m addr (mkNatLit n) vInt m' framed
  let cont ← FC.newCont (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k m')
  FC.withCtx do
    let aVal ← mkAppM ``LeanQbe.T.Arg.val #[a]
    let hok' ← mkExpectedTypeHint hok (← mkAppM ``LeanQbe.T.storeOk #[m, t, aVal])
    if let some (isFl, argE, wE, wN) := bvStoreInfo? then
      let hn ← mkExpectedTypeHint (← mkEqRefl (mkNatLit wN))
        (← mkEq wE (← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit n]))
      let hk' ← mkExpectedTypeHint cont (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k
        (← mkAppM ``Mem.storeInt
          #[m, aVal, mkNatLit n,
            ← mkAppM ``BitVec.toInt #[← mkAppM ``LeanQbe.T.Arg.val #[v]]]))
      let thmNm := if isFl then ``wp_store_float_of else ``wp_store_bits_of
      return mkAppN (mkConst thmNm)
        #[rs, Γ, Q, X, argE, mkNatLit n, v, a, k, m, hn, hok', hk']
    else
      return mkAppN (mkConst ``wp_store_of) #[rs, Γ, Q, X, t, v, a, k, m, hok', cont]

/-- Is `e` already headed by an `Expr` constructor? -/
private def isExprHead (e : Expr) : Bool :=
  match e.getAppFn.consumeMData.constName? with
  | some ``LeanQbe.T.Expr.let_ | some ``LeanQbe.T.Expr.load | some ``LeanQbe.T.Expr.store
  | some ``LeanQbe.T.Expr.jnz | some ``LeanQbe.T.Expr.jump | some ``LeanQbe.T.Expr.ret
  | some ``LeanQbe.T.Expr.exit | some ``LeanQbe.T.Expr.group | some ``LeanQbe.T.Expr.call
  | some ``LeanQbe.T.Expr.hlt => true
  | _ => false

/-- The `wp` goal's arguments and its program head, if any. Mirrors `FC.Head.whnfHeadExpr`:
peels `Blocks.get` both before and after `whnfR`. -/
def wpHead? (g : MVarId) : MetaM (Option (Array Expr × Expr)) := do
  -- `have`/`show` leave annotations on the goal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return none
  let args := ty.getAppArgs
  let e := FC.HeadCore.peelBlocksGet args[4]!
  if isExprHead e then
    return some (args, e)
  let e' := FC.HeadCore.peelBlocksGet (← whnfR e)
  let e'' ← if isExprHead e' then pure e' else whnfR e'
  return some (args, e'')

/-- Split the existential and conjunctive hypotheses that are not in `parent` (an invariant
`∃ bs', … ∧ (bytes a bs' ⋆ R) m ∧ …` becomes `bs'` and its parts), so heap facts are hypotheses of
the form `P m` and pure facts reach the E-graph one by one. -/
partial def splitNew (m : MVarId) (parent : LocalContext) : MetaM MVarId := m.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
    -- reducible only: `(P ⋆ R) m` must stay a heap fact, not become `∃ a b, …`
    let ty ← whnfR (← instantiateMVars d.type)
    if ← FC.isSpatialHyp ty then continue
    if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
      let m ← m.replaceLocalDeclDefEq d.fvarId ty
      let #[sg] ← m.cases d.fvarId | return m
      return ← splitNew sg.mvarId parent
  return m

/-- Structural normalisation of C0 terms in `SymM` without `simp` or unfolding:
- `Arg.val (.var _ x)` and `Arg.val (.imm _ v)` reduce to `x` / `v`;
- `Prod` projections of pair literals (`Prod.fst`/`Prod.snd`/`.1`/`.2`) reduce to their fields;
- when `valToBitVec` is set (declaration types), `Val t` where `t` reduces at reducible
  transparency to `Ty.bits n` is rewritten to `BitVec n`. Grind matches types syntactically, and
  its bit-vector rules do not fire at `Val (.bits n)`. -/
private def normC0Step (valToBitVec : Bool) : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``Prod.fst 3 then
    let st := e.appArg!
    if st.isAppOfArity ``Prod.mk 4 then
      return .step (st.getArg! 2) (done := true)
  if e.isAppOfArity ``Prod.snd 3 then
    let st := e.appArg!
    if st.isAppOfArity ``Prod.mk 4 then
      return .step (st.getArg! 3) (done := true)
  if e.isAppOfArity ``LeanQbe.T.Arg.val 2 then
    let a := e.appArg!
    if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
      return .step a.appArg! (done := true)
  if e.isAppOfArity ``LeanQbe.T.vals 2 then
    let ts := (e.getArg! 0).consumeMData
    let xs := e.getArg! 1
    if ts.isAppOf ``List.nil then
      return .step (mkConst ``Unit.unit) (done := true)
    else if ts.isAppOfArity ``List.cons 3 && xs.isAppOfArity ``Prod.mk 4 then
      let t := ts.getArg! 1
      let restTs := ts.getArg! 2
      let hd := mkApp2 (mkConst ``LeanQbe.T.Arg.val) t (xs.getArg! 2)
      let tl := mkApp2 (mkConst ``LeanQbe.T.vals) restTs (xs.getArg! 3)
      let valT := mkApp (mkConst ``LeanQbe.T.Val) t
      let tupTl := mkApp3 (mkConst ``LeanQbe.T.Tup)
        (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) restTs
      let prod := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) valT tupTl hd tl
      return .step prod (done := false)
  if valToBitVec && e.isAppOfArity ``LeanQbe.T.Val 1 && !e.appArg!.hasLooseBVars then
    let t ← withReducible (whnf e.appArg!)
    if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
      let bv ← Sym.shareCommonWithoutChecks (mkApp (mkConst ``BitVec) t.appArg!)
      return .step bv (done := true)
  return .rfl

private def normC0Term (e : Expr) (valToBitVec := false) : Sym.SymM Expr := do
  let e ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e)
  Sym.dsimp e (methods := { post := normC0Step valToBitVec })

private def hasConstAny (e : Expr) (targets : Array Name) : Bool :=
  (e.find? fun sub =>
    match sub.constName? with
    | some n => targets.contains n
    | none => false).isSome

private def mentionsSpatialOrWp (e : Expr) : Bool :=
  hasConstAny e #[
    ``Std.ExtHashMap, ``Std.ExtHashMap.sep,
    `LeanQbe.T.Mem, `Kraken.Mem,
    `LeanQbe.T.wp, `LeanQbe.T.Func.wp, `LeanQbe.T.Post, `LeanQbe.T.XPost,
    ``LeanQbe.T.bytes, ``LeanQbe.T.region, ``LeanQbe.T.cell, ``LeanQbe.T.cell64,
    ``LeanQbe.T.array, ``LeanQbe.T.array64
  ]

private partial def evalNormIdxNat? (e0 : Expr) : Option Nat := do
  let e := e0.consumeMData
  if let some n := e.rawNatLit? then return n
  if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Nat then
    return ← evalNormIdxNat? (e.getArg! 1)
  if e.isAppOfArity ``Nat.succ 1 then
    return (← evalNormIdxNat? e.appArg!) + 1
  if e.isAppOfArity ``BitVec.toNat 2 then
    let w ← evalNormIdxNat? (e.getArg! 0)
    if w > 256 then failure
    let v := (e.getArg! 1).consumeMData
    if v.isAppOfArity ``BitVec.ofNat 2 || v.isAppOfArity ``OfNat.ofNat 3 then
      return (← evalNormIdxNat? (v.getArg! 1)) % 2 ^ w
    failure
  let fn := e.getAppFn
  let args := e.getAppArgs
  if args.size == 6 && (args[0]!).isConstOf ``Nat then
    let a ← evalNormIdxNat? args[4]!
    let b ← evalNormIdxNat? args[5]!
    if fn.isConstOf ``HAdd.hAdd then return a + b
    if fn.isConstOf ``HSub.hSub then return a - b
    if fn.isConstOf ``HMul.hMul then return a * b
    if fn.isConstOf ``HDiv.hDiv then return a / b
    if fn.isConstOf ``HMod.hMod then return a % b
    if fn.isConstOf ``HPow.hPow then if b ≤ 256 then return a ^ b else failure
  if args.size == 2 then
    let a ← evalNormIdxNat? args[0]!
    let b ← evalNormIdxNat? args[1]!
    if fn.isConstOf ``Nat.add then return a + b
    if fn.isConstOf ``Nat.sub then return a - b
    if fn.isConstOf ``Nat.mul then return a * b
    if fn.isConstOf ``Nat.div then return a / b
    if fn.isConstOf ``Nat.mod then return a % b
    if fn.isConstOf ``Nat.pow then if b ≤ 256 then return a ^ b else failure
  failure

private def twoPowExp? (e0 : Expr) : Option Nat :=
  let e := e0.consumeMData
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat &&
      evalNormIdxNat? (e.getArg! 4) == some 2 then
    evalNormIdxNat? (e.getArg! 5)
  else if e.isAppOfArity ``Nat.pow 2 && evalNormIdxNat? (e.getArg! 0) == some 2 then
    evalNormIdxNat? (e.getArg! 1)
  else none

private def hasNestedOrOfNatMod (e : Expr) : Bool :=
  (e.find? fun sub =>
    let s := sub.consumeMData
    let modPair? :=
      if s.isAppOfArity ``HMod.hMod 6 && (s.getArg! 0).isConstOf ``Nat then
        some (s.getArg! 4, s.getArg! 5)
      else if s.isAppOfArity ``Nat.mod 2 then
        some (s.getArg! 0, s.getArg! 1)
      else none
    match modPair? with
    | some (inner, m) =>
      let i0 := inner.consumeMData
      (i0.isAppOfArity ``HMod.hMod 6 && (i0.getArg! 0).isConstOf ``Nat) ||
        i0.isAppOfArity ``Nat.mod 2 ||
        (i0.isAppOfArity ``BitVec.toNat 2 &&
          let bv := (i0.getArg! 1).consumeMData
          bv.isAppOfArity ``BitVec.ofNat 2 || bv.isAppOfArity ``BitVec.setWidth 3 ||
            bv.isAppOfArity ``BitVec.zeroExtend 3) ||
        ((twoPowExp? m).isSome &&
          hasConstAny i0 #[``HSub.hSub, ``Nat.sub, ``BitVec.toNat])
    | none => false).isSome

private def hasTwoPowMod (e : Expr) : Bool :=
  (e.find? fun sub =>
    let s := sub.consumeMData
    let m? :=
      if s.isAppOfArity ``HMod.hMod 6 && (s.getArg! 0).isConstOf ``Nat then some (s.getArg! 5)
      else if s.isAppOfArity ``Nat.mod 2 then some (s.getArg! 1)
      else none
    m?.any fun m => (twoPowExp? m).isSome).isSome

private def hasBitVecOfNatToNat (e : Expr) : Bool :=
  (e.find? fun sub =>
    let s := sub.consumeMData
    s.isAppOfArity ``BitVec.toNat 2 &&
      (s.getArg! 1).consumeMData.isAppOfArity ``OfNat.ofNat 3).isSome

private def needsBvIdxNorm (ty : Expr) : Bool :=
  if ty.hasExprMVar then false
  else
    let nonDep := match ty.consumeMData with
      | .forallE _ _ b _ => !b.hasLooseBVar 0
      | _ => true
    nonDep && !mentionsSpatialOrWp ty &&
      ((hasConstAny ty #[``BitVec.toNat] &&
        hasConstAny ty #[
          ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight,
          ``HMul.hMul, ``HSub.hSub, ``BitVec.setWidth, ``BitVec.zeroExtend, ``HAnd.hAnd,
          ``Complement.complement
        ]) ||
       (hasConstAny ty #[``GetElem.getElem] && (hasBitVecOfNatToNat ty || hasTwoPowMod ty)) ||
       hasNestedOrOfNatMod ty)

private def normIdxEvalGround : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  if e0.hasFVar || e0.hasMVar || e0.hasLooseBVars then return .rfl
  if e0.isAppOfArity ``Eq 3 || e0.isAppOfArity ``Ne 3 || e0.isAppOfArity ``Iff 2 ||
     e0.isAppOfArity ``LT.lt 4 || e0.isAppOfArity ``LE.le 4 ||
     e0.isAppOfArity ``GT.gt 4 || e0.isAppOfArity ``GE.ge 4 then
    return .rfl
  if let some w := twoPowExp? e0 then
    if w > 8 then return .rfl
  if e0.isAppOfArity ``HSub.hSub 6 && (e0.getArg! 0).isConstOf ``Nat then
    if (twoPowExp? (e0.getArg! 4)).any (· > 8) then return .rfl
  if !e0.isRawNatLit && (← inferType e0).isConstOf ``Nat then
    if let some v := evalNormIdxNat? e0 then
      if v ≤ 65536 then
        let vE ← Sym.share (mkNatLit v)
        if Sym.isSameExpr e vE then return .rfl
        let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) vE
        return .step vE pf (done := true)
    return .rfl
  Sym.Simp.evalGround {} e0

private def normIdxGrindConfig (base : Lean.Grind.Config := {}) : Lean.Grind.Config :=
  { base with
    ematch := 0
    branches := 8
    splits := 4
    splitIte := true
    splitMatch := false
    splitIndPred := false
    splitImp := false
    ext := false
    funext := false
    mbtc := false }

private def runChildBoundedGrind? (goal1 : Meta.Grind.Goal) (prop : Expr)
    (methods : Meta.Grind.MethodsRef) (ctx : Meta.Grind.Context) (st : Meta.Grind.State) :
    Sym.SymM (Option Expr) := do
  let prop ← Sym.instantiateMVarsS prop
  if prop.hasExprMVar then return none
  let ctx' : Meta.Grind.Context := { ctx with config := normIdxGrindConfig ctx.config }
  let savedIssues ← Sym.getIssues
  try
    let res ← (do
      let decl ← goal1.mvarId.getDecl
      let mvar ← mkFreshExprMVarAt decl.lctx decl.localInstances prop .syntheticOpaque
      let some mContra ← mvar.mvarId!.byContra? | return none
      let (fvar, mContra) ← mContra.intro1
      let g2 := { goal1 with mvarId := mContra }
      let g2 ← Meta.Grind.GoalM.run' g2 do
        let d ← fvar.getDecl
        let r ← Meta.Grind.preprocess d.type
        let pf ← r.getProof
        Meta.Grind.add r.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) d.type r.expr pf d.toExpr)
      if (← Meta.Grind.solve g2).isSome then
        return none
      let pf ← instantiateMVars mvar
      if pf.hasSyntheticSorry || pf.hasExprMVar then return none
      return some pf : Meta.Grind.GrindM (Option Expr)) methods ctx' |>.run' st
    return res
  catch _ =>
    return none
  finally
    modifyThe Sym.State fun s => { s with issues := savedIssues }

private abbrev ChildTier2Cache :=
  Option (MVarId × Meta.Grind.Goal × Meta.Grind.State × Std.HashMap Expr (Option Expr))

private def mkChildTier2Factory :
    Meta.Grind.GrindM (MVarId → Expr → Sym.SymM (Option Expr)) := do
  let methods ← Meta.Grind.getMethodsRef
  let ctx ← readThe Meta.Grind.Context
  let st0 ← get
  let cacheRef ← IO.mkRef (none : ChildTier2Cache)
  let buildFor (cur : MVarId) : Sym.SymM (Meta.Grind.Goal × Meta.Grind.State) := do
    let decl ← cur.getDecl
    (do
      let pm ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False)
      let g0 ← Meta.Grind.mkGoal pm.mvarId!
      let g1 ← Meta.Grind.GoalM.run' g0 <|
        withLCtx decl.lctx decl.localInstances (FC.internaliseDecls decl.lctx {})
      return (g1, ← get) : Meta.Grind.GrindM _) methods ctx |>.run' st0
  return fun cur prop => do
    let (goal1, st, memo) ← match ← cacheRef.get with
      | some (mid, g1, s1, m) =>
        if mid == cur then pure (g1, s1, m)
        else
          let (g1', s1') ← buildFor cur
          cacheRef.set (some (cur, g1', s1', {}))
          pure (g1', s1', {})
      | none =>
        let (g1', s1') ← buildFor cur
        cacheRef.set (some (cur, g1', s1', {}))
        pure (g1', s1', {})
    if let some cached := memo[prop]? then return cached
    let res ← runChildBoundedGrind? goal1 prop methods ctx st
    cacheRef.set (some (cur, goal1, st, memo.insert prop res))
    return res

private initialize normIdxThmsRef : IO.Ref (Option Sym.Simp.Theorems) ← IO.mkRef none

private def normIdxThmNames : Array Name := #[
  ``normIdx_bv64_mul4_toNat, ``normIdx_bv64_mul8_toNat,
  ``BitVec.toNat_add, ``BitVec.toNat_sub, ``BitVec.toNat_mul,
  ``BitVec.toNat_udiv, ``BitVec.toNat_umod, ``BitVec.toNat_and, ``BitVec.toNat_not,
  ``BitVec.toNat_setWidth, ``BitVec.toNat_ofNat, ``BitVec.truncate_eq_setWidth,
  ``normIdx_toNat_zeroExtend,
  ``normIdx_toNat_shiftLeft_nat, ``normIdx_toNat_shiftLeft_bv,
  ``normIdx_toNat_ushiftRight_nat, ``normIdx_toNat_ushiftRight_bv,
  ``normIdx_toNat_OfNat,
  ``normIdx_bv32_setWidth64_toNat,
  ``normIdx_bv32_shr1_nat_toNat, ``normIdx_bv32_shr1_toNat,
  ``normIdx_bv32_and_7fffffff_toNat,
  ``normIdx_ofNat32_toNat_mod_32, ``normIdx_ofNat64_toNat_mod_64,
  ``normIdx_ofNat32_toNat_mod_64, ``normIdx_ofNat16_toNat_mod_16,
  ``normIdx_ofNat8_toNat_mod_8,
  ``Nat.add_zero, ``Nat.zero_add, ``Nat.mul_one, ``Nat.one_mul,
  ``Nat.mul_zero, ``Nat.zero_mul, ``Nat.sub_zero, ``Nat.div_one,
  ``Nat.shiftLeft_eq, ``Nat.shiftRight_eq_div_pow,
  ``normIdx_mod_add_mod, ``normIdx_add_mod_mod,
  ``normIdx_mod_mul_mod, ``normIdx_mul_mod_mod, ``normIdx_mod_mod,
  ``normIdx_mod_2pow32_mod_32, ``normIdx_mod_2pow64_mod_64,
  ``normIdx_mod_2pow32_mod_64, ``normIdx_mod_2pow16_mod_16,
  ``normIdx_mod_2pow8_mod_8, ``normIdx_mod_256_mod_8,
  ``normIdx_mod_2pow16_mod_2pow32, ``normIdx_mod_256_mod_2pow32,
  ``normIdx_mod_2pow16_mod_32, ``normIdx_mod_256_mod_32,
  ``normIdx_nat_not_le, ``normIdx_nat_not_lt,
  ``normIdx_not_not_lt, ``normIdx_not_not_le,
  ``normIdx_bv_lt, ``normIdx_bv_le
]

private def getNormIdxThms : MetaM Sym.Simp.Theorems := do
  if let some thms ← normIdxThmsRef.get then return thms
  let mut thms : Sym.Simp.Theorems := {}
  for d in normIdxThmNames do
    thms := thms.insert (← Sym.Simp.mkTheoremFromDecl d)
  normIdxThmsRef.set (some thms)
  return thms

private def normIdxDivAndMask : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  let div? :=
    if e0.isAppOfArity ``HDiv.hDiv 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.div 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  if let some (num, den) := div? then
    if let some cv := evalNormIdxNat? den then
      if cv > 0 then
        let mul? :=
          let n0 := num.consumeMData
          if n0.isAppOfArity ``HMul.hMul 6 && (n0.getArg! 0).isConstOf ``Nat then
            some (n0.getArg! 4, n0.getArg! 5)
          else if n0.isAppOfArity ``Nat.mul 2 then
            some (n0.getArg! 0, n0.getArg! 1)
          else none
        if let some (a, b) := mul? then
          if evalNormIdxNat? a == some cv then
            let hPos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, den])
            let pf ← mkExpectedTypeHint
              (mkApp3 (mkConst ``normIdx_mul_div_cancel_left) den b hPos) (← mkEq e b)
            return .step b pf
          if evalNormIdxNat? b == some cv then
            let hPos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, den])
            let pf ← mkExpectedTypeHint
              (mkApp3 (mkConst ``normIdx_mul_div_cancel_right) den a hPos) (← mkEq e a)
            return .step a pf
  let and? :=
    if e0.isAppOfArity ``HAnd.hAnd 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.land 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  if let some (a, m) := and? then
    if let some mv := evalNormIdxNat? m then
      if mv > 0 && (mv &&& (mv + 1)) == 0 then
        let k := Nat.log2 (mv + 1)
        let kE := mkNatLit k
        let powE ← mkAppM ``HPow.hPow #[mkNatLit 2, kE]
        let e' ← mkAppM ``HMod.hMod #[a, powE]
        let pf ← mkExpectedTypeHint
          (mkApp2 (mkConst ``Nat.and_two_pow_sub_one_eq_mod) a kE) (← mkEq e e')
        return .step e' pf
  return .rfl

private partial def collectModWrapTerms (m : Expr) (e : Expr)
    (pos neg : Array Expr) (wraps : Nat) : Array Expr × Array Expr × Nat :=
  let e0 := e.consumeMData
  let addPair? :=
    if e0.isAppOfArity ``HAdd.hAdd 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.add 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  if let some (a, b) := addPair? then
    let (p1, n1, w1) := collectModWrapTerms m a pos neg wraps
    collectModWrapTerms m b p1 n1 w1
  else
    let subPair? :=
      if e0.isAppOfArity ``HSub.hSub 6 && (e0.getArg! 0).isConstOf ``Nat then
        some (e0.getArg! 4, e0.getArg! 5)
      else if e0.isAppOfArity ``Nat.sub 2 then
        some (e0.getArg! 0, e0.getArg! 1)
      else none
    if let some (lhs, rhs) := subPair? then
      let sameMod := lhs == m ||
        ((twoPowExp? m).isSome && twoPowExp? lhs == twoPowExp? m) ||
        ((evalNormIdxNat? m).isSome && evalNormIdxNat? lhs == evalNormIdxNat? m)
      if sameMod then (pos, neg.push rhs, wraps + 1)
      else (pos.push e, neg, wraps)
    else (pos.push e, neg, wraps)

private def mkNatSumExpr (xs : Array Expr) : MetaM Expr := do
  let some x0 := xs[0]? | return mkNatLit 0
  xs.extract 1 xs.size |>.foldlM (fun acc x => mkAppM ``HAdd.hAdd #[acc, x]) x0

private def normIdxWrapElim (tier2 : Expr → Sym.SymM (Option Expr)) : Sym.Simp.Simproc :=
    fun e => do
  let e0 := e.consumeMData
  let mod? :=
    if e0.isAppOfArity ``HMod.hMod 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.mod 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  let some (t, m) := mod? | return .rfl
  if (twoPowExp? m).isSome || (evalNormIdxNat? m).any (· > 0) then
    let prop ← mkAppM ``LT.lt #[t, m]
    if let some hLt ← tier2 prop then
      let pf ← mkExpectedTypeHint (mkApp3 (mkConst ``normIdx_wrap_elim) t m hLt) (← mkEq e t)
      return .step t pf
    let (pos, neg, wraps) := collectModWrapTerms m t #[] #[] 0
    if wraps ≥ 1 && !pos.isEmpty && !neg.isEmpty then
      let posE ← mkNatSumExpr pos
      let negE ← mkNatSumExpr neg
      let r ← Sym.shareCommon (← mkAppM ``HSub.hSub #[posE, negE])
      let ltProp ← mkAppM ``LT.lt #[r, m]
      if let some hLt ← tier2 ltProp then
        let kRaw := mkRawNatLit wraps
        let kE := mkApp3 (mkConst ``OfNat.ofNat [Level.zero])
          (mkConst ``Nat) kRaw (mkApp (mkConst ``instOfNatNat) kRaw)
        let eqRhs ← mkAppM ``HAdd.hAdd #[r, ← mkAppM ``HMul.hMul #[m, kE]]
        let eqProp ← mkEq t eqRhs
        if let some hEq ← tier2 eqProp then
          let pf ← mkExpectedTypeHint
            (mkApp6 (mkConst ``normIdx_multi_wrap_elim) t r kE m hEq hLt) (← mkEq e r)
          return .step r pf
  return .rfl

private def collapseNestedOfNatStep : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty := e.getArg! 0
    let val := e.getArg! 1
    let inst := e.getArg! 2
    if ty.isConstOf ``Nat && val.isAppOfArity ``OfNat.ofNat 3 &&
       inst.isAppOfArity ``instOfNatNat 1 then
      return .step val
  return .rfl

private def runNormIdxSym (ty : Expr) (methods : Sym.Simp.Methods) :
    Sym.SymM (Expr × Option Expr) := do
  let run1 (e : Expr) : Sym.SymM (Expr × Option Expr) := do
    let e0 ← instantiateMVars e
    let ePre ← Sym.preprocessExpr e0
    match ← Sym.simp ePre methods with
    | .rfl _ _ => return (e0, none)
    | .step e' h _ _ => return (e', some h)
  let mut cur := ty
  let mut pfAcc? : Option Expr := none
  for _ in [:3] do
    let (next, pf?) ← run1 cur
    let some h := pf? | break
    pfAcc? ← match pfAcc? with
      | none => pure (some h)
      | some acc => pure (some (← mkEqTrans acc h))
    cur := next
  return (cur, pfAcc?)

/-- Normalise C0 terms in new local declarations (including `Val (.bits n)` → `BitVec n`) and, for
non-`wp` goals, in the target (where call-spec instantiations leave `Arg.val` terms).
When `framecalc.normIdx = true`, also splits new `Exists`/`And` declarations and normalizes
new non-spatial pure `Prop` hypotheses containing `BitVec.toNat` with bitvector/scaling ops. -/
private def normNewGoal (m : MVarId) (parent : LocalContext) :
    Meta.Grind.GrindM MVarId := m.withContext do
  let mut m := m
  for d in (← m.getDecl).lctx do
    if d.isImplementationDetail || parent.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    let ty' ← normC0Term ty (valToBitVec := true)
    if ty' != ty then
      m ← m.replaceLocalDeclDefEq d.fvarId ty'
  if (← wpHead? m).isNone then
    let target ← instantiateMVars (← m.getType)
    let target' ← normC0Term target
    if target' != target then
      m ← m.replaceTargetDefEq target'
  unless FC.framecalc.normIdx.get (← getOptions) do
    return m
  for d in (← m.getDecl).lctx do
    if d.isImplementationDetail || parent.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    let ty' ← Sym.dsimp (← Sym.shareCommonWithoutChecks ty)
      (methods := { post := collapseNestedOfNatStep })
    if ty' != ty then
      m ← m.replaceLocalDeclDefEq d.fvarId ty'
  let mut cur ← splitNew m parent
  let mut candIds : Array FVarId := #[]
  for d in (← cur.getDecl).lctx do
    if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
    let ty ← instantiateMVars d.type
    if !(← cur.withContext (isProp ty)) then continue
    if ← cur.withContext (FC.isSpatialHyp ty) then continue
    if needsBvIdxNorm ty then
      candIds := candIds.push d.fvarId
  if candIds.isEmpty then
    return cur
  let thms ← getNormIdxThms
  let tier2For ← mkChildTier2Factory
  for i in [:candIds.size] do
    let fid := candIds[i]!
    let (cur', subst) ← cur.withContext do
      let some decl := (← getLCtx).find? fid | return (cur, ({} : FVarSubst))
      let ty ← instantiateMVars decl.type
      let methods : Sym.Simp.Methods := {
        pre := Sym.Simp.simpControl >> Sym.Simp.simpArrowTelescope
        post := normIdxEvalGround <|> thms.rewrite <|> normIdxDivAndMask <|>
          normIdxWrapElim (tier2For cur)
      }
      let (ty', pf?) ← runNormIdxSym ty methods
      let some hEq := pf? | return (cur, ({} : FVarSubst))
      let res ← cur.replaceLocalDecl fid ty' hEq
      return (res.mvarId, res.subst)
    if cur' != cur then
      for j in [i + 1 : candIds.size] do
        if let .fvar newId := subst.get candIds[j]! then
          candIds := candIds.set! j newId
    cur := cur'
  return cur

/-- A goal produced by a `TacticM` step from the Grind goal `g` (whose context is `parent`): its new
hypotheses are split (`splitNew`), and it keeps `g`'s E-graph, internalising only the declarations
it added. A goal whose context dropped some of `parent`'s declarations gets a fresh E-graph. -/
def childGoal (g : Meta.Grind.Goal) (parent : LocalContext) (m : MVarId) :
    GrindTacticM Meta.Grind.Goal := do
  let normIdx := FC.framecalc.normIdx.get (← getOptions)
  let m ← Elab.Tactic.Grind.liftGrindM (normNewGoal m parent)
  let m ← if normIdx then pure m else splitNew m parent
  let d ← m.getDecl
  let extends_ := parent.foldl (fun ok x => ok && d.lctx.contains x.fvarId) true
  Elab.Tactic.Grind.liftGrindM do
    let (g0, known) ← if extends_ then pure ({ g with mvarId := m }, parent)
      else pure (← Meta.Grind.mkGoal m, {})
    Meta.Grind.GoalM.run' g0 <| withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx known)

/-- A jump to a loop head or join point whose hypothesis is in context (`hJ : ∀ xs m, Inv xs m → J
xs m` from `wp_loop_inv`, or the back-edge `ih`): apply it only when the choice is forced —
exactly one local hypothesis has the goal's head predicate as its conclusion, and applying it
leaves only proof obligations — with the tuple `match`es reduced via `Sym.dsimp`. -/
private partial def splitJoinSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    splitJoinSepAtoms e.appArg! (splitJoinSepAtoms e.appFn!.appArg! acc)
  else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc
  else acc.push e

private partial def etaExpandStructMVar? (m : MVarId) (fuel : Nat := 3) : MetaM Bool := do
  if fuel == 0 || (← m.isAssigned) then return false
  let ty ← whnf (← instantiateMVars (← m.getType))
  let .const structName lvls := ty.getAppFn | return false
  let env ← getEnv
  unless isStructure env structName && !isClass env structName do return false
  let ctor := getStructureCtor env structName
  let ctorVal ← getConstInfoCtor ctor.name
  if ctorVal.numFields == 0 || ctorVal.numFields > 16 then return false
  let params := ty.getAppArgs.take ctorVal.numParams
  let ctorFn := mkAppN (mkConst ctor.name lvls) params
  let mut curTy ← inferType ctorFn
  let mut fieldArgs : Array Expr := #[]
  let mut newMVars : Array MVarId := #[]
  for _ in [:ctorVal.numFields] do
    curTy ← whnf curTy
    let .forallE n d b _ := curTy | return false
    let fv ← mkFreshExprMVar d .natural n
    fieldArgs := fieldArgs.push fv
    newMVars := newMVars.push fv.mvarId!
    curTy := b.instantiate1 fv
  let val := mkAppN ctorFn fieldArgs
  if ← isDefEq (mkMVar m) val then
    for fm in newMVars do
      discard <| etaExpandStructMVar? fm (fuel - 1)
    return true
  return false

private def collectUnassignedNonPropMVars (gs : List MVarId) : MetaM (Array MVarId) := do
  let mut seen : Std.HashSet MVarId := {}
  let mut out : Array MVarId := #[]
  let addMV (mv : MVarId) (seen : Std.HashSet MVarId) (out : Array MVarId) :
      MetaM (Std.HashSet MVarId × Array MVarId) := do
    if seen.contains mv || (← mv.isAssigned) then return (seen, out)
    let mTy ← instantiateMVars (← mv.getType)
    if ← isProp mTy then return (seen, out)
    return (seen.insert mv, out.push mv)
  for g in gs do
    if ← g.isAssigned then continue
    let (s, o) ← addMV g seen out
    seen := s; out := o
    let ty ← instantiateMVars (← g.getType)
    let (_, st) ← (Meta.collectMVars ty).run {}
    for mv in st.result do
      let (s', o') ← addMV mv seen out
      seen := s'; out := o'
  return out

private def unfoldPredHeadOnce? (p : Expr) : MetaM (Option Expr) := do
  let p := p.cleanupAnnotations.headBeta
  let some fnName := p.getAppFn.constName? | return none
  if fnName == ``Std.ExtHashMap.sep || fnName == ``Std.ExtHashMap.emp || fnName == ``Eq ||
      fnName == `LeanQbe.T.bytes || fnName == `LeanQbe.T.region ||
      fnName == `LeanQbe.T.cell || fnName == `LeanQbe.T.cell64 ||
      fnName == `LeanQbe.T.array || fnName == `LeanQbe.T.array64 ||
      (← protectedSpatialHeadHookRef.get) fnName then
    return none
  let some unf ← withDefault (unfoldDefinition? p) | return none
  let unf := unf.cleanupAnnotations.headBeta
  match unf with
  | .lam _ _ (.app f (.bvar 0)) _ =>
    return some (if !f.hasLooseBVar 0 then f else unf)
  | _ => return some unf

private def tryDefEqDefault (a b : Expr) : MetaM Bool := do
  let s ← saveState
  if ← withDefault (isDefEq a b) then
    return true
  restoreState s
  return false

private partial def collectJoinAndConjuncts (e : Expr) (acc : Array Expr := #[]) :
    Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    collectJoinAndConjuncts e.appArg! (collectJoinAndConjuncts e.appFn!.appArg! acc)
  else
    acc.push e

private partial def isMVarOrStructProj (e : Expr) : Bool :=
  let e := e.consumeMData.headBeta
  if e.isMVar then true
  else if e.isProj then isMVarOrStructProj e.projExpr!
  else if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    isMVarOrStructProj (e.getArg! 2)
  else false

private def collectContextMVars (m : MVarId) : MetaM (Std.HashSet MVarId) := m.withContext do
  let mut seen : Std.HashSet MVarId := {}
  let (_, stTgt) ← (Meta.collectMVars (← instantiateMVars (← m.getType))).run {}
  for mv in stTgt.result do
    seen := seen.insert mv
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let (_, stD) ← (Meta.collectMVars (← instantiateMVars d.type)).run {}
    for mv in stD.result do
      seen := seen.insert mv
  return seen

private def resolveJoinSubgoals (m : MVarId) (preMVars : Std.HashSet MVarId)
    (gs0 : List MVarId) (unifyGhost : Bool) : MetaM (List MVarId) := m.withContext do
  let mut gs ← gs0.filterM fun g => return !(← g.isAssigned)
  if !unifyGhost then
    unless ← gs.allM (fun g => g.withContext do isProp (← instantiateMVars (← g.getType))) do
      throwError "applyJoinHyp?: unresolved non-proof argument"
    let remMVs ← collectUnassignedNonPropMVars gs
    for mv in remMVs do
      unless preMVars.contains mv do
        throwError "applyJoinHyp?: unresolved non-proof argument"
    return gs
  let freshMVs ← collectUnassignedNonPropMVars gs
  -- Collect spatial hyps in caller context once.
  let mut spatialHyps : Array (LocalDecl × Expr × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isAuxDecl then continue
    let dTy ← instantiateMVars d.type
    if let some (dPred, dMem) ← FC.spatialView? dTy then
      spatialHyps := spatialHyps.push (d, dPred, dMem)
  let runUnifyPass (gsCur : List MVarId) : MetaM (List MVarId) := do
    for _ in [:4] do
      let mut changed := false
      for g in gsCur do
        if ← g.isAssigned then continue
        let gTy ← instantiateMVars (← g.getType)
        if let some (_, lhs, rhs) := gTy.eq? then
          if (isMVarOrStructProj lhs && !rhs.hasExprMVar) ||
              (isMVarOrStructProj rhs && !lhs.hasExprMVar) then
            if ← tryDefEqDefault lhs rhs then
              let lhs' ← instantiateMVars lhs
              if !lhs'.hasExprMVar then
                g.assign (← mkEqRefl lhs')
                changed := true
                continue
        if let some (gPred, gMem) ← FC.spatialView? gTy then
          if gTy.hasExprMVar then
            let mut matched := false
            for (d, dPred, dMem) in spatialHyps do
              if !(gMem == dMem || (← withNewMCtxDepth (isDefEq gMem dMem))) then continue
              if ← tryDefEqDefault gPred dPred then
                let dTyInst ← instantiateMVars d.type
                let gTyInst ← instantiateMVars gTy
                if ← tryDefEqDefault gTyInst dTyInst then
                  g.assign d.toExpr
                changed := true
                matched := true
                break
            if matched then continue
            let gUnf? ← unfoldPredHeadOnce? gPred
            for (_d, dPred, dMem) in spatialHyps do
              if !(gMem == dMem || (← withNewMCtxDepth (isDefEq gMem dMem))) then continue
              let dUnf? ← unfoldPredHeadOnce? dPred
              let dAtoms := splitJoinSepAtoms (dUnf?.getD dPred)
              let mut hit := false
              for a in dAtoms do
                if ← tryDefEqDefault gPred a then
                  hit := true; break
                if let some gUnf := gUnf? then
                  let gAtoms := splitJoinSepAtoms gUnf
                  if gAtoms.size == 1 then
                    if ← tryDefEqDefault gAtoms[0]! a then
                      hit := true; break
              if !hit then
                if let (some gUnf, some dUnf) := (gUnf?, dUnf?) then
                  if ← tryDefEqDefault gUnf dUnf then
                    hit := true
              if hit then
                changed := true
                break
            if changed then continue
        if gTy.hasExprMVar && (← isProp gTy) then
          let mut matchD : Option LocalDecl := none
          let mut multi := false
          for d in (← getLCtx) do
            if d.isImplementationDetail || d.isAuxDecl then continue
            let dTy ← instantiateMVars d.type
            if dTy.hasExprMVar then continue
            let saved ← saveState
            if ← withDefault (isDefEq gTy dTy) then
              restoreState saved
              if matchD.isSome then multi := true; break
              matchD := some d
            else
              restoreState saved
          if !multi then
            if let some d := matchD then
              if ← tryDefEqDefault gTy (← instantiateMVars d.type) then
                g.assign d.toExpr
                changed := true
                continue
        if gTy.consumeMData.isAppOfArity ``And 2 && gTy.hasExprMVar then
          for c0 in collectJoinAndConjuncts gTy do
            let c ← instantiateMVars c0
            if let some (_, lhs, rhs) := c.eq? then
              if (isMVarOrStructProj lhs && !rhs.hasExprMVar) ||
                  (isMVarOrStructProj rhs && !lhs.hasExprMVar) then
                if ← tryDefEqDefault lhs rhs then
                  changed := true
            else if let some (cPred, cMem) ← FC.spatialView? c then
              if c.hasExprMVar then
                let mut matched := false
                for (_d, dPred, dMem) in spatialHyps do
                  if !(cMem == dMem || (← withNewMCtxDepth (isDefEq cMem dMem))) then continue
                  if ← tryDefEqDefault cPred dPred then
                    changed := true; matched := true; break
                unless matched do
                  let cUnf? ← unfoldPredHeadOnce? cPred
                  for (_d, dPred, dMem) in spatialHyps do
                    if !(cMem == dMem || (← withNewMCtxDepth (isDefEq cMem dMem))) then continue
                    let dUnf? ← unfoldPredHeadOnce? dPred
                    let dAtoms := splitJoinSepAtoms (dUnf?.getD dPred)
                    let mut hit := false
                    for a in dAtoms do
                      if ← tryDefEqDefault cPred a then
                        hit := true; break
                      if let some cUnf := cUnf? then
                        let cAtoms := splitJoinSepAtoms cUnf
                        if cAtoms.size == 1 then
                          if ← tryDefEqDefault cAtoms[0]! a then
                            hit := true; break
                    if hit then
                      changed := true; break
      unless changed do break
    gsCur.filterM fun g => return !(← g.isAssigned)
  -- Pass 0: whole-term unification before structure eta-expansion.
  gs ← runUnifyPass gs
  -- Pass 1: eta-expand remaining unassigned structure/Prod ghost mvars and unify again.
  let mut expanded := false
  for mv in freshMVs do
    unless ← mv.isAssigned do
      if ← etaExpandStructMVar? mv then
        expanded := true
  if expanded then
    gs ← runUnifyPass gs
  unless ← gs.allM (fun g => g.withContext do isProp (← instantiateMVars (← g.getType))) do
    throwError "applyJoinHyp?: unresolved non-proof argument"
  let remMVs ← collectUnassignedNonPropMVars gs
  for mv in remMVs do
    unless preMVars.contains mv do
      throwError "applyJoinHyp?: unresolved non-proof argument"
  return gs

/-- Apply a join/loop hypothesis (or explicit `proof?`) to a continuation-jump goal `m`,
unifying ghost-state binders (`Prod`/structures + spatial hypotheses) and normalizing subgoals. -/
def applyJoinHypWith? (m : MVarId) (proof? : Option Expr := none) (unifyGhost : Bool := true) :
    Sym.SymM (Option (List MVarId)) := m.withContext do
  let some gs ← withDefault do
    let pf? ← match proof? with
      | some p => pure (some p)
      | none =>
        let ty ← instantiateMVars (← m.getType)
        let ty := if unifyGhost then FC.Head.reduceSmall ty else ty
        let .fvar j := ty.getAppFn | pure none
        let skipPost ← if unifyGhost then
            let jTy := (← instantiateMVars (← inferType (.fvar j))).consumeMData
            pure (jTy.isAppOf ``LeanQbe.T.Post)
          else pure false
        if skipPost then pure none
        else
          let mut cands : Array LocalDecl := #[]
          for d in (← getLCtx) do
            if d.isImplementationDetail then continue
            let concl ← forallTelescopeReducing d.type fun _ c => pure c
            if concl.getAppFn == .fvar j then
              cands := cands.push d
          match cands with
          | #[d] => pure (some d.toExpr)
          | _ => pure none
    let some pf := pf? | return (none : Option (List MVarId))
    if !unifyGhost then
      (observing? (do
        let gs ← m.apply pf
        let gs ← gs.filterM fun g => return !(← g.isAssigned)
        unless ← gs.allM (fun g => g.withContext do isProp (← instantiateMVars (← g.getType))) do
          throwError "applyJoinHyp?: unresolved non-proof argument"
        pure gs) : MetaM _)
    else
      let preMVars ← collectContextMVars m
      let applyWithMetaFallback : MetaM (List MVarId) := do
        let s ← saveState
        try
          return ← m.apply pf
        catch _ =>
          restoreState s
          let pfTy ← instantiateMVars (← inferType pf)
          let (mvars, _, concl) ← forallMetaTelescopeReducing pfTy
          for mv in mvars do
            unless ← mv.mvarId!.isAssigned do
              let mTy ← instantiateMVars (← mv.mvarId!.getType)
              unless ← isProp mTy do
                discard <| etaExpandStructMVar? mv.mvarId!
          let mTy ← instantiateMVars (← m.getType)
          unless ← withDefault (isDefEq concl mTy) do
            throwError "applyJoinHyp?: conclusion mismatch"
          m.assign (mkAppN pf mvars)
          let mut out : List MVarId := []
          for mv in mvars do
            unless ← mv.mvarId!.isAssigned do
              out := out ++ [mv.mvarId!]
          return out
      (observing? (do
        let gs ← applyWithMetaFallback
        resolveJoinSubgoals m preMVars gs true) : MetaM _)
    | return none
  let dsimpMethods : Sym.DSimp.Methods := {
    pre := Sym.DSimp.zeta >> Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.zeta >>
      Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch
  }
  let gs' ← gs.mapM fun g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    let tShared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs t)
    let t' ← Sym.dsimp tShared (methods := dsimpMethods)
    if t' != t then g.replaceTargetDefEq t' else pure g
  return some gs'

def applyJoinHyp? (m : MVarId) : Sym.SymM (Option (List MVarId)) :=
  applyJoinHypWith? m none false

/-- Internalise the new declarations of `gs` into `g`'s E-graph. -/
def childGoals (g : Meta.Grind.Goal) (parent : LocalContext) (gs : List MVarId) :
    GrindTacticM (List Meta.Grind.Goal) :=
  withTraceNode `fstep (fun _ => return m!"child goals: {gs.length}") do
    gs.mapM (childGoal g parent)

/-- Outcome of trying one hybrid step on a Grind goal. -/
inductive StepResult where
  | stepped (goals : List Meta.Grind.Goal)
  | notSteppable
  | stuck (report : MessageData)

private def runMemStep (g : Meta.Grind.Goal) (k : FC.GrindContextM Expr) :
    GrindTacticM StepResult := do
  let b : Elab.Tactic.Grind.SavedState ← saveState
  try
    return .stepped (← FC.runSessionOn g {} k)
  catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    restoreState b
    return .stuck e.toMessageData

/-- One hybrid step on a Grind goal (`sym =>` mode). Memory steps run a framecalc session on the
goal's E-graph, returning `.stuck` when framing fails; anything else is one `c0_hstep`, whose new
declarations (`J`, `hJ`, branch facts, lets) are added to the goal's E-graph. Nothing is ever
re-internalised, and the ambient `Sym` state (hash-consing table, caches) spans the whole run.
When `unrollGroup := false`, stepping stops before `Expr.group` (matching `c0_hsteps_nogrp`). -/
def fstepGoal (g : Meta.Grind.Goal) (using? : Option Expr := none) (unrollGroup : Bool := true) :
    GrindTacticM StepResult := do
  if let some (args, e) ← g.mvarId.withContext (wpHead? g.mvarId) then
    if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      let ea := e.getAppArgs
      return ← runMemStep g (stepLoad args ea[3]! ea[4]! ea[5]! using?)
    if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      let ea := e.getAppArgs
      return ← runMemStep g (stepStore args ea[3]! ea[4]! ea[5]! ea[6]! using?)
    if !unrollGroup && e.isAppOf ``LeanQbe.T.Expr.group then
      return .notSteppable
  if let some u := using? then
    throwError "fstep: `using {u}` applies to loads and stores; the next step is not one"
  let parent := (← g.mvarId.getDecl).lctx
  -- a jump to a loop head / join point with its hypothesis in context
  let joined? ← withTraceNode `fstep (fun _ => return m!"join hypothesis") do
    Elab.Tactic.Grind.liftGrindM (applyJoinHyp? g.mvarId)
  if let some gs := joined? then return .stepped (← childGoals g parent gs)
  let gs? ← withTraceNode `fstep (fun _ => return m!"c0_hstep") do
    try
      some <$> Tactic.run g.mvarId (Tactic.withoutRecover do
        unless ← FC.HeadCore.headStepOnce { unrollGroup } do
          throwError "c0_hstep: no step applies")
    catch e =>
      trace[framecalc.match] "fstep: c0_hstep failed: {e.toMessageData}"
      pure none
  let some gs := gs? | return .notSteppable
  if gs == [g.mvarId] then return .notSteppable
  return .stepped (← childGoals g parent gs)

/-- `ftactic => tac`: run an ordinary tactic on the main goal and keep the goals it leaves, each
with the parent's E-graph plus its new declarations (unlike `tactic =>`, which must close the
goal). The interface for steps the stepper does not take itself, e.g. a loop rule with a user
invariant: `ftactic => refine wp_loop_inv Inv μ ?_ ?_`. -/
syntax (name := ftacticTac) "ftactic" " => " tacticSeq : grind

@[grind_tactic ftacticTac] def evalFtactic : GrindTactic := fun stx => do
  let `(grind| ftactic => $seq:tacticSeq) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← Tactic.run g.mvarId (Tactic.evalTactic seq)
  Elab.Tactic.Grind.replaceMainGoal (← gs.mapM (childGoal g parent))

syntax (name := fstepTac) "fstep" (" using " term)? : grind
syntax (name := fstepsTac) "fsteps" : grind
syntax (name := fstepsNogrpTac) "fsteps_nogrp" : grind

@[grind_tactic fstepTac] def evalFstep : GrindTactic := fun stx => do
  let `(grind| fstep $[using $u]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let using? ← g.mvarId.withContext do u.mapM (fun t => FC.elabUsing t)
  match ← g.mvarId.withContext (fstepGoal g using?) with
  | .stepped gs => Elab.Tactic.Grind.replaceMainGoal gs
  | .notSteppable => throwError "fstep: nothing to step"
  | .stuck report => throwError report

private def foldPkChains (g : Meta.Grind.Goal) (entryFVars : Std.HashSet FVarId) :
    GrindTacticM (Option Meta.Grind.Goal) := do
  let (mNew?, lctxChanged) ← Elab.Tactic.Grind.liftGrindM <|
    FC.foldPkOnGoal g.mvarId .wildcard (egoal? := some g) (entryFVars? := some entryFVars)
  match mNew? with
  | none => return none
  | some mNew =>
    if mNew == g.mvarId then
      return some g
    else if lctxChanged then
      let g' ← Elab.Tactic.Grind.liftGrindM do
        let g0 ← Meta.Grind.mkGoal mNew
        let d ← mNew.getDecl
        Meta.Grind.GoalM.run' g0 <|
          withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx {})
      return some g'
    else
      return some { g with mvarId := mNew }

private def runFsteps (unrollGroup : Bool) : GrindTacticM Unit := do
  let mut fuel := 10000
  let mut todo ← Elab.Tactic.Grind.getGoals
  let mut done : List Meta.Grind.Goal := []
  let doFoldPk := FC.framecalc.foldPk.get (← getOptions)
  let entryFVars ← if doFoldPk then
    todo.foldlM (init := ({} : Std.HashSet FVarId)) fun acc g => do
      let d ← g.mvarId.getDecl
      return d.lctx.foldl (init := acc) fun s ld => s.insert ld.fvarId
  else
    pure {}
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g := todo.head!
    todo := todo.tail!
    if ← g.mvarId.isAssigned then continue
    let kind ← g.mvarId.withContext do
      match ← wpHead? g.mvarId with
      | some (_, e) => addMessageContext m!"{e.getAppFn}"
      | none => addMessageContext m!"{(← instantiateMVars (← g.mvarId.getType)).getAppFn}"
    -- one trace node per step; the session's framecalc and solver traces nest under it
    let mark : Except Exception StepResult → MessageData
      | .ok (.stepped gs) => m!"{kind} ⟶ {gs.length} goal(s)"
      | .ok .notSteppable => m!"{kind}: not steppable"
      | .ok (.stuck _) => m!"{kind}: stuck"
      | .error _ => m!"{kind}: failed"
    let budget := fstep.stepBudget.get (← getOptions)
    let h0 ← IO.getNumHeartbeats
    let r ← withTraceNode `fstep (fun r => return mark r) do
      let r ← g.mvarId.withContext (fstepGoal g (unrollGroup := unrollGroup))
      let used := ((← IO.getNumHeartbeats) - h0) / 1000
      if budget > 0 && used > budget then
        throwError "fsteps: a step on{indentD kind}\nused {used}k heartbeats, over \
          fstep.stepBudget = {budget}k"
      match r with
      | .stepped gs =>
        for g' in gs do trace[fstep] "{MessageData.ofGoal g'.mvarId}"
      | .stuck report =>
        trace[fstep] "{report}"
      | .notSteppable => pure ()
      return r
    match r with
    | .stepped gs => todo := gs ++ todo
    | .notSteppable =>
      if doFoldPk then
        if let some g' ← foldPkChains g entryFVars then
          done := done ++ [g']
      else
        done := done ++ [g]
    | .stuck _ => done := done ++ [g]
  Elab.Tactic.Grind.setGoals (done ++ todo)

/-- `fstep` on all goals to a fixpoint: what is left is the goals it cannot step (postconditions
or stuck memory steps). -/
@[grind_tactic fstepsTac] def evalFsteps : GrindTactic := fun _ =>
  runFsteps (unrollGroup := true)

/-- `fsteps` stopping before `Expr.group` (matching `c0_hsteps_nogrp`). -/
@[grind_tactic fstepsNogrpTac] def evalFstepsNogrp : GrindTactic := fun _ =>
  runFsteps (unrollGroup := false)

/-! ## Callee auto-framing (`fcall`) -/

private def resolveCalleeHyp (Γ f : Expr) : MetaM Expr := do
  let mut cands : Array (Name × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ok ← forallTelescopeReducing ty fun _ concl => do
      let concl := concl.consumeMData
      unless concl.getAppNumArgs == 7 do return false
      unless ← withNewMCtxDepth (withReducible (isDefEq concl.getAppFn Γ)) do return false
      withNewMCtxDepth (withDefault (isDefEq (concl.getArg! 0) f))
    if ok then cands := cands.push (d.userName, d.toExpr)
  match cands with
  | #[(_, e)] => return e
  | #[] => throwError "fcall: no callee hypothesis for {f} in context"
  | _ =>
    let names := MessageData.joinSep (cands.toList.map (m!"{·.1}")) ", "
    throwError "fcall: multiple callee hypotheses for {f} ({names}); pass one with `fcall h`"

private def stepCallSite (g : MVarId) (wpArgs : Array Expr) (callExpr : Expr)
    (hSpec : Expr) : Sym.SymM (MVarId × List MVarId × Expr) := g.withContext do
  let Γ := wpArgs[0]!
  let rs := wpArgs[1]!
  let Q := wpArgs[2]!
  let X := wpArgs[3]!
  let m := wpArgs[5]!
  let f := callExpr.getArg! 3
  let as := callExpr.getArg! 4
  let bs := callExpr.getArg! 5
  let args := callExpr.getArg! 6
  let k := callExpr.getArg! 7
  let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) as args
  let vs ← normC0Term valsRaw
  let hvs ← mkExpectedTypeHint (← mkEqRefl vs) (← mkEq valsRaw vs)
  let contLam ← withLocalDeclD `r (mkApp3 (mkConst ``LeanQbe.T.Tup)
      (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) bs) fun r => do
    let mTy ← inferType m
    withLocalDeclD `m' mTy fun m' => do
      mkLambdaFVars #[r, m'] (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k r).headBeta m')
  let mv ← mkFreshExprSyntheticOpaqueMVar (mkAppN Γ #[f, as, bs, vs, m, contLam, X])
  let pf ← mkAppOptM ``FC.Head.head_wp_call
    #[some Γ, some rs, some Q, some X, some m, some as, some bs, some f, some args,
      some vs, some k, some hvs, some mv]
  g.assign pf
  let gCall := mv.mvarId!
  let subgoals ← gCall.apply hSpec
  let subgoals ← subgoals.filterM fun sg => return !(← sg.isAssigned)
  let some gSpec := subgoals.head? | throwError "fcall: spec lemma left no spec goal"
  return (gSpec, subgoals.tail, mkConst ``LeanQbe.T.wp)

private def resolveTableHyp (Γ tbl : Expr) : MetaM Expr := do
  let mut cands : Array (Name × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ok ← withoutModifyingState do
      let (_, _, concl) ← withReducible (forallMetaTelescopeReducing ty)
      let concl ← whnfR concl.consumeMData
      unless concl.isAppOfArity ``LeanQbe.T.Env.HasTable 5 do return false
      unless ← withNewMCtxDepth (withReducible (isDefEq (concl.getArg! 0) Γ)) do return false
      withNewMCtxDepth (withDefault (isDefEq (concl.getArg! 1) tbl))
    if ok then cands := cands.push (d.userName, d.toExpr)
  match cands with
  | #[(_, e)] => return e
  | #[] => throwError "fcall_tbl: no table hypothesis for {tbl} in context"
  | _ =>
    let names := MessageData.joinSep (cands.toList.map (m!"{·.1}")) ", "
    throwError
      "fcall_tbl: multiple table hypotheses for {tbl} ({names}); pass one with `fcall_tbl h`"

private def stepCallTableSite (g : MVarId) (wpArgs : Array Expr) (callExpr : Expr)
    (hTbl : Expr) : Sym.SymM (MVarId × List MVarId × Expr) := g.withContext do
  let Γ := wpArgs[0]!
  let rs := wpArgs[1]!
  let Q := wpArgs[2]!
  let X := wpArgs[3]!
  let m := wpArgs[5]!
  let tbl := callExpr.getArg! 3
  let as := callExpr.getArg! 4
  let bs := callExpr.getArg! 5
  let idx := callExpr.getArg! 6
  let args := callExpr.getArg! 7
  let k := callExpr.getArg! 8
  let idxRaw := mkApp2 (mkConst ``LeanQbe.T.Arg.val) (mkConst ``LeanQbe.T.i32) idx
  let vidx ← normC0Term idxRaw
  let hidx ← mkExpectedTypeHint (← mkEqRefl vidx) (← mkEq idxRaw vidx)
  let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) as args
  let vs ← normC0Term valsRaw
  let hvs ← mkExpectedTypeHint (← mkEqRefl vs) (← mkEq valsRaw vs)
  let contLam ← withLocalDeclD `r (mkApp3 (mkConst ``LeanQbe.T.Tup)
      (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) bs) fun r => do
    let mTy ← inferType m
    withLocalDeclD `m' mTy fun m' => do
      mkLambdaFVars #[r, m'] (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k r).headBeta m')
  let hTblTy ← inferType hTbl
  let (mvars, _, concl) ← withReducible (forallMetaTelescopeReducing hTblTy)
  let concl ← whnfR concl.consumeMData
  unless concl.isAppOfArity ``LeanQbe.T.Env.HasTable 5 do
    throwError "fcall_tbl: hypothesis does not conclude `Env.HasTable`:{indentExpr concl}"
  unless ← isDefEq (concl.getArg! 0) Γ do
    throwError "fcall_tbl: table hypothesis environment does not match goal"
  unless ← isDefEq (concl.getArg! 1) tbl do
    throwError "fcall_tbl: table hypothesis `CallTable` does not match goal"
  unless ← isDefEq (concl.getArg! 2) as do
    throwError "fcall_tbl: table hypothesis argument signature does not match goal"
  unless ← isDefEq (concl.getArg! 3) bs do
    throwError "fcall_tbl: table hypothesis return signature does not match goal"
  let specs ← instantiateMVars (concl.getArg! 4)
  let hTblApp := mkAppN hTbl mvars
  let idxNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) vidx
  let targetsLen := mkApp2 (mkConst ``List.length [.zero]) (mkConst ``LeanQbe.T.Sym)
    (mkApp (mkConst ``LeanQbe.T.CallTable.targets) tbl)
  let ltTy ← mkAppM ``LT.lt #[idxNat, targetsLen]
  let mvLt ← mkFreshExprSyntheticOpaqueMVar ltTy
  let specTy := (mkAppN specs #[idxNat, vs, m, contLam, X]).headBeta
  let mvSpec ← mkFreshExprSyntheticOpaqueMVar specTy
  let pf ← mkAppOptM ``FC.Head.head_wp_callTable_hasTable
    #[some Γ, some rs, some Q, some X, some m, some as, some bs, some tbl, some specs,
      some idx, some vidx, some args, some vs, some k, some hidx, some hvs,
      some hTblApp, some mvLt, some mvSpec]
  g.assign pf
  let extraBinders ← mvars.toList.filterMapM fun mv => do
    let id := mv.mvarId!
    return if ← id.isAssigned then none else some id
  return (mvSpec.mvarId!, mvLt.mvarId! :: extraBinders, mkConst ``LeanQbe.T.wp)

private partial def unfoldSpecHead (ty : Expr) : MetaM Expr :=
  withTransparency .default do
    let mut cur := ty.cleanupAnnotations.headBeta
    for _ in [:16] do
      let fn := cur.getAppFn
      if cur.isForall || fn.isConstOf ``Exists || fn.isConstOf ``And ||
          fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``LeanQbe.T.wp ||
          fn.isConstOf ``Std.ExtHashMap.sep || fn.isConstOf ``Eq ||
          fn.isConstOf ``LeanQbe.T.bytes || fn.isConstOf ``LeanQbe.T.region ||
          fn.isConstOf ``LeanQbe.T.cell || fn.isConstOf ``LeanQbe.T.cell64 ||
          fn.isConstOf ``LeanQbe.T.array || fn.isConstOf ``LeanQbe.T.array64 then
        break
      if ← FC.isSpatialHyp cur then break
      let curW ← whnfR cur
      if curW != cur then
        cur := curW.cleanupAnnotations.headBeta
        continue
      match ← unfoldDefinition? cur with
      | some next => cur := next.cleanupAnnotations.headBeta
      | none => break
    return cur

private def protectedSpatialHead (env : Environment) (n : Name) : IO Bool := do
  if n == ``Std.ExtHashMap.emp || n == ``Std.ExtHashMap.sep || n == ``Eq ||
      n == `LeanQbe.T.bytes || n == `LeanQbe.T.region ||
      n == `LeanQbe.T.cell || n == `LeanQbe.T.cell64 ||
      n == `LeanQbe.T.array || n == `LeanQbe.T.array64 ||
      n == ``LeanQbe.T.FC.contains ||
      !(FC.frameProcExt.getEntries env n).isEmpty ||
      !(FC.targetProcExt.getEntries env n).isEmpty then
    return true
  return (← protectedSpatialHeadHookRef.get) n

private def etaReduceMemLam (e : Expr) : Expr :=
  match e with
  | .lam _ _ (.app f (.bvar 0)) _ => if !f.hasLooseBVar 0 then f else e
  | _ => e

private partial def isCleanSpatialTree (e : Expr) : MetaM Bool := do
  let e := etaReduceMemLam e.cleanupAnnotations.headBeta
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    return (← isCleanSpatialTree e.appFn!.appArg!) && (← isCleanSpatialTree e.appArg!)
  let fn := e.getAppFn
  if fn.isFVar || fn.isMVar then return true
  let some n := fn.constName? | return false
  if n == ``Std.ExtHashMap.emp || n == ``Eq ||
      n == `LeanQbe.T.bytes || n == `LeanQbe.T.region ||
      n == `LeanQbe.T.cell || n == `LeanQbe.T.cell64 ||
      n == `LeanQbe.T.array || n == `LeanQbe.T.array64 ||
      (← protectedSpatialHeadHookRef.get) n then
    return true
  if e.isLambda || e.isForall then return false
  FC.isHeapPredTy (← inferType e)

private def mkSepEmpSimp? (fn lhs rhs : Expr) : MetaM (Option (Expr × Expr)) := do
  if lhs.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    let pf ← mkAppM ``Std.ExtHashMap.emp_sep #[rhs]
    let pf ← mkExpectedTypeHint pf (← mkEq (mkApp2 fn lhs rhs) rhs)
    return some (rhs, pf)
  if rhs.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    let pf ← mkAppM ``Std.ExtHashMap.sep_emp #[lhs]
    let pf ← mkExpectedTypeHint pf (← mkEq (mkApp2 fn lhs rhs) lhs)
    return some (lhs, pf)
  return none

private partial def normSpatialPred (depth : Nat) (p0 : Expr) : MetaM (Expr × Option Expr) := do
  let p := etaReduceMemLam p0.cleanupAnnotations.headBeta
  if p.getAppFn.isConstOf ``Std.ExtHashMap.sep && p.getAppNumArgs ≥ 2 then
    let fn := p.appFn!.appFn!
    let l := p.appFn!.appArg!
    let r := p.appArg!
    let (l', hl?) ← normSpatialPred depth l
    let (r', hr?) ← normSpatialPred depth r
    let pfLR? ← match hl?, hr? with
      | none, none => pure none
      | some hl, none => pure (some (← mkCongrFun (← mkCongrArg fn hl) r))
      | none, some hr => pure (some (← mkCongrArg (mkApp fn l) hr))
      | some hl, some hr => pure (some (← mkCongr (← mkCongrArg fn hl) hr))
    let pMid := if hl?.isNone && hr?.isNone then p else mkApp2 fn l' r'
    if let some (pSimp, hEmp) ← mkSepEmpSimp? fn l' r' then
      let pf ← FC.pGet (← FC.pTrans pfLR? (some hEmp)) p0
      return (pSimp, some (← mkExpectedTypeHint pf (← mkEq p0 pSimp)))
    match pfLR? with
    | none =>
      if p == p0 then return (p0, none)
      return (p, some (← mkExpectedTypeHint (← mkEqRefl p) (← mkEq p0 p)))
    | some pf =>
      return (pMid, some (← mkExpectedTypeHint pf (← mkEq p0 pMid)))
  if depth == 0 then return (p0, none)
  let env ← getEnv
  let some fnName := p.getAppFn.constName? | return (p0, none)
  if ← protectedSpatialHead env fnName then return (p0, none)
  let rules := (FC.registryExt.getState env).rules
  for rule in rules do
    if rule.kind != .eqn || rule.lhsHead != fnName then continue
    let res? ← withNewMCtxDepth do
      let (pf0, xs, body) ← FC.instRuleMeta rule.declName
      let some (_, lhs, rhs) := body.eq? | return none
      unless ← withReducible (isDefEq lhs p) do return none
      unless ← xs.allM (·.mvarId!.isAssigned) do return none
      let rhs' := etaReduceMemLam (← instantiateMVars rhs).headBeta
      unless ← isCleanSpatialTree rhs' do return none
      return some (rhs', ← instantiateMVars pf0)
    if let some (rhs', eq1) := res? then
      let (rhs'', eq2?) ← normSpatialPred (depth - 1) rhs'
      let pf ← FC.pGet (← FC.pTrans (some eq1) eq2?) p0
      return (rhs'', some (← mkExpectedTypeHint pf (← mkEq p0 rhs'')))
  let some (.defnInfo di) := env.find? fnName | return (p0, none)
  if di.all.length != 1 || (di.value.find? (·.isConstOf fnName)).isSome then return (p0, none)
  unless ← FC.isHeapPredTy (← inferType p) do return (p0, none)
  let some unf ← withDefault (unfoldDefinition? p) | return (p0, none)
  let rhs' := etaReduceMemLam unf.cleanupAnnotations.headBeta
  if rhs' == p then return (p0, none)
  unless ← isCleanSpatialTree rhs' do return (p0, none)
  let eq1 ← mkExpectedTypeHint (← mkEqRefl rhs') (← mkEq p0 rhs')
  let (rhs'', eq2?) ← normSpatialPred (depth - 1) rhs'
  let pf ← FC.pGet (← FC.pTrans (some eq1) eq2?) p0
  return (rhs'', some (← mkExpectedTypeHint pf (← mkEq p0 rhs'')))

private partial def normCallSpecProp (e0 : Expr) : MetaM (Expr × Option Expr) := do
  let e := e0.cleanupAnnotations.headBeta
  let wrap (e' : Expr) (pf : Expr) : MetaM (Expr × Option Expr) := do
    return (e', some (← mkExpectedTypeHint pf (← mkEq e0 e')))
  match_expr e with
  | Exists α p =>
    let pLam ← match p with
      | .lam .. => pure p
      | _ => withLocalDeclD `w α fun x => mkLambdaFVars #[x] (mkApp p x).headBeta
    let .lam n d b bi := pLam | return (e0, none)
    withLocalDecl n bi d fun x => do
      let (b', hb?) ← normCallSpecProp (b.instantiate1 x)
      let some hb := hb? | return (e0, none)
      let p' ← mkLambdaFVars #[x] b'
      let u ← getLevel α
      let e' := mkApp2 (mkConst ``Exists [u]) α p'
      let hAll ← mkLambdaFVars #[x] hb
      let pf ← mkAppOptM ``fc_exists_eq #[some α, some p, some p', some hAll]
      wrap e' pf
  | And a b =>
    let (a', ha?) ← normCallSpecProp a
    let (b', hb?) ← normCallSpecProp b
    if ha?.isNone && hb?.isNone then return (e0, none)
    let e' := mkApp2 (mkConst ``And) a' b'
    let pf ← match ha?, hb? with
      | some ha, none => mkCongrFun (← mkCongrArg (mkConst ``And) ha) b
      | none, some hb => mkCongrArg (mkApp (mkConst ``And) a) hb
      | some ha, some hb => mkCongr (← mkCongrArg (mkConst ``And) ha) hb
      | none, none => unreachable!
    wrap e' pf
  | _ =>
    if e.isAppOfArity ``ite 5 && (e.getArg! 0).isProp then
      let α := e.getArg! 0; let c := e.getArg! 1; let dec := e.getArg! 2
      let t := e.getArg! 3; let f := e.getArg! 4
      let (t', ht?) ← normCallSpecProp t
      let (f', hf?) ← normCallSpecProp f
      if ht?.isNone && hf?.isNone then return (e0, none)
      let e' := mkApp5 e.getAppFn α c dec t' f'
      let ht ← match ht? with | some h => pure h | none => mkEqRefl t
      let hf ← match hf? with | some h => pure h | none => mkEqRefl f
      let pf ← mkAppOptM ``fc_ite_eq #[some α, some c, some dec, some t, some t', some f,
        some f', some ht, some hf]
      return ← wrap e' pf
    if e.isAppOfArity ``dite 5 && (e.getArg! 0).isProp then
      let α := e.getArg! 0; let c := e.getArg! 1; let dec := e.getArg! 2
      let tLam := e.getArg! 3; let fLam := e.getArg! 4
      let (t', ht?) ← withLocalDeclD `hc c fun hc => do
        let (tb', hb?) ← normCallSpecProp (mkApp tLam hc).headBeta
        match hb? with
        | some hb => pure (← mkLambdaFVars #[hc] tb', some (← mkLambdaFVars #[hc] hb))
        | none => pure (tLam, none)
      let (f', hf?) ← withLocalDeclD `hnc (mkNot c) fun hnc => do
        let (fb', hb?) ← normCallSpecProp (mkApp fLam hnc).headBeta
        match hb? with
        | some hb => pure (← mkLambdaFVars #[hnc] fb', some (← mkLambdaFVars #[hnc] hb))
        | none => pure (fLam, none)
      if ht?.isNone && hf?.isNone then return (e0, none)
      let e' := mkApp5 e.getAppFn α c dec t' f'
      let ht ← match ht? with
        | some h => pure h
        | none => withLocalDeclD `hc c fun hc => do
          mkLambdaFVars #[hc] (← mkEqRefl (mkApp tLam hc))
      let hf ← match hf? with
        | some h => pure h
        | none => withLocalDeclD `hnc (mkNot c) fun hnc => do
          mkLambdaFVars #[hnc] (← mkEqRefl (mkApp fLam hnc))
      let pf ← mkAppOptM ``fc_dite_eq #[some α, some c, some dec, some tLam, some t', some fLam,
        some f', some ht, some hf]
      return ← wrap e' pf
    if let .letE n t v b nondep := e then
      return ← withLetDecl n t v (nondep := nondep) fun x => do
        let (b', hb?) ← normCallSpecProp (b.instantiate1 x)
        let some hb := hb? | return (e0, none)
        let e' ← mkLetFVars #[x] b' (usedLetOnly := false)
        let pf ← mkLetFVars #[x] hb (usedLetOnly := false)
        wrap e' pf
    if let .forallE n d b bi := e then
      if e.getAppFn.isConstOf ``LeanQbe.T.wp then return (e0, none)
      if b.hasLooseBVar 0 then
        return ← withLocalDecl n bi d fun x => do
          let (b', hb?) ← normCallSpecProp (b.instantiate1 x)
          let some hb := hb? | return (e0, none)
          let bLam0 ← mkLambdaFVars #[x] (b.instantiate1 x)
          let bLam' ← mkLambdaFVars #[x] b'
          let e' ← mkForallFVars #[x] b'
          let hAll ← mkLambdaFVars #[x] hb
          let pf ← mkAppOptM ``fc_forall_eq #[some d, some bLam0, some bLam', some hAll]
          wrap e' pf
      else
        let normDom := d.isAppOfArity ``And 2 || d.isAppOfArity ``Exists 2 ||
          (← FC.isSpatialHyp d)
        let (d', hd?) ← if normDom then normCallSpecProp d else pure (d, none)
        let (b', hb?) ← normCallSpecProp b
        if hd?.isNone && hb?.isNone then return (e0, none)
        let e' := Expr.forallE n d' b' bi
        let hd ← match hd? with | some h => pure h | none => mkEqRefl d
        let hb ← match hb? with | some h => pure h | none => mkEqRefl b
        let pf ← mkAppOptM ``fc_imp_eq #[some d, some d', some b, some b', some hd, some hb]
        return ← wrap e' pf
    if let some (pred, mem) ← FC.spatialView? e then
      let (pred', hP?) ← normSpatialPred 4 pred
      let some hP := hP? | return (e0, none)
      let e' := mkApp pred' mem
      let pf ← mkCongrFun hP mem
      return ← wrap e' pf
    return (e0, none)

private def normCallSpecGoal (gSpec : MVarId) (v2 : Bool := false) : Sym.SymM MVarId :=
    gSpec.withContext do
  let ty0 ← instantiateMVars (← gSpec.getType)
  let ty1 ← unfoldSpecHead ty0
  let dsimpMethods : Sym.DSimp.Methods := {
    pre := Sym.DSimp.zeta >> Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.zeta >>
      Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch >> normC0Step false
  }
  let shared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty1)
  let ty2 ← Sym.dsimp shared (methods := dsimpMethods)
  let ty3 ← unfoldSpecHead ty2
  let ty4 ← if ty3 != ty2 then
      Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty3)) (methods := dsimpMethods)
    else pure ty2
  let mut curG ← if ty4 != ty0 then gSpec.replaceTargetDefEq ty4 else pure gSpec
  if v2 then
    let tyCur ← curG.withContext do instantiateMVars (← curG.getType)
    let (ty5, pf?) ← curG.withContext (normCallSpecProp tyCur)
    if let some pf := pf? then
      if ty5 != tyCur then
        curG ← curG.withContext (curG.replaceTargetEq ty5 pf)
  return curG

private partial def isCallCont (postHead : Expr) (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (ty.cleanupAnnotations.headBeta)
  if ty.isForall then
    forallTelescopeReducing ty fun _ body => isCallCont postHead body
  else if ty.isAppOfArity ``ite 5 || ty.isAppOfArity ``dite 5 then
    let t := ty.getArg! 3
    let e := ty.getArg! 4
    return (← isCallCont postHead t) || (← isCallCont postHead e)
  else
    let fn := ty.getAppFn
    if fn.isConstOf ``LeanQbe.T.wp then return true
    return fn == postHead

private partial def peelCallSpec (postHead : Expr) (ty : Expr) :
    FC.GrindContextM Expr := FC.withCtx do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  let ty' ← whnfR ty
  match_expr ty' with
  | Exists α p =>
    let n := match p with | .lam n .. => n | _ => `w
    let w ← FC.newUnknown α n
    let body ← peelCallSpec postHead (mkApp p w).headBeta
    let u ← getLevel α
    return mkApp4 (mkConst ``Exists.intro [u]) α p w body
  | And a b =>
    let pa ← peelCallSpec postHead a
    let pb ← peelCallSpec postHead b
    return mkApp4 (mkConst ``And.intro) a b pa pb
  | _ =>
    if ← isCallCont postHead ty' then
      return ← FC.newCont ty'
    if let some (_, m) ← FC.spatialView? ty' then
      discard <| FC.ensureSC (← inferType m)
      let g ← FC.newUnknown ty' (kind := .syntheticOpaque)
      modify fun s => { s with tasks := s.tasks.push g.mvarId! }
      return g
    FC.newPure ty'

private def tryResolveIteGoal (g : Meta.Grind.Goal) : GrindTacticM Meta.Grind.Goal := do
  let ty ← g.mvarId.withContext do
    return (← instantiateMVars (← g.mvarId.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``ite 5 do return g
  let α := ty.getArg! 0
  let cond := ty.getArg! 1
  let dec := ty.getArg! 2
  let tBranch := ty.getArg! 3
  let eBranch := ty.getArg! 4
  let b ← saveState
  try
    let pickedRef ← IO.mkRef (none : Option (Expr × Expr))
    discard <| FC.runOn g {} do
      if let some hc ← FC.discharge? cond then
        let eq ← FC.withCtx <| mkAppOptM ``fc_ite_pos
          #[some α, some cond, some dec, some tBranch, some eBranch, some hc]
        pickedRef.set (some (tBranch, eq))
      else if let some hnc ← FC.discharge? (mkNot cond) then
        let eq ← FC.withCtx <| mkAppOptM ``fc_ite_neg
          #[some α, some cond, some dec, some tBranch, some eBranch, some hnc]
        pickedRef.set (some (eBranch, eq))
      return #[]
    let some (tgt, eq) ← pickedRef.get | throwError "undecided"
    let m' ← g.mvarId.withContext (g.mvarId.replaceTargetEq tgt eq)
    return { g with mvarId := m' }
  catch _ =>
    restoreState b
    return g

private partial def splitSepAtomsStepper (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    splitSepAtomsStepper e.appArg! (splitSepAtomsStepper e.appFn!.appArg! acc)
  else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    acc
  else
    acc.push e

private def isPrimitiveSpatialAtom (e : Expr) : IO Bool := do
  let fn := e.getAppFn
  match fn.constName? with
  | some n =>
    if n == ``Eq || n == ``Std.ExtHashMap.emp ||
        n == `LeanQbe.T.bytes || n == `LeanQbe.T.region ||
        n == `LeanQbe.T.cell || n == `LeanQbe.T.cell64 ||
        n == `LeanQbe.T.array || n == `LeanQbe.T.array64 then
      return true
    return (← protectedSpatialHeadHookRef.get) n
  | none => return false

private def mkEmpFrameForType? (fTy : Expr) (arity : Nat) : MetaM (Option Expr) := do
  forallBoundedTelescope fTy (some arity) fun xs retTy => do
    if xs.size != arity then return none
    let .forallE _ memTy body _ ← whnfR retTy | return none
    if body.hasLooseBVar 0 || !body.isProp then return none
    let p0 := Expr.lam `m memTy (mkConst ``True) .default
    let se ← mkAppM ``Std.ExtHashMap.sep_emp #[p0]
    let some (_, lhs, _) := (← inferType se).eq? | return none
    return some (← mkLambdaFVars xs lhs.appArg!)

private def resolveCallExtraFrames? (gt : MVarId) (using? : Option Expr) :
    FC.GrindContextM Unit := do
  let goalTy ← FC.withCtx do instantiateMVars (← gt.getType)
  let some (tgtPred, mem) ← FC.withCtx (FC.spatialView? goalTy) | return
  let tgtAtoms := splitSepAtomsStepper tgtPred
  let fAtoms ← tgtAtoms.filterM fun t => do
    if t.getAppFn.isMVar && t.getAppNumArgs ≥ 1 then
      return !(← t.getAppFn.mvarId!.isAssigned)
    return false
  if fAtoms.isEmpty then return
  let mut hyps ← FC.spatialHyps mem
  if let some u := using? then
    hyps := hyps.filter fun h => h.pf == u || Expr.fvar h.fvarId == u
  let some firstHyp := hyps[0]? | return
  let mut bestHyp := firstHyp
  if hyps.size > 1 then
    let mut bestScore := 0
    for hyp in hyps do
      let pred := if hyp.isContains then hyp.ty.appArg! else hyp.ty.appFn!
      let sAtoms := splitSepAtomsStepper pred
      let mut sc := 0
      for t in tgtAtoms do
        if t.getAppFn.isMVar then continue
        for s in sAtoms do
          sc := max sc (FC.affinity s t)
      if sc > bestScore then
        bestScore := sc
        bestHyp := hyp
  let hypPred := if bestHyp.isContains then bestHyp.ty.appArg! else bestHyp.ty.appFn!
  let srcAtoms ← (splitSepAtomsStepper hypPred).mapM (FC.withCtx <| instantiateMVars ·)
  let mut claimed := Array.replicate srcAtoms.size false
  let mut hdrHint? : Option Expr := none
  for t in tgtAtoms do
    if t.getAppFn.isMVar then continue
    for i in [:srcAtoms.size] do
      if claimed[i]! then continue
      if FC.headName? srcAtoms[i]! == FC.headName? t && FC.affinity srcAtoms[i]! t ≥ 8 then
        claimed := claimed.set! i true
        break
  for s in srcAtoms do
    if s.isAppOfArity ``Eq 3 then
      let lhs := s.getArg! 1
      if lhs.isApp && lhs.appFn!.isApp && (lhs.appFn!.appArg!).isApp then
        let arg := lhs.appFn!.appArg!
        if arg.getAppNumArgs ≥ 1 then
          hdrHint? := some arg.appArg!
          break
  for tF in fAtoms do
    let fMv := tF.getAppFn.mvarId!
    if ← fMv.isAssigned then continue
    let fTy ← FC.withCtx do instantiateMVars (← inferType tF.getAppFn)
    let tArgs := tF.getAppArgs
    let mut cands : Array (Expr × Nat) := #[]
    for i in [:srcAtoms.size] do
      if claimed[i]! then continue
      let s := srcAtoms[i]!
      if ← isPrimitiveSpatialAtom s then continue
      if s.isFVar || s.isMVar || s.getAppNumArgs < tArgs.size then continue
      let sArgs := s.getAppArgs
      let sPrefix := mkAppN s.getAppFn (sArgs[:sArgs.size - tArgs.size])
      let sTail := sArgs[sArgs.size - tArgs.size:]
      let compat? ← FC.withCtx <| withNewMCtxDepth do
        unless ← isDefEq (← inferType sPrefix) fTy do return none
        let mut sc := if sPrefix.isFVar then 2 else 1
        for k in [:tArgs.size] do
          let ta ← instantiateMVars tArgs[k]!
          let sa := sTail[k]!
          if !ta.hasExprMVar then
            if ← isDefEq sa ta then
              sc := sc + 10
            else if (← FC.egraphEq? sa ta).isSome then
              sc := sc + 8
            else
              return none
          else if let some hh := hdrHint? then
            if sa == hh then sc := sc + 4
        return some sc
      if let some sc := compat? then
        cands := cands.push (sPrefix, sc)
    if cands.isEmpty then
      let emp? ← FC.withCtx (mkEmpFrameForType? fTy tArgs.size)
      if let some empF := emp? then
        discard <| FC.withCtx (isDefEq (mkMVar fMv) empF)
    else
      let sorted := cands.qsort fun a b => a.2 > b.2
      let win := sorted[0]!
      let strictlyBest := cands.size == 1 || win.2 > sorted[1]!.2
      if strictlyBest then
        discard <| FC.withCtx (isDefEq (mkMVar fMv) win.1)

private partial def solvePureGoalStructural? (prop : Expr) : FC.GrindContextM (Option Expr) := do
  let prop ← FC.withCtx do instantiateMVars prop
  if let some pf ← FC.discharge? prop then
    return some pf
  let propW := prop.cleanupAnnotations.headBeta
  if propW.isAppOfArity ``And 2 then
    let a := propW.getArg! 0
    let b := propW.getArg! 1
    if let some pa ← solvePureGoalStructural? a then
      if let some pb ← solvePureGoalStructural? b then
        return some (mkApp4 (mkConst ``And.intro) a b pa pb)
  if propW.isAppOfArity ``Exists 2 then
    let α := propW.getArg! 0
    let p := propW.getArg! 1
    let res? ← FC.commitWhenSomeF? do
      let w ← FC.withCtx (mkFreshExprMVar α)
      let body := (mkApp p w).headBeta
      let env ← getEnv
      let lctx ← FC.withCtx getLCtx
      let rec tryMatchHyp (ty pf : Expr) (depth : Nat) : FC.GrindContextM (Option Expr) := do
        if ← FC.withCtx (withReducible (isDefEq ty body)) then
          return some pf
        if depth > 0 then
          if let .const sName _ := ty.getAppFn then
            if isStructure env sName && !isClass env sName then
              let ctor := getStructureCtor env sName
              if ctor.numFields ≤ 16 && (ty.getAppArgs.any (·.isFVar)) then
                for j in [:ctor.numFields] do
                  let projPf := Expr.proj sName j pf
                  let projTy ← FC.withCtx do instantiateMVars (← inferType projPf)
                  if ← FC.withCtx (isProp projTy) then
                    if let some ans ← tryMatchHyp projTy projPf (depth - 1) then
                      return some ans
        return none
      for d in lctx do
        if d.isImplementationDetail then continue
        let dTy ← FC.withCtx do instantiateMVars d.type
        if dTy.hasExprMVar then continue
        if !(← FC.withCtx (isProp dTy)) || (← FC.withCtx (FC.isSpatialHyp dTy)) then continue
        if let some bPf ← tryMatchHyp dTy d.toExpr 1 then
          let w' ← FC.withCtx (instantiateMVars w)
          unless w'.hasExprMVar do
            let u ← FC.withCtx (getLevel α)
            return some (mkApp4 (mkConst ``Exists.intro [u]) α p w' bPf)
      return none
    if res?.isSome then return res?
  if !propW.hasExprMVar then
    let propU ← FC.withCtx do
      match ← withDefault (unfoldDefinition? propW) with
      | some u => pure u.headBeta
      | none => pure propW
    if let .forallE n d (.forallE n2 memHyp body bi2) bi := propU then
      if memHyp.isAppOfArity ``Membership.mem 5 && !body.hasLooseBVar 0 then
        let subListE := memHyp.getArg! 3
        let lctx ← FC.withCtx getLCtx
        for ld in lctx do
          if ld.isImplementationDetail then continue
          let ldTy ← FC.withCtx do instantiateMVars ld.type
          if ldTy.hasExprMVar then continue
          let ldU ← FC.withCtx do
            match ← withDefault (unfoldDefinition? ldTy) with
            | some u => pure u.headBeta
            | none => pure ldTy
          let .forallE _ _ (.forallE _ memHyp2 body2 _) _ := ldU | continue
          unless memHyp2.isAppOfArity ``Membership.mem 5 && !body2.hasLooseBVar 0 do continue
          let supListE := memHyp2.getArg! 3
          let subPf? ← FC.withCtx do
            try
              let propSub ← mkAppM ``HasSubset.Subset #[subListE, supListE]
              return some (← mkDecideProof propSub)
            catch _ => return none
          let some hSub := subPf? | continue
          let pf? ← FC.withCtx do
            withLocalDecl n bi d fun a =>
              withLocalDecl n2 bi2 (memHyp.instantiate1 a) fun ha => do
                let b1 := body.instantiate1 a
                let b2 := body2.instantiate1 a
                if b2 == b1 || (← withNewMCtxDepth (withReducible (isDefEq b2 b1))) then
                  let hMemSup := mkApp2 hSub a ha
                  let pfBody := mkApp2 ld.toExpr a hMemSup
                  let lam ← mkLambdaFVars #[a, ha] pfBody
                  return some (← mkExpectedTypeHint lam propW)
                return none
          if let some pf := pf? then
            return some pf
  return ← (← fcallPureCloserHookRef.get) propW

private def solveCallPureGoals (preTask : Bool) (taskMVars : Std.HashSet MVarId) :
    FC.GrindContextM Unit := do
  for _ in [:2] do
    let mut progress := false
    let pures := (← get).pures
    for p in pures do
      if ← p.isAssigned then continue
      let ty ← FC.withCtx do instantiateMVars (← p.getType)
      if preTask then
        let mvs ← FC.withCtx (getMVarsNoDelayed ty)
        if mvs.any taskMVars.contains then continue
        if ty.hasExprMVar then
          -- Only resolve non-spatial pure existentials from lctx before spatial matching
          if let some pf ← solvePureGoalStructural? ty then
            p.assign pf
            progress := true
          continue
      if let some pf ← solvePureGoalStructural? ty then
        p.assign pf
        progress := true
    unless progress do break

private def repackPostHeap (g : Meta.Grind.Goal) (parent : LocalContext)
    (savedSteps : Array (Array FC.Step)) (v2 : Bool := false)
    (carves : Array (Expr × Expr × Expr) := #[]) : GrindTacticM Meta.Grind.Goal := do
  if savedSteps.all (·.isEmpty) && (!v2 || carves.isEmpty) then return g
  let opts ← getOptions
  let cfg : FC.Config := {
    check := framecalc.check.get opts
    fastProp := framecalc.fastProp.get opts
  }
  let mut cur := g
  let decls := (← cur.mvarId.getDecl).lctx
  let mut spatialFVars : Array FVarId := #[]
  for d in decls do
    if d.isImplementationDetail || parent.contains d.fvarId then continue
    if ← cur.mvarId.withContext (FC.isSpatialHyp (← instantiateMVars d.type)) then
      spatialFVars := spatialFVars.push d.fvarId
  for fid in spatialFVars do
    let d ← cur.mvarId.withContext (fid.getDecl)
    let dTy ← cur.mvarId.withContext do return (← instantiateMVars d.type).headBeta
    let some (_, mem) ← cur.mvarId.withContext (FC.spatialView? dTy) | continue
    let mut repacked? : Option (Expr × Expr) := none
    for steps in savedSteps do
      if steps.isEmpty then continue
      let b ← saveState
      try
        let decl ← cur.mvarId.getDecl
        let st : FC.FrameState := {
          lctx := decl.lctx
          insts := decl.localInstances
          egoal := cur
          cfg
        }
        let (out?, _) ← cur.mvarId.withContext do
          (do
            discard <| FC.ensureSC (← FC.withCtx (inferType mem))
            let pf' ← FC.withCtx (instantiateMVars (← FC.repackIn steps d.toExpr))
            let ty' ← FC.withCtx do return (← instantiateMVars (← inferType pf')).headBeta
            let residuals ← FC.closePures
            if !residuals.isEmpty || ty' == dTy then return none
            return some (pf', ty')).run st
        if let some pair := out? then
          repacked? := some pair
          break
        else
          restoreState b
      catch e =>
        trace[framecalc.repack] "repackPostHeap failed: {e.toMessageData}"
        restoreState b
    if v2 && !carves.isEmpty then
      let baseProof := match repacked? with
        | some (pf', _) => pf'
        | none => d.toExpr
      let b ← saveState
      try
        let decl ← cur.mvarId.getDecl
        let st : FC.FrameState := {
          lctx := decl.lctx
          insts := decl.localInstances
          egoal := cur
          cfg
        }
        let (fb?, _) ← cur.mvarId.withContext do
          ((← FC.postHeapMergeFallbackHookRef.get) baseProof carves).run st
        if let some (pf2, ty2) := fb? then
          let pf2 ← cur.mvarId.withContext (instantiateMVars pf2)
          let ty2 ← cur.mvarId.withContext (instantiateMVars ty2)
          if ty2 != dTy then
            repacked? := some (pf2, ty2)
        else
          restoreState b
      catch e =>
        trace[framecalc.repack] "repackPostHeap ArrSet fallback failed: {e.toMessageData}"
        restoreState b
    if let some (pf', ty') := repacked? then
      let preRepackLCtx := (← cur.mvarId.getDecl).lctx
      let (mNext, extractedLetFVs) ← cur.mvarId.withContext do
        let mut mCur := cur.mvarId
        let mut tyCur := ty'
        let mut extractedLetFVs : Array FVarId := #[]
        if v2 then
          let letTargets := (← FC.postHeapLetExtractHookRef.get) tyCur
          for (lName, lVal) in letTargets do
            let lTy ← inferType lVal
            let lName' ← MonadQuotation.addMacroScope lName
            let mDef ← mCur.define lName' lTy lVal
            let (lFv, mIntroLet) ← mDef.intro1P
            tyCur := tyCur.replace fun sub => if sub == lVal then some (.fvar lFv) else none
            mCur := mIntroLet
            extractedLetFVs := extractedLetFVs.push lFv
        let mAssert ← mCur.assert `hm tyCur pf'
        let (_, mIntro) ← mAssert.intro1P
        let dIntro ← mIntro.getDecl
        let lctx' := dIntro.lctx.setKind fid .implDetail
        let mClean ← mkFreshExprMVarAt lctx' dIntro.localInstances dIntro.type
          .syntheticOpaque dIntro.userName
        mIntro.assign mClean
        return (mClean.mvarId!, extractedLetFVs)
      cur := { cur with mvarId := mNext }
      if !extractedLetFVs.isEmpty then
        let dNext ← mNext.getDecl
        cur ← Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run' cur <|
          withLCtx dNext.lctx dNext.localInstances (FC.internaliseDecls dNext.lctx preRepackLCtx)
        -- Hide extracted `let` binders after internalising so `grind` learns them without
        -- shifting `rename_i` binder counts across call sites.
        let mHidden ← cur.mvarId.withContext do
          if ← cur.mvarId.isAssigned then
            return cur.mvarId
          let dNow ← cur.mvarId.getDecl
          let lctx' := extractedLetFVs.foldl
            (fun lc fv => if lc.contains fv then lc.setKind fv .implDetail else lc) dNow.lctx
          let mClean ← mkFreshExprMVarAt lctx' dNow.localInstances dNow.type
            .syntheticOpaque dNow.userName
          cur.mvarId.assign mClean
          return mClean.mvarId!
        cur := { cur with mvarId := mHidden }
  return cur

private def finishFcallGoal (g : Meta.Grind.Goal) (parent : LocalContext)
    (gSpec : MVarId) (extraGoals : List MVarId) (postHead : Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext)) (v2 : Bool) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let gSpec ← Elab.Tactic.Grind.liftGrindM (normCallSpecGoal gSpec v2)
  let contCountRef ← IO.mkRef (0 : Nat)
  let savedStepsRef ← IO.mkRef (#[] : Array (Array FC.Step))
  let carvesRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let cfg : FC.Config := { using? }
  let prevCarves ← FC.recordedArrSetCarvesRef.get
  if v2 then
    FC.recordedArrSetCarvesRef.set (some #[])
  let gs ← try
    FC.runOn { g with mvarId := gSpec } cfg (pendingDecls? := pendingDecls?) do
      let ty ← FC.withCtx do instantiateMVars (← gSpec.getType)
      let sk ← peelCallSpec postHead ty
      let s ← get
      contCountRef.set s.conts.size
      for ge in s.predEqs do FC.solvePredEq ge
      let mut taskMVars : Std.HashSet MVarId := {}
      if v2 then
        for gt in s.tasks do
          let gtTy ← FC.withCtx do instantiateMVars (← gt.getType)
          for mv in ← FC.withCtx (getMVarsNoDelayed gtTy) do
            taskMVars := taskMVars.insert mv
        solveCallPureGoals true taskMVars
      let mut stepTraces : Array (Array FC.Step) := #[]
      for gt in s.tasks do
        if v2 then
          resolveCallExtraFrames? gt using?
        let (_, steps) ← FC.solveTask gt (forceRank := v2)
        stepTraces := stepTraces.push steps
      if v2 then
        solveCallPureGoals false taskMVars
      savedStepsRef.set stepTraces
      return #[(gSpec, sk)]
  finally
    if v2 then
      if let some recorded ← FC.recordedArrSetCarvesRef.get then
        carvesRef.set recorded
    FC.recordedArrSetCarvesRef.set prevCarves
  let nConts ← contCountRef.get
  let savedSteps ← savedStepsRef.get
  let carves ← carvesRef.get
  let contGoals := gs.take nConts
  let pureGoals := gs.drop nConts
  let finalConts ← contGoals.mapM fun cg => do
    let cg ← tryResolveIteGoal cg
    let (_, m1) ← cg.mvarId.intros
    let cg1 ← childGoal g parent m1
    repackPostHeap cg1 parent savedSteps v2 carves
  let extraGrindGoals ← extraGoals.mapM (childGoal g parent)
  return finalConts ++ pureGoals ++ extraGrindGoals

def runFcallGoal (g : Meta.Grind.Goal) (spec? : Option Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let v2 := v2 || framecalc.fcall.v2.get (← getOptions)
  let some (wpArgs, callExpr) ← g.mvarId.withContext (wpHead? g.mvarId) |
    throwError "fcall: goal is not a `wp … (.call …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.call 8 do
    throwError "fcall: head expression is not a function call"
  let parent := (← g.mvarId.getDecl).lctx
  let hSpec ← g.mvarId.withContext do
    match spec? with
    | some h => pure h
    | none => resolveCalleeHyp wpArgs[0]! (callExpr.getArg! 3)
  let (gSpec, extraGoals, postHead) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallSite g.mvarId wpArgs callExpr hSpec
  finishFcallGoal g parent gSpec extraGoals postHead using? pendingDecls? v2

def runFcallTblGoal (g : Meta.Grind.Goal) (tblSpec? : Option Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let v2 := v2 || framecalc.fcall.v2.get (← getOptions)
  let some (wpArgs, callExpr) ← g.mvarId.withContext (wpHead? g.mvarId) |
    throwError "fcall_tbl: goal is not a `wp … (.callTable …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.callTable 9 do
    throwError "fcall_tbl: head expression is not an indirect table call"
  let parent := (← g.mvarId.getDecl).lctx
  let hTbl ← g.mvarId.withContext do
    match tblSpec? with
    | some h => pure h
    | none => resolveTableHyp wpArgs[0]! (callExpr.getArg! 3)
  let (gSpec, extraGoals, postHead) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallTableSite g.mvarId wpArgs callExpr hTbl
  finishFcallGoal g parent gSpec extraGoals postHead using? pendingDecls? v2

syntax (name := grindFcallTac) "fcall" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcall) "fcall" (ppSpace colGt term)? (" using " term)? : tactic
syntax (name := grindFcallV2Tac) "fcall!" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcallV2) "fcall!" (ppSpace colGt term)? (" using " term)? : tactic
syntax (name := grindFcallTblTac) "fcall_tbl" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcallTbl) "fcall_tbl" (ppSpace colGt term)? (" using " term)? : tactic
syntax (name := grindFcallTblV2Tac) "fcall_tbl!" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcallTblV2) "fcall_tbl!" (ppSpace colGt term)? (" using " term)? : tactic

private def evalGrindFcallAux (tbl v2 : Bool)
    (h u : Option (TSyntax `term)) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let spec? ← g.mvarId.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.mvarId.withContext do u.mapM (FC.elabUsing ·)
  let res ← if tbl then runFcallTblGoal g spec? using? (v2 := v2)
            else runFcallGoal g spec? using? (v2 := v2)
  Elab.Tactic.Grind.replaceMainGoal res

private def evalTacFcallAux (tbl v2 : Bool)
    (h u : Option (TSyntax `term)) : TacticM Unit := do
  let g ← getMainGoal
  let decl ← g.getDecl
  let spec? ← g.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.withContext do u.mapM (FC.elabUsing ·)
  let p := some (decl.lctx, decl.localInstances, {})
  let residual ← FC.runIsolated g fun eg => do
    let gs ← if tbl then runFcallTblGoal { eg with mvarId := g } spec? using? p v2
             else runFcallGoal { eg with mvarId := g } spec? using? p v2
    return gs.map (·.mvarId)
  replaceMainGoal residual

@[grind_tactic grindFcallTac] def evalGrindFcall : GrindTactic := fun stx => do
  let `(grind| fcall $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalGrindFcallAux false false h u

@[tactic tacFcall] def evalTacFcall : Tactic := fun stx => do
  let `(tactic| fcall $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalTacFcallAux false false h u

@[grind_tactic grindFcallV2Tac] def evalGrindFcallV2 : GrindTactic := fun stx => do
  let `(grind| fcall! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalGrindFcallAux false true h u

@[tactic tacFcallV2] def evalTacFcallV2 : Tactic := fun stx => do
  let `(tactic| fcall! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalTacFcallAux false true h u

@[grind_tactic grindFcallTblTac] def evalGrindFcallTbl : GrindTactic := fun stx => do
  let `(grind| fcall_tbl $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalGrindFcallAux true false h u

@[tactic tacFcallTbl] def evalTacFcallTbl : Tactic := fun stx => do
  let `(tactic| fcall_tbl $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalTacFcallAux true false h u

@[grind_tactic grindFcallTblV2Tac] def evalGrindFcallTblV2 : GrindTactic := fun stx => do
  let `(grind| fcall_tbl! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalGrindFcallAux true true h u

@[tactic tacFcallTblV2] def evalTacFcallTblV2 : Tactic := fun stx => do
  let `(tactic| fcall_tbl! $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  evalTacFcallAux true true h u

end FC.C0Stepper

end
