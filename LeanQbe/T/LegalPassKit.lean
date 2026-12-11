module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Legal
public import LeanQbe.T.StepSimp

/-!
# Shared Legal `supportsSource` & `supportsSourceWith` Structural Helpers (`LegalPassKit`)

Factorizes `TFlat.supportsSource`, `TFlat.supportsSourceTables`, and unified `allowTables`-indexed
`supportsSourceWith` block access, reconstruction, and `@[t_step_simp]` constructor simplifications
used across `LicmRoLemmas`, `LicmLemmas`, and `LegalMemLemmas`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace LegalPassKit

/-! ## 1. `TFlat.supportsSource` & `TBlocks.supportsSource` `[t_step_simp]` Rules -/

theorem toTBlocks_supportsSource_get_full (target : LegalTarget) {rs : List Ty} (nv nl : Nat) :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig),
      (toTBlocks bs nv nl).supportsSource target = true →
      ∀ {ts} (i : Member ts sig),
        ts.all target.supportsTy = true ∧
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSource target = true
  | _, .nil, _, _, i => nomatch i
  | _, .cons _ _, hs, _, .here => by
    dsimp only [toTBlocks, TBlocks.supportsSource] at hs
    simp only [Bool.and_eq_true] at hs
    exact ⟨hs.1.1, hs.1.2⟩
  | _, .cons _ bs, hs, _, .there i => by
    dsimp only [toTBlocks, TBlocks.supportsSource] at hs
    simp only [Bool.and_eq_true] at hs
    exact toTBlocks_supportsSource_get_full target nv nl bs hs.2 i

theorem toTBlocks_supportsSource_get (target : LegalTarget) {rs : List Ty} (nv nl : Nat)
    {sig : List (List Ty)} (bs : Blocks K KL rs sig)
    (hs : (toTBlocks bs nv nl).supportsSource target = true)
    {ts} (i : Member ts sig) :
    (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSource target = true :=
  (toTBlocks_supportsSource_get_full target nv nl bs hs i).2

theorem toTBlocks_supportsSource_of_get (target : LegalTarget) {rs : List Ty} (nv nl : Nat) :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig),
      sig.all (·.all target.supportsTy) = true →
      (∀ {ts} (i : Member ts sig),
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSource target = true) →
      (toTBlocks bs nv nl).supportsSource target = true
  | [], .nil, _, _ => rfl
  | _ :: _, .cons _ bs, hsig, hget => by
    dsimp only [List.all_cons] at hsig
    simp only [Bool.and_eq_true] at hsig
    dsimp only [toTBlocks, TBlocks.supportsSource]
    simp only [Bool.and_eq_true]
    exact ⟨⟨hsig.1, hget .here⟩, toTBlocks_supportsSource_of_get target nv nl bs hsig.2
      (fun i => hget (.there i))⟩

@[t_step_simp] theorem TFlat.supportsSource_let {target : LegalTarget} {rs ts : List Ty}
    {op : Op K ts} {k : TFlat rs} :
    (TFlat.let_ op k).supportsSource target = true ↔
      target.supportsOpCode op.code = true ∧ k.supportsSource target = true := by
  simp [TFlat.supportsSource]

@[t_step_simp] theorem TFlat.supportsSource_roAddr {target : LegalTarget} {rs : List Ty}
    {sym : Sym} {k : TFlat rs} :
    (TFlat.roAddr sym k).supportsSource target = true ↔ k.supportsSource target = true := by
  simp [TFlat.supportsSource]

@[t_step_simp] theorem TFlat.supportsSource_load {target : LegalTarget} {rs : List Ty}
    {t : Ty} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.load t a k).supportsSource target = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧ k.supportsSource target = true := by
  simp [TFlat.supportsSource, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem TFlat.supportsSource_store {target : LegalTarget} {rs : List Ty}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.store v a k).supportsSource target = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧ k.supportsSource target = true := by
  simp [TFlat.supportsSource, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem TFlat.supportsSource_call {target : LegalTarget} {rs : List Ty}
    {f : Sym} {as bs : List Ty} {hint : InlineHint} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.call f bs (hint := hint) args k).supportsSource target = true ↔
      (as.all target.supportsTy = true ∧ bs.all target.supportsTy = true) ∧
        k.supportsSource target = true := by
  simp [TFlat.supportsSource, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem TFlat.supportsSource_callTable {target : LegalTarget} {rs : List Ty}
    {tbl : CallTable} {as bs : List Ty} {idx : Arg K i32} {args : Tup (Arg K) as}
    {k : TFlat rs} :
    (TFlat.callTable tbl bs idx args k).supportsSource target = false := rfl

@[t_step_simp] theorem TFlat.supportsSourceTables_callTable {target : LegalTarget} {rs : List Ty}
    {tbl : CallTable} {as bs : List Ty} {idx : Arg K i32} {args : Tup (Arg K) as}
    {k : TFlat rs} :
    (TFlat.callTable tbl bs idx args k).supportsSourceTables target = true ↔
      (32 ∈ target.bitWidths ∧ as.all target.supportsTy = true ∧ bs.all target.supportsTy = true) ∧
        k.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem TFlat.supportsSource_stackalloc {target : LegalTarget} {rs : List Ty}
    {size align : Nat} {ts : List Ty} {body k : TFlat rs} :
    (TFlat.stackalloc size align ts body k).supportsSource target = true ↔
      ts.all target.supportsTy = true ∧ body.supportsSource target = true ∧
        k.supportsSource target = true := by
  simp [TFlat.supportsSource, Bool.and_assoc]

@[t_step_simp] theorem TFlat.supportsSource_jnz {target : LegalTarget} {rs : List Ty}
    {c : Arg K .bool} {t e : TFlat rs} :
    (TFlat.jnz c t e).supportsSource target = true ↔
      t.supportsSource target = true ∧ e.supportsSource target = true := by
  simp [TFlat.supportsSource]

@[t_step_simp] theorem TFlat.supportsSource_jump {target : LegalTarget} {rs ts : List Ty}
    {j : Nat} {args : Tup (Arg K) ts} :
    (TFlat.jump (rs := rs) j args).supportsSource target = ts.all target.supportsTy := rfl

@[t_step_simp] theorem TFlat.supportsSource_ret {target : LegalTarget} {rs : List Ty}
    {vs : Tup (Arg K) rs} :
    (TFlat.ret vs).supportsSource target = rs.all target.supportsTy := rfl

@[t_step_simp] theorem TFlat.supportsSource_exit {target : LegalTarget} {rs as : List Ty}
    {f : Sym} {args : Tup (Arg K) as} :
    (TFlat.exit (rs := rs) f args).supportsSource target = as.all target.supportsTy := rfl

@[t_step_simp] theorem TFlat.supportsSource_hlt {target : LegalTarget} {rs : List Ty} :
    (TFlat.hlt : TFlat rs).supportsSource target = true := rfl

@[t_step_simp] theorem TFlat.supportsSource_group {target : LegalTarget} {rs : List Ty}
    {sig : List (List Ty)} {bs : TBlocks rs sig} {k : TFlat rs} :
    (TFlat.group bs k).supportsSource target = true ↔
      sig.all (·.all target.supportsTy) = true ∧
        bs.supportsSource target = true ∧ k.supportsSource target = true := by
  simp [TFlat.supportsSource, Bool.and_assoc]

@[t_step_simp] theorem TBlocks.supportsSource_nil {target : LegalTarget} {rs : List Ty} :
    (TBlocks.nil : TBlocks rs []).supportsSource target = true := rfl

@[t_step_simp] theorem TBlocks.supportsSource_cons {target : LegalTarget} {rs ts : List Ty}
    {sig : List (List Ty)} {b : TFlat rs} {bs : TBlocks rs sig} :
    (TBlocks.cons (ts := ts) b bs).supportsSource target = true ↔
      (ts.all target.supportsTy = true ∧ b.supportsSource target = true) ∧
        bs.supportsSource target = true := by
  simp [TBlocks.supportsSource, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem toTFlat_supportsSource_let {target : LegalTarget} {rs ts : List Ty}
    {op : Op K ts} {k : Tup K ts → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.let_ op k) nv nl).supportsSource target = true ↔
      target.supportsOpCode op.code = true ∧
        (toTFlat (k (Tup.levels ts nv)) (nv + ts.length) nl).supportsSource target = true :=
  TFlat.supportsSource_let

@[t_step_simp] theorem toTFlat_supportsSource_roAddr {target : LegalTarget} {rs : List Ty}
    {sym : Sym} {k : K i64 → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.roAddr sym k) nv nl).supportsSource target = true ↔
      (toTFlat (k nv) (nv + 1) nl).supportsSource target = true :=
  TFlat.supportsSource_roAddr

@[t_step_simp] theorem toTFlat_supportsSource_load {target : LegalTarget} {rs : List Ty}
    {t : Ty} {a : Arg K i64} {k : K t → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.load t a k) nv nl).supportsSource target = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧
        (toTFlat (k nv) (nv + 1) nl).supportsSource target = true :=
  TFlat.supportsSource_load

@[t_step_simp] theorem toTFlat_supportsSource_store {target : LegalTarget} {rs : List Ty}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k : Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.store v a k) nv nl).supportsSource target = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧
        (toTFlat k nv nl).supportsSource target = true :=
  TFlat.supportsSource_store

@[t_step_simp] theorem toTFlat_supportsSource_call {target : LegalTarget} {rs : List Ty}
    {f : Sym} {as bs : List Ty} {hint : InlineHint} {args : Tup (Arg K) as}
    {k : Tup K bs → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.call f (bs := bs) (hint := hint) args k) nv nl).supportsSource target = true ↔
      (as.all target.supportsTy = true ∧ bs.all target.supportsTy = true) ∧
        (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl).supportsSource target = true :=
  TFlat.supportsSource_call

@[t_step_simp] theorem toTFlat_supportsSourceTables_callTable {target : LegalTarget} {rs : List Ty}
    {tbl : CallTable} {as bs : List Ty} {idx : Arg K i32} {args : Tup (Arg K) as}
    {k : Tup K bs → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.callTable tbl (bs := bs) idx args k) nv nl).supportsSourceTables target = true ↔
      (32 ∈ target.bitWidths ∧ as.all target.supportsTy = true ∧ bs.all target.supportsTy = true) ∧
        (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl).supportsSourceTables target = true :=
  TFlat.supportsSourceTables_callTable

@[t_step_simp] theorem toTFlat_supportsSource_stackalloc {target : LegalTarget} {rs ts : List Ty}
    {size align : Nat} {body : K i64 → KL ts → Expr K KL rs}
    {k : Tup K ts → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.stackalloc size align (ts := ts) body k) nv nl).supportsSource target = true ↔
      ts.all target.supportsTy = true ∧
        (toTFlat (body nv 0) (nv + 1) 1).supportsSource target = true ∧
        (toTFlat (k (Tup.levels ts nv)) (nv + ts.length) nl).supportsSource target = true :=
  TFlat.supportsSource_stackalloc

@[t_step_simp] theorem toTFlat_supportsSource_jnz {target : LegalTarget} {rs : List Ty}
    {c : Arg K .bool} {t e : Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.jnz c t e) nv nl).supportsSource target = true ↔
      (toTFlat t nv nl).supportsSource target = true ∧
        (toTFlat e nv nl).supportsSource target = true :=
  TFlat.supportsSource_jnz

@[t_step_simp] theorem toTFlat_supportsSource_group {target : LegalTarget} {rs : List Ty}
    {sig : List (List Ty)} {bs : Tup KL sig → Blocks K KL rs sig}
    {k : Tup KL sig → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.group bs k) nv nl).supportsSource target = true ↔
      sig.all (·.all target.supportsTy) = true ∧
        (toTBlocks (bs (Tup.levels sig nl)) nv (nl + sig.length)).supportsSource target = true ∧
        (toTFlat (k (Tup.levels sig nl)) nv (nl + sig.length)).supportsSource target = true :=
  TFlat.supportsSource_group

/-! ## 2. Unified `allowTables : Bool` Source-Support Helpers (`supportsSourceWith`) -/

/-- Unified `TFlat` source-support predicate parameterized by `allowTables`. -/
@[expose] def TFlat.supportsSourceWith (target : LegalTarget) (allowTables : Bool)
    {rs : List Ty} (tf : TFlat rs) : Bool :=
  if allowTables then tf.supportsSourceTables target else tf.supportsSource target

/-- Block-list companion of `TFlat.supportsSourceWith`. -/
@[expose] def TBlocks.supportsSourceWith (target : LegalTarget) (allowTables : Bool)
    {rs : List Ty} {sig : List (List Ty)} (bs : TBlocks rs sig) : Bool :=
  if allowTables then bs.supportsSourceTables target else bs.supportsSource target

theorem toTBlocks_supportsSourceWith_get_full (target : LegalTarget) (allowTables : Bool)
    {rs : List Ty} (nv nl : Nat) :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig),
      TBlocks.supportsSourceWith target allowTables (toTBlocks bs nv nl) = true →
      ∀ {ts} (i : Member ts sig),
        ts.all target.supportsTy = true ∧
        TFlat.supportsSourceWith target allowTables
          (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl) = true
  | _, .nil, _, _, i => nomatch i
  | _, .cons _ _, hs, _, .here => by
    cases allowTables <;>
      simp only [TBlocks.supportsSourceWith, TFlat.supportsSourceWith, toTBlocks,
        TBlocks.supportsSource, TBlocks.supportsSourceTables, ↓reduceIte, Bool.false_eq_true,
        Bool.and_eq_true] at hs ⊢ <;>
      exact ⟨hs.1.1, hs.1.2⟩
  | _, .cons _ bs, hs, _, .there i => by
    cases allowTables <;>
      simp only [TBlocks.supportsSourceWith, toTBlocks, TBlocks.supportsSource,
        TBlocks.supportsSourceTables, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at hs <;>
      exact toTBlocks_supportsSourceWith_get_full target _ nv nl bs
        (by simpa [TBlocks.supportsSourceWith] using hs.2) i

@[t_step_simp] theorem toTFlat_supportsSourceWith_let {target : LegalTarget} {allowTables : Bool}
    {rs ts : List Ty} {op : Op K ts} {k : Tup K ts → Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.let_ op k) nv nl) = true ↔
      target.supportsOpCode op.code = true ∧
        TFlat.supportsSourceWith target allowTables
          (toTFlat (k (Tup.levels ts nv)) (nv + ts.length) nl) = true := by
  cases allowTables <;>
    simp [TFlat.supportsSourceWith, toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables]

@[t_step_simp] theorem toTFlat_supportsSourceWith_roAddr {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {sym : Sym} {k : K i64 → Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.roAddr sym k) nv nl) = true ↔
      TFlat.supportsSourceWith target allowTables (toTFlat (k nv) (nv + 1) nl) = true := by
  cases allowTables <;>
    simp [TFlat.supportsSourceWith, toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables]

@[t_step_simp] theorem toTFlat_supportsSourceWith_load {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {t : Ty} {a : Arg K i64} {k : K t → Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.load t a k) nv nl) = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧
        TFlat.supportsSourceWith target allowTables (toTFlat (k nv) (nv + 1) nl) = true := by
  cases allowTables <;>
    simp [TFlat.supportsSourceWith, toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
      Bool.and_assoc, and_assoc]

@[t_step_simp] theorem toTFlat_supportsSourceWith_store {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {t : Ty} {v : Arg K t} {a : Arg K i64} {k : Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.store v a k) nv nl) = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧
        TFlat.supportsSourceWith target allowTables (toTFlat k nv nl) = true := by
  cases allowTables <;>
    simp [TFlat.supportsSourceWith, toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
      Bool.and_assoc, and_assoc]

@[t_step_simp] theorem toTFlat_supportsSourceWith_call {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {f : Sym} {as bs : List Ty} {hint : InlineHint} {args : Tup (Arg K) as}
    {k : Tup K bs → Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables
        (toTFlat (.call f (bs := bs) (hint := hint) args k) nv nl) = true ↔
      (as.all target.supportsTy = true ∧ bs.all target.supportsTy = true) ∧
        TFlat.supportsSourceWith target allowTables
          (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl) = true := by
  cases allowTables <;>
    simp [TFlat.supportsSourceWith, toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
      Bool.and_assoc, and_assoc]

@[t_step_simp] theorem toTFlat_supportsSourceWith_callTable {target : LegalTarget}
    {allowTables : Bool} {rs : List Ty} {tbl : CallTable} {as bs : List Ty}
    {idx : Arg K i32} {args : Tup (Arg K) as} {k : Tup K bs → Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables
        (toTFlat (.callTable tbl (bs := bs) idx args k) nv nl) = true ↔
      allowTables = true ∧ 32 ∈ target.bitWidths ∧
        as.all target.supportsTy = true ∧ bs.all target.supportsTy = true ∧
        TFlat.supportsSourceWith target allowTables
          (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl) = true := by
  cases allowTables <;>
    simp [TFlat.supportsSourceWith, toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
      Bool.and_assoc]

@[t_step_simp] theorem toTFlat_supportsSourceWith_stackalloc {target : LegalTarget}
    {allowTables : Bool} {rs ts : List Ty} {size align : Nat}
    {body : K i64 → KL ts → Expr K KL rs} {k : Tup K ts → Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables
        (toTFlat (.stackalloc size align (ts := ts) body k) nv nl) = true ↔
      ts.all target.supportsTy = true ∧
        TFlat.supportsSourceWith target allowTables (toTFlat (body nv 0) (nv + 1) 1) = true ∧
        TFlat.supportsSourceWith target allowTables
          (toTFlat (k (Tup.levels ts nv)) (nv + ts.length) nl) = true := by
  cases allowTables <;>
    simp [TFlat.supportsSourceWith, toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
      Bool.and_assoc]

@[t_step_simp] theorem toTFlat_supportsSourceWith_jnz {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {c : Arg K .bool} {t e : Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.jnz c t e) nv nl) = true ↔
      TFlat.supportsSourceWith target allowTables (toTFlat t nv nl) = true ∧
        TFlat.supportsSourceWith target allowTables (toTFlat e nv nl) = true := by
  cases allowTables <;>
    simp [TFlat.supportsSourceWith, toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables]

@[t_step_simp] theorem toTFlat_supportsSourceWith_jump {target : LegalTarget} {allowTables : Bool}
    {rs ts : List Ty} {j : KL ts} {args : Tup (Arg K) ts} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.jump (rs := rs) j args) nv nl) =
      ts.all target.supportsTy := by
  cases allowTables <;> rfl

@[t_step_simp] theorem toTFlat_supportsSourceWith_ret {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {vs : Tup (Arg K) rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.ret vs) nv nl) =
      rs.all target.supportsTy := by
  cases allowTables <;> rfl

@[t_step_simp] theorem toTFlat_supportsSourceWith_exit {target : LegalTarget} {allowTables : Bool}
    {rs as : List Ty} {f : Sym} {args : Tup (Arg K) as} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.exit (rs := rs) f args) nv nl) =
      as.all target.supportsTy := by
  cases allowTables <;> rfl

@[t_step_simp] theorem toTFlat_supportsSourceWith_hlt {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.hlt : Expr K KL rs) nv nl) = true := by
  cases allowTables <;> rfl

@[t_step_simp] theorem toTFlat_supportsSourceWith_group {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {sig : List (List Ty)} {bs : Tup KL sig → Blocks K KL rs sig}
    {k : Tup KL sig → Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.group bs k) nv nl) = true ↔
      sig.all (·.all target.supportsTy) = true ∧
        TBlocks.supportsSourceWith target allowTables
          (toTBlocks (bs (Tup.levels sig nl)) nv (nl + sig.length)) = true ∧
        TFlat.supportsSourceWith target allowTables
          (toTFlat (k (Tup.levels sig nl)) nv (nl + sig.length)) = true := by
  cases allowTables <;>
    simp [TFlat.supportsSourceWith, TBlocks.supportsSourceWith, toTFlat, TFlat.supportsSource,
      TFlat.supportsSourceTables, Bool.and_assoc]

end LegalPassKit

end LeanQbe.T
