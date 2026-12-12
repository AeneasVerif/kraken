module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Legal
public import LeanQbe.T.StepSimp

/-!
# Shared Legal `supportsSource`, `isLegal`, & Legalization Pass Kit (`LegalPassKit`)

Factorizes boilerplate shared across `Legal*` passes (`LegalBaseLemmas`, `LegalCheck1..3b`,
`LegalWf*`, `LegalWp*`, `LegalOpWp*`, `LegalMemLemmas*`, `LegalFlatLemmas*`, `LicmLemmas`,
`LicmRoLemmas`):

1. **`TFlat.supportsSource` / `supportsSourceTables` / `supportsSourceWith`**: complete
   `@[t_step_simp]` constructor equations (`TFlat`, `TBlocks`, and `toTFlat`) and block access /
   reconstruction lemmas (`toTBlocks_supportsSource*_get*`, `*_of_get`).
2. **`TFlat.isLegal` & `LegalCheck*` combinators**: `@[t_step_simp]` `isLegal` / `checkLegalArg*`
   equivalences, `toTBlocks_isLegal_of_forall`, `member_map_inv`, `isLegalTy_*`, `isLegalOp_of_*`,
   `dite_isLegal` / `ite_isLegal`, `supportsTy_*`, and `valid_mem*`.
3. **`ExprSupports` reification bridge**: reusable `ExprSupports` inductive and
   `exprSupports_of_wf_toTFlat_with` / `exprSupports_of_reify*` transfer lemmas.
4. **WP / `EnvRefines` / `legalExpr` helpers**: `legalSig_*`, `legalPost_*`, `legalXPost_*`,
   `EnvRefines.*`, and `legalExpr_*` / `legalBlocks_*` structural step equations.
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

@[t_step_simp] theorem TFlat.supportsSource_fnAddr {target : LegalTarget} {rs : List Ty}
    {sym : Sym} {k : TFlat rs} :
    (TFlat.fnAddr sym k).supportsSource target = false := rfl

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

@[t_step_simp] theorem TFlat.supportsSource_callInd {target : LegalTarget} {rs : List Ty}
    {fn : Arg K i64} {as bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.callInd fn bs args k).supportsSource target = false := rfl

@[t_step_simp] theorem TFlat.supportsSourceTables_callTable {target : LegalTarget} {rs : List Ty}
    {tbl : CallTable} {as bs : List Ty} {idx : Arg K i32} {args : Tup (Arg K) as}
    {k : TFlat rs} :
    (TFlat.callTable tbl bs idx args k).supportsSourceTables target = true ↔
      (32 ∈ target.bitWidths ∧ as.all target.supportsTy = true ∧ bs.all target.supportsTy = true) ∧
        k.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem TFlat.supportsSourceTables_callInd {target : LegalTarget} {rs : List Ty}
    {fn : Arg K i64} {as bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.callInd fn bs args k).supportsSourceTables target = false := rfl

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

@[t_step_simp] theorem toTFlat_supportsSource_fnAddr {target : LegalTarget} {rs : List Ty}
    {sym : Sym} {k : K i64 → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.fnAddr sym k) nv nl).supportsSource target = false := rfl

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

@[t_step_simp] theorem toTFlat_supportsSource_callTable {target : LegalTarget} {rs : List Ty}
    {tbl : CallTable} {as bs : List Ty} {idx : Arg K i32} {args : Tup (Arg K) as}
    {k : Tup K bs → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.callTable tbl (bs := bs) idx args k) nv nl).supportsSource target = false := rfl

@[t_step_simp] theorem toTFlat_supportsSource_callInd {target : LegalTarget} {rs : List Ty}
    {fn : Arg K i64} {as bs : List Ty} {args : Tup (Arg K) as}
    {k : Tup K bs → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.callInd (bs := bs) fn args k) nv nl).supportsSource target = false := rfl

@[t_step_simp] theorem toTFlat_supportsSource_jump {target : LegalTarget} {rs ts : List Ty}
    {j : KL ts} {args : Tup (Arg K) ts} {nv nl : Nat} :
    (toTFlat (.jump (rs := rs) j args) nv nl).supportsSource target =
      ts.all target.supportsTy := rfl

@[t_step_simp] theorem toTFlat_supportsSource_ret {target : LegalTarget} {rs : List Ty}
    {vs : Tup (Arg K) rs} {nv nl : Nat} :
    (toTFlat (.ret vs) nv nl).supportsSource target = rs.all target.supportsTy := rfl

@[t_step_simp] theorem toTFlat_supportsSource_exit {target : LegalTarget} {rs as : List Ty}
    {f : Sym} {args : Tup (Arg K) as} {nv nl : Nat} :
    (toTFlat (.exit (rs := rs) f args) nv nl).supportsSource target =
      as.all target.supportsTy := rfl

@[t_step_simp] theorem toTFlat_supportsSource_hlt {target : LegalTarget} {rs : List Ty}
    {nv nl : Nat} :
    (toTFlat (.hlt : Expr K KL rs) nv nl).supportsSource target = true := rfl

/-! ### Complete `supportsSourceTables` `[t_step_simp]` & Block Helpers -/

theorem toTBlocks_supportsSourceTables_get_full (target : LegalTarget) {rs : List Ty}
    (nv nl : Nat) :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig),
      (toTBlocks bs nv nl).supportsSourceTables target = true →
      ∀ {ts} (i : Member ts sig),
        ts.all target.supportsTy = true ∧
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSourceTables target =
          true
  | _, .nil, _, _, i => nomatch i
  | _, .cons _ _, hs, _, .here => by
    dsimp only [toTBlocks, TBlocks.supportsSourceTables] at hs
    simp only [Bool.and_eq_true] at hs
    exact ⟨hs.1.1, hs.1.2⟩
  | _, .cons _ bs, hs, _, .there i => by
    dsimp only [toTBlocks, TBlocks.supportsSourceTables] at hs
    simp only [Bool.and_eq_true] at hs
    exact toTBlocks_supportsSourceTables_get_full target nv nl bs hs.2 i

theorem toTBlocks_supportsSourceTables_get (target : LegalTarget) {rs : List Ty} (nv nl : Nat)
    {sig : List (List Ty)} (bs : Blocks K KL rs sig)
    (hs : (toTBlocks bs nv nl).supportsSourceTables target = true)
    {ts} (i : Member ts sig) :
    (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSourceTables target =
      true :=
  (toTBlocks_supportsSourceTables_get_full target nv nl bs hs i).2

theorem toTBlocks_supportsSourceTables_of_get (target : LegalTarget) {rs : List Ty} (nv nl : Nat) :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig),
      sig.all (·.all target.supportsTy) = true →
      (∀ {ts} (i : Member ts sig),
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSourceTables target =
          true) →
      (toTBlocks bs nv nl).supportsSourceTables target = true
  | [], .nil, _, _ => rfl
  | _ :: _, .cons _ bs, hsig, hget => by
    dsimp only [List.all_cons] at hsig
    simp only [Bool.and_eq_true] at hsig
    dsimp only [toTBlocks, TBlocks.supportsSourceTables]
    simp only [Bool.and_eq_true]
    exact ⟨⟨hsig.1, hget .here⟩, toTBlocks_supportsSourceTables_of_get target nv nl bs hsig.2
      (fun i => hget (.there i))⟩

@[t_step_simp] theorem TFlat.supportsSourceTables_let {target : LegalTarget} {rs ts : List Ty}
    {op : Op K ts} {k : TFlat rs} :
    (TFlat.let_ op k).supportsSourceTables target = true ↔
      target.supportsOpCode op.code = true ∧ k.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables]

@[t_step_simp] theorem TFlat.supportsSourceTables_roAddr {target : LegalTarget} {rs : List Ty}
    {sym : Sym} {k : TFlat rs} :
    (TFlat.roAddr sym k).supportsSourceTables target = true ↔
      k.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables]

@[t_step_simp] theorem TFlat.supportsSourceTables_fnAddr {target : LegalTarget} {rs : List Ty}
    {sym : Sym} {k : TFlat rs} :
    (TFlat.fnAddr sym k).supportsSourceTables target = false := rfl

@[t_step_simp] theorem TFlat.supportsSourceTables_load {target : LegalTarget} {rs : List Ty}
    {t : Ty} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.load t a k).supportsSourceTables target = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧ k.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem TFlat.supportsSourceTables_store {target : LegalTarget} {rs : List Ty}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.store v a k).supportsSourceTables target = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧ k.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem TFlat.supportsSourceTables_call {target : LegalTarget} {rs : List Ty}
    {f : Sym} {as bs : List Ty} {hint : InlineHint} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.call f bs (hint := hint) args k).supportsSourceTables target = true ↔
      (as.all target.supportsTy = true ∧ bs.all target.supportsTy = true) ∧
        k.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem TFlat.supportsSourceTables_stackalloc {target : LegalTarget} {rs : List Ty}
    {size align : Nat} {ts : List Ty} {body k : TFlat rs} :
    (TFlat.stackalloc size align ts body k).supportsSourceTables target = true ↔
      ts.all target.supportsTy = true ∧ body.supportsSourceTables target = true ∧
        k.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables, Bool.and_assoc]

@[t_step_simp] theorem TFlat.supportsSourceTables_jnz {target : LegalTarget} {rs : List Ty}
    {c : Arg K .bool} {t e : TFlat rs} :
    (TFlat.jnz c t e).supportsSourceTables target = true ↔
      t.supportsSourceTables target = true ∧ e.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables]

@[t_step_simp] theorem TFlat.supportsSourceTables_jump {target : LegalTarget} {rs ts : List Ty}
    {j : Nat} {args : Tup (Arg K) ts} :
    (TFlat.jump (rs := rs) j args).supportsSourceTables target = ts.all target.supportsTy := rfl

@[t_step_simp] theorem TFlat.supportsSourceTables_ret {target : LegalTarget} {rs : List Ty}
    {vs : Tup (Arg K) rs} :
    (TFlat.ret vs).supportsSourceTables target = rs.all target.supportsTy := rfl

@[t_step_simp] theorem TFlat.supportsSourceTables_exit {target : LegalTarget} {rs as : List Ty}
    {f : Sym} {args : Tup (Arg K) as} :
    (TFlat.exit (rs := rs) f args).supportsSourceTables target = as.all target.supportsTy := rfl

@[t_step_simp] theorem TFlat.supportsSourceTables_hlt {target : LegalTarget} {rs : List Ty} :
    (TFlat.hlt : TFlat rs).supportsSourceTables target = true := rfl

@[t_step_simp] theorem TFlat.supportsSourceTables_group {target : LegalTarget} {rs : List Ty}
    {sig : List (List Ty)} {bs : TBlocks rs sig} {k : TFlat rs} :
    (TFlat.group bs k).supportsSourceTables target = true ↔
      sig.all (·.all target.supportsTy) = true ∧
        bs.supportsSourceTables target = true ∧ k.supportsSourceTables target = true := by
  simp [TFlat.supportsSourceTables, Bool.and_assoc]

@[t_step_simp] theorem TBlocks.supportsSourceTables_nil {target : LegalTarget} {rs : List Ty} :
    (TBlocks.nil : TBlocks rs []).supportsSourceTables target = true := rfl

@[t_step_simp] theorem TBlocks.supportsSourceTables_cons {target : LegalTarget} {rs ts : List Ty}
    {sig : List (List Ty)} {b : TFlat rs} {bs : TBlocks rs sig} :
    (TBlocks.cons (ts := ts) b bs).supportsSourceTables target = true ↔
      (ts.all target.supportsTy = true ∧ b.supportsSourceTables target = true) ∧
        bs.supportsSourceTables target = true := by
  simp [TBlocks.supportsSourceTables, Bool.and_assoc, and_assoc]

@[t_step_simp] theorem toTFlat_supportsSourceTables_let {target : LegalTarget} {rs ts : List Ty}
    {op : Op K ts} {k : Tup K ts → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.let_ op k) nv nl).supportsSourceTables target = true ↔
      target.supportsOpCode op.code = true ∧
        (toTFlat (k (Tup.levels ts nv)) (nv + ts.length) nl).supportsSourceTables target = true :=
  TFlat.supportsSourceTables_let

@[t_step_simp] theorem toTFlat_supportsSourceTables_roAddr {target : LegalTarget} {rs : List Ty}
    {sym : Sym} {k : K i64 → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.roAddr sym k) nv nl).supportsSourceTables target = true ↔
      (toTFlat (k nv) (nv + 1) nl).supportsSourceTables target = true :=
  TFlat.supportsSourceTables_roAddr

@[t_step_simp] theorem toTFlat_supportsSourceTables_fnAddr {target : LegalTarget} {rs : List Ty}
    {sym : Sym} {k : K i64 → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.fnAddr sym k) nv nl).supportsSourceTables target = false := rfl

@[t_step_simp] theorem toTFlat_supportsSourceTables_callInd {target : LegalTarget} {rs : List Ty}
    {fn : Arg K i64} {as bs : List Ty} {args : Tup (Arg K) as}
    {k : Tup K bs → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.callInd (bs := bs) fn args k) nv nl).supportsSourceTables target = false := rfl

@[t_step_simp] theorem toTFlat_supportsSourceTables_load {target : LegalTarget} {rs : List Ty}
    {t : Ty} {a : Arg K i64} {k : K t → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.load t a k) nv nl).supportsSourceTables target = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧
        (toTFlat (k nv) (nv + 1) nl).supportsSourceTables target = true :=
  TFlat.supportsSourceTables_load

@[t_step_simp] theorem toTFlat_supportsSourceTables_store {target : LegalTarget} {rs : List Ty}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k : Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.store v a k) nv nl).supportsSourceTables target = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧
        (toTFlat k nv nl).supportsSourceTables target = true :=
  TFlat.supportsSourceTables_store

@[t_step_simp] theorem toTFlat_supportsSourceTables_call {target : LegalTarget} {rs : List Ty}
    {f : Sym} {as bs : List Ty} {hint : InlineHint} {args : Tup (Arg K) as}
    {k : Tup K bs → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.call f (bs := bs) (hint := hint) args k) nv nl).supportsSourceTables target = true ↔
      (as.all target.supportsTy = true ∧ bs.all target.supportsTy = true) ∧
        (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl).supportsSourceTables target = true :=
  TFlat.supportsSourceTables_call

@[t_step_simp] theorem toTFlat_supportsSourceTables_stackalloc {target : LegalTarget}
    {rs ts : List Ty} {size align : Nat} {body : K i64 → KL ts → Expr K KL rs}
    {k : Tup K ts → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.stackalloc size align (ts := ts) body k) nv nl).supportsSourceTables target = true ↔
      ts.all target.supportsTy = true ∧
        (toTFlat (body nv 0) (nv + 1) 1).supportsSourceTables target = true ∧
        (toTFlat (k (Tup.levels ts nv)) (nv + ts.length) nl).supportsSourceTables target = true :=
  TFlat.supportsSourceTables_stackalloc

@[t_step_simp] theorem toTFlat_supportsSourceTables_jnz {target : LegalTarget} {rs : List Ty}
    {c : Arg K .bool} {t e : Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.jnz c t e) nv nl).supportsSourceTables target = true ↔
      (toTFlat t nv nl).supportsSourceTables target = true ∧
        (toTFlat e nv nl).supportsSourceTables target = true :=
  TFlat.supportsSourceTables_jnz

@[t_step_simp] theorem toTFlat_supportsSourceTables_jump {target : LegalTarget} {rs ts : List Ty}
    {j : KL ts} {args : Tup (Arg K) ts} {nv nl : Nat} :
    (toTFlat (.jump (rs := rs) j args) nv nl).supportsSourceTables target =
      ts.all target.supportsTy := rfl

@[t_step_simp] theorem toTFlat_supportsSourceTables_ret {target : LegalTarget} {rs : List Ty}
    {vs : Tup (Arg K) rs} {nv nl : Nat} :
    (toTFlat (.ret vs) nv nl).supportsSourceTables target = rs.all target.supportsTy := rfl

@[t_step_simp] theorem toTFlat_supportsSourceTables_exit {target : LegalTarget} {rs as : List Ty}
    {f : Sym} {args : Tup (Arg K) as} {nv nl : Nat} :
    (toTFlat (.exit (rs := rs) f args) nv nl).supportsSourceTables target =
      as.all target.supportsTy := rfl

@[t_step_simp] theorem toTFlat_supportsSourceTables_hlt {target : LegalTarget} {rs : List Ty}
    {nv nl : Nat} :
    (toTFlat (.hlt : Expr K KL rs) nv nl).supportsSourceTables target = true := rfl

@[t_step_simp] theorem toTFlat_supportsSourceTables_group {target : LegalTarget} {rs : List Ty}
    {sig : List (List Ty)} {bs : Tup KL sig → Blocks K KL rs sig}
    {k : Tup KL sig → Expr K KL rs} {nv nl : Nat} :
    (toTFlat (.group bs k) nv nl).supportsSourceTables target = true ↔
      sig.all (·.all target.supportsTy) = true ∧
        (toTBlocks (bs (Tup.levels sig nl)) nv (nl + sig.length)).supportsSourceTables target =
          true ∧
        (toTFlat (k (Tup.levels sig nl)) nv (nl + sig.length)).supportsSourceTables target = true :=
  TFlat.supportsSourceTables_group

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

@[t_step_simp] theorem toTFlat_supportsSourceWith_fnAddr {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {sym : Sym} {k : K i64 → Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables (toTFlat (.fnAddr sym k) nv nl) = false := by
  cases allowTables <;> rfl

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

@[t_step_simp] theorem toTFlat_supportsSourceWith_callInd {target : LegalTarget}
    {allowTables : Bool} {rs : List Ty} {fn : Arg K i64} {as bs : List Ty}
    {args : Tup (Arg K) as} {k : Tup K bs → Expr K KL rs} {nv nl : Nat} :
    TFlat.supportsSourceWith target allowTables
        (toTFlat (.callInd (bs := bs) fn args k) nv nl) = false := by
  cases allowTables <;> rfl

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

/-- Unified `Func` source-support predicate parameterized by `allowTables`. -/
@[expose] def Func.supportsSourceWith (target : LegalTarget) (allowTables : Bool)
    {as rs : List Ty} (f : Func as rs) : Bool :=
  if allowTables then f.supportsSourceTables target else f.supportsSource target

theorem TFlat.supportsSourceWith_false (target : LegalTarget) {rs : List Ty} (tf : TFlat rs) :
    TFlat.supportsSourceWith target false tf = tf.supportsSource target := rfl

theorem TFlat.supportsSourceWith_true (target : LegalTarget) {rs : List Ty} (tf : TFlat rs) :
    TFlat.supportsSourceWith target true tf = tf.supportsSourceTables target := rfl

theorem TBlocks.supportsSourceWith_false (target : LegalTarget) {rs : List Ty}
    {sig : List (List Ty)} (bs : TBlocks rs sig) :
    TBlocks.supportsSourceWith target false bs = bs.supportsSource target := rfl

theorem TBlocks.supportsSourceWith_true (target : LegalTarget) {rs : List Ty}
    {sig : List (List Ty)} (bs : TBlocks rs sig) :
    TBlocks.supportsSourceWith target true bs = bs.supportsSourceTables target := rfl

theorem Func.supportsSourceWith_false (target : LegalTarget) {as rs : List Ty} (f : Func as rs) :
    Func.supportsSourceWith target false f = f.supportsSource target := rfl

theorem Func.supportsSourceWith_true (target : LegalTarget) {as rs : List Ty} (f : Func as rs) :
    Func.supportsSourceWith target true f = f.supportsSourceTables target := rfl

theorem toTBlocks_supportsSourceWith_get (target : LegalTarget) (allowTables : Bool)
    {rs : List Ty} (nv nl : Nat) {sig : List (List Ty)} (bs : Blocks K KL rs sig)
    (hs : TBlocks.supportsSourceWith target allowTables (toTBlocks bs nv nl) = true)
    {ts} (i : Member ts sig) :
    TFlat.supportsSourceWith target allowTables
      (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl) = true :=
  (toTBlocks_supportsSourceWith_get_full target allowTables nv nl bs hs i).2

theorem toTBlocks_supportsSourceWith_of_get (target : LegalTarget) (allowTables : Bool)
    {rs : List Ty} (nv nl : Nat) {sig : List (List Ty)} (bs : Blocks K KL rs sig)
    (hsig : sig.all (·.all target.supportsTy) = true)
    (hget : ∀ {ts} (i : Member ts sig),
      TFlat.supportsSourceWith target allowTables
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl) = true) :
    TBlocks.supportsSourceWith target allowTables (toTBlocks bs nv nl) = true := by
  cases allowTables with
  | false => exact toTBlocks_supportsSource_of_get target nv nl bs hsig hget
  | true => exact toTBlocks_supportsSourceTables_of_get target nv nl bs hsig hget

@[t_step_simp] theorem TFlat.supportsSourceWith_let {target : LegalTarget} {allowTables : Bool}
    {rs ts : List Ty} {op : Op K ts} {k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.let_ op k) = true ↔
      target.supportsOpCode op.code = true ∧
        TFlat.supportsSourceWith target allowTables k = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, t_step_simp]

@[t_step_simp] theorem TFlat.supportsSourceWith_roAddr {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {sym : Sym} {k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.roAddr sym k) = true ↔
      TFlat.supportsSourceWith target allowTables k = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, t_step_simp]

@[t_step_simp] theorem TFlat.supportsSourceWith_fnAddr {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {sym : Sym} {k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.fnAddr sym k) = false := by
  cases allowTables <;> rfl

@[t_step_simp] theorem TFlat.supportsSourceWith_load {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {t : Ty} {a : Arg K i64} {k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.load t a k) = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧
        TFlat.supportsSourceWith target allowTables k = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, t_step_simp]

@[t_step_simp] theorem TFlat.supportsSourceWith_store {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.store v a k) = true ↔
      (target.supportsTy t = true ∧ t.bytes ≤ 2 ^ 64) ∧
        TFlat.supportsSourceWith target allowTables k = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, t_step_simp]

@[t_step_simp] theorem TFlat.supportsSourceWith_call {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {f : Sym} {as bs : List Ty} {hint : InlineHint} {args : Tup (Arg K) as}
    {k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.call f bs (hint := hint) args k) = true ↔
      (as.all target.supportsTy = true ∧ bs.all target.supportsTy = true) ∧
        TFlat.supportsSourceWith target allowTables k = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, t_step_simp]

@[t_step_simp] theorem TFlat.supportsSourceWith_callTable {target : LegalTarget}
    {allowTables : Bool} {rs : List Ty} {tbl : CallTable} {as bs : List Ty}
    {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.callTable tbl bs idx args k) = true ↔
      allowTables = true ∧ 32 ∈ target.bitWidths ∧
        as.all target.supportsTy = true ∧ bs.all target.supportsTy = true ∧
        TFlat.supportsSourceWith target allowTables k = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, t_step_simp, and_assoc]

@[t_step_simp] theorem TFlat.supportsSourceWith_callInd {target : LegalTarget}
    {allowTables : Bool} {rs : List Ty} {fn : Arg K i64} {as bs : List Ty}
    {args : Tup (Arg K) as} {k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.callInd fn bs args k) = false := by
  cases allowTables <;> rfl

@[t_step_simp] theorem TFlat.supportsSourceWith_stackalloc {target : LegalTarget}
    {allowTables : Bool} {rs ts : List Ty} {size align : Nat} {body k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.stackalloc size align ts body k) = true ↔
      ts.all target.supportsTy = true ∧
        TFlat.supportsSourceWith target allowTables body = true ∧
        TFlat.supportsSourceWith target allowTables k = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, t_step_simp]

@[t_step_simp] theorem TFlat.supportsSourceWith_jnz {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {c : Arg K .bool} {t e : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.jnz c t e) = true ↔
      TFlat.supportsSourceWith target allowTables t = true ∧
        TFlat.supportsSourceWith target allowTables e = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, t_step_simp]

@[t_step_simp] theorem TFlat.supportsSourceWith_jump {target : LegalTarget} {allowTables : Bool}
    {rs ts : List Ty} {j : Nat} {args : Tup (Arg K) ts} :
    TFlat.supportsSourceWith target allowTables (.jump (rs := rs) j args) =
      ts.all target.supportsTy := by
  cases allowTables <;> rfl

@[t_step_simp] theorem TFlat.supportsSourceWith_ret {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {vs : Tup (Arg K) rs} :
    TFlat.supportsSourceWith target allowTables (.ret vs) = rs.all target.supportsTy := by
  cases allowTables <;> rfl

@[t_step_simp] theorem TFlat.supportsSourceWith_exit {target : LegalTarget} {allowTables : Bool}
    {rs as : List Ty} {f : Sym} {args : Tup (Arg K) as} :
    TFlat.supportsSourceWith target allowTables (.exit (rs := rs) f args) =
      as.all target.supportsTy := by
  cases allowTables <;> rfl

@[t_step_simp] theorem TFlat.supportsSourceWith_hlt {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} :
    TFlat.supportsSourceWith target allowTables (.hlt : TFlat rs) = true := by
  cases allowTables <;> rfl

@[t_step_simp] theorem TFlat.supportsSourceWith_group {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} {sig : List (List Ty)} {bs : TBlocks rs sig} {k : TFlat rs} :
    TFlat.supportsSourceWith target allowTables (.group bs k) = true ↔
      sig.all (·.all target.supportsTy) = true ∧
        TBlocks.supportsSourceWith target allowTables bs = true ∧
        TFlat.supportsSourceWith target allowTables k = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, TBlocks.supportsSourceWith, t_step_simp]

@[t_step_simp] theorem TBlocks.supportsSourceWith_nil {target : LegalTarget} {allowTables : Bool}
    {rs : List Ty} :
    TBlocks.supportsSourceWith target allowTables (.nil : TBlocks rs []) = true := by
  cases allowTables <;> rfl

@[t_step_simp] theorem TBlocks.supportsSourceWith_cons {target : LegalTarget} {allowTables : Bool}
    {rs ts : List Ty} {sig : List (List Ty)} {b : TFlat rs} {bs : TBlocks rs sig} :
    TBlocks.supportsSourceWith target allowTables (.cons (ts := ts) b bs) = true ↔
      (ts.all target.supportsTy = true ∧ TFlat.supportsSourceWith target allowTables b = true) ∧
        TBlocks.supportsSourceWith target allowTables bs = true := by
  cases allowTables <;> simp [TFlat.supportsSourceWith, TBlocks.supportsSourceWith, t_step_simp]

/-! ## 3. `TFlat.isLegal` `[t_step_simp]` Rules & `LegalCheck*` Combinators -/

@[t_step_simp] theorem checkLegalArg_imm (Γ : List (Ty × VarKind)) {t : Ty} (c : Val t) :
    checkLegalArg Γ t (.imm c) = true := rfl

@[t_step_simp] theorem checkLegalArgs_nil (Γ : List (Ty × VarKind)) :
    checkLegalArgs Γ (ts := []) () = true := rfl

@[t_step_simp ↓] theorem checkLegalArgs_cons_eq_true (Γ : List (Ty × VarKind)) {t : Ty}
    {ts : List Ty} (a : Arg K t) (as : Tup (Arg K) ts) :
    checkLegalArgs Γ (ts := t :: ts) (a, as) = true ↔
      checkLegalArg Γ t a = true ∧ checkLegalArgs Γ as = true := by
  dsimp only [checkLegalArgs]; exact Bool.and_eq_true_iff

@[t_step_simp ↓] theorem TFlat.isLegal_roAddr_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty} {sym : Sym} {k : TFlat rs} :
    (TFlat.roAddr sym k).isLegal target Γ Δ = true ↔
      target.isLegalTy i64 = true ∧ k.isLegal target ((i64, .normal) :: Γ) Δ = true := by
  dsimp only [TFlat.isLegal]; exact Bool.and_eq_true_iff

@[t_step_simp ↓] theorem TFlat.isLegal_fnAddr_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty} {sym : Sym} {k : TFlat rs} :
    (TFlat.fnAddr sym k).isLegal target Γ Δ = true ↔
      target.isLegalTy i64 = true ∧ k.isLegal target ((i64, .normal) :: Γ) Δ = true := by
  dsimp only [TFlat.isLegal]; exact Bool.and_eq_true_iff

@[t_step_simp ↓] theorem TFlat.isLegal_load_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty}
    {t : Ty} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.load t a k).isLegal target Γ Δ = true ↔
      target.isLegalTy t = true ∧ checkLegalArg Γ i64 a = true ∧
        k.isLegal target ((t, .normal) :: Γ) Δ = true := by
  dsimp only [TFlat.isLegal]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp ↓] theorem TFlat.isLegal_store_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.store v a k).isLegal target Γ Δ = true ↔
      target.isLegalTy t = true ∧ checkLegalArg Γ t v = true ∧ checkLegalArg Γ i64 a = true ∧
        k.isLegal target Γ Δ = true := by
  dsimp only [TFlat.isLegal]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp ↓] theorem TFlat.isLegal_call_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs as : List Ty}
    {f : Sym} {bs : List Ty} {hint : InlineHint} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.call f bs (hint := hint) args k).isLegal target Γ Δ = true ↔
      target.isLegalSig as = true ∧ target.isLegalSig bs = true ∧ checkLegalArgs Γ args = true ∧
        k.isLegal target (pushNormal bs Γ) Δ = true := by
  dsimp only [TFlat.isLegal]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp ↓] theorem TFlat.isLegal_callTable_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs as : List Ty}
    {tbl : CallTable} {bs : List Ty} {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.callTable tbl bs idx args k).isLegal target Γ Δ = true ↔
      target.isLegalTy i32 = true ∧ target.isLegalSig as = true ∧ target.isLegalSig bs = true ∧
        checkLegalArg Γ i32 idx = true ∧ checkLegalArgs Γ args = true ∧
        k.isLegal target (pushNormal bs Γ) Δ = true := by
  dsimp only [TFlat.isLegal]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp ↓] theorem TFlat.isLegal_callInd_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs as : List Ty}
    {fn : Arg K i64} {bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.callInd fn bs args k).isLegal target Γ Δ = true ↔
      target.isLegalTy i64 = true ∧ target.isLegalSig as = true ∧ target.isLegalSig bs = true ∧
        checkLegalArg Γ i64 fn = true ∧ checkLegalArgs Γ args = true ∧
        k.isLegal target (pushNormal bs Γ) Δ = true := by
  dsimp only [TFlat.isLegal]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp ↓] theorem TFlat.isLegal_stackalloc_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty}
    {size align : Nat} {ts : List Ty} {body k : TFlat rs} :
    (TFlat.stackalloc size align ts body k).isLegal target Γ Δ = true ↔
      target.isLegalTy i64 = true ∧ target.isLegalSig ts = true ∧
        body.isLegal target ((i64, .normal) :: Γ) [ts] = true ∧
        k.isLegal target (pushNormal ts Γ) Δ = true := by
  dsimp only [TFlat.isLegal]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp ↓] theorem TFlat.isLegal_jnz_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty}
    {c : Arg K .bool} {t e : TFlat rs} :
    (TFlat.jnz c t e).isLegal target Γ Δ = true ↔
      checkLegalArg Γ .bool c = true ∧ t.isLegal target Γ Δ = true ∧
        e.isLegal target Γ Δ = true := by
  dsimp only [TFlat.isLegal]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp ↓] theorem TFlat.isLegal_jump_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs ts : List Ty}
    {j : Nat} {args : Tup (Arg K) ts} :
    (TFlat.jump (rs := rs) j args).isLegal target Γ Δ = true ↔
      target.isLegalSig ts = true ∧ listGet? Δ j = some ts ∧ checkLegalArgs Γ args = true := by
  dsimp only [TFlat.isLegal]
  simp only [Bool.and_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  cases h : listGet? Δ j with
  | none => simp
  | some ts' =>
    cases hdec : listTyDecEq ts' ts with
    | isFalse hne => simp [hdec]; exact hne
    | isTrue heq => subst heq; simp [hdec]

@[t_step_simp ↓] theorem TFlat.isLegal_ret_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty} {vs : Tup (Arg K) rs} :
    (TFlat.ret vs).isLegal target Γ Δ = true ↔
      target.isLegalSig rs = true ∧ checkLegalArgs Γ vs = true := by
  dsimp only [TFlat.isLegal]; exact Bool.and_eq_true_iff

@[t_step_simp ↓] theorem TFlat.isLegal_exit_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs as : List Ty}
    {f : Sym} {args : Tup (Arg K) as} :
    (TFlat.exit (rs := rs) f args).isLegal target Γ Δ = true ↔
      target.isLegalSig as = true ∧ checkLegalArgs Γ args = true := by
  dsimp only [TFlat.isLegal]; exact Bool.and_eq_true_iff

@[t_step_simp] theorem TFlat.isLegal_hlt {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty} :
    (TFlat.hlt : TFlat rs).isLegal target Γ Δ = true := rfl

@[t_step_simp ↓] theorem TFlat.isLegal_group_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty}
    {sig : List (List Ty)} {bs : TBlocks rs sig} {k : TFlat rs} :
    (TFlat.group bs k).isLegal target Γ Δ = true ↔
      sig.all target.isLegalSig = true ∧
        bs.isLegal target Γ (pushTypes sig Δ) = true ∧
        k.isLegal target Γ (pushTypes sig Δ) = true := by
  dsimp only [TFlat.isLegal]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp] theorem TBlocks.isLegal_nil {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty} :
    (TBlocks.nil : TBlocks rs []).isLegal target Γ Δ = true := rfl

@[t_step_simp ↓] theorem TBlocks.isLegal_cons_eq_true {target : LegalTarget}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs ts : List Ty}
    {sig : List (List Ty)} {b : TFlat rs} {bs : TBlocks rs sig} :
    (TBlocks.cons (ts := ts) b bs).isLegal target Γ Δ = true ↔
      target.isLegalSig ts = true ∧ b.isLegal target (pushNormal ts Γ) Δ = true ∧
        bs.isLegal target Γ Δ = true := by
  dsimp only [TBlocks.isLegal]; simp only [Bool.and_eq_true, and_assoc]

/-- Block-list reconstruction for `TBlocks.isLegal` from pointwise member legality. -/
theorem toTBlocks_isLegal_of_forall (target : LegalTarget) {rs : List Ty}
    {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig),
      (∀ ts (i : Member ts sig),
        target.isLegalSig ts = true ∧
        (toTFlat (bs.get i (Tup.levels ts Γ.length)) (Γ.length + ts.length) Δ.length).isLegal
          target (pushNormal ts Γ) Δ = true) →
      (toTBlocks bs Γ.length Δ.length).isLegal target Γ Δ = true
  | [], .nil, _ => rfl
  | ts :: _, .cons _ bs, h => by
    dsimp only [toTBlocks]
    rw [TBlocks.isLegal_cons_eq_true]
    have h0 := h ts .here
    exact ⟨h0.1, h0.2, toTBlocks_isLegal_of_forall target bs fun ts' i => h ts' (.there i)⟩

/-- Invert membership in a mapped list `xs.map f` back to an original `Member` witness. -/
theorem member_map_inv {α β : Type} (f : α → β) :
    ∀ {xs : List α} {b : β} (i' : Member b (xs.map f)),
      ∃ a, ∃ (i : Member a xs), b = f a ∧ HEq i' (Member.map f i)
  | [], _, i' => nomatch i'
  | a :: _, _, .here => ⟨a, .here, rfl, HEq.rfl⟩
  | _ :: xs, _, .there j => by
    obtain ⟨a0, i0, rfl, hij⟩ := member_map_inv f j
    exact ⟨a0, .there i0, rfl, by cases hij; exact HEq.rfl⟩

theorem isLegalTy_bool (target : LegalTarget) : target.isLegalTy .bool = true := rfl

theorem isLegalTy_bits {target : LegalTarget} {w : Nat} (hw : w ∈ target.bitWidths) :
    target.isLegalTy (.bits w) = true :=
  decide_eq_true hw

theorem isLegalTy_float {target : LegalTarget} {f : Fmt} (hf : f ∈ target.floatFmts) :
    target.isLegalTy (.float f) = true :=
  decide_eq_true hf

theorem isLegalSig_nil (target : LegalTarget) : target.isLegalSig [] = true := rfl

theorem isLegalSig_cons {target : LegalTarget} {t : Ty} {ts : List Ty} :
    target.isLegalSig (t :: ts) = true ↔
      target.isLegalTy t = true ∧ target.isLegalSig ts = true := by
  simp [LegalTarget.isLegalSig]

theorem isLegalOp_of_bool {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a : Bool} (ha : a = true) (h : target.isLegalOp op u = a) :
    target.isLegalOp op u = true :=
  h.trans ha

theorem isLegalOp_of_decide {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u : Bool} {w : Nat} (hw : w ∈ target.bitWidths)
    (h : target.isLegalOp op u = decide (w ∈ target.bitWidths)) :
    target.isLegalOp op u = true :=
  h.trans (decide_eq_true hw)

theorem isLegalOp_of_and2 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b : Bool} (ha : a = true) (hb : b = true)
    (h : target.isLegalOp op u = (a && b)) :
    target.isLegalOp op u = true := by
  rw [h, ha, hb]; rfl

theorem isLegalOp_of_and3 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true)
    (h : target.isLegalOp op u = (a && b && c)) :
    target.isLegalOp op u = true := by
  rw [h, ha, hb, hc]; rfl

theorem isLegalOp_of_and4 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b c d : Bool}
    (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true)
    (h : target.isLegalOp op u = (a && b && c && d)) :
    target.isLegalOp op u = true := by
  rw [h, ha, hb, hc, hd]; rfl

theorem isLegalOp_bitcast {target : LegalTarget} {t u : Ty} {hsz : t.size = u.size}
    {unif : Bool} (ht : target.isLegalTy t = true) (hu : target.isLegalTy u = true)
    (hne : (t != u) = true) :
    target.isLegalOp (.bitcast t u hsz) unif = true := by
  change (target.isLegalTy t && target.isLegalTy u && (t != u)) = true
  rw [ht, hu, hne]; rfl

theorem dite_pred {α : Type} {p : Prop} [Decidable p] {t : p → α} {e : ¬p → α}
    {P : α → Prop} (ht : ∀ h, P (t h)) (he : ∀ h, P (e h)) : P (dite p t e) := by
  by_cases h : p
  · rw [dite_eq_left h]; exact ht h
  · rw [dite_eq_right h]; exact he h

theorem ite_pred {α : Type} {p : Prop} [Decidable p] {t e : α}
    {P : α → Prop} (ht : p → P t) (he : ¬p → P e) : P (if p then t else e) := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ht h
  · rw [ite_eq_right h]; exact he h

theorem dite_isLegal {target : LegalTarget} {Γ : List (Ty × VarKind)} {Δ : List (List Ty)}
    {rs : List Ty} {p : Prop} [Decidable p] {t : p → Expr K KL rs} {e : ¬p → Expr K KL rs}
    (ht : ∀ h, (toTFlat (t h) Γ.length Δ.length).isLegal target Γ Δ = true)
    (he : ∀ h, (toTFlat (e h) Γ.length Δ.length).isLegal target Γ Δ = true) :
    (toTFlat (dite p t e) Γ.length Δ.length).isLegal target Γ Δ = true :=
  dite_pred (P := fun x => (toTFlat x Γ.length Δ.length).isLegal target Γ Δ = true) ht he

theorem ite_isLegal {target : LegalTarget} {Γ : List (Ty × VarKind)} {Δ : List (List Ty)}
    {rs : List Ty} {p : Prop} [Decidable p] {t e : Expr K KL rs}
    (ht : p → (toTFlat t Γ.length Δ.length).isLegal target Γ Δ = true)
    (he : ¬p → (toTFlat e Γ.length Δ.length).isLegal target Γ Δ = true) :
    (toTFlat (if p then t else e) Γ.length Δ.length).isLegal target Γ Δ = true :=
  ite_pred (P := fun x => (toTFlat x Γ.length Δ.length).isLegal target Γ Δ = true) ht he

theorem supportsTy_bool (target : LegalTarget) : target.supportsTy .bool = true := rfl

theorem supportsTy_pair {target : LegalTarget} {a b : Ty} :
    target.supportsTy (.pair a b) = true ↔
      target.supportsTy a = true ∧ target.supportsTy b = true := by
  simp [LegalTarget.supportsTy]

theorem supportsTy_bits_iff {target : LegalTarget} {n : Nat} :
    target.supportsTy (.bits n) = true ↔ (∃ w ∈ target.bitWidths, n ≤ w) ∧ n ≤ 64 := by
  simp [LegalTarget.supportsTy]

theorem supportsTy_float_iff {target : LegalTarget} {f : Fmt} :
    target.supportsTy (.float f) = true ↔ f ∈ target.floatFmts ∧ f.width ≤ 64 := by
  simp [LegalTarget.supportsTy]

theorem valid_mem8 {target : LegalTarget} (hv : target.valid = true) :
    8 ∈ target.bitWidths := by
  simp only [LegalTarget.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.1

theorem valid_mem64 {target : LegalTarget} (hv : target.valid = true) :
    64 ∈ target.bitWidths := by
  simp only [LegalTarget.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.2

theorem valid_bitWidth_spec {target : LegalTarget} (hv : target.valid = true) {w : Nat}
    (hw : w ∈ target.bitWidths) : 0 < w ∧ w % 8 = 0 ∧ w ≤ 64 := by
  simp only [LegalTarget.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hv
  exact ⟨(hv.1.2 w hw).1.1, (hv.1.2 w hw).1.2, (hv.1.2 w hw).2⟩

/-! ## 4. Reusable `ExprSupports` Inductive & Reification Bridge -/

/-- Structural PHOAS witness that every operation, memory access, and signature in `e` lies in
`target`'s legalizable source domain (with `.callTable` governed by `allowTables`). -/
inductive ExprSupports (target : LegalTarget) (allowTables : Bool) :
    {rs : List Ty} → Expr Val Cont rs → Prop
  | let_ {rs ts : List Ty} (op : Op Val ts) (k : Tup Val ts → Expr Val Cont rs) :
    target.supportsOpCode op.code = true →
    (∀ xs, ExprSupports target allowTables (k xs)) →
    ExprSupports target allowTables (.let_ op k)
  | roAddr {rs : List Ty} (sym : Sym) (k : Val i64 → Expr Val Cont rs) :
    (∀ p, ExprSupports target allowTables (k p)) →
    ExprSupports target allowTables (.roAddr sym k)
  | load {rs : List Ty} (t : Ty) (a : Arg Val i64) (k : Val t → Expr Val Cont rs) :
    target.supportsTy t = true → t.bytes ≤ 2 ^ 64 →
    (∀ v, ExprSupports target allowTables (k v)) →
    ExprSupports target allowTables (.load t a k)
  | store {rs : List Ty} {t : Ty} (v : Arg Val t) (a : Arg Val i64) (k : Expr Val Cont rs) :
    target.supportsTy t = true → t.bytes ≤ 2 ^ 64 →
    ExprSupports target allowTables k →
    ExprSupports target allowTables (.store v a k)
  | call {rs as bs : List Ty} {hint : InlineHint} (f : Sym) (args : Tup (Arg Val) as)
      (k : Tup Val bs → Expr Val Cont rs) :
    as.all target.supportsTy = true → bs.all target.supportsTy = true →
    (∀ xs, ExprSupports target allowTables (k xs)) →
    ExprSupports target allowTables (.call f (hint := hint) args k)
  | callTable {rs as bs : List Ty} (tbl : CallTable) (idx : Arg Val i32)
      (args : Tup (Arg Val) as) (k : Tup Val bs → Expr Val Cont rs) :
    allowTables = true → 32 ∈ target.bitWidths →
    as.all target.supportsTy = true → bs.all target.supportsTy = true →
    (∀ xs, ExprSupports target allowTables (k xs)) →
    ExprSupports target allowTables (.callTable tbl idx args k)
  | stackalloc {rs ts : List Ty} (size align : Nat)
      (body : Val i64 → Cont ts → Expr Val Cont rs) (k : Tup Val ts → Expr Val Cont rs) :
    ts.all target.supportsTy = true →
    (∀ p d, ExprSupports target allowTables (body p d)) →
    (∀ xs, ExprSupports target allowTables (k xs)) →
    ExprSupports target allowTables (.stackalloc size align body k)
  | jnz {rs : List Ty} (c : Arg Val .bool) (t e : Expr Val Cont rs) :
    ExprSupports target allowTables t → ExprSupports target allowTables e →
    ExprSupports target allowTables (.jnz c t e)
  | jump {rs ts : List Ty} (j : Cont ts) (args : Tup (Arg Val) ts) :
    ts.all target.supportsTy = true →
    ExprSupports target allowTables (.jump (rs := rs) j args)
  | ret {rs : List Ty} (vs : Tup (Arg Val) rs) :
    rs.all target.supportsTy = true →
    ExprSupports target allowTables (.ret vs)
  | exit {rs as : List Ty} (f : Sym) (args : Tup (Arg Val) as) :
    as.all target.supportsTy = true →
    ExprSupports target allowTables (.exit (rs := rs) f args)
  | hlt {rs : List Ty} :
    ExprSupports target allowTables (.hlt (rs := rs))
  | group {rs : List Ty} {sig : List (List Ty)}
      (bodies : Tup Cont sig → Blocks Val Cont rs sig)
      (k : Tup Cont sig → Expr Val Cont rs) :
    (sig.all (·.all target.supportsTy)) = true →
    (∀ Js {ts} (i : Member ts sig) xs, ExprSupports target allowTables ((bodies Js).get i xs)) →
    (∀ Js, ExprSupports target allowTables (k Js)) →
    ExprSupports target allowTables (.group bodies k)

theorem ExprSupports.mono_allowTables {target : LegalTarget} {rs : List Ty}
    {e : Expr Val Cont rs} (h : ExprSupports target false e) :
    ExprSupports target true e := by
  induction h with
  | let_ op k ho _ ih => exact .let_ op k ho ih
  | roAddr sym k _ ih => exact .roAddr sym k ih
  | load t a k ht hb _ ih => exact .load t a k ht hb ih
  | store v a k ht hb _ ih => exact .store v a k ht hb ih
  | call f args k ha hb _ ih => exact .call f args k ha hb ih
  | callTable _ _ _ _ hf => cases hf
  | stackalloc sz al body k hts _ _ ihb ihk => exact .stackalloc sz al body k hts ihb ihk
  | jnz c t e _ _ iht ihe => exact .jnz c t e iht ihe
  | jump j args hts => exact .jump j args hts
  | ret vs hrs => exact .ret vs hrs
  | exit f args has => exact .exit f args has
  | hlt => exact .hlt
  | group bodies k hsig _ _ ihb ihk => exact .group bodies k hsig ihb ihk

theorem exprSupports_of_wf_toTFlat_with (target : LegalTarget) (allowTables : Bool) :
    {rs : List Ty} → {G : Ctx K Val} → {D : Ctx KL Cont} →
    {eK : Expr K KL rs} → {eV : Expr Val Cont rs} →
    Wf G D eK eV →
    ∀ nv nl,
      TFlat.supportsSourceWith target allowTables (toTFlat eK nv nl) = true →
      ExprSupports target allowTables eV := by
  intro rs G D eK eV hwf
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro nv nl hs
    rcases hop with ⟨_, _⟩
    simp only [t_step_simp] at hs
    exact .let_ _ k₂ hs.1 fun xs => ih (Tup.levels ts nv) xs (nv + ts.length) nl hs.2
  | @roAddr G D sym k₁ k₂ _ ih =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .roAddr sym k₂ fun p => ih nv p (nv + 1) nl hs
  | fnAddr _ _ _ =>
    intro _ _ hs
    simp only [t_step_simp] at hs
    cases hs
  | @load G D t a₁ a₂ k₁ k₂ _ _ ih =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .load t a₂ k₂ hs.1.1 hs.1.2 fun v => ih nv v (nv + 1) nl hs.2
  | @store G D t v₁ v₂ a₁ a₂ k₁ k₂ _ _ _ ih =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .store v₂ a₂ k₂ hs.1.1 hs.1.2 (ih nv nl hs.2)
  | @call G D f as bs _ args₁ args₂ k₁ k₂ _ _ ih =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .call f args₂ k₂ hs.1.1 hs.1.2 fun xs =>
      ih (Tup.levels bs nv) xs (nv + bs.length) nl hs.2
  | @callTable G D tbl as bs idx₁ idx₂ args₁ args₂ k₁ k₂ _ _ _ ih =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .callTable tbl idx₂ args₂ k₂ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 fun xs =>
      ih (Tup.levels bs nv) xs (nv + bs.length) nl hs.2.2.2.2
  | callInd _ _ _ _ =>
    intro _ _ hs
    simp only [t_step_simp] at hs
    cases hs
  | @stackalloc G D size align ts body₁ body₂ k₁ k₂ _ _ ihb ihk =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .stackalloc size align body₂ k₂ hs.1
      (fun p d => ihb nv p 0 d (nv + 1) 1 hs.2.1)
      (fun xs => ihk (Tup.levels ts nv) xs (nv + ts.length) nl hs.2.2)
  | @jnz G D c₁ c₂ t₁ t₂ e₁ e₂ _ _ _ iht ihe =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .jnz c₂ t₂ e₂ (iht nv nl hs.1) (ihe nv nl hs.2)
  | @jump G D ts j₁ j₂ args₁ args₂ _ _ =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .jump (rs := rs) j₂ args₂ hs
  | @ret G D vs₁ vs₂ _ =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .ret vs₂ hs
  | @exit G D f as args₁ args₂ _ =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    exact .exit (rs := rs) f args₂ hs
  | hlt =>
    intro _ _ _
    exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro nv nl hs
    simp only [t_step_simp] at hs
    refine .group b₂ k₂ hs.1 (fun Js ts i xs => ?_)
      (fun Js => ihk (Tup.levels sig nl) Js nv (nl + sig.length) hs.2.2)
    exact ihb (Tup.levels sig nl) Js i (Tup.levels ts nv) xs (nv + ts.length) (nl + sig.length)
      (toTBlocks_supportsSourceWith_get target allowTables nv (nl + sig.length)
        (b₁ (Tup.levels sig nl)) hs.2.1 i)

theorem exprSupports_of_reify_with (target : LegalTarget) (allowTables : Bool) {as rs : List Ty}
    (f : Func as rs) (hf : f.Wf)
    (hsupp : Func.supportsSourceWith target allowTables f = true) (xs : Tup Val as) :
    ExprSupports target allowTables (f Val Cont xs) := by
  cases allowTables with
  | false =>
    simp only [Func.supportsSourceWith, Bool.false_eq_true, ↓reduceIte, Func.supportsSource,
      Bool.and_eq_true] at hsupp
    exact exprSupports_of_wf_toTFlat_with target false
      (hf K Val KL Cont (Tup.levels as 0) xs) as.length 0 hsupp.2
  | true =>
    simp only [Func.supportsSourceWith, ↓reduceIte, Func.supportsSourceTables,
      Bool.and_eq_true] at hsupp
    exact exprSupports_of_wf_toTFlat_with target true
      (hf K Val KL Cont (Tup.levels as 0) xs) as.length 0 hsupp.2

theorem exprSupports_of_reify (target : LegalTarget) {as rs : List Ty}
    (f : Func as rs) (hf : f.Wf) (hsupp : f.supportsSource target = true) (xs : Tup Val as) :
    ExprSupports target false (f Val Cont xs) :=
  exprSupports_of_reify_with target false f hf hsupp xs

theorem exprSupports_of_reify_tables (target : LegalTarget) {as rs : List Ty}
    (f : Func as rs) (hf : f.Wf) (hsupp : f.supportsSourceTables target = true) (xs : Tup Val as) :
    ExprSupports target true (f Val Cont xs) :=
  exprSupports_of_reify_with target true f hf hsupp xs

/-! ## 5. `legalSig`, `legalPost` / `legalXPost`, `EnvRefines`, & `legalExpr` Helpers -/

theorem legalSig_nil (target : LegalTarget) : target.legalSig [] = [] := rfl

theorem legalSig_cons (target : LegalTarget) (t : Ty) (ts : List Ty) :
    target.legalSig (t :: ts) = target.legalTys t ++ target.legalSig ts := rfl

theorem legalSig_append (target : LegalTarget) :
    ∀ (as bs : List Ty), target.legalSig (as ++ bs) = target.legalSig as ++ target.legalSig bs
  | [], _ => rfl
  | t :: as, bs => by
    simp only [List.cons_append, legalSig_cons, legalSig_append target as bs, List.append_assoc]

theorem legalPost_of_post {target : LegalTarget} {rs : List Ty} {Q : Post rs}
    {xs : Tup Val rs} {m : Mem 64} (h : Q xs m) :
    legalPost target Q (encodeTup target rs xs) m :=
  ⟨xs, rfl, h⟩

theorem legalPost_mono {target : LegalTarget} {rs : List Ty} {Q₁ Q₂ : Post rs}
    (hQ : ∀ xs m, Q₁ xs m → Q₂ xs m) {ys : Tup Val (target.legalSig rs)} {m : Mem 64}
    (h : legalPost target Q₁ ys m) : legalPost target Q₂ ys m :=
  let ⟨xs, hxs, hq⟩ := h; ⟨xs, hxs, hQ xs m hq⟩

theorem legalXPost_of_xpost {target : LegalTarget} {X : XPost} {g : Sym} {cs : List Ty}
    {xs : Tup Val cs} {m : Mem 64} (h : X g cs xs m) :
    legalXPost target X g (target.legalSig cs) (encodeTup target cs xs) m :=
  ⟨cs, rfl, xs, rfl, h⟩

theorem legalXPost_mono {target : LegalTarget} {X₁ X₂ : XPost}
    (hX : ∀ g cs xs m, X₁ g cs xs m → X₂ g cs xs m)
    {g : Sym} {cs' : List Ty} {ys : Tup Val cs'} {m : Mem 64}
    (h : legalXPost target X₁ g cs' ys m) : legalXPost target X₂ g cs' ys m :=
  let ⟨cs, hcs, xs, hxs, hx⟩ := h; ⟨cs, hcs, xs, hxs, hX g cs xs m hx⟩

theorem envRefines_legalEnv (target : LegalTarget) (Γ : Env) :
    EnvRefines target Γ (legalEnv target Γ) :=
  fun _ as bs xs _ P E h =>
    ⟨as, bs, rfl, rfl, xs, P, E, rfl, fun _ _ hr => hr, fun _ _ _ _ hx => hx, h⟩

theorem envRefines_mono_tgt {target : LegalTarget} {Γsrc Γ₁ Γ₂ : Env}
    (hR : EnvRefines target Γsrc Γ₁)
    (hSub : ∀ f as bs xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X) :
    EnvRefines target Γsrc Γ₂ :=
  fun f as bs xs m P E h => hSub _ _ _ _ _ _ _ (hR f as bs xs m P E h)

theorem legalExpr_let (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs ts : List Ty} (op : Op (LVar target V) ts) (k : Tup (LVar target V) ts →
      Expr (LVar target V) (LLab target L) rs) (allowTables : Bool := false)
    (allowCallInd : Bool := false) :
    legalExpr target (.let_ op k) allowTables allowCallInd =
      legalOp target op fun res => legalExpr target (k res) allowTables allowCallInd := rfl

theorem legalExpr_call (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} {hint : InlineHint} (f : Sym) (args : Tup (Arg (LVar target V)) as)
    (k : Tup (LVar target V) bs → Expr (LVar target V) (LLab target L) rs)
    (allowTables : Bool := false) (allowCallInd : Bool := false) :
    legalExpr target (.call f (bs := bs) (hint := hint) args k) allowTables allowCallInd =
      .call f (as := target.legalSig as) (bs := target.legalSig bs) (hint := hint)
        (joinArgs target args) fun res =>
          legalExpr target (k (splitParams target bs res)) allowTables allowCallInd := rfl

theorem legalExpr_jnz (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (c : Arg (LVar target V) .bool)
    (t e : Expr (LVar target V) (LLab target L) rs) (allowTables : Bool := false)
    (allowCallInd : Bool := false) :
    legalExpr target (.jnz c t e) allowTables allowCallInd =
      .jnz (legalArg target c).1 (legalExpr target t allowTables allowCallInd)
        (legalExpr target e allowTables allowCallInd) := rfl

theorem legalExpr_jump (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs ts : List Ty} (j : LLab target L ts) (args : Tup (Arg (LVar target V)) ts)
    (allowTables : Bool := false) (allowCallInd : Bool := false) :
    legalExpr target (.jump (rs := rs) j args) allowTables allowCallInd =
      .jump j (joinArgs target args) := rfl

theorem legalExpr_ret (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (vs : Tup (Arg (LVar target V)) rs) (allowTables : Bool := false)
    (allowCallInd : Bool := false) :
    legalExpr target (L := L) (.ret vs) allowTables allowCallInd =
      .ret (joinArgs target vs) := rfl

theorem legalExpr_exit (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs as : List Ty} (f : Sym) (args : Tup (Arg (LVar target V)) as)
    (allowTables : Bool := false) (allowCallInd : Bool := false) :
    legalExpr target (L := L) (.exit (rs := rs) f args) allowTables allowCallInd =
      .exit f (as := target.legalSig as) (joinArgs target args) := rfl

theorem legalExpr_hlt (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (allowTables : Bool := false) (allowCallInd : Bool := false) :
    legalExpr target (.hlt : Expr (LVar target V) (LLab target L) rs) allowTables allowCallInd =
      .hlt := rfl

theorem legalExpr_group (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} {sig : List (List Ty)}
    (bodies : Tup (LLab target L) sig → Blocks (LVar target V) (LLab target L) rs sig)
    (k : Tup (LLab target L) sig → Expr (LVar target V) (LLab target L) rs)
    (allowTables : Bool := false) (allowCallInd : Bool := false) :
    legalExpr target (.group bodies k) allowTables allowCallInd =
      .group (sig := sig.map target.legalSig)
        (fun Js =>
          legalBlocks target (bodies (tupLiftMap target.legalSig L Js)) allowTables allowCallInd)
        (fun Js =>
          legalExpr target (k (tupLiftMap target.legalSig L Js)) allowTables allowCallInd) := rfl

theorem legalBlocks_nil (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (allowTables : Bool := false) (allowCallInd : Bool := false) :
    legalBlocks target (.nil : Blocks (LVar target V) (LLab target L) rs [])
        allowTables allowCallInd = .nil := rfl

theorem legalBlocks_cons (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs ts : List Ty} {sig : List (List Ty)}
    (b : Tup (LVar target V) ts → Expr (LVar target V) (LLab target L) rs)
    (bs : Blocks (LVar target V) (LLab target L) rs sig) (allowTables : Bool := false)
    (allowCallInd : Bool := false) :
    legalBlocks target (.cons b bs) allowTables allowCallInd =
      .cons (fun xs => legalExpr target (b (splitParams target ts xs)) allowTables allowCallInd)
        (legalBlocks target bs allowTables allowCallInd) := rfl

end LegalPassKit

end LeanQbe.T
