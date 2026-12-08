module

public import LeanQbe.T.Notation
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Wf

/-!
# Generic `n`-Limb Memory Combinators and Aliasing Specs (`FiatCrypto.Kit.LimbMem`)

Generic `loadNK` and `storeNK` / `storeArgsK` CPS combinators over `array64` with
`loadNK_spec` and `storeNK_spec` for arbitrary `n`, plus `Spec.or`-combined four-layout
aliasing wrappers (`disjoint`, `out = a`, `out = b`, `out = a = b`) and two-layout unary
aliasing wrappers (`disjoint`, `out = a`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Kit

open LeanQbe.T Std.ExtHashMap LeanQbe.T.ProofUtil

/-! ## 1. Generic `n`-Limb Load & Store Combinators -/

/-- Load `n` consecutive 64-bit limbs starting at `p + 8 * off`, passing the list in order. -/
@[expose] public def loadNKFrom {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) : (off n : Nat) → (List (V i64) → Expr V L rs) → Expr V L rs
  | _, 0, k => k []
  | off, n + 1, k =>
    if off == 0 then
      .load i64 (.var p) fun x =>
        loadNKFrom p (off + 1) n fun xs => k (x :: xs)
    else
      .let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 (8 * off)), ())) fun (addr, ()) =>
      .load i64 (.var addr) fun x =>
        loadNKFrom p (off + 1) n fun xs => k (x :: xs)

/-- Load `n` consecutive 64-bit limbs from `p`. -/
@[expose] public def loadNK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (p : V i64) (k : List (V i64) → Expr V L rs) : Expr V L rs :=
  loadNKFrom p 0 n k

/-- Store a list of `Arg V i64` limbs starting at `p + 8 * off`. -/
@[expose] public def storeArgsFromK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) : Nat → List (Arg V i64) → Expr V L rs → Expr V L rs
  | _, [], k => k
  | off, a :: rest, k =>
    if off == 0 then
      .store a (.var p) (storeArgsFromK p (off + 1) rest k)
    else
      .let_ (Op.mk (.add i64) (.var p, .imm (BitVec.ofNat 64 (8 * off)), ())) fun (addr, ()) =>
      .store a (.var addr) (storeArgsFromK p (off + 1) rest k)

/-- Store a list of `Arg V i64` limbs starting at `p`. -/
@[expose] public def storeArgsK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) (args : List (Arg V i64)) (k : Expr V L rs) : Expr V L rs :=
  storeArgsFromK p 0 args k

/-- Store a list of `V i64` limb variables starting at `p`. -/
@[expose] public def storeNK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) (xs : List (V i64)) (k : Expr V L rs) : Expr V L rs :=
  storeArgsFromK p 0 (xs.map Arg.var) k

/-- Void 2-pointer call helper `(a, b)`. -/
@[expose] public def callVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (.var a, .var b, ()) (fun _ => k)

/-- Void 3-pointer call helper `(a, b, c)`. -/
@[expose] public def callVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64]) (bs := []) callee (.var a, .var b, .var c, ()) (fun _ => k)

/-- Void 4-pointer/scalar call helper `(a, b, c, d)`. -/
@[expose] public def callVoid4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c d : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64, i64]) (bs := []) callee
    (.var a, .var b, .var c, .var d, ()) (fun _ => k)

/-! ## 2. `loadNK_spec` and `storeNK_spec` -/

private theorem bv64_add_8mul_succ (p : BitVec 64) (off : Nat) :
    p + BitVec.ofNat 64 (8 * off) + 8 = p + BitVec.ofNat 64 (8 * (off + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  grind

private theorem loadNKFrom_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} :
    ∀ (off n : Nat) (xs : List (BitVec 64)) {R : Mem 64 → Prop}
      {k : List (BitVec 64) → Expr Val Cont rs},
      xs.length = n →
      (array64 (p + BitVec.ofNat 64 (8 * off)) xs ⋆ R) m →
      wp Γ Q X (k xs) m →
      wp Γ Q X (loadNKFrom p off n k) m
  | _, 0, [], _, _, _, _, hk => hk
  | _, 0, _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _, _ + 1, [], _, _, hlen, _, _ => by simp at hlen
  | off, n + 1, x :: rest, R, k, hlen, hm, hk => by
    have hlen' : rest.length = n := by simp at hlen; omega
    rw [array64_cons, sep_assoc] at hm
    have hload : loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some x := loadVal_cell64 hm
    have hmRest : (array64 (p + BitVec.ofNat 64 (8 * (off + 1))) rest ⋆
        (cell64 (p + BitVec.ofNat 64 (8 * off)) x ⋆ R)) m := by
      rw [← bv64_add_8mul_succ]; exact sep_ac hm
    unfold loadNKFrom
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
      rw [h0] at hload
      exact ⟨x, hload, loadNKFrom_spec 1 n rest hlen' hmRest hk⟩
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      t_wp_unfold
      exact ⟨x, hload, loadNKFrom_spec (off + 1) n rest hlen' hmRest hk⟩

/-- Generic `n`-limb load rule over `array64 p xs`. -/
public theorem loadNK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {n : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : List (BitVec 64) → Expr Val Cont rs}
    (hlen : xs.length = n) (hm : (array64 p xs ⋆ R) m) (hk : wp Γ Q X (k xs) m) :
    wp Γ Q X (loadNK n p k) m := by
  have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
  exact loadNKFrom_spec 0 n xs hlen (h0.symm ▸ hm) hk

private theorem storeArgsFromK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} :
    ∀ (off : Nat) (old : List (BitVec 64)) (args : List (Arg Val i64))
      {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs},
      old.length = args.length →
      (array64 (p + BitVec.ofNat 64 (8 * off)) old ⋆ R) m →
      (∀ m', (array64 (p + BitVec.ofNat 64 (8 * off)) (args.map Arg.val) ⋆ R) m' →
        wp Γ Q X k m') →
      wp Γ Q X (storeArgsFromK p off args k) m
  | _, [], [], _, _, _, _, hm, hk => hk _ hm
  | _, [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | off, o :: orest, a :: arest, R, m, k, hlen, hm, hk => by
    have hlen' : orest.length = arest.length := by simp at hlen; omega
    rw [array64_cons, sep_assoc] at hm
    obtain ⟨hstOk, hm1⟩ := store_cell64 a.val hm
    have hm1Rest : (array64 (p + BitVec.ofNat 64 (8 * (off + 1))) orest ⋆
        (cell64 (p + BitVec.ofNat 64 (8 * off)) a.val ⋆ R))
        (storeMem m i64 (p + BitVec.ofNat 64 (8 * off)) a.val) := by
      rw [← bv64_add_8mul_succ]; exact sep_ac hm1
    have hcont : wp Γ Q X (storeArgsFromK p (off + 1) arest k)
        (storeMem m i64 (p + BitVec.ofNat 64 (8 * off)) a.val) := by
      refine storeArgsFromK_spec (off + 1) orest arest hlen' hm1Rest fun m' hm' => hk m' ?_
      rw [List.map_cons, array64_cons, sep_assoc, bv64_add_8mul_succ]
      exact sep_ac hm'
    unfold storeArgsFromK
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
      rw [h0] at hstOk hcont
      exact ⟨hstOk, hcont⟩
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      t_wp_unfold
      exact ⟨hstOk, hcont⟩

/-- Generic `n`-limb `Arg`-list store rule over `array64 p old`. -/
public theorem storeArgsK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {old : List (BitVec 64)} {args : List (Arg Val i64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hlen : old.length = args.length) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', (array64 p (args.map Arg.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeArgsK p args k) m := by
  have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
  exact storeArgsFromK_spec 0 old args hlen (h0.symm ▸ hm) (fun m' hm' => hk m' (h0 ▸ hm'))

/-- Generic `n`-limb variable-list store rule over `array64 p old`. -/
public theorem storeNK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {old xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hlen : old.length = xs.length) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', (array64 p xs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeNK p xs k) m := by
  refine storeArgsK_spec (by simp [hlen]) hm fun m' hm' => hk m' ?_
  have hmap : (xs.map (Arg.var (V := Val) (t := i64))).map Arg.val = xs := by
    clear hlen hk hm'
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, Arg.val]
      exact congrArg (x :: ·) ih
  rwa [hmap] at hm'

/-! ## 3. Four-Layout Aliasing Specs (`Spec.or`) -/

/-- Disjoint layout `(out, pa, pb)` for an `n`-limb binary kernel. -/
@[expose] public def binDisjointSpec (n : Nat)
    (Pre : List (BitVec 64) → List (BitVec 64) → Prop)
    (Post : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [] :=
  fun (out, pa, pb, ()) m Q _ =>
    ∃ (as bs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = n ∧ bs.length = n ∧ out0.length = n ∧
      Pre as bs ∧
      (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = n → Post as bs rs →
        (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m' → Q () m'

/-- In-place `out = pa` layout for an `n`-limb binary kernel. -/
@[expose] public def binAliasASpec (n : Nat)
    (Pre : List (BitVec 64) → List (BitVec 64) → Prop)
    (Post : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [] :=
  fun (out, pa, pb, ()) m Q _ =>
    out = pa ∧
    ∃ (as bs : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = n ∧ bs.length = n ∧
      Pre as bs ∧
      (array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = n → Post as bs rs →
        (array64 pa rs ⋆ array64 pb bs ⋆ R) m' → Q () m'

/-- In-place `out = pb` layout for an `n`-limb binary kernel. -/
@[expose] public def binAliasBSpec (n : Nat)
    (Pre : List (BitVec 64) → List (BitVec 64) → Prop)
    (Post : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [] :=
  fun (out, pa, pb, ()) m Q _ =>
    out = pb ∧
    ∃ (as bs : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = n ∧ bs.length = n ∧
      Pre as bs ∧
      (array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = n → Post as bs rs →
        (array64 pa as ⋆ array64 pb rs ⋆ R) m' → Q () m'

/-- Fully aliased `out = pa = pb` layout for an `n`-limb binary kernel. -/
@[expose] public def binAliasABSpec (n : Nat)
    (Pre : List (BitVec 64) → List (BitVec 64) → Prop)
    (Post : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [] :=
  fun (out, pa, pb, ()) m Q _ =>
    out = pa ∧ pb = pa ∧
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = n ∧
      Pre as as ∧
      (array64 pa as ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = n → Post as as rs →
        (array64 pa rs ⋆ R) m' → Q () m'

/-- Combined four-layout specification (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) via `Spec.or`. -/
@[expose] public def binAllLayoutsSpec (n : Nat)
    (Pre : List (BitVec 64) → List (BitVec 64) → Prop)
    (Post : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64] [] :=
  Spec.or (binDisjointSpec n Pre Post)
    (Spec.or (binAliasASpec n Pre Post)
      (Spec.or (binAliasBSpec n Pre Post) (binAliasABSpec n Pre Post)))

/-- Disjoint layout `(out, pa)` for an `n`-limb unary kernel. -/
@[expose] public def unaryDisjointSpec (n : Nat)
    (Pre : List (BitVec 64) → Prop)
    (Post : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64] [] :=
  fun (out, pa, ()) m Q _ =>
    ∃ (as out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = n ∧ out0.length = n ∧
      Pre as ∧
      (array64 out out0 ⋆ array64 pa as ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = n → Post as rs →
        (array64 out rs ⋆ array64 pa as ⋆ R) m' → Q () m'

/-- In-place `out = pa` layout for an `n`-limb unary kernel. -/
@[expose] public def unaryAliasSpec (n : Nat)
    (Pre : List (BitVec 64) → Prop)
    (Post : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64] [] :=
  fun (out, pa, ()) m Q _ =>
    out = pa ∧
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = n ∧
      Pre as ∧
      (array64 pa as ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = n → Post as rs →
        (array64 pa rs ⋆ R) m' → Q () m'

/-- Combined two-layout unary specification (`disjoint ∨ out=a`) via `Spec.or`. -/
@[expose] public def unaryAllLayoutsSpec (n : Nat)
    (Pre : List (BitVec 64) → Prop)
    (Post : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64] [] :=
  Spec.or (unaryDisjointSpec n Pre Post) (unaryAliasSpec n Pre Post)

/-- Discharge all four binary aliasing layouts from one memory-read-only core lemma. -/
public theorem binAllLayouts_prove {Γ : Env} {f : Func [i64, i64, i64] []} {n : Nat}
    {Pre : List (BitVec 64) → List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hcore : ∀ (out pa pb : BitVec 64) (as bs out0 : List (BitVec 64))
      (Rout : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost)
      (has : as.length = n) (hbs : bs.length = n), out0.length = n →
      Pre as bs →
      (∀ (i : Nat) (hi : i < n),
        loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi))) →
      (∀ (i : Nat) (hi : i < n),
        loadVal m i64 (pb + BitVec.ofNat 64 (8 * i)) = some (bs[i]'(hbs ▸ hi))) →
      (array64 out out0 ⋆ Rout) m →
      (∀ (rs : List (BitVec 64)) m', rs.length = n → Rel as bs rs →
        (array64 out rs ⋆ Rout) m' → Q () m') →
      Func.wp Γ f (out, pa, pb, ()) m Q X) :
    ∀ args m Q X, binAllLayoutsSpec n Pre Rel args m Q X → Func.wp Γ f args m Q X := by
  refine Spec.impl_or ?_ (Spec.impl_or ?_ (Spec.impl_or ?_ ?_))
  · rintro ⟨out, pa, pb, ⟨⟩⟩ m Q X ⟨as, bs, out0, R, has, hbs, hout0, hpre, hm, hQ⟩
    refine hcore out pa pb as bs out0 (array64 pa as ⋆ array64 pb bs ⋆ R) m Q X
      has hbs hout0 hpre
      (fun i hi => loadVal_array64 (i := i) (R := array64 out out0 ⋆ array64 pb bs ⋆ R)
        (has ▸ hi) (sep_ac hm))
      (fun i hi => loadVal_array64 (i := i) (R := array64 out out0 ⋆ array64 pa as ⋆ R)
        (hbs ▸ hi) (sep_ac hm))
      (sep_ac hm) (fun rs m' hrs hpost hm' => hQ rs m' hrs hpost (sep_ac hm'))
  · rintro ⟨out, pa, pb, ⟨⟩⟩ m Q X ⟨rfl, as, bs, R, has, hbs, hpre, hm, hQ⟩
    refine hcore out out pb as bs as (array64 pb bs ⋆ R) m Q X
      has hbs has hpre
      (fun i hi => loadVal_array64 (i := i) (R := array64 pb bs ⋆ R)
        (has ▸ hi) (sep_ac hm))
      (fun i hi => loadVal_array64 (i := i) (R := array64 out as ⋆ R)
        (hbs ▸ hi) (sep_ac hm))
      (sep_ac hm) (fun rs m' hrs hpost hm' => hQ rs m' hrs hpost (sep_ac hm'))
  · rintro ⟨out, pa, pb, ⟨⟩⟩ m Q X ⟨rfl, as, bs, R, has, hbs, hpre, hm, hQ⟩
    refine hcore out pa out as bs bs (array64 pa as ⋆ R) m Q X
      has hbs hbs hpre
      (fun i hi => loadVal_array64 (i := i) (R := array64 out bs ⋆ R)
        (has ▸ hi) (sep_ac hm))
      (fun i hi => loadVal_array64 (i := i) (R := array64 pa as ⋆ R)
        (hbs ▸ hi) (sep_ac hm))
      (sep_ac hm) (fun rs m' hrs hpost hm' => hQ rs m' hrs hpost (sep_ac hm'))
  · rintro ⟨out, pa, pb, ⟨⟩⟩ m Q X ⟨hout, hpb, as, R, has, hpre, hm, hQ⟩
    subst hout; subst hpb
    refine hcore pb pb pb as as as R m Q X
      has has has hpre
      (fun i hi => loadVal_array64 (i := i) (R := R) (has ▸ hi) hm)
      (fun i hi => loadVal_array64 (i := i) (R := R) (has ▸ hi) hm)
      hm hQ

/-- Discharge both unary aliasing layouts (`disjoint ∨ out=a`) from one core lemma. -/
public theorem unaryAllLayouts_prove {Γ : Env} {f : Func [i64, i64] []} {n : Nat}
    {Pre : List (BitVec 64) → Prop}
    {Rel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hcore : ∀ (out pa : BitVec 64) (as out0 : List (BitVec 64))
      (Rout : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost)
      (has : as.length = n), out0.length = n →
      Pre as →
      (∀ (i : Nat) (hi : i < n),
        loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi))) →
      (array64 out out0 ⋆ Rout) m →
      (∀ (rs : List (BitVec 64)) m', rs.length = n → Rel as rs →
        (array64 out rs ⋆ Rout) m' → Q () m') →
      Func.wp Γ f (out, pa, ()) m Q X) :
    ∀ args m Q X, unaryAllLayoutsSpec n Pre Rel args m Q X → Func.wp Γ f args m Q X := by
  refine Spec.impl_or ?_ ?_
  · rintro ⟨out, pa, ⟨⟩⟩ m Q X ⟨as, out0, R, has, hout0, hpre, hm, hQ⟩
    refine hcore out pa as out0 (array64 pa as ⋆ R) m Q X
      has hout0 hpre
      (fun i hi => loadVal_array64 (i := i) (R := array64 out out0 ⋆ R) (has ▸ hi) (sep_ac hm))
      (sep_ac hm) (fun rs m' hrs hpost hm' => hQ rs m' hrs hpost (sep_ac hm'))
  · rintro ⟨out, pa, ⟨⟩⟩ m Q X ⟨rfl, as, R, has, hpre, hm, hQ⟩
    refine hcore out out as as R m Q X
      has has hpre
      (fun i hi => loadVal_array64 (i := i) (R := R) (has ▸ hi) hm)
      hm hQ

/-! ## 4. Parametric PHOAS Well-Formedness (`Wf`) for `storeArgsK` -/

/-- Pointwise `ArgRel` over two equal-length lists of 64-bit arguments. -/
public inductive ArgListRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    List (Arg V₁ i64) → List (Arg V₂ i64) → Prop
  | nil : ArgListRel G [] []
  | cons {a₁ a₂ r₁ r₂} : ArgRel G i64 a₁ a₂ → ArgListRel G r₁ r₂ →
      ArgListRel G (a₁ :: r₁) (a₂ :: r₂)

private theorem argRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂} {t : Ty}
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (hsub : ∀ x ∈ G, x ∈ G')
    (h : ArgRel G t a₁ a₂) : ArgRel G' t a₁ a₂ := by
  cases h with
  | var hm => exact .var (hsub _ hm)
  | imm c => exact .imm c

private theorem argListRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    {as₁ : List (Arg V₁ i64)} {as₂ : List (Arg V₂ i64)}
    (hsub : ∀ x ∈ G, x ∈ G') (h : ArgListRel G as₁ as₂) : ArgListRel G' as₁ as₂ := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (argRel_mono hsub ha) ih

public theorem storeArgsFromK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {D : Ctx L₁ L₂} {p₁ : V₁ i64} {p₂ : V₂ i64} :
    ∀ (off : Nat) {G : Ctx V₁ V₂} (as₁ : List (Arg V₁ i64)) (as₂ : List (Arg V₂ i64))
      {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs},
      ⟨i64, p₁, p₂⟩ ∈ G →
      ArgListRel G as₁ as₂ →
      (∀ G', (∀ x ∈ G, x ∈ G') → Wf G' D k₁ k₂) →
      Wf G D (storeArgsFromK p₁ off as₁ k₁) (storeArgsFromK p₂ off as₂ k₂)
  | _, _, [], [], _, _, _, .nil, hk => hk _ fun _ h => h
  | off, G, a₁ :: r₁, a₂ :: r₂, _, _, hp, .cons ha hr, hk => by
    unfold storeArgsFromK
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      exact .store ha (.var hp) (storeArgsFromK_wf 1 r₁ r₂ hp hr hk)
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      refine .let_ (.mk (.add i64) (.cons (.var hp) (.cons (.imm _) .nil)))
        fun (x₁, ()) (x₂, ()) => ?_
      have hsub : ∀ z ∈ G, z ∈ (Tup.zip (as := [i64]) (x₁, ()) (x₂, ()) ++ G) :=
        fun _ hz => List.mem_append_right _ hz
      refine .store (argRel_mono hsub ha) (.var (List.Mem.head _)) ?_
      exact storeArgsFromK_wf (off + 1) r₁ r₂ (hsub _ hp)
        (argListRel_mono hsub hr)
        (fun G' hsub' => hk G' fun z hz => hsub' z (hsub z hz))

public theorem storeArgsK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : V₁ i64} {p₂ : V₂ i64}
    {as₁ : List (Arg V₁ i64)} {as₂ : List (Arg V₂ i64)}
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hp : ⟨i64, p₁, p₂⟩ ∈ G)
    (has : ArgListRel G as₁ as₂)
    (hk : ∀ G', (∀ x ∈ G, x ∈ G') → Wf G' D k₁ k₂) :
    Wf G D (storeArgsK p₁ as₁ k₁) (storeArgsK p₂ as₂ k₂) :=
  storeArgsFromK_wf 0 as₁ as₂ hp has hk

end LeanQbe.T.Examples.FiatCrypto.Kit
