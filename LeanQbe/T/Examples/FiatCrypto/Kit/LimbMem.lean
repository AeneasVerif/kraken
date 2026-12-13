module

public import LeanQbe.T.Notation
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Wf
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.BignumProg
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Generic `n`-Limb Memory Combinators and Aliasing Specs (`FiatCrypto.Kit.LimbMem`)

Generic `loadNK` and `storeNK` / `storeArgsK` CPS combinators over `array64` with
`loadNK_spec` and `storeNK_spec` for arbitrary `n`, plus `Spec.or`-combined four-layout
aliasing wrappers (`disjoint`, `out = a`, `out = b`, `out = a = b`) and two-layout unary
aliasing wrappers (`disjoint`, `out = a`).
-/

set_option autoImplicit false
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.FiatCrypto.Kit

open LeanQbe.T LeanQbe.T.SemExt Std.ExtHashMap LeanQbe.T.ProofUtil LeanQbe.T.Examples.Bignum
open scoped LeanQbe.T.FC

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

private theorem loadNKFrom_of_loadVal {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {p : BitVec 64} :
    ∀ (off n : Nat) (xs : List (BitVec 64))
      {k : List (BitVec 64) → Expr Val Cont rs},
      (hlen : xs.length = n) →
      (∀ (i : Nat) (hi : i < n),
        loadVal m i64 (p + BitVec.ofNat 64 (8 * (off + i))) = some (xs[i]'(hlen ▸ hi))) →
      wp Γ Q X (k xs) m →
      wp Γ Q X (loadNKFrom p off n k) m
  | _, 0, [], _, _, _, hk => hk
  | _, 0, _ :: _, _, hl, _, _ => by simp at hl
  | _, _ + 1, [], _, hl, _, _ => by simp at hl
  | off, n + 1, x :: rest, k, hl, hload, hk => by
    have h0 := hload 0 (Nat.zero_lt_succ n)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hrest : ∀ (i : Nat) (hi : i < n),
        loadVal m i64 (p + BitVec.ofNat 64 (8 * (off + 1 + i))) =
          some (rest[i]'(by simp at hl; omega)) := fun i hi => by
      have h := hload (i + 1) (Nat.succ_lt_succ hi)
      rwa [show off + (i + 1) = off + 1 + i by omega] at h
    unfold loadNKFrom
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0
      exact ⟨x, h0, loadNKFrom_of_loadVal 1 n rest (by simp at hl; omega) hrest hk⟩
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      sym =>
        fsteps
        tactic =>
          exact ⟨x, h0, loadNKFrom_of_loadVal (off + 1) n rest (by simp at hl; omega) hrest hk⟩

/-- Generic `n`-limb load rule from pointwise `loadVal` equations (aliasing-friendly). -/
public theorem loadNK_of_loadVal {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {p : BitVec 64} {n : Nat} {xs : List (BitVec 64)}
    {k : List (BitVec 64) → Expr Val Cont rs}
    (hlen : xs.length = n)
    (hload : ∀ (i : Nat) (hi : i < n),
      loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (xs[i]'(hlen ▸ hi)))
    (hk : wp Γ Q X (k xs) m) :
    wp Γ Q X (loadNK n p k) m :=
  loadNKFrom_of_loadVal 0 n xs hlen (fun i hi => by simpa using hload i hi) hk

/-- Generic `n`-limb load rule over `array64 p xs`. -/
public theorem loadNK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {n : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : List (BitVec 64) → Expr Val Cont rs}
    (hlen : xs.length = n) (hm : (array64 p xs ⋆ R) m) (hk : wp Γ Q X (k xs) m) :
    wp Γ Q X (loadNK n p k) m :=
  loadNK_of_loadVal hlen (fun i hi => loadVal_array64 (i := i) (hlen ▸ hi) hm) hk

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
      rw [← bv64_add_8mul_succ]; fperm hm1
    have hcont : wp Γ Q X (storeArgsFromK p (off + 1) arest k)
        (storeMem m i64 (p + BitVec.ofNat 64 (8 * off)) a.val) := by
      refine storeArgsFromK_spec (off + 1) orest arest hlen' hm1Rest fun m' hm' => hk m' ?_
      rw [List.map_cons, array64_cons, sep_assoc, bv64_add_8mul_succ]
      fperm hm'
    unfold storeArgsFromK
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
      rw [h0] at hstOk hcont
      exact ⟨hstOk, hcont⟩
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      sym =>
        fstep
        tactic => exact ⟨hstOk, hcont⟩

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
        (has ▸ hi) (by fperm hm))
      (fun i hi => loadVal_array64 (i := i) (R := array64 out out0 ⋆ array64 pa as ⋆ R)
        (hbs ▸ hi) (by fperm hm))
      (by fperm hm) (fun rs m' hrs hpost hm' => hQ rs m' hrs hpost (by fperm hm'))
  · rintro ⟨out, pa, pb, ⟨⟩⟩ m Q X ⟨rfl, as, bs, R, has, hbs, hpre, hm, hQ⟩
    refine hcore out out pb as bs as (array64 pb bs ⋆ R) m Q X
      has hbs has hpre
      (fun i hi => loadVal_array64 (i := i) (R := array64 pb bs ⋆ R)
        (has ▸ hi) (by fperm hm))
      (fun i hi => loadVal_array64 (i := i) (R := array64 out as ⋆ R)
        (hbs ▸ hi) (by fperm hm))
      (by fperm hm) (fun rs m' hrs hpost hm' => hQ rs m' hrs hpost (by fperm hm'))
  · rintro ⟨out, pa, pb, ⟨⟩⟩ m Q X ⟨rfl, as, bs, R, has, hbs, hpre, hm, hQ⟩
    refine hcore out pa out as bs bs (array64 pa as ⋆ R) m Q X
      has hbs hbs hpre
      (fun i hi => loadVal_array64 (i := i) (R := array64 out bs ⋆ R)
        (has ▸ hi) (by fperm hm))
      (fun i hi => loadVal_array64 (i := i) (R := array64 pa as ⋆ R)
        (hbs ▸ hi) (by fperm hm))
      (by fperm hm) (fun rs m' hrs hpost hm' => hQ rs m' hrs hpost (by fperm hm'))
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
      (fun i hi => loadVal_array64 (i := i) (R := array64 out out0 ⋆ R) (has ▸ hi) (by fperm hm))
      (by fperm hm) (fun rs m' hrs hpost hm' => hQ rs m' hrs hpost (by fperm hm'))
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

private theorem storeArgsFromK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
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

/-! ## 5. Shared 4-Limb List Unpacking, `load4K_of_loadVal`, & DOIT CT Helpers -/

public theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

public theorem list4_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

public theorem list5_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 5) :
    ∃ x0 x1 x2 x3 x4, xs = [x0, x1, x2, x3, x4] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, rfl⟩

public theorem list6_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 6) :
    ∃ x0 x1 x2 x3 x4 x5, xs = [x0, x1, x2, x3, x4, x5] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, rfl⟩

public theorem list8_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rcases xs with
    _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

public theorem limbsArg_lt_pow (xs : List (Arg Val i64)) :
    limbsArg xs < 2 ^ (64 * xs.length) := by
  rw [limbsArg_eq_limbsVal]
  simpa [List.length_map] using limbsVal_lt_pow (xs.map Arg.val)

public theorem bv_or_eq_zero_iff {w : Nat} (x y : BitVec w) :
    (x ||| y) = 0#w ↔ x = 0#w ∧ y = 0#w := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hx, hy⟩ => by simp [hx, hy]⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i _
     have hb := congrArg (fun v : BitVec w => v.getLsbD i) h
     simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
     simp [hb])

public theorem or4_eq_zero_iff (a0 a1 a2 a3 : BitVec 64) :
    ((a0 ||| a1) ||| (a2 ||| a3)) = 0#64 ↔ limbsVal [a0, a1, a2, a3] = 0 := by
  dsimp only [limbsVal]
  rw [bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ => by simp [h0, h1, h2, h3], fun h => ?_⟩
  exact ⟨⟨BitVec.eq_of_toNat_eq (by change a0.toNat = 0; omega),
          BitVec.eq_of_toNat_eq (by change a1.toNat = 0; omega)⟩,
         ⟨BitVec.eq_of_toNat_eq (by change a2.toNat = 0; omega),
          BitVec.eq_of_toNat_eq (by change a3.toNat = 0; omega)⟩⟩

public theorem load4K_of_loadVal {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {xs : List (BitVec 64)}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hlen : xs.length = 4)
    (hload : ∀ (i : Nat) (hi : i < 4),
      loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (xs[i]'(hlen ▸ hi)))
    (hk : ∀ x0 x1 x2 x3, xs = [x0, x1, x2, x3] → wp Γ Q X (k x0 x1 x2 x3) m) :
    wp Γ Q X (load4K p k) m := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hlen
  have h0 : loadVal m i64 p = some x0 := by simpa using hload 0 (by decide)
  have h1 : loadVal m i64 (p + 8#64) = some x1 := by simpa using hload 1 (by decide)
  have h2 : loadVal m i64 (p + 16#64) = some x2 := by simpa using hload 2 (by decide)
  have h3 : loadVal m i64 (p + 24#64) = some x3 := by simpa using hload 3 (by decide)
  unfold load4K
  exact ⟨x0, h0, x1, h1, x2, h2, x3, h3, hk x0 x1 x2 x3 rfl⟩

@[expose] public def loadNLeak (p : BitVec 64) : Nat → Nat → LeakTrace
  | _, 0 => []
  | off, n + 1 => .load i64 (p + BitVec.ofNat 64 (8 * off)) :: loadNLeak p (off + 1) n

@[expose] public def storeArgsLeak (p : BitVec 64) : Nat → Nat → LeakTrace
  | _, 0 => []
  | off, n + 1 => .store i64 (p + BitVec.ofNat 64 (8 * off)) :: storeArgsLeak p (off + 1) n

@[expose] public def load4Leak (p : BitVec 64) : LeakTrace :=
  [.load i64 p, .load i64 (p + 8#64), .load i64 (p + 16#64), .load i64 (p + 24#64)]

@[expose] public def store4Leak (p : BitVec 64) : LeakTrace :=
  [.store i64 p, .store i64 (p + 8#64), .store i64 (p + 16#64), .store i64 (p + 24#64)]

@[expose] public def kitFe4Any (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ xs : List (BitVec 64), xs.length = 4 ∧ array64 p xs m

@[expose] public def kitCtPres (P : Mem 64 → Prop) (l : LeakTrace) (m : Mem 64) (tr : LeakTrace)
    (Q : PostG LeakTrace []) : Prop :=
  ∃ R : Mem 64 → Prop, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)

@[expose] public def kitBin5CtSpec (leak : BitVec 64 × BitVec 64 × BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64, i64] [] := fun (out, pa, pb, ()) m tr Q _ =>
  let l := leak (out, pa, pb)
  kitCtPres (kitFe4Any out ⋆ kitFe4Any pa ⋆ kitFe4Any pb) l m tr Q ∨
  (out = pa ∧ kitCtPres (kitFe4Any pa ⋆ kitFe4Any pb) l m tr Q) ∨
  (out = pb ∧ kitCtPres (kitFe4Any pa ⋆ kitFe4Any pb) l m tr Q) ∨
  (out = pa ∧ pb = pa ∧ kitCtPres (kitFe4Any pa) l m tr Q) ∨
  (pa = pb ∧ kitCtPres (kitFe4Any out ⋆ kitFe4Any pa) l m tr Q)

@[expose] public def kitUn2CtSpec (leak : BitVec 64 × BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64] [] := fun (out, pa, ()) m tr Q _ =>
  let l := leak (out, pa)
  kitCtPres (kitFe4Any out ⋆ kitFe4Any pa) l m tr Q ∨
  (out = pa ∧ kitCtPres (kitFe4Any pa) l m tr Q)

public theorem loadNKFrom_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {p : BitVec 64} :
    ∀ (off n : Nat) (xs : List (BitVec 64)) {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace}
      {k : List (BitVec 64) → Expr Val (ContG LeakTrace) rs},
      xs.length = n →
      (array64 (p + BitVec.ofNat 64 (8 * off)) xs ⋆ R) m →
      wpGen ObsSem.ct Γ Q X (k xs) m (tr ++ loadNLeak p off n) →
      wpGen ObsSem.ct Γ Q X (loadNKFrom p off n k) m tr
  | _, 0, [], _, _, _, _, _, _, hk => by simpa [loadNKFrom, loadNLeak] using hk
  | _, 0, _ :: _, _, _, _, _, hl, _, _ => by simp at hl
  | _, _ + 1, [], _, _, _, _, hl, _, _ => by simp at hl
  | off, n + 1, x :: rest, R, m, tr, k, hl, hm, hk => by
    have hl' : rest.length = n := by simp at hl; omega
    rw [array64_cons, sep_assoc] at hm
    have hload : loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some x := loadVal_cell64 hm
    have hmRest : (array64 (p + BitVec.ofNat 64 (8 * (off + 1))) rest ⋆
        (cell64 (p + BitVec.ofNat 64 (8 * off)) x ⋆ R)) m := by
      rw [← bv64_add_8mul_succ]; fperm hm
    unfold loadNKFrom
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
      rw [h0] at hload
      refine ⟨x, hload, ?_⟩
      change wpGen ObsSem.ct Γ Q X (loadNKFrom p 1 n fun xs => k (x :: xs)) m (tr ++ [.load i64 p])
      refine loadNKFrom_ct 1 n rest hl' hmRest ?_
      simpa [loadNLeak, h0, List.append_assoc] using hk
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      refine ⟨rfl, x, hload, ?_⟩
      change wpGen ObsSem.ct Γ Q X (loadNKFrom p (off + 1) n fun xs => k (x :: xs)) m
        (tr ++ [.load i64 (p + BitVec.ofNat 64 (8 * off))])
      refine loadNKFrom_ct (off + 1) n rest hl' hmRest ?_
      simpa [loadNLeak, List.append_assoc] using hk

public theorem storeArgsFromK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {p : BitVec 64} :
    ∀ (off : Nat) (old : List (BitVec 64)) (args : List (Arg Val i64))
      {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {k : Expr Val (ContG LeakTrace) rs},
      old.length = args.length →
      (array64 (p + BitVec.ofNat 64 (8 * off)) old ⋆ R) m →
      (∀ m', wpGen ObsSem.ct Γ Q X k m' (tr ++ storeArgsLeak p off args.length)) →
      wpGen ObsSem.ct Γ Q X (storeArgsFromK p off args k) m tr
  | _, [], [], _, _, _, _, _, _, hk => by simpa [storeArgsFromK, storeArgsLeak] using hk _
  | _, [], _ :: _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | off, x :: oldRest, a :: argRest, R, m, tr, k, hlen, hm, hk => by
    have hlen' : oldRest.length = argRest.length := by simp at hlen; omega
    rw [array64_cons, sep_assoc] at hm
    have hst := store_cell64 (v := a.val) hm
    have hok : storeOk m i64 (p + BitVec.ofNat 64 (8 * off)) := hst.1
    have hm1 : (array64 (p + BitVec.ofNat 64 (8 * (off + 1))) oldRest ⋆
        (cell64 (p + BitVec.ofNat 64 (8 * off)) a.val ⋆ R))
        (storeMem m i64 (p + BitVec.ofNat 64 (8 * off)) a.val) := by
      rw [← bv64_add_8mul_succ]; fperm hst.2
    unfold storeArgsFromK
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
      rw [h0] at hok hm1
      refine ⟨hok, ?_⟩
      change wpGen ObsSem.ct Γ Q X (storeArgsFromK p 1 argRest k) _ (tr ++ [.store i64 p])
      refine storeArgsFromK_ct 1 oldRest argRest hlen' hm1 fun m' => ?_
      have := hk m'
      simpa [storeArgsLeak, h0, List.append_assoc] using this
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      refine ⟨rfl, hok, ?_⟩
      change wpGen ObsSem.ct Γ Q X (storeArgsFromK p (off + 1) argRest k) _
        (tr ++ [.store i64 (p + BitVec.ofNat 64 (8 * off))])
      refine storeArgsFromK_ct (off + 1) oldRest argRest hlen' hm1 fun m' => ?_
      have := hk m'
      simpa [storeArgsLeak, List.append_assoc] using this

public theorem load4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hm : (array64 p [x0, x1, x2, x3] ⋆ R) m)
    (hk : wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ load4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  unfold load4K
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, vals, Arg.val, lift2]
  refine ⟨x0, by simpa using loadVal_array64 (i := 0) (by simp) hm, rfl,
    x1, by simpa using loadVal_array64 (i := 1) (by simp) hm, rfl,
    x2, by simpa using loadVal_array64 (i := 2) (by simp) hm, rfl,
    x3, by simpa using loadVal_array64 (i := 3) (by simp) hm, ?_⟩
  change wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m _
  simpa [load4Leak, List.append_assoc] using hk

public theorem store4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {old : List (BitVec 64)} {x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs}
    (hlen : old.length = 4) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', (array64 p [x0, x1, x2, x3] ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ store4Leak p)) :
    wpGen ObsSem.ct Γ Q X (store4K p x0 x1 x2 x3 k) m tr := by
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hlen
  unfold store4K
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, vals, lift2, Arg.val]
  obtain ⟨h0, hm⟩ := store_array64 x0 (i := 0) (by simp) hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm
  obtain ⟨h1, hm⟩ := store_array64 x1 (i := 1) (by simp) hm
  obtain ⟨h2, hm⟩ := store_array64 x2 (i := 2) (by simp) hm
  obtain ⟨h3, hm⟩ := store_array64 x3 (i := 3) (by simp) hm
  simp only [List.set, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h1 h2 h3 hm
  refine ⟨h0, rfl, h1, rfl, h2, rfl, h3, ?_⟩
  change wpGen ObsSem.ct Γ Q X k _ _
  simpa [store4Leak, List.append_assoc] using hk _ hm

public theorem storeArgs4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {old : List (BitVec 64)} {zs : List (Arg Val i64)} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs}
    (hold : old.length = 4) (hzs : zs.length = 4) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', wpGen ObsSem.ct Γ Q X k m' (tr ++ store4Leak p)) :
    wpGen ObsSem.ct Γ Q X (storeArgsK p zs k) m tr := by
  have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
  refine storeArgsFromK_ct 0 old zs (by omega) (h0.symm ▸ hm) fun m' => ?_
  have hle : storeArgsLeak p 0 zs.length = store4Leak p := by
    rw [hzs]; simp [storeArgsLeak, store4Leak, h0]
  simpa [hle] using hk m'

private theorem kitFe4Any_elim {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (kitFe4Any p ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = 4 ∧ (array64 p xs ⋆ R) m := by
  obtain ⟨xs, h1⟩ := sep_ex_l.mp h; obtain ⟨hl, hm⟩ := sep_pure_l.mp h1; exact ⟨xs, hl, hm⟩

private theorem kitFe4Any_intro {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hlen : xs.length = 4) (h : (array64 p xs ⋆ R) m) :
    (kitFe4Any p ⋆ R) m :=
  Std.ExtHashMap.sep_mono (fun _ hm => ⟨xs, hlen, hm⟩) (fun _ hr => hr) h

public theorem kitBin5Layouts_ct {leak : BitVec 64 × BitVec 64 × BitVec 64 → LeakTrace}
    {G : BitVec 64 → BitVec 64 → BitVec 64 → Prop}
    {out pa pb : BitVec 64} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace}
    (hcore : ∀ (out' pa' pb' : BitVec 64) (as bs out0 : List (BitVec 64))
      (Ra Rb Rout : Mem 64 → Prop),
      as.length = 4 → bs.length = 4 → out0.length = 4 →
      (array64 pa' as ⋆ Ra) m → (array64 pb' bs ⋆ Rb) m → (array64 out' out0 ⋆ Rout) m →
      (∀ rs : List (BitVec 64), ∀ m', rs.length = 4 → (array64 out' rs ⋆ Rout) m' →
        Q () m' (tr ++ leak (out', pa', pb'))) →
      G out' pa' pb')
    (hspec : kitBin5CtSpec leak (out, pa, pb, ()) m tr Q X) :
    G out pa pb := by
  rcases hspec with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩ |
    ⟨rfl, rfl, R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · obtain ⟨out0, hout, hm1⟩ :=
      kitFe4Any_elim (by fperm hm : (kitFe4Any out ⋆ (kitFe4Any pa ⋆ kitFe4Any pb ⋆ R)) m)
    obtain ⟨as, has, hm2⟩ :=
      kitFe4Any_elim (by fperm hm1 : (kitFe4Any pa ⋆ (array64 out out0 ⋆ kitFe4Any pb ⋆ R)) m)
    obtain ⟨bs, hbs, hm3⟩ :=
      kitFe4Any_elim (by fperm hm2 : (kitFe4Any pb ⋆ (array64 out out0 ⋆ array64 pa as ⋆ R)) m)
    refine hcore out pa pb as bs out0
      (array64 pb bs ⋆ array64 out out0 ⋆ R)
      (array64 out out0 ⋆ array64 pa as ⋆ R)
      (array64 pa as ⋆ array64 pb bs ⋆ R)
      has hbs hout (by fperm hm3) hm3 (by fperm hm3) fun rs m' hrs hm' => hk m' ?_
    have h1 := kitFe4Any_intro hrs hm'
    have h2 := kitFe4Any_intro has
      (by fperm h1 : (array64 pa as ⋆ (kitFe4Any out ⋆ array64 pb bs ⋆ R)) m')
    have h3 := kitFe4Any_intro hbs
      (by fperm h2 : (array64 pb bs ⋆ (kitFe4Any out ⋆ kitFe4Any pa ⋆ R)) m')
    fperm h3
  · obtain ⟨as, has, hm1⟩ :=
      kitFe4Any_elim (by fperm hm : (kitFe4Any out ⋆ (kitFe4Any pb ⋆ R)) m)
    obtain ⟨bs, hbs, hm2⟩ :=
      kitFe4Any_elim (by fperm hm1 : (kitFe4Any pb ⋆ (array64 out as ⋆ R)) m)
    refine hcore out out pb as bs as
      (array64 pb bs ⋆ R) (array64 out as ⋆ R) (array64 pb bs ⋆ R)
      has hbs has (by fperm hm2) hm2 (by fperm hm2) fun rs m' hrs hm' => hk m' ?_
    have h1 := kitFe4Any_intro hrs hm'
    have h2 := kitFe4Any_intro hbs (by fperm h1 : (array64 pb bs ⋆ (kitFe4Any out ⋆ R)) m')
    fperm h2
  · obtain ⟨as, has, hm1⟩ :=
      kitFe4Any_elim (by fperm hm : (kitFe4Any pa ⋆ (kitFe4Any out ⋆ R)) m)
    obtain ⟨bs, hbs, hm2⟩ :=
      kitFe4Any_elim (by fperm hm1 : (kitFe4Any out ⋆ (array64 pa as ⋆ R)) m)
    refine hcore out pa out as bs bs
      (array64 out bs ⋆ R) (array64 pa as ⋆ R) (array64 pa as ⋆ R)
      has hbs hbs (by fperm hm2) hm2 hm2 fun rs m' hrs hm' => hk m' ?_
    have h1 := kitFe4Any_intro hrs hm'
    have h2 := kitFe4Any_intro has (by fperm h1 : (array64 pa as ⋆ (kitFe4Any out ⋆ R)) m')
    fperm h2
  · obtain ⟨as, has, hm1⟩ := kitFe4Any_elim hm
    exact hcore pb pb pb as as as R R R has has has hm1 hm1 hm1
      fun rs m' hrs hm' => hk m' (kitFe4Any_intro hrs hm')
  · obtain ⟨out0, hout, hm1⟩ :=
      kitFe4Any_elim (by fperm hm : (kitFe4Any out ⋆ (kitFe4Any pa ⋆ R)) m)
    obtain ⟨as, has, hm2⟩ :=
      kitFe4Any_elim (by fperm hm1 : (kitFe4Any pa ⋆ (array64 out out0 ⋆ R)) m)
    refine hcore out pa pa as as out0
      (array64 out out0 ⋆ R) (array64 out out0 ⋆ R) (array64 pa as ⋆ R)
      has has hout hm2 hm2 (by fperm hm2) fun rs m' hrs hm' => hk m' ?_
    have h1 := kitFe4Any_intro hrs hm'
    have h2 := kitFe4Any_intro has (by fperm h1 : (array64 pa as ⋆ (kitFe4Any out ⋆ R)) m')
    fperm h2

public theorem kitUn2Layouts_ct {leak : BitVec 64 × BitVec 64 → LeakTrace}
    {G : BitVec 64 → BitVec 64 → Prop}
    {out pa : BitVec 64} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace}
    (hcore : ∀ (out' pa' : BitVec 64) (as out0 : List (BitVec 64)) (Ra Rout : Mem 64 → Prop),
      as.length = 4 → out0.length = 4 →
      (array64 pa' as ⋆ Ra) m → (array64 out' out0 ⋆ Rout) m →
      (∀ rs : List (BitVec 64), ∀ m', rs.length = 4 → (array64 out' rs ⋆ Rout) m' →
        Q () m' (tr ++ leak (out', pa'))) →
      G out' pa')
    (hspec : kitUn2CtSpec leak (out, pa, ()) m tr Q X) :
    G out pa := by
  rcases hspec with ⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩
  · obtain ⟨out0, hout, hm1⟩ :=
      kitFe4Any_elim (by fperm hm : (kitFe4Any out ⋆ (kitFe4Any pa ⋆ R)) m)
    obtain ⟨as, has, hm2⟩ :=
      kitFe4Any_elim (by fperm hm1 : (kitFe4Any pa ⋆ (array64 out out0 ⋆ R)) m)
    refine hcore out pa as out0 (array64 out out0 ⋆ R) (array64 pa as ⋆ R)
      has hout hm2 (by fperm hm2) fun rs m' hrs hm' => hk m' ?_
    have h1 := kitFe4Any_intro hrs hm'
    have h2 := kitFe4Any_intro has (by fperm h1 : (array64 pa as ⋆ (kitFe4Any out ⋆ R)) m')
    fperm h2
  · obtain ⟨as, has, hm1⟩ := kitFe4Any_elim hm
    exact hcore out out as as R R has has hm1 hm1
      fun rs m' hrs hm' => hk m' (kitFe4Any_intro hrs hm')

end LeanQbe.T.Examples.FiatCrypto.Kit
