/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.BasicMemCodec

/-!
# Shared Scalar Language & Map Stepping Kit (`MiniRustSpec.ScalarLangKit`)

Cross-cutting operational lemmas over verbatim AeneasBelt `Upstream` (`Specr` + `MiniRust`)
shared across `AeneasToReg*`, `RegToAeneas*`, and `AeneasProgram*` (`<= std3`, `0` sorry):

1. **Unified `ScalarExprValWf`**: canonical value well-formedness for scalar expressions typed
   by `inferCoreExprTy`, unifying `ExprValWf` and `EvalValWf` with `ScalarValOk` and
   `Ty.encode`/`Ty.decode` bridges.
2. **Scalar `Ty.beq` & `ScalarRoundTrip` Equality Cluster**: left/right/self/option `BEq`
   characterizations for `ScalarRoundTrip` types (`u64`, `u8`, `bool`, `MiniRust.unitTy`).
3. **Shared `evalUnOpLang` / `evalBinOpLang` Stepping Laws**: integer arithmetic simulation
   (`evalBinOpLang_int_sim`, `evalBinOpLang_int_eq`), `bool → 1-byte Int` transmute, integer
   negation, integer/pointer relational ops, and environment-irrelevance / pure-or-panic laws.
4. **`SpecMap LocalName` Fold / `insertOnly` / `remove` Algebra**: sortedness, entry/lookup
   correspondence, no-op removal on absent keys, key-list congruence, and `foldl` agreement.
5. **Stack-Snoc & Two-Frame `Thread` Helpers**: `curFrame`, `mutateCurFrame` (`PanicM` and
   `LangStepM`), and `jumpToBlock` reductions for `pre ++ [fr]` and `[c0, c1]` call stacks.
6. **Shared Stack-Slot Simulation (`PrefixPreserved`, `LocalSlotSim`)**: frame-local stack-slot
   simulation invariant and core preservation lemmas (`localSlotSim_empty`,
   `localSlotSim_congr_rLocs`, `localSlotSim_remove_none`, `localSlotSim_dealloc_at`,
   `localSlotSim_remove_some`, `localSlotSim_alloc_fresh`, `localSlotSim_update_bytes`), shared
   by both `RegToAeneas*` and `AeneasToReg*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

@[expose] public section

/-! ## 1. Unified Scalar Expression Value Well-Formedness (`ScalarExprValWf`) -/

/-- Canonical well-formedness predicate for `(ty, v)` pairs produced by scalar expression
evaluation (`regEvalVal` / `Thread.evalValueLang`) on expressions accepted by `inferCoreExprTy`.
Unifies `ExprValWf` (`AeneasToRegBase`) and `EvalValWf` (`RegToAeneasBase`). -/
def ScalarExprValWf (ty : Ty) (v : Value BasicProv) : Prop :=
  @MiniRust.Ty.casesOn (fun _ => Prop) ty
    (fun it => @Value.casesOn BasicProv (fun _ => Prop) v
      (fun x =>
        (it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8) ∧
        it.canRepresent x = true)
      (fun _ => False) (fun _ => False) (fun _ => False) (fun _ _ => False) (fun _ => False))
    (@Value.casesOn BasicProv (fun _ => Prop) v
      (fun _ => False) (fun _ => True) (fun _ => False) (fun _ => False)
      (fun _ _ => False) (fun _ => False))
    (fun pt => @Value.casesOn BasicProv (fun _ => Prop) v
      (fun _ => False) (fun _ => False)
      (fun p => pt = .Raw .None ∧ p.metadata = none ∧
        SpecInt.inBounds p.thin_pointer.addr .Unsigned (Size.fromBytesConst 8) = true)
      (fun _ => False) (fun _ _ => False) (fun _ => False))
    (fun _ _ => False)
    (fun fs head unsized => @Value.casesOn BasicProv (fun _ => Prop) v
      (fun _ => False) (fun _ => False) (fun _ => False)
      (fun vs => vs = [] ∧ MiniRust.Ty.Tuple fs head unsized = MiniRust.unitTy)
      (fun _ _ => False) (fun _ => False))
    (fun _ _ => False)
    (fun _ => False)
    (fun _ _ _ _ => False)
    (fun _ _ _ _ _ => False)
    (fun _ => False)

/-- Pre-call allocation prefix `[0, N0)` is preserved unchanged in `mm`. -/
def PrefixPreserved (N0 : Nat) (mm0 mm : BasicMem X86_64) : Prop :=
  ∃ (h0 : N0 ≤ mm0.allocations.length) (h1 : N0 ≤ mm.allocations.length),
    ∀ i (hi : i < N0),
      mm.allocations[i]'(Nat.lt_of_lt_of_le hi h1) =
        mm0.allocations[i]'(Nat.lt_of_lt_of_le hi h0)

/-- Invariant relating `RegFrameState.locals` (`rLocs`) to `StackFrame.locals` (`fLocs`)
and `BasicMem X86_64` (`mm`), with all callee local `AllocId`s `≥ N0`. -/
structure LocalSlotSim
    (fn : Function) (N0 : Nat)
    (rLocs : SpecMap LocalName (Option (Value BasicProv)))
    (fLocs : SpecMap LocalName (ThinPointer BasicProv))
    (mm : BasicMem X86_64) : Prop where
  n0_le : N0 ≤ mm.allocations.length
  rSorted : LocalKeysSorted rLocs
  fSorted : LocalKeysSorted fLocs
  hScalar : ∀ nm ty, fn.locals.get nm = some ty → ScalarRoundTrip ty
  dom_none : ∀ nm, rLocs.get nm = none ↔ fLocs.get nm = none
  slots :
    ∀ nm optV, rLocs.get nm = some optV →
      ∃ ty sz al k, ∃ (hk : k < mm.allocations.length),
        fn.locals.get nm = some ty ∧
        ty.layout? X86_64 = some (.Sized sz al) ∧
        N0 ≤ k ∧
        fLocs.get nm = some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ ∧
        (mm.allocations[k]'hk).live = true ∧
        (mm.allocations[k]'hk).kind = .Stack ∧
        (mm.allocations[k]'hk).align = al ∧
        al.isAligned (mm.allocations[k]'hk).addr = true ∧
        (mm.allocations[k]'hk).data.length = sz.raw ∧
        (Ty.decode X86_64 (Prov := BasicProv) ty (mm.allocations[k]'hk).data).run = .ret optV ∧
        (∀ v, optV = some v → ScalarValOk ty v)
  disjoint :
    ∀ nm1 nm2 ptr1 ptr2,
      fLocs.get nm1 = some ptr1 →
      fLocs.get nm2 = some ptr2 →
      nm1 ≠ nm2 →
      ptr1.provenance ≠ ptr2.provenance

end

public section

/-! ## 2. Scalar `Ty.beq` & `ScalarRoundTrip` Equality Cluster -/

private theorem intTypeBeq_eq {a b : IntType} (h : (a == b) = true) : a = b := by
  rcases a with ⟨s1, ⟨n1⟩⟩; rcases b with ⟨s2, ⟨n2⟩⟩
  change (s1 == s2 && n1 == n2) = true at h
  rw [Bool.and_eq_true] at h
  have hs : s1 = s2 := by cases s1 <;> cases s2 <;> first | rfl | cases h.1
  have hn : n1 = n2 := beq_iff_eq.mp h.2
  subst hs hn; rfl

theorem ty_beq_unit_iff (t : Ty) :
    (t == MiniRust.unitTy) = true ↔ t = MiniRust.unitTy := by
  constructor
  · intro h
    change MiniRust.Ty.beq t MiniRust.unitTy = true at h
    unfold MiniRust.unitTy at h ⊢
    cases t with
    | Tuple fs hd uf =>
        unfold MiniRust.Ty.beq at h
        cases fs with
        | cons _ _ =>
            unfold MiniRust.Ty.beqFields at h
            rw [Bool.false_and, Bool.false_and] at h; cases h
        | nil =>
            unfold MiniRust.Ty.beqFields at h
            cases uf with
            | some _ => unfold MiniRust.Ty.beqOpt at h; rw [Bool.and_false] at h; cases h
            | none =>
                unfold MiniRust.Ty.beqOpt at h
                rw [Bool.true_and, Bool.and_true] at h
                rcases hd with ⟨⟨sz⟩, ⟨al⟩, pa⟩
                cases pa with
                | some _ =>
                    change ((sz == 0 && al == 0) && false) = true at h
                    rw [Bool.and_false] at h; cases h
                | none =>
                    change ((sz == 0 && al == 0) && true) = true at h
                    rw [Bool.and_true, Bool.and_eq_true] at h
                    have hsz : sz = 0 := beq_iff_eq.mp h.1
                    have hal : al = 0 := beq_iff_eq.mp h.2
                    subst hsz hal; rfl
    | _ => unfold MiniRust.Ty.beq at h; cases h
  · intro h; subst h; exact ty_beq_unit

theorem ty_beq_left_iff_of_scalarRoundTrip {ty : Ty} (hrt : ScalarRoundTrip ty) (t' : Ty) :
    (ty == t') = true ↔ t' = ty := by
  rcases hrt.2 with ⟨_, _, _, _, _, _, _, hiff, _⟩; exact hiff t'

theorem ty_beq_left_of_scalarRoundTrip {ty t' : Ty}
    (hrt : ScalarRoundTrip ty) (h : (ty == t') = true) : t' = ty :=
  (ty_beq_left_iff_of_scalarRoundTrip hrt t').mp h

theorem ty_beq_self_of_scalarRoundTrip {ty : Ty} (hrt : ScalarRoundTrip ty) :
    (ty == ty) = true :=
  (ty_beq_left_iff_of_scalarRoundTrip hrt ty).mpr rfl

theorem ty_bne_self_of_scalarRoundTrip {ty : Ty} (hrt : ScalarRoundTrip ty) :
    (ty != ty) = false := by
  change (!(ty == ty)) = false; rw [ty_beq_self_of_scalarRoundTrip hrt]; rfl

theorem ty_beq_unit_left_iff (t : Ty) :
    (MiniRust.unitTy == t) = true ↔ t = MiniRust.unitTy :=
  ty_beq_left_iff_of_scalarRoundTrip scalarRoundTrip_unit t

theorem ty_beq_right_iff_of_scalarRoundTrip {ty : Ty} (hrt : ScalarRoundTrip ty) (t' : Ty) :
    (t' == ty) = true ↔ t' = ty := by
  constructor
  · intro h
    rcases hrt.1 with rfl | rfl | rfl | rfl
    · change MiniRust.Ty.beq t' (.Int u64IntTy) = true at h
      cases t' with
      | Int it' => unfold MiniRust.Ty.beq at h; exact congrArg MiniRust.Ty.Int (intTypeBeq_eq h)
      | _ => unfold MiniRust.Ty.beq at h; cases h
    · change MiniRust.Ty.beq t' (.Int u8IntTy) = true at h
      cases t' with
      | Int it' => unfold MiniRust.Ty.beq at h; exact congrArg MiniRust.Ty.Int (intTypeBeq_eq h)
      | _ => unfold MiniRust.Ty.beq at h; cases h
    · change MiniRust.Ty.beq t' .Bool = true at h
      cases t' with
      | Bool => rfl
      | _ => unfold MiniRust.Ty.beq at h; cases h
    · exact (ty_beq_unit_iff t').mp h
  · intro h; subst h; exact ty_beq_self_of_scalarRoundTrip hrt

theorem ty_beq_right_eq_of_scalarRoundTrip {t' ty : Ty}
    (hrt : ScalarRoundTrip ty) (h : (t' == ty) = true) : t' = ty :=
  (ty_beq_right_iff_of_scalarRoundTrip hrt t').mp h

theorem ty_bne_right_iff_of_scalarRoundTrip {ty : Ty} (hrt : ScalarRoundTrip ty) (t' : Ty) :
    (t' != ty) = true ↔ t' ≠ ty := by
  change (!(t' == ty)) = true ↔ t' ≠ ty
  rw [Bool.not_eq_true']
  constructor
  · intro hf heq
    have ht := (ty_beq_right_iff_of_scalarRoundTrip hrt t').mpr heq
    rw [hf] at ht; cases ht
  · intro hne
    cases hb : (t' == ty) with
    | false => rfl
    | true => exact False.elim (hne ((ty_beq_right_iff_of_scalarRoundTrip hrt t').mp hb))

theorem ty_beq_bool_iff (t : Ty) : (t == .Bool) = true ↔ t = .Bool :=
  ty_beq_right_iff_of_scalarRoundTrip scalarRoundTrip_bool t

theorem ty_beq_u64_iff (t : Ty) : (t == .Int u64IntTy) = true ↔ t = .Int u64IntTy :=
  ty_beq_right_iff_of_scalarRoundTrip scalarRoundTrip_u64 t

theorem ty_beq_u8_iff (t : Ty) : (t == .Int u8IntTy) = true ↔ t = .Int u8IntTy :=
  ty_beq_right_iff_of_scalarRoundTrip scalarRoundTrip_u8 t

theorem opt_ty_beq_some_iff_of_scalarRoundTrip {ty : Ty} (hrt : ScalarRoundTrip ty)
    (o : Option Ty) :
    (o == some ty) = true ↔ o = some ty := by
  cases o with
  | none => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | some t' =>
      change (t' == ty) = true ↔ some t' = some ty
      rw [ty_beq_right_iff_of_scalarRoundTrip hrt t']
      exact Iff.intro (congrArg some) (fun h => by injection h)

theorem opt_ty_beq_some_of_scalarRoundTrip {o : Option Ty} {ty : Ty}
    (hrt : ScalarRoundTrip ty) (h : (o == some ty) = true) : o = some ty :=
  (opt_ty_beq_some_iff_of_scalarRoundTrip hrt o).mp h

theorem opt_ty_beq_some_unit {o : Option Ty} (h : (o == some MiniRust.unitTy) = true) :
    o = some MiniRust.unitTy :=
  opt_ty_beq_some_of_scalarRoundTrip scalarRoundTrip_unit h

theorem opt_ty_beq_some_bool {o : Option Ty} (h : (o == some .Bool) = true) :
    o = some .Bool :=
  opt_ty_beq_some_of_scalarRoundTrip scalarRoundTrip_bool h

/-! ## 3. `ScalarExprValWf` Constructors, Inversion & Codec Bridges -/

theorem ScalarExprValWf.of_int {it : IntType} {x : Int}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    (hrep : it.canRepresent x = true) : ScalarExprValWf (.Int it) (.Int x) :=
  ⟨hsz, hrep⟩

theorem ScalarExprValWf.of_bool (b : Bool) : ScalarExprValWf .Bool (.Bool b) := trivial

theorem ScalarExprValWf.of_unit : ScalarExprValWf MiniRust.unitTy MiniRust.unitValue :=
  ⟨rfl, rfl⟩

theorem ScalarExprValWf.of_ptr {p : Pointer BasicProv}
    (hmeta : p.metadata = none)
    (hinb : SpecInt.inBounds p.thin_pointer.addr .Unsigned (Size.fromBytesConst 8) = true) :
    ScalarExprValWf (.Ptr (.Raw .None)) (.Ptr p) :=
  ⟨rfl, hmeta, hinb⟩

theorem ScalarExprValWf.of_ptr_eq {pt : PtrType} {p : Pointer BasicProv}
    (hpt : pt = .Raw .None) (hmeta : p.metadata = none)
    (hinb : SpecInt.inBounds p.thin_pointer.addr .Unsigned (Size.fromBytesConst 8) = true) :
    ScalarExprValWf (.Ptr pt) (.Ptr p) :=
  ⟨hpt, hmeta, hinb⟩

theorem ScalarExprValWf.int_inv {it : IntType} {v : Value BasicProv}
    (h : ScalarExprValWf (.Int it) v) :
    ∃ x, v = .Int x ∧
      (it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8) ∧
      it.canRepresent x = true := by
  cases v with
  | Int x => exact ⟨x, rfl, h.1, h.2⟩
  | _ => exact False.elim h

theorem ScalarExprValWf.bool_inv {v : Value BasicProv} (h : ScalarExprValWf .Bool v) :
    ∃ b, v = .Bool b := by
  cases v with
  | Bool b => exact ⟨b, rfl⟩
  | _ => exact False.elim h

theorem ScalarExprValWf.unit_inv {v : Value BasicProv}
    (h : ScalarExprValWf MiniRust.unitTy v) : v = MiniRust.unitValue := by
  unfold MiniRust.unitTy ScalarExprValWf at h
  cases v with
  | Tuple vs => exact congrArg Value.Tuple h.1
  | _ => exact False.elim h

theorem ScalarExprValWf.ptr_inv {pt : PtrType} {v : Value BasicProv}
    (h : ScalarExprValWf (.Ptr pt) v) :
    pt = .Raw .None ∧ ∃ p, v = .Ptr p ∧ p.metadata = none ∧
      SpecInt.inBounds p.thin_pointer.addr .Unsigned (Size.fromBytesConst 8) = true := by
  cases v with
  | Ptr p => exact ⟨h.1, p, rfl, h.2.1, h.2.2⟩
  | _ => exact False.elim h

theorem ScalarExprValWf.of_scalarValOk {ty : Ty} {v : Value BasicProv}
    (hrt : ScalarRoundTrip ty) (hv : ScalarValOk ty v) : ScalarExprValWf ty v := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · cases v with | Int _ => exact ⟨validSize8, hv⟩ | _ => exact False.elim hv
  · cases v with | Int _ => exact ⟨validSize1, hv⟩ | _ => exact False.elim hv
  · cases v with | Bool _ => trivial | _ => exact False.elim hv
  · unfold MiniRust.unitTy ScalarValOk at hv
    cases v with
    | Tuple vs => cases vs with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact False.elim hv
    | _ => exact False.elim hv

theorem ScalarExprValWf.to_scalarValOk {ty : Ty} {v : Value BasicProv}
    (hrt : ScalarRoundTrip ty) (hv : ScalarExprValWf ty v) : ScalarValOk ty v := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · cases v with | Int _ => exact hv.2 | _ => exact False.elim hv
  · cases v with | Int _ => exact hv.2 | _ => exact False.elim hv
  · cases v with | Bool _ => trivial | _ => exact False.elim hv
  · unfold MiniRust.unitTy ScalarExprValWf at hv
    cases v with
    | Tuple vs => cases vs with | nil => rfl | cons _ _ => exact nomatch hv.1
    | _ => exact False.elim hv

theorem ScalarExprValWf.of_scalarRoundTrip_decode {ty : Ty} {sz : Size} {al : Align}
    {bs : List (AbstractByte BasicProv)} {v : Value BasicProv}
    (hrt : ScalarRoundTrip ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hlen : bs.length = sz.raw)
    (hdec : (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret (some v)) :
    ScalarExprValWf ty v := by
  rcases hrt.2 with ⟨sz', al', hlay', _, _, _, _, _, _, hdecTot, _⟩
  rw [hlay] at hlay'; injection hlay' with hls; injection hls with hszEq _; subst hszEq
  obtain ⟨optV, hdec', hok⟩ := hdecTot bs hlen
  rw [hdec] at hdec'; injection hdec' with hopt
  exact ScalarExprValWf.of_scalarValOk hrt (hok v hopt.symm)

theorem ScalarExprValWf.encode_of_wf {ty : Ty} {sz : Size} {al : Align}
    {v : Value BasicProv} (hrt : ScalarRoundTrip ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hwf : ScalarExprValWf ty v) :
    ∃ bs,
      Ty.encode X86_64 (Prov := BasicProv) ty v = .ret bs ∧
      bs.length = sz.raw ∧
      (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret (some v) := by
  rcases hrt.2 with ⟨sz', al', hlay', _, _, _, _, _, hencFn, _, _⟩
  rw [hlay] at hlay'; injection hlay' with hls; injection hls with hszEq _; subst hszEq
  exact hencFn v (hwf.to_scalarValOk hrt)

private theorem encode_int_inv {it : IntType} {v : Value BasicProv}
    {bs : List (AbstractByte BasicProv)}
    (henc : Ty.encode X86_64 (Prov := BasicProv) (.Int it) v = .ret bs) :
    ∃ x, v = .Int x ∧ it.canRepresent x = true := by
  rw [Ty.encode.eq_def] at henc
  cases v with
  | Int i =>
      dsimp only at henc
      unfold encodeIntBytes Option.unwrapM Endianness.encode at henc
      cases hinb : SpecInt.inBounds i it.signed it.size with
      | false =>
          rw [hinb] at henc
          dsimp only [Bool.not_false, ↓reduceIte, specPanic, Functor.map, Bind.bind,
            ITree.bind] at henc
          nomatch henc
      | true => exact ⟨i, rfl, hinb⟩
  | _ => nomatch henc

theorem ScalarExprValWf.of_encode_ret {ty : Ty} {v : Value BasicProv}
    {bs : List (AbstractByte BasicProv)} (hrt : ScalarRoundTrip ty)
    (henc : Ty.encode X86_64 (Prov := BasicProv) ty v = .ret bs) :
    ScalarExprValWf ty v := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · obtain ⟨x, rfl, hrep⟩ := encode_int_inv henc; exact ⟨validSize8, hrep⟩
  · obtain ⟨x, rfl, hrep⟩ := encode_int_inv henc; exact ⟨validSize1, hrep⟩
  · rw [Ty.encode.eq_def] at henc
    cases v with | Bool _ => trivial | _ => nomatch henc
  · unfold MiniRust.unitTy at henc; rw [Ty.encode.eq_def] at henc
    cases v with
    | Tuple vs => cases vs with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => nomatch henc
    | _ => nomatch henc

theorem ScalarExprValWf.of_initLocalVal {ty : Ty} {v : Value BasicProv}
    (hrt : ScalarRoundTrip ty) (hv : initLocalVal ty = some v) :
    ScalarExprValWf ty v := by
  unfold initLocalVal at hv
  cases heq : (ty == MiniRust.unitTy) with
  | false => rw [heq] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv; cases hv
  | true =>
      rw [heq] at hv; simp only [↓reduceIte, Option.some.injEq] at hv
      have hty := (ty_beq_unit_iff ty).mp heq; subst hty hv
      exact ScalarExprValWf.of_unit

/-! ## 4. Shared `evalUnOpLang` / `evalBinOpLang` Stepping Laws -/

private theorem evalBinOpLang_int_checked_ret (env : GlobalEnv (BasicMem X86_64))
    {iop : IntBinOp} {it1 : IntType} {rty : Ty} {l r v : Int}
    (hrep : it1.canRepresent v = true)
    (hev : (GlobalEnv.evalIntBinOp iop l r it1).run = .ret (.ok v)) :
    (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, rty)).run =
      .ret (.ok (.Int v, .Int it1)) := by
  unfold GlobalEnv.evalBinOpLang
  rw [liftResult_lang_bind_ok _ hev]
  change ITree.ret (Except.ok (Value.Int (it1.bringInBounds v), MiniRust.Ty.Int it1)) = _
  rw [bringInBounds_of_canRepresent hrep]

private theorem evalBinOpLang_int_ub (env : GlobalEnv (BasicMem X86_64))
    {iop : IntBinOp} {it1 : IntType} {rty : Ty} {l r : Int} {msg : String}
    (hev : (GlobalEnv.evalIntBinOp iop l r it1).run = .ret (.error (.Ub msg))) :
    (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, rty)).run =
      .ret (.error (.Ub msg)) := by
  unfold GlobalEnv.evalBinOpLang
  change ITree.bind (ITree.liftPanic (GlobalEnv.evalIntBinOp iop l r it1).run) _ = _
  rw [hev]; rfl

private theorem evalBinOpLang_int_unchecked_sim (env : GlobalEnv (BasicMem X86_64))
    {iop : IntBinOp} {it1 : IntType} {rty : Ty} {l r res : Int} {msg : String}
    (hpure : evalPureIntBinOp iop it1 l r = if it1.canRepresent res then some res else none)
    (hok : it1.canRepresent res = true →
      (GlobalEnv.evalIntBinOp iop l r it1).run = .ret (.ok res))
    (hub : it1.canRepresent res = false →
      (GlobalEnv.evalIntBinOp iop l r it1).run = .ret (.error (.Ub msg))) :
    (∃ v, evalPureIntBinOp iop it1 l r = some v ∧ it1.canRepresent v = true ∧
      (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, rty)).run =
        .ret (.ok (.Int v, .Int it1))) ∨
    (evalPureIntBinOp iop it1 l r = none ∧ ∃ m,
      (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, rty)).run =
        .ret (.error (.Ub m))) := by
  cases hc : it1.canRepresent res with
  | true =>
      exact Or.inl ⟨res, by rw [hpure, hc]; rfl, hc, evalBinOpLang_int_checked_ret env hc (hok hc)⟩
  | false =>
      exact Or.inr ⟨by rw [hpure, hc]; rfl, msg, evalBinOpLang_int_ub env (hub hc)⟩

/-- Simulation between `GlobalEnv.evalBinOpLang (.Int iop)` and `evalPureIntBinOp` on
all `coreIntBinOpAllowed` integer binary operations (total success or deterministic UB). -/
theorem evalBinOpLang_int_sim (env : GlobalEnv (BasicMem X86_64))
    (iop : IntBinOp) (it1 : IntType) (l r : Int)
    (hsz : it1.size.raw = 1 ∨ it1.size.raw = 2 ∨ it1.size.raw = 4 ∨ it1.size.raw = 8)
    (halw : coreIntBinOpAllowed iop it1 = true)
    (rty : Ty := .Int it1) :
    (∃ res, evalPureIntBinOp iop it1 l r = some res ∧
      it1.canRepresent res = true ∧
      (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, rty)).run =
        .ret (.ok (.Int res, .Int it1))) ∨
    (evalPureIntBinOp iop it1 l r = none ∧
      ∃ msg,
        (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, rty)).run =
          .ret (.error (.Ub msg))) := by
  cases iop <;> dsimp only [coreIntBinOpAllowed] at halw <;> try (cases halw; done)
  · exact Or.inl ⟨it1.bringInBounds (l + r), rfl, canRepresent_bringInBounds it1 _ hsz, rfl⟩
  · exact evalBinOpLang_int_unchecked_sim env (res := l + r) (msg := "overflow in unchecked add")
      rfl (fun hc => by unfold GlobalEnv.evalIntBinOp; simp only [hc, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]; rfl)
      (fun hc => by unfold GlobalEnv.evalIntBinOp; simp only [hc, Bool.not_false, ↓reduceIte]; rfl)
  · exact Or.inl ⟨it1.bringInBounds (l - r), rfl, canRepresent_bringInBounds it1 _ hsz, rfl⟩
  · exact evalBinOpLang_int_unchecked_sim env (res := l - r) (msg := "overflow in unchecked sub")
      rfl (fun hc => by unfold GlobalEnv.evalIntBinOp; simp only [hc, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]; rfl)
      (fun hc => by unfold GlobalEnv.evalIntBinOp; simp only [hc, Bool.not_false, ↓reduceIte]; rfl)
  · exact Or.inl ⟨it1.bringInBounds (l * r), rfl, canRepresent_bringInBounds it1 _ hsz, rfl⟩
  · exact evalBinOpLang_int_unchecked_sim env (res := l * r) (msg := "overflow in unchecked mul")
      rfl (fun hc => by unfold GlobalEnv.evalIntBinOp; simp only [hc, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]; rfl)
      (fun hc => by unfold GlobalEnv.evalIntBinOp; simp only [hc, Bool.not_false, ↓reduceIte]; rfl)
  · cases hr0 : (r == 0) with
    | true =>
        exact Or.inr ⟨by dsimp only [evalPureIntBinOp]; rw [hr0]; rfl, "division by zero",
          evalBinOpLang_int_ub env (by
            unfold GlobalEnv.evalIntBinOp; simp only [hr0, ↓reduceIte]; rfl)⟩
    | false =>
        cases hc : it1.canRepresent (SpecInt.tdiv l r) with
        | true =>
            exact Or.inl ⟨SpecInt.tdiv l r,
              by dsimp only [evalPureIntBinOp]; rw [hr0, hc]; rfl, hc,
              evalBinOpLang_int_checked_ret env hc (by
                unfold GlobalEnv.evalIntBinOp
                simp only [hr0, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl)⟩
        | false =>
            exact Or.inr ⟨by dsimp only [evalPureIntBinOp]; rw [hr0, hc]; rfl,
              "overflow in division", evalBinOpLang_int_ub env (by
                unfold GlobalEnv.evalIntBinOp
                simp only [hr0, hc, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl)⟩
  · cases hr0 : (r == 0) with
    | true =>
        exact Or.inr ⟨by dsimp only [evalPureIntBinOp]; rw [hr0]; rfl, "division by zero",
          evalBinOpLang_int_ub env (by
            unfold GlobalEnv.evalIntBinOp; simp only [hr0, ↓reduceIte]; rfl)⟩
    | false =>
        cases hc : it1.canRepresent (SpecInt.tdiv l r) with
        | true =>
            cases hm0 : (SpecInt.tmod l r != 0) with
            | true =>
                exact Or.inr ⟨by dsimp only [evalPureIntBinOp]; rw [hr0, hc, hm0]; rfl,
                  "non-zero remainder in exact division", evalBinOpLang_int_ub env (by
                    unfold GlobalEnv.evalIntBinOp
                    simp only [hr0, hc, hm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl)⟩
            | false =>
                exact Or.inl ⟨SpecInt.tdiv l r,
                  by dsimp only [evalPureIntBinOp]; rw [hr0, hc, hm0]; rfl, hc,
                  evalBinOpLang_int_checked_ret env hc (by
                    unfold GlobalEnv.evalIntBinOp
                    simp only [hr0, hc, hm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl)⟩
        | false =>
            exact Or.inr ⟨by dsimp only [evalPureIntBinOp]; rw [hr0, hc]; rfl,
              "overflow in division", evalBinOpLang_int_ub env (by
                unfold GlobalEnv.evalIntBinOp
                simp only [hr0, hc, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl)⟩
  · cases hr0 : (r == 0) with
    | true =>
        exact Or.inr ⟨by dsimp only [evalPureIntBinOp]; rw [hr0]; rfl,
          "modulus of remainder is zero", evalBinOpLang_int_ub env (by
            unfold GlobalEnv.evalIntBinOp; simp only [hr0, ↓reduceIte]; rfl)⟩
    | false =>
        cases hc : it1.canRepresent (SpecInt.tdiv l r) with
        | true =>
            refine Or.inl ⟨it1.bringInBounds (SpecInt.tmod l r),
              by dsimp only [evalPureIntBinOp]; rw [hr0, hc]; rfl,
              canRepresent_bringInBounds it1 _ hsz, ?_⟩
            unfold GlobalEnv.evalBinOpLang GlobalEnv.evalIntBinOp
            simp only [hr0, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
        | false =>
            exact Or.inr ⟨by dsimp only [evalPureIntBinOp]; rw [hr0, hc]; rfl,
              "overflow in remainder", evalBinOpLang_int_ub env (by
                unfold GlobalEnv.evalIntBinOp
                simp only [hr0, hc, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl)⟩

/-- Deterministic success corollary of `evalBinOpLang_int_sim` when `evalPureIntBinOp` returns
`some res`. -/
theorem evalBinOpLang_int_eq (env : GlobalEnv (BasicMem X86_64))
    {iop : IntBinOp} {it1 : IntType} {rty : Ty} {l r res : Int}
    (hsz : it1.size.raw = 1 ∨ it1.size.raw = 2 ∨ it1.size.raw = 4 ∨ it1.size.raw = 8)
    (halw : coreIntBinOpAllowed iop it1 = true)
    (hpure : evalPureIntBinOp iop it1 l r = some res) :
    it1.canRepresent res = true ∧
    (env.evalBinOpLang (.Int iop) (.Int l, .Int it1) (.Int r, rty)).run =
      .ret (.ok (.Int res, .Int it1)) := by
  rcases evalBinOpLang_int_sim env iop it1 l r hsz halw rty with
    ⟨res', hp', hrep', hrun'⟩ | ⟨hnone, _⟩
  · rw [hpure] at hp'; injection hp' with hEq; subst hEq; exact ⟨hrep', hrun'⟩
  · rw [hpure] at hnone; cases hnone

/-- Pure evaluation of `Transmute` from `Bool` to any 1-byte `IntType` (`u8` or `i8`). -/
theorem evalUnOpLang_transmute_bool_1byte (env : GlobalEnv (BasicMem X86_64))
    (b : Bool) (dst : IntType) (hdst : dst.size.raw = 1) :
    dst.canRepresent (if b then 1 else 0) = true ∧
    (env.evalUnOpLang (.Cast (.Transmute (.Int dst))) (.Bool b, .Bool)).run =
      .ret (.ok (.Int (if b then 1 else 0), .Int dst)) := by
  rcases dst with ⟨sg, ⟨sz⟩⟩; dsimp only at hdst; subst hdst
  have hrep : (IntType.mk sg ⟨1⟩).canRepresent (if b then 1 else 0) = true := by
    cases sg <;> cases b <;> rfl
  refine ⟨hrep, ?_⟩
  have hlayB : MiniRust.Ty.Bool.layout X86_64 = .ret (.Sized ⟨1⟩ Align.ONE) := rfl
  have hlayI : (MiniRust.Ty.Int ⟨sg, ⟨1⟩⟩).layout X86_64 = .ret (.Sized ⟨1⟩ Align.ONE) := by
    cases sg <;> rfl
  have hencB : MiniRust.Ty.Bool.encode X86_64 (Prov := BasicProv) (.Bool b) =
      .ret [.Init (if b then 1 else 0) none] := by rw [MiniRust.Ty.encode.eq_def]; rfl
  have hdecI :
      (@MiniRust.Ty.decode X86_64 inferInstance (Memory.Provenance (BasicMem X86_64))
        instBEqOfDecidableEq (.Int ⟨sg, ⟨1⟩⟩) [.Init (if b then 1 else 0) none]).run =
      .ret (some (.Int (if b then 1 else 0))) := by
    cases sg <;> cases b <;> (rw [MiniRust.Ty.decode.eq_def]; rfl)
  have hchkI : (env.checkValue (.Int (if b then 1 else 0)) (.Int ⟨sg, ⟨1⟩⟩)).run =
      .ret (.ok ()) := by
    rw [GlobalEnv.checkValue.eq_def]; dsimp only [ensureElseUb]; rw [hrep]; rfl
  have hderefI : (env.checkValueDerefLang (.Int (if b then 1 else 0)) (.Int ⟨sg, ⟨1⟩⟩)).run =
      .ret (.ok ()) := by rw [GlobalEnv.checkValueDerefLang.eq_def]; rfl
  have htrans : (env.transmuteLang (.Bool b) .Bool (.Int ⟨sg, ⟨1⟩⟩)).run =
      .ret (.ok (.Int (if b then 1 else 0))) := by
    unfold GlobalEnv.transmuteLang; dsimp only [Memory.T]
    rw [liftPanic_lang_bind_ret _ hlayB, liftPanic_lang_bind_ret _ hlayI,
      liftPanic_lang_bind_ret _
        (rfl : (LayoutStrategy.Sized ⟨1⟩ Align.ONE).expectSize _ = .ret ⟨1⟩),
      liftPanic_lang_bind_ret _
        (rfl : (LayoutStrategy.Sized ⟨1⟩ Align.ONE).expectSize _ = .ret ⟨1⟩),
      liftPanic_lang_bind_ret _ (rfl : assertM (Size.mk 1 == Size.mk 1) _ = .ret ()),
      liftPanic_lang_bind_ret _ hencB, liftPanic_lang_bind_ret _ hdecI,
      liftResult_lang_bind_ok _ hchkI, exceptT_bind_ok _ hderefI]
    rfl
  unfold GlobalEnv.evalUnOpLang GlobalEnv.evalCastOpLang; dsimp only [Memory.T]
  rw [liftPanic_lang_bind_ret _ hlayB, liftPanic_lang_bind_ret _ hlayI,
    liftPanic_lang_bind_ret _ (rfl : (LayoutStrategy.Sized ⟨1⟩ Align.ONE).expectSize _ = .ret ⟨1⟩),
    liftPanic_lang_bind_ret _ (rfl : (LayoutStrategy.Sized ⟨1⟩ Align.ONE).expectSize _ = .ret ⟨1⟩)]
  have hszNe : (Size.mk 1 != Size.mk 1) = false := rfl
  simp only [hszNe, Bool.false_eq_true, ↓reduceIte]
  rw [exceptT_bind_ok _ htrans]; rfl

/-- Pure evaluation of unary integer negation `UnOp.Int .Neg`. -/
theorem evalUnOpLang_intNeg_eq (env : GlobalEnv (BasicMem X86_64))
    {it : IntType} (v : Int)
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8) :
    it.canRepresent (it.bringInBounds (-v)) = true ∧
    (env.evalUnOpLang (.Int .Neg) (.Int v, .Int it)).run =
      .ret (.ok (.Int (it.bringInBounds (-v)), .Int it)) := by
  have hrep := canRepresent_bringInBounds it (-v) hsz
  refine ⟨hrep, ?_⟩
  have hchk : (env.checkValue (.Int (it.bringInBounds (-v))) (.Int it)).run = .ret (.ok ()) := by
    rw [GlobalEnv.checkValue.eq_def]; dsimp only [ensureElseUb]; rw [hrep]; rfl
  unfold GlobalEnv.evalUnOpLang
  rw [liftResult_lang_bind_ok _
      (rfl : (GlobalEnv.evalIntUnOp .Neg v it).run = .ret (.ok (it.bringInBounds (-v)))),
    liftPanic_lang_bind_ret _ (resultPanicM_unwrapM_ok hchk)]
  rfl

/-- `GlobalEnv.comparePtr` on thin pointers (`metadata = none`) reduces to address comparison. -/
theorem comparePtr_of_metadata_none {Prov : Type} {lp rp : Pointer Prov}
    (hlm : lp.metadata = none) (hrm : rp.metadata = none) :
    GlobalEnv.comparePtr lp rp = .ret (compare lp.thin_pointer.addr rp.thin_pointer.addr) := by
  unfold GlobalEnv.comparePtr; rw [hlm, hrm]
  dsimp only [Bind.bind, Pure.pure, ITree.bind, ITree.pure]
  cases compare lp.thin_pointer.addr rp.thin_pointer.addr <;> rfl

/-- Pure evaluation of integer relational comparison `BinOp.Rel rop` (`rop ≠ .Cmp`). -/
theorem evalBinOpLang_rel_int_eq (env : GlobalEnv (BasicMem X86_64))
    {rop : RelOp} (it1 : IntType) (rty : Ty) (l r : Int)
    (hnotCmp : (rop == .Cmp) = false) :
    ∃ b, evalPureRelOp rop l r = some b ∧
      (env.evalBinOpLang (.Rel rop) (.Int l, .Int it1) (.Int r, rty)).run =
        .ret (.ok (.Bool b, .Bool)) := by
  obtain ⟨b, hpure, hrel⟩ := evalRelOp_compare_int l r hnotCmp
  refine ⟨b, hpure, ?_⟩
  unfold GlobalEnv.evalBinOpLang; rw [exceptT_pure_bind]; dsimp only; rw [hrel]; rfl

/-- Pure evaluation of thin-pointer relational comparison `BinOp.Rel rop` (`rop ≠ .Cmp`). -/
theorem evalBinOpLang_rel_ptr_eq (env : GlobalEnv (BasicMem X86_64))
    {rop : RelOp} (pt1 : PtrType) (rty : Ty) {lp rp : Pointer BasicProv}
    (hnotCmp : (rop == .Cmp) = false)
    (hlm : lp.metadata = none) (hrm : rp.metadata = none) :
    ∃ b, evalPureRelOp rop lp.thin_pointer.addr rp.thin_pointer.addr = some b ∧
      (env.evalBinOpLang (.Rel rop) (.Ptr lp, .Ptr pt1) (.Ptr rp, rty)).run =
        .ret (.ok (.Bool b, .Bool)) := by
  obtain ⟨b, hpure, hrel⟩ :=
    evalRelOp_compare_int lp.thin_pointer.addr rp.thin_pointer.addr hnotCmp
  refine ⟨b, hpure, ?_⟩
  unfold GlobalEnv.evalBinOpLang
  rw [liftPanic_lang_bind_ret _ (comparePtr_of_metadata_none hlm hrm)]
  dsimp only; rw [hrel]; rfl

private theorem liftPanic_bind_pureOrPanic {α β : Type} (p : PanicM α)
    (f : α → LangStepM (BasicMem X86_64) β)
    (hf : ∀ a, (∃ r, (f a).run = .ret r) ∨
      (∃ msg k, (f a).run = .vis (.inl (.inl (.panic msg))) k)) :
    (∃ r, (liftM p >>= f : LangStepM (BasicMem X86_64) β).run = .ret r) ∨
    (∃ msg k, (liftM p >>= f : LangStepM (BasicMem X86_64) β).run =
      .vis (.inl (.inl (.panic msg))) k) := by
  cases p with
  | ret a => exact hf a
  | vis q _ => cases q with | panic msg => exact Or.inr ⟨msg, _, rfl⟩

private theorem liftResult_bind_pureOrPanic {α β : Type} (t : ResultPanicM α)
    (f : α → LangStepM (BasicMem X86_64) β)
    (hf : ∀ a, (∃ r, (f a).run = .ret r) ∨
      (∃ msg k, (f a).run = .vis (.inl (.inl (.panic msg))) k)) :
    (∃ r, (liftM t >>= f : LangStepM (BasicMem X86_64) β).run = .ret r) ∨
    (∃ msg k, (liftM t >>= f : LangStepM (BasicMem X86_64) β).run =
      .vis (.inl (.inl (.panic msg))) k) := by
  change (∃ r, ITree.bind (ITree.liftPanic t.run) (ExceptT.bindCont f) = .ret r) ∨
    (∃ msg k, ITree.bind (ITree.liftPanic t.run) (ExceptT.bindCont f) =
      .vis (.inl (.inl (.panic msg))) k)
  cases t.run with
  | ret r =>
      cases r with
      | ok a => exact hf a
      | error e => exact Or.inl ⟨.error e, rfl⟩
  | vis q _ => cases q with | panic msg => exact Or.inr ⟨msg, _, rfl⟩

private theorem exceptT_bind_pureOrPanic {α β : Type}
    (m : LangStepM (BasicMem X86_64) α) (f : α → LangStepM (BasicMem X86_64) β)
    (hm : (∃ r, m.run = .ret r) ∨ (∃ msg k, m.run = .vis (.inl (.inl (.panic msg))) k))
    (hf : ∀ a, (∃ r, (f a).run = .ret r) ∨
      (∃ msg k, (f a).run = .vis (.inl (.inl (.panic msg))) k)) :
    (∃ r, (m >>= f).run = .ret r) ∨
    (∃ msg k, (m >>= f).run = .vis (.inl (.inl (.panic msg))) k) := by
  rw [exceptT_bind_run]
  rcases hm with ⟨r, hr⟩ | ⟨msg, _, hk⟩
  · rw [hr]; cases r with | ok a => exact hf a | error e => exact Or.inl ⟨.error e, rfl⟩
  · rw [hk]; exact Or.inr ⟨msg, _, rfl⟩

theorem evalUnOpLang_intNeg_noMem (env1 env2 : GlobalEnv (BasicMem X86_64))
    (vt : Value BasicProv × Ty) :
    env1.evalUnOpLang (.Int .Neg) vt = env2.evalUnOpLang (.Int .Neg) vt ∧
    ((∃ r, (env2.evalUnOpLang (.Int .Neg) vt).run = .ret r) ∨
     (∃ msg k, (env2.evalUnOpLang (.Int .Neg) vt).run = .vis (.inl (.inl (.panic msg))) k)) := by
  rcases vt with ⟨v, opTy⟩; unfold GlobalEnv.evalUnOpLang
  cases opTy with
  | Int it =>
      cases v with
      | Int i =>
          dsimp only
          have hchk : ∀ x : Int,
              env1.checkValue (.Int x) (.Int it) = env2.checkValue (.Int x) (.Int it) := fun _ => by
            rw [GlobalEnv.checkValue.eq_def, GlobalEnv.checkValue.eq_def]
          refine ⟨?_, ?_⟩
          · congr 1; funext resInt; rw [hchk resInt]
          · refine liftResult_bind_pureOrPanic _ _ fun _ => ?_
            exact liftPanic_bind_pureOrPanic _ _ fun _ => Or.inl ⟨_, rfl⟩
      | _ => exact ⟨rfl, Or.inr ⟨_, _, rfl⟩⟩
  | _ => exact ⟨rfl, Or.inr ⟨_, _, rfl⟩⟩

theorem evalUnOpLang_transmuteInt_noMem (env1 env2 : GlobalEnv (BasicMem X86_64))
    (dst : IntType) (vt : Value BasicProv × Ty) :
    env1.evalUnOpLang (.Cast (.Transmute (.Int dst))) vt =
      env2.evalUnOpLang (.Cast (.Transmute (.Int dst))) vt ∧
    ((∃ r, (env2.evalUnOpLang (.Cast (.Transmute (.Int dst))) vt).run = .ret r) ∨
     (∃ msg k, (env2.evalUnOpLang (.Cast (.Transmute (.Int dst))) vt).run =
       .vis (.inl (.inl (.panic msg))) k)) := by
  rcases vt with ⟨v, oldTy⟩
  have hchk : ∀ rv : Value BasicProv,
      env1.checkValue rv (.Int dst) = env2.checkValue rv (.Int dst) := fun rv => by
    rw [GlobalEnv.checkValue.eq_def, GlobalEnv.checkValue.eq_def]; cases rv <;> rfl
  have hderef : ∀ rv : Value BasicProv,
      env1.checkValueDerefLang rv (.Int dst) =
        env2.checkValueDerefLang rv (.Int dst) := fun rv => by
    rw [GlobalEnv.checkValueDerefLang.eq_def, GlobalEnv.checkValueDerefLang.eq_def]
    cases rv <;> rfl
  have htrans : env1.transmuteLang v oldTy (.Int dst) = env2.transmuteLang v oldTy (.Int dst) := by
    unfold GlobalEnv.transmuteLang
    congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
    congr 1; funext _; congr 1; funext _; congr 1; funext optV
    cases optV with | none => rfl | some rv => dsimp only; rw [hchk rv, hderef rv]
  refine ⟨?_, ?_⟩
  · unfold GlobalEnv.evalUnOpLang GlobalEnv.evalCastOpLang; dsimp only
    congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; rw [htrans]
  · unfold GlobalEnv.evalUnOpLang GlobalEnv.evalCastOpLang
    refine liftPanic_bind_pureOrPanic _ _ fun _ =>
      liftPanic_bind_pureOrPanic _ _ fun _ =>
      liftPanic_bind_pureOrPanic _ _ fun oldSz =>
      liftPanic_bind_pureOrPanic _ _ fun newSz => ?_
    cases (oldSz != newSz) with
    | true => exact Or.inl ⟨_, rfl⟩
    | false =>
        dsimp only [Bool.false_eq_true, ↓reduceIte]
        refine exceptT_bind_pureOrPanic _ _ ?_ (fun _ => Or.inl ⟨_, rfl⟩)
        unfold GlobalEnv.transmuteLang
        refine liftPanic_bind_pureOrPanic _ _ fun _ =>
          liftPanic_bind_pureOrPanic _ _ fun _ =>
          liftPanic_bind_pureOrPanic _ _ fun _ =>
          liftPanic_bind_pureOrPanic _ _ fun _ =>
          liftPanic_bind_pureOrPanic _ _ fun _ =>
          liftPanic_bind_pureOrPanic _ _ fun _ =>
          liftPanic_bind_pureOrPanic _ _ fun optV => ?_
        cases optV with
        | none => exact Or.inl ⟨_, rfl⟩
        | some rv =>
            dsimp only
            refine liftResult_bind_pureOrPanic _ _ fun _ =>
              exceptT_bind_pureOrPanic _ _ ?_ (fun _ => Or.inl ⟨_, rfl⟩)
            rw [GlobalEnv.checkValueDerefLang.eq_def]
            cases rv with | Int _ => exact Or.inl ⟨.ok (), rfl⟩ | _ => exact Or.inr ⟨_, _, rfl⟩

theorem evalBinOpLang_int_noMem (env1 env2 : GlobalEnv (BasicMem X86_64))
    (iop : IntBinOp) (lv rv : Value BasicProv × Ty) :
    env1.evalBinOpLang (.Int iop) lv rv = env2.evalBinOpLang (.Int iop) lv rv ∧
    ((∃ r, (env2.evalBinOpLang (.Int iop) lv rv).run = .ret r) ∨
     (∃ msg k, (env2.evalBinOpLang (.Int iop) lv rv).run = .vis (.inl (.inl (.panic msg))) k)) := by
  refine ⟨rfl, ?_⟩
  rcases lv with ⟨l, lty⟩; rcases rv with ⟨r, rty⟩; unfold GlobalEnv.evalBinOpLang
  cases lty with
  | Int _ =>
      cases l with
      | Int _ =>
          cases r with
          | Int _ => dsimp only; exact liftResult_bind_pureOrPanic _ _ fun _ => Or.inl ⟨_, rfl⟩
          | _ => exact Or.inr ⟨_, _, rfl⟩
      | _ => exact Or.inr ⟨_, _, rfl⟩
  | _ => exact Or.inr ⟨_, _, rfl⟩

theorem evalBinOpLang_rel_noMem (env1 env2 : GlobalEnv (BasicMem X86_64))
    (rop : RelOp) (lv rv : Value BasicProv × Ty) :
    env1.evalBinOpLang (.Rel rop) lv rv = env2.evalBinOpLang (.Rel rop) lv rv ∧
    ((∃ r, (env2.evalBinOpLang (.Rel rop) lv rv).run = .ret r) ∨
     (∃ msg k, (env2.evalBinOpLang (.Rel rop) lv rv).run = .vis (.inl (.inl (.panic msg))) k)) := by
  refine ⟨rfl, ?_⟩
  rcases lv with ⟨l, lty⟩; rcases rv with ⟨r, rty⟩; unfold GlobalEnv.evalBinOpLang
  cases lty with
  | Int _ =>
      cases l with
      | Int _ => cases r with | Int _ => exact Or.inl ⟨_, rfl⟩ | _ => exact Or.inr ⟨_, _, rfl⟩
      | _ => exact Or.inr ⟨_, _, rfl⟩
  | Bool =>
      cases l with
      | Bool _ => cases r with | Bool _ => exact Or.inl ⟨_, rfl⟩ | _ => exact Or.inr ⟨_, _, rfl⟩
      | _ => exact Or.inr ⟨_, _, rfl⟩
  | Ptr _ =>
      cases l with
      | Ptr _ =>
          cases r with
          | Ptr _ => dsimp only; exact liftPanic_bind_pureOrPanic _ _ fun _ => Or.inl ⟨_, rfl⟩
          | _ => exact Or.inr ⟨_, _, rfl⟩
      | _ => exact Or.inr ⟨_, _, rfl⟩
  | _ => exact Or.inr ⟨_, _, rfl⟩

/-! ## 5. `SpecMap LocalName` Fold, `insertOnly`, `remove` & Lookup Algebra -/

theorem specMap_get_empty {V : Type} (k : LocalName) :
    (SpecMap.empty (K := LocalName) (V := V)).get k = none := rfl

theorem specMap_remove_empty {V : Type} (k : LocalName) :
    (SpecMap.empty (K := LocalName) (V := V)).remove k = (none, SpecMap.empty) := rfl

theorem specMap_get_of_mem_entries {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) {nm : LocalName} {v : V} (hmem : (nm, v) ∈ m.entries) :
    m.get nm = some v := by
  unfold LocalKeysSorted at hs
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) → (nm, v) ∈ xs →
      xs.find? (fun (ek, _) => compare ek nm == .eq) = some (nm, v) := by
    intro xs
    induction xs with
    | nil => intro _ h; exact nomatch h
    | cons hd tl ih =>
        intro hpw h; rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        rcases List.mem_cons.mp h with hhead | htail
        · injection hhead with hk hv; subst hk hv
          have hcmp : (compare nm nm == .eq) = true :=
            beq_iff_eq.mpr ((localName_compare_eq_iff nm nm).mpr rfl)
          dsimp only [List.find?]; rw [hcmp]
        · have hlt : lnNat ek < lnNat nm := hpw.1 nm (List.mem_map.mpr ⟨(nm, v), htail, rfl⟩)
          have hne : ek ≠ nm := fun hEq => by subst hEq; exact Nat.lt_irrefl _ hlt
          have hcmp : (compare ek nm == .eq) = false :=
            Bool.eq_false_iff.mpr fun hb =>
              hne ((localName_compare_eq_iff ek nm).mp (beq_iff_eq.mp hb))
          dsimp only [List.find?]; rw [hcmp]; exact ih hpw.2 htail
  unfold SpecMap.get; rw [go m.entries hs hmem]

theorem specMap_mem_entries_of_get {V : Type} {m : SpecMap LocalName V}
    {nm : LocalName} {v : V} (h : m.get nm = some v) : (nm, v) ∈ m.entries := by
  unfold SpecMap.get at h
  cases hf : m.entries.find? (fun (ek, _) => compare ek nm == .eq) with
  | none => rw [hf] at h; cases h
  | some p =>
      rw [hf] at h; injection h with hpSnd
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      rcases p with ⟨ek, ev⟩; dsimp only at hpred hpSnd
      have hpFst : ek = nm := (localName_compare_eq_iff ek nm).mp (beq_iff_eq.mp hpred)
      subst hpFst hpSnd; exact hmem

theorem specMap_insertOnly_keys_eq {V₁ V₂ : Type}
    {m₁ : SpecMap LocalName V₁} {m₂ : SpecMap LocalName V₂}
    (hk : m₁.keys = m₂.keys) (k : LocalName) (v₁ : V₁) (v₂ : V₂) :
    (m₁.insertOnly k v₁).keys = (m₂.insertOnly k v₂).keys := by
  unfold SpecMap.keys at hk ⊢; unfold SpecMap.insertOnly SpecMap.insert
  have go : ∀ (xs : List (LocalName × V₁)) (ys : List (LocalName × V₂)),
      xs.map Prod.fst = ys.map Prod.fst →
      (SpecMap.insertSorted k v₁ xs).2.map Prod.fst =
        (SpecMap.insertSorted k v₂ ys).2.map Prod.fst := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => cases h
    | cons x xtl ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons y ytl =>
            rcases x with ⟨xk, xv⟩; rcases y with ⟨yk, yv⟩
            injection h with hxy htl; subst hxy
            dsimp only [SpecMap.insertSorted]
            cases compare k xk with
            | lt => simp only [List.map_cons, htl]
            | eq => simp only [List.map_cons, htl]
            | gt => simp only [List.map_cons, ih ytl htl]
  exact go m₁.entries m₂.entries hk

theorem specMap_remove_of_get_none {V : Type} {m : SpecMap LocalName V}
    {k : LocalName} (hnone : m.get k = none) : m.remove k = (none, m) := by
  have hall : ∀ p ∈ m.entries, p.1 ≠ k := by
    unfold SpecMap.get at hnone
    cases hf : m.entries.find? (fun (ek, _) => compare ek k == .eq) with
    | some _ => rw [hf] at hnone; cases hnone
    | none =>
        intro p hp hEq
        exact List.find?_eq_none.mp hf p hp
          (beq_iff_eq.mpr ((localName_compare_eq_iff p.1 k).mpr hEq))
  have go : ∀ (xs : List (LocalName × V)),
      (∀ p ∈ xs, p.1 ≠ k) → SpecMap.removeSorted k xs = (none, xs) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro hxs; rcases hd with ⟨ek, ev⟩; dsimp only [SpecMap.removeSorted]
        cases hc : compare k ek with
        | lt => rfl
        | eq =>
            exact False.elim (hxs (ek, ev) (List.mem_cons_self ..)
              ((localName_compare_eq_iff k ek).mp hc).symm)
        | gt => rw [ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))]
  rcases m with ⟨entries⟩; unfold SpecMap.remove; dsimp only at hall ⊢; rw [go entries hall]

theorem specMap_remove_snd_of_get_none {V : Type} {m : SpecMap LocalName V}
    {k : LocalName} (hnone : m.get k = none) : (m.remove k).2 = m :=
  congrArg Prod.snd (specMap_remove_of_get_none hnone)

theorem specMap_insertOnly_remove_of_get_none {V : Type} {m : SpecMap LocalName V}
    {k : LocalName} (v : V) (hnone : m.get k = none) :
    (m.remove k).2.insertOnly k v = m.insertOnly k v := by
  rw [specMap_remove_snd_of_get_none hnone]

theorem localKeysSorted_remove_insertOnly {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) (k : LocalName) (v : V) :
    LocalKeysSorted ((m.remove k).2.insertOnly k v) :=
  localKeysSorted_insertOnly (localKeysSorted_remove hs k) k v

theorem specMap_get_remove_insertOnly_eq {V : Type} (m : SpecMap LocalName V)
    (k : LocalName) (v : V) :
    ((m.remove k).2.insertOnly k v).get k = some v :=
  specMap_get_insertOnly_eq (m.remove k).2 k v

theorem specMap_get_remove_insertOnly_ne {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) {k k' : LocalName} (v : V) (hne : k' ≠ k) :
    ((m.remove k).2.insertOnly k v).get k' = m.get k' := by
  rw [specMap_get_insertOnly_ne (m.remove k).2 hne, specMap_get_remove_ne hs hne]

theorem specMap_three_insertOnly_clean {V : Type}
    {r a0 a1 : LocalName} (pR p0 p1 : V)
    (hne01 : a0 ≠ a1) (hneR0 : r ≠ a0) (hneR1 : r ≠ a1) :
    ((((((SpecMap.empty.remove r).2.insertOnly r pR).remove a0).2).insertOnly a0 p0).remove
      a1).2.insertOnly a1 p1 =
      ((SpecMap.empty.insertOnly r pR).insertOnly a0 p0).insertOnly a1 p1 := by
  have h1 : ((SpecMap.empty.insertOnly r pR).remove a0).2 = SpecMap.empty.insertOnly r pR := by
    apply specMap_remove_snd_of_get_none; rw [specMap_get_insertOnly_ne _ hneR0.symm]; rfl
  have h2 : (((SpecMap.empty.insertOnly r pR).insertOnly a0 p0).remove a1).2 =
      (SpecMap.empty.insertOnly r pR).insertOnly a0 p0 := by
    apply specMap_remove_snd_of_get_none
    rw [specMap_get_insertOnly_ne _ hne01.symm, specMap_get_insertOnly_ne _ hneR1.symm]; rfl
  change (((((SpecMap.empty.insertOnly r pR).remove a0).2).insertOnly a0 p0).remove
    a1).2.insertOnly a1 p1 = _
  rw [h1, h2]

theorem localKeysSorted_foldl_insertOnly_map {α V : Type} (f : α → V)
    (pairs : List (LocalName × α)) :
    ∀ {m : SpecMap LocalName V}, LocalKeysSorted m →
      LocalKeysSorted (pairs.foldl (fun acc p => acc.insertOnly p.1 (f p.2)) m) := by
  induction pairs with
  | nil => intro _ hs; exact hs
  | cons hd tl ih => intro m hs; exact ih (localKeysSorted_insertOnly hs hd.1 (f hd.2))

theorem localKeysSorted_foldl_insertOnly {V : Type} (pairs : List (LocalName × V))
    {m : SpecMap LocalName V} (hs : LocalKeysSorted m) :
    LocalKeysSorted (pairs.foldl (fun acc p => acc.insertOnly p.1 p.2) m) :=
  localKeysSorted_foldl_insertOnly_map id pairs hs

theorem localKeysSorted_foldl_insertOnly_some {V : Type} (pairs : List (LocalName × V))
    {m : SpecMap LocalName (Option V)} (hs : LocalKeysSorted m) :
    LocalKeysSorted (pairs.foldl (fun acc p => acc.insertOnly p.1 (some p.2)) m) :=
  localKeysSorted_foldl_insertOnly_map some pairs hs

theorem specMap_foldl_insertOnly_map_get_not_mem {α V : Type} (f : α → V)
    (pairs : List (LocalName × α)) :
    ∀ (m : SpecMap LocalName V) {k : LocalName},
      k ∉ pairs.map Prod.fst →
      (pairs.foldl (fun acc p => acc.insertOnly p.1 (f p.2)) m).get k = m.get k := by
  induction pairs with
  | nil => intro _ _ _; rfl
  | cons hd tl ih =>
      intro m k hnot; rcases hd with ⟨nm, v⟩; dsimp only [List.foldl_cons]
      have hne : k ≠ nm := fun hEq => hnot (List.mem_cons.mpr (Or.inl hEq))
      have htl : k ∉ tl.map Prod.fst := fun hm => hnot (List.mem_cons.mpr (Or.inr hm))
      rw [ih (m.insertOnly nm (f v)) htl, specMap_get_insertOnly_ne m hne]

theorem specMap_foldl_insertOnly_get_not_mem {V : Type} (pairs : List (LocalName × V))
    (m : SpecMap LocalName V) {k : LocalName} (hnot : k ∉ pairs.map Prod.fst) :
    (pairs.foldl (fun acc p => acc.insertOnly p.1 p.2) m).get k = m.get k :=
  specMap_foldl_insertOnly_map_get_not_mem id pairs m hnot

theorem specMap_foldl_insertOnly_some_get_not_mem {V : Type} (pairs : List (LocalName × V))
    (m : SpecMap LocalName (Option V)) {k : LocalName} (hnot : k ∉ pairs.map Prod.fst) :
    (pairs.foldl (fun acc p => acc.insertOnly p.1 (some p.2)) m).get k = m.get k :=
  specMap_foldl_insertOnly_map_get_not_mem some pairs m hnot

theorem specMap_foldl_insertOnly_map_get_agree {α V : Type} (f : α → V)
    (pairs : List (LocalName × α)) :
    ∀ (mA mB : SpecMap LocalName V),
      (∀ k, k ∉ pairs.map Prod.fst → mA.get k = mB.get k) →
      ∀ k,
        (pairs.foldl (fun m p => m.insertOnly p.1 (f p.2)) mA).get k =
        (pairs.foldl (fun m p => m.insertOnly p.1 (f p.2)) mB).get k := by
  induction pairs with
  | nil => intro _ _ hout k; exact hout k (fun hm => nomatch hm)
  | cons hd tl ih =>
      intro mA mB hout k; rcases hd with ⟨nm, v⟩; dsimp only [List.foldl_cons]
      refine ih (mA.insertOnly nm (f v)) (mB.insertOnly nm (f v)) (fun k' hk' => ?_) k
      by_cases hkn : k' = nm
      · subst hkn; rw [specMap_get_insertOnly_eq, specMap_get_insertOnly_eq]
      · rw [specMap_get_insertOnly_ne mA hkn, specMap_get_insertOnly_ne mB hkn]
        exact hout k' (fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hkn h1
          · exact hk' h2)

theorem specMap_foldl_insertOnly_get_agree {V : Type} (pairs : List (LocalName × V))
    (mA mB : SpecMap LocalName V)
    (hout : ∀ k, k ∉ pairs.map Prod.fst → mA.get k = mB.get k) (k : LocalName) :
    (pairs.foldl (fun m p => m.insertOnly p.1 p.2) mA).get k =
    (pairs.foldl (fun m p => m.insertOnly p.1 p.2) mB).get k :=
  specMap_foldl_insertOnly_map_get_agree id pairs mA mB hout k

theorem specMap_foldl_insertOnly_some_get_agree {V : Type} (pairs : List (LocalName × V))
    (mA mB : SpecMap LocalName (Option V))
    (hout : ∀ k, k ∉ pairs.map Prod.fst → mA.get k = mB.get k) (k : LocalName) :
    (pairs.foldl (fun m p => m.insertOnly p.1 (some p.2)) mA).get k =
    (pairs.foldl (fun m p => m.insertOnly p.1 (some p.2)) mB).get k :=
  specMap_foldl_insertOnly_map_get_agree some pairs mA mB hout k

theorem specMap_foldl_zip_insertOnly_some_get_agree {V : Type}
    (nms : List LocalName) (vs : List V)
    (mA mB : SpecMap LocalName (Option V))
    (hlen : vs.length = nms.length)
    (hout : ∀ k, k ∉ nms → mA.get k = mB.get k) (k : LocalName) :
    ((nms.zip vs).foldl (fun m p => m.insertOnly p.1 (some p.2)) mA).get k =
    ((nms.zip vs).foldl (fun m p => m.insertOnly p.1 (some p.2)) mB).get k := by
  have hfst : (nms.zip vs).map Prod.fst = nms := List.map_fst_zip (by omega)
  exact specMap_foldl_insertOnly_some_get_agree (nms.zip vs) mA mB
    (fun k' hk' => hout k' (hfst ▸ hk')) k

/-! ## 6. Stack-Snoc & Two-Frame `curFrame` / `mutateCurFrame` / `jumpToBlock` Helpers -/

private theorem list_getLast?_snoc_aux {α : Type} (pre : List α) (x : α) :
    (pre ++ [x]).getLast? = some x := by
  induction pre with
  | nil => rfl
  | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => exact ih

private theorem list_getElem?_snoc_len_aux {α : Type} (pre : List α) (x : α) :
    (pre ++ [x])[pre.length]? = some x := by
  induction pre with | nil => rfl | cons _ _ ih => exact ih

private theorem list_set_snoc_len_aux {α : Type} (pre : List α) (x y : α) :
    (pre ++ [x]).set pre.length y = pre ++ [y] := by
  induction pre with | nil => rfl | cons a _ ih => exact congrArg (a :: ·) ih

private theorem specList_len_snoc_sub_one {α : Type} (pre : List α) (x : α) :
    SpecList.len (pre ++ [x]) - 1 = Int.ofNat pre.length := by
  unfold SpecList.len
  rw [List.length_append]
  simp only [List.length_singleton, Int.ofNat_eq_natCast]
  omega

private theorem specList_indexAtM_snoc_last {α : Type} (pre : List α) (x : α) :
    SpecList.indexAtM (pre ++ [x]) (Int.ofNat pre.length) = .ret x := by
  unfold SpecList.indexAtM assertM Option.unwrapM
  have hnn : decide (Int.ofNat pre.length ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have hto : (Int.ofNat pre.length).toNat = pre.length := rfl
  simp only [hnn, ↓reduceIte, hto, list_getElem?_snoc_len_aux]
  rfl

theorem thread_curFrame_snoc {M : Type} [inst : Memory M]
    (pre : List (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : List (ThinPointer inst.Provenance)) :
    ({ stack := pre ++ [fr], state := st, unwind_payloads := up } : Thread M).curFrame =
      .ret fr := by
  unfold Thread.curFrame SpecList.last; rw [list_getLast?_snoc_aux]; rfl

theorem thread_curFrame_two {M : Type} [inst : Memory M]
    (c0 c1 : StackFrame M) (st : ThreadState) (up : List (ThinPointer inst.Provenance)) :
    ({ stack := [c0, c1], state := st, unwind_payloads := up } : Thread M).curFrame =
      .ret c1 :=
  thread_curFrame_snoc [c0] c1 st up

theorem thread_mutateCurFrame_snoc_panic {M : Type} [inst : Memory M] {O : Type}
    (pre : List (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : List (ThinPointer inst.Provenance))
    (f : StackFrame M → PanicM (O × StackFrame M))
    {out : O} {fr' : StackFrame M} (hf : f fr = .ret (out, fr')) :
    ({ stack := pre ++ [fr], state := st, unwind_payloads := up } : Thread M).mutateCurFrame
        (m := PanicM) f =
      .ret (out, { stack := pre ++ [fr'], state := st, unwind_payloads := up }) := by
  unfold Thread.mutateCurFrame SpecList.mutateAtM
  have hne : (pre ++ [fr]).isEmpty = false := by cases pre <;> rfl
  rw [hne, specList_len_snoc_sub_one]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [specList_indexAtM_snoc_last]
  change ITree.bind (ITree.bind (f fr) _) _ = _
  rw [hf]; dsimp only [ITree.bind]
  have hto : (Int.ofNat pre.length).toNat = pre.length := rfl
  rw [hto, list_set_snoc_len_aux]; rfl

theorem thread_mutateCurFrame_two_panic {M : Type} [inst : Memory M] {O : Type}
    (c0 c1 : StackFrame M) (st : ThreadState) (up : List (ThinPointer inst.Provenance))
    (f : StackFrame M → PanicM (O × StackFrame M))
    {out : O} {c1' : StackFrame M} (hf : f c1 = .ret (out, c1')) :
    ({ stack := [c0, c1], state := st, unwind_payloads := up } : Thread M).mutateCurFrame
        (m := PanicM) f =
      .ret (out, { stack := [c0, c1'], state := st, unwind_payloads := up }) :=
  thread_mutateCurFrame_snoc_panic [c0] c1 st up f hf

theorem thread_jumpToBlock_snoc {M : Type} [inst : Memory M]
    (pre : List (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : List (ThinPointer inst.Provenance)) (b : BbName) :
    ({ stack := pre ++ [fr], state := st, unwind_payloads := up } : Thread M).jumpToBlock b =
      .ret { stack := pre ++ [fr.jumpToBlock b], state := st, unwind_payloads := up } := by
  unfold Thread.jumpToBlock; dsimp only [Bind.bind, Pure.pure]
  rw [thread_mutateCurFrame_snoc_panic pre fr st up _ rfl]; rfl

theorem thread_jumpToBlock_two {M : Type} [inst : Memory M]
    (c0 c1 : StackFrame M) (st : ThreadState) (up : List (ThinPointer inst.Provenance))
    (b : BbName) :
    ({ stack := [c0, c1], state := st, unwind_payloads := up } : Thread M).jumpToBlock b =
      .ret { stack := [c0, c1.jumpToBlock b], state := st, unwind_payloads := up } :=
  thread_jumpToBlock_snoc [c0] c1 st up b

theorem thread_mutateCurFrame_snoc_lang {M : Type} [inst : Memory M] {O : Type}
    (pre : List (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : List (ThinPointer inst.Provenance))
    (f : StackFrame M → LangStepM M (O × StackFrame M)) :
    (({ stack := pre ++ [fr], state := st, unwind_payloads := up } : Thread M).mutateCurFrame
        (m := LangStepM M) f).run =
      (f fr >>= fun res =>
        pure (res.1, ({ stack := pre ++ [res.2], state := st, unwind_payloads := up } :
          Thread M))).run := by
  unfold Thread.mutateCurFrame SpecList.mutateAtM
  have hne : (pre ++ [fr]).isEmpty = false := by cases pre <;> rfl
  rw [hne, specList_len_snoc_sub_one]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [specList_indexAtM_snoc_last]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, Pure.pure, ITree.pure, ITree.bind]
  rw [bind_liftPanic_lang_ret]
  dsimp only [ExceptT.bindCont, ExceptT.pure]
  rw [ITree.bind_assoc]
  congr 1; funext r
  rcases r with _ | ⟨_, _⟩
  · rfl
  · dsimp only [ExceptT.bindCont, ITree.bind]
    have hto : (Int.ofNat pre.length).toNat = pre.length := rfl
    rw [hto, list_set_snoc_len_aux]; rfl

theorem thread_mutateCurFrame_two_lang {M : Type} [inst : Memory M] {O : Type}
    (c0 c1 : StackFrame M) (st : ThreadState) (up : List (ThinPointer inst.Provenance))
    (f : StackFrame M → LangStepM M (O × StackFrame M)) :
    (({ stack := [c0, c1], state := st, unwind_payloads := up } : Thread M).mutateCurFrame
        (m := LangStepM M) f).run =
      (f c1 >>= fun res =>
        pure (res.1, ({ stack := [c0, res.2], state := st, unwind_payloads := up } :
          Thread M))).run :=
  thread_mutateCurFrame_snoc_lang [c0] c1 st up f

/-! ## 7. Shared `PrefixPreserved` & `LocalSlotSim` Preservation Lemmas -/

theorem prefixPreserved_refl (mm0 : BasicMem X86_64) :
    PrefixPreserved mm0.allocations.length mm0 mm0 :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem prefixPreserved_push {N0 : Nat} {mm0 mm : BasicMem X86_64}
    (hpre : PrefixPreserved N0 mm0 mm) (alloc : Allocation Unit Unit) :
    PrefixPreserved N0 mm0 ⟨mm.allocations ++ [alloc]⟩ := by
  rcases hpre with ⟨h0, h1, heq⟩
  refine ⟨h0, by rw [List.length_append]; omega, fun i hi => ?_⟩
  have hilt : i < mm.allocations.length := Nat.lt_of_lt_of_le hi h1
  rw [List.getElem_append_left hilt]
  exact heq i hi

theorem prefixPreserved_set {N0 k : Nat} {mm0 mm : BasicMem X86_64}
    (hpre : PrefixPreserved N0 mm0 mm) (hkN : N0 ≤ k)
    (alloc : Allocation Unit Unit) :
    PrefixPreserved N0 mm0 ⟨mm.allocations.set k alloc⟩ := by
  rcases hpre with ⟨h0, h1, heq⟩
  refine ⟨h0, by rw [List.length_set]; exact h1, fun i hi => ?_⟩
  rw [List.getElem_set_ne (by omega)]
  exact heq i hi

theorem layout_of_scalarRoundTrip {ty : Ty} {sz : Size} {al : Align}
    (hrt : ScalarRoundTrip ty) (hlay : ty.layout? X86_64 = some (.Sized sz al)) :
    ty.layout X86_64 = .ret (.Sized sz al) ∧ Target.validSize X86_64 sz = true := by
  rcases hrt.2 with ⟨sz', al', hlay', hlayM, _, _, hvs, _⟩
  rw [hlay] at hlay'
  injection hlay' with heq
  cases heq
  exact ⟨hlayM, hvs⟩

theorem localSlotSim_empty (fn : Function) (N0 : Nat) (mm : BasicMem X86_64)
    (hn0 : N0 ≤ mm.allocations.length)
    (hScalar : ∀ nm ty, fn.locals.get nm = some ty → ScalarRoundTrip ty) :
    LocalSlotSim fn N0 SpecMap.empty SpecMap.empty mm where
  n0_le := hn0
  rSorted := localKeysSorted_empty
  fSorted := localKeysSorted_empty
  hScalar := hScalar
  dom_none := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  slots := fun _ _ h => nomatch h
  disjoint := fun _ _ _ _ h => nomatch h

theorem localSlotSim_congr_rLocs
    {fn : Function} {N0 : Nat}
    {rLocs rLocs' : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hsort : LocalKeysSorted rLocs')
    (hget : ∀ nm, rLocs'.get nm = rLocs.get nm) :
    LocalSlotSim fn N0 rLocs' fLocs mm where
  n0_le := hsim.n0_le
  rSorted := hsort
  fSorted := hsim.fSorted
  hScalar := hsim.hScalar
  dom_none := fun nm => by rw [hget nm]; exact hsim.dom_none nm
  slots := fun nm optV h => by rw [hget nm] at h; exact hsim.slots nm optV h
  disjoint := hsim.disjoint

theorem basicProv_id_inj {k1 k2 : Nat}
    (h : (some (⟨Int.ofNat k1⟩, ()) : Option BasicProv) = some (⟨Int.ofNat k2⟩, ())) :
    k1 = k2 := by
  injection h with hPair
  injection hPair with hId _
  injection hId with hInt
  exact Int.ofNat.inj hInt

private theorem localSlotSim_slots_lift {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs fLocs' : SpecMap LocalName (ThinPointer BasicProv)}
    {mm mm' : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    {nm' : LocalName} {optV' : Option (Value BasicProv)}
    (hr : rLocs.get nm' = some optV')
    (hfEq : fLocs'.get nm' = fLocs.get nm')
    (hMem : ∀ k' (hk' : k' < mm.allocations.length),
      fLocs.get nm' = some ⟨(mm.allocations[k']'hk').addr, some (⟨Int.ofNat k'⟩, ())⟩ →
      ∃ hk'2 : k' < mm'.allocations.length, mm'.allocations[k']'hk'2 = mm.allocations[k']'hk') :
    ∃ ty' sz' al' k', ∃ (hk'2 : k' < mm'.allocations.length),
      fn.locals.get nm' = some ty' ∧
      ty'.layout? X86_64 = some (.Sized sz' al') ∧
      N0 ≤ k' ∧
      fLocs'.get nm' = some ⟨(mm'.allocations[k']'hk'2).addr, some (⟨Int.ofNat k'⟩, ())⟩ ∧
      (mm'.allocations[k']'hk'2).live = true ∧
      (mm'.allocations[k']'hk'2).kind = .Stack ∧
      (mm'.allocations[k']'hk'2).align = al' ∧
      al'.isAligned (mm'.allocations[k']'hk'2).addr = true ∧
      (mm'.allocations[k']'hk'2).data.length = sz'.raw ∧
      (Ty.decode X86_64 (Prov := BasicProv) ty' (mm'.allocations[k']'hk'2).data).run = .ret optV' ∧
      (∀ v, optV' = some v → ScalarValOk ty' v) := by
  obtain ⟨ty', sz', al', k', hk', h1, h2, h3, hf', h4, h5, h6, h7, h8, h9, h10⟩ :=
    hsim.slots nm' optV' hr
  obtain ⟨hk'2, haEq⟩ := hMem k' hk' hf'
  exact ⟨ty', sz', al', k', hk'2, h1, h2, h3, by rw [hfEq, haEq]; exact hf',
    by rw [haEq]; exact h4, by rw [haEq]; exact h5, by rw [haEq]; exact h6,
    by rw [haEq]; exact h7, by rw [haEq]; exact h8, by rw [haEq]; exact h9, h10⟩

private theorem localSlotSim_remove_core
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm mm' : BasicMem X86_64} {nm : LocalName}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hn0 : N0 ≤ mm'.allocations.length)
    (hMem : ∀ nm' k' (hk' : k' < mm.allocations.length), nm' ≠ nm →
      fLocs.get nm' = some ⟨(mm.allocations[k']'hk').addr, some (⟨Int.ofNat k'⟩, ())⟩ →
      ∃ hk'2 : k' < mm'.allocations.length, mm'.allocations[k']'hk'2 = mm.allocations[k']'hk') :
    LocalSlotSim fn N0 (rLocs.remove nm).2 (fLocs.remove nm).2 mm' where
  n0_le := hn0
  rSorted := localKeysSorted_remove hsim.rSorted nm
  fSorted := localKeysSorted_remove hsim.fSorted nm
  hScalar := hsim.hScalar
  dom_none := fun nm' => by
    by_cases hne : nm' = nm
    · subst hne
      rw [specMap_get_remove_self hsim.rSorted, specMap_get_remove_self hsim.fSorted]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [specMap_get_remove_ne hsim.rSorted hne, specMap_get_remove_ne hsim.fSorted hne]
      exact hsim.dom_none nm'
  slots := fun nm' optV' hr' => by
    by_cases hne : nm' = nm
    · subst hne; rw [specMap_get_remove_self hsim.rSorted] at hr'; cases hr'
    · rw [specMap_get_remove_ne hsim.rSorted hne] at hr'
      exact localSlotSim_slots_lift hsim hr' (specMap_get_remove_ne hsim.fSorted hne)
        (fun k' hk' hf' => hMem nm' k' hk' hne hf')
  disjoint := fun nm1 nm2 p1 p2 hp1 hp2 hne =>
    hsim.disjoint nm1 nm2 p1 p2
      (specMap_get_remove_sub hsim.fSorted nm nm1 p1 hp1)
      (specMap_get_remove_sub hsim.fSorted nm nm2 p2 hp2) hne

theorem localSlotSim_remove_none
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    {nm : LocalName} (hrNone : rLocs.get nm = none) :
    (fLocs.remove nm).1 = none ∧
    LocalSlotSim fn N0 (rLocs.remove nm).2 (fLocs.remove nm).2 mm :=
  ⟨(specMap_remove_fst_eq_get hsim.fSorted nm).trans ((hsim.dom_none nm).mp hrNone),
    localSlotSim_remove_core hsim hsim.n0_le (fun _ _ hk' _ _ => ⟨hk', rfl⟩)⟩

/-- Concrete-index stack-slot removal preserving `PrefixPreserved` and `LocalSlotSim`. -/
theorem localSlotSim_dealloc_at
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hpre : PrefixPreserved N0 mm0 mm)
    {nm : LocalName} {optV : Option (Value BasicProv)}
    (hrSome : rLocs.get nm = some optV) :
    ∃ ty sz al k, ∃ (hk : k < mm.allocations.length),
      fn.locals.get nm = some ty ∧
      ty.layout? X86_64 = some (.Sized sz al) ∧
      N0 ≤ k ∧
      (fLocs.remove nm).1 = some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ ∧
      (mm.allocations[k]'hk).live = true ∧
      (mm.allocations[k]'hk).kind = .Stack ∧
      (mm.allocations[k]'hk).data.length = sz.raw ∧
      (mm.allocations[k]'hk).align = al ∧
      PrefixPreserved N0 mm0
        ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩ ∧
      LocalSlotSim fn N0 (rLocs.remove nm).2 (fLocs.remove nm).2
        ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩ := by
  obtain ⟨ty, sz, al, k, hk, hty, hlay, hkN, hfGet, hlive, hkind, halEq, _, hlen, _, _⟩ :=
    hsim.slots nm optV hrSome
  let mm' : BasicMem X86_64 := ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩
  refine ⟨ty, sz, al, k, hk, hty, hlay, hkN,
    (specMap_remove_fst_eq_get hsim.fSorted nm).trans hfGet,
    hlive, hkind, hlen, halEq, prefixPreserved_set hpre hkN _,
    localSlotSim_remove_core hsim
      (by show N0 ≤ (mm.allocations.set k _).length; rw [List.length_set]; exact hsim.n0_le)
      fun nm' k' hk' hne hf' => ?_⟩
  have hkNe : k' ≠ k := fun heq => by subst heq; exact hsim.disjoint nm' nm _ _ hf' hfGet hne rfl
  have hk'2 : k' < mm'.allocations.length := by
    show k' < (mm.allocations.set k _).length; rw [List.length_set]; exact hk'
  exact ⟨hk'2, List.getElem_set_ne hkNe.symm hk'2⟩

theorem localSlotSim_remove_some
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hpre : PrefixPreserved N0 mm0 mm)
    {nm : LocalName} {optV : Option (Value BasicProv)}
    (hrSome : rLocs.get nm = some optV) :
    ∃ ty sz al ptr mm',
      fn.locals.get nm = some ty ∧
      ty.layout X86_64 = .ret (.Sized sz al) ∧
      (fLocs.remove nm).1 = some ptr ∧
      (Memory.deallocate mm ptr .Stack sz al).run = .ret (.ok mm') ∧
      PrefixPreserved N0 mm0 mm' ∧
      LocalSlotSim fn N0 (rLocs.remove nm).2 (fLocs.remove nm).2 mm' := by
  obtain ⟨ty, sz, al, k, hk, hty, hlay, _, hfRm, hlive, hkind, hlen, halEq, hpre', hslot'⟩ :=
    localSlotSim_dealloc_at hsim hpre hrSome
  obtain ⟨hlayM, _⟩ := layout_of_scalarRoundTrip (hsim.hScalar nm ty hty) hlay
  exact ⟨ty, sz, al, ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩,
    ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩,
    hty, hlayM, hfRm, basicMem_memDealloc_at_slot hk hlive hkind hlen halEq, hpre', hslot'⟩

theorem localSlotSim_alloc_fresh
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hpre : PrefixPreserved N0 mm0 mm)
    {nm : LocalName} {ty : Ty} {sz : Size} {al : Align} {addr : Int}
    (hty : fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hal : al.isAligned addr = true) :
    let id : AllocId := ⟨Int.ofNat mm.allocations.length⟩
    let alloc : Allocation Unit Unit := {
      data := List.replicate sz.bytesNat .Uninit
      addr := addr, align := al, kind := .Stack, live := true, extra := ()
    }
    let ptr : ThinPointer BasicProv := ⟨addr, some (id, ())⟩
    let mm' : BasicMem X86_64 := ⟨mm.allocations ++ [alloc]⟩
    PrefixPreserved N0 mm0 mm' ∧
    LocalSlotSim fn N0 (rLocs.insertOnly nm (initLocalVal ty))
      (fLocs.insertOnly nm ptr) mm' := by
  intro id alloc ptr mm'
  have hrt := hsim.hScalar nm ty hty
  refine ⟨prefixPreserved_push hpre alloc, ?_⟩
  have hkNew : mm.allocations.length < mm'.allocations.length := by
    show mm.allocations.length < (mm.allocations ++ [alloc]).length
    rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
  have haNew : mm'.allocations[mm.allocations.length]'hkNew = alloc := by
    show (mm.allocations ++ [alloc])[mm.allocations.length]'hkNew = alloc
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
  refine {
    n0_le := Nat.le_trans hsim.n0_le (Nat.le_of_lt hkNew)
    rSorted := localKeysSorted_insertOnly hsim.rSorted nm (initLocalVal ty)
    fSorted := localKeysSorted_insertOnly hsim.fSorted nm ptr
    hScalar := hsim.hScalar
    dom_none := fun nm' => by
      by_cases hne : nm' = nm
      · subst hne; rw [specMap_get_insertOnly_eq, specMap_get_insertOnly_eq]
        exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
      · rw [specMap_get_insertOnly_ne _ hne, specMap_get_insertOnly_ne _ hne]
        exact hsim.dom_none nm'
    slots := fun nm' optV hr' => by
      by_cases hne : nm' = nm
      · subst hne
        rw [specMap_get_insertOnly_eq] at hr'; cases hr'
        rcases hrt.2 with ⟨sz', al', hlay', _, _, _, _, _, _, _, hdecU⟩
        rw [hlay] at hlay'; injection hlay' with heq; cases heq
        exact ⟨ty, sz, al, mm.allocations.length, hkNew, hty, hlay, hsim.n0_le,
          by rw [specMap_get_insertOnly_eq, haNew], by rw [haNew], by rw [haNew], by rw [haNew],
          by rw [haNew]; exact hal, by rw [haNew]; exact List.length_replicate,
          by rw [haNew]; exact hdecU,
          fun _ hv => (ScalarExprValWf.of_initLocalVal hrt hv).to_scalarValOk hrt⟩
      · rw [specMap_get_insertOnly_ne _ hne] at hr'
        exact localSlotSim_slots_lift hsim hr' (specMap_get_insertOnly_ne _ hne _)
          (fun k' hk' _ => ⟨Nat.lt_trans hk' hkNew, List.getElem_append_left hk'⟩)
    disjoint := fun nm1 nm2 p1 p2 hp1 hp2 hne => by
      have provNe : ∀ nmX pX, fLocs.get nmX = some pX →
          pX.provenance ≠ some (id, ()) := by
        intro nmX pX hfX hEq
        cases hrX : rLocs.get nmX with
        | none => rw [(hsim.dom_none nmX).mp hrX] at hfX; cases hfX
        | some ov =>
            obtain ⟨_, _, _, kX, hkX, _, _, _, hfX', _⟩ := hsim.slots nmX ov hrX
            rw [hfX] at hfX'; cases hfX'
            have := basicProv_id_inj hEq; omega
      by_cases h1 : nm1 = nm
      · subst h1; rw [specMap_get_insertOnly_eq] at hp1; cases hp1
        rw [specMap_get_insertOnly_ne _ hne.symm] at hp2
        exact (provNe nm2 p2 hp2).symm
      · rw [specMap_get_insertOnly_ne _ h1] at hp1
        by_cases h2 : nm2 = nm
        · subst h2; rw [specMap_get_insertOnly_eq] at hp2; cases hp2
          exact provNe nm1 p1 hp1
        · rw [specMap_get_insertOnly_ne _ h2] at hp2
          exact hsim.disjoint nm1 nm2 p1 p2 hp1 hp2 hne
  }

theorem localSlotSim_update_bytes
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {mm : BasicMem X86_64}
    (hsim : LocalSlotSim fn N0 rLocs fLocs mm)
    (hpre : PrefixPreserved N0 mm0 mm)
    {nm : LocalName} {oldOptV newOptV : Option (Value BasicProv)}
    {ty : Ty} {sz : Size} {al : Align} {k : Nat} (hk : k < mm.allocations.length)
    (hrSome : rLocs.get nm = some oldOptV)
    (hty : fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hkN : N0 ≤ k)
    (hfGet : fLocs.get nm = some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    {bs : List (AbstractByte BasicProv)}
    (hbsLen : bs.length = sz.raw)
    (hdec : (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret newOptV)
    (hok : ∀ v, newOptV = some v → ScalarValOk ty v) :
    let mm' : BasicMem X86_64 :=
      ⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩
    PrefixPreserved N0 mm0 mm' ∧
    LocalSlotSim fn N0 (rLocs.insertOnly nm newOptV) fLocs mm' := by
  intro mm'
  obtain ⟨ty0, sz0, al0, k0, hk0, hty0, hlay0, _, hfGet0,
          hlive0, hkind0, halEq0, halAl0, _, _, _⟩ := hsim.slots nm oldOptV hrSome
  rw [hty] at hty0; cases hty0
  rw [hlay] at hlay0; injection hlay0 with hls; cases hls
  rw [hfGet] at hfGet0; injection hfGet0 with hpEq
  have hkEq : k0 = k := basicProv_id_inj (congrArg ThinPointer.provenance hpEq).symm
  subst hkEq
  refine ⟨prefixPreserved_set hpre hkN _, ?_⟩
  have hk2 : k0 < mm'.allocations.length := by
    show k0 < (mm.allocations.set k0 _).length; rw [List.length_set]; exact hk
  have haSelf : mm'.allocations[k0]'hk2 = { (mm.allocations[k0]'hk) with data := bs } :=
    List.getElem_set_self hk2
  refine {
    n0_le := by show N0 ≤ (mm.allocations.set k0 _).length; rw [List.length_set]; exact hsim.n0_le
    rSorted := localKeysSorted_insertOnly hsim.rSorted nm newOptV
    fSorted := hsim.fSorted
    hScalar := hsim.hScalar
    dom_none := fun nm' => by
      by_cases hne : nm' = nm
      · subst hne; rw [specMap_get_insertOnly_eq, hfGet]
        exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
      · rw [specMap_get_insertOnly_ne _ hne]; exact hsim.dom_none nm'
    slots := fun nm' optV' hr' => by
      by_cases hne : nm' = nm
      · subst hne; rw [specMap_get_insertOnly_eq] at hr'; cases hr'
        exact ⟨ty, sz, al, k0, hk2, hty, hlay, hkN, by rw [haSelf]; exact hfGet,
          by rw [haSelf]; exact hlive0, by rw [haSelf]; exact hkind0,
          by rw [haSelf]; exact halEq0, by rw [haSelf]; exact halAl0,
          by rw [haSelf]; exact hbsLen, by rw [haSelf]; exact hdec, hok⟩
      · rw [specMap_get_insertOnly_ne _ hne] at hr'
        refine localSlotSim_slots_lift hsim hr' rfl fun k' hk' hf' => ?_
        have hkNe : k' ≠ k0 := fun heq => by
          subst heq; exact hsim.disjoint nm' nm _ _ hf' hfGet hne rfl
        have hk'2 : k' < mm'.allocations.length := by
          show k' < (mm.allocations.set k0 _).length; rw [List.length_set]; exact hk'
        exact ⟨hk'2, List.getElem_set_ne hkNe.symm hk'2⟩
    disjoint := hsim.disjoint
  }

end

end LeanQbe.T.Frontend.MiniRustSpec
