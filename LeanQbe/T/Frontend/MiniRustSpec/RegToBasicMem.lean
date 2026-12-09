/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.BasicMemCodec

/-!
# Promoted-Local to `BasicMem` Simulation (`MiniRustSpec.RegToBasicMem`)

Proves the arbitrary-address demonic simulation `RegFuncWp → FuncWp X86_64`
(`funcWp_of_regFuncWp`) and the `FuncWp → SafeRun` convergence bridge (`funcWp_toSafeSteps`)
(`<= std3`, `0` sorry, `0` axiom):
- **`ArbLocalsSim` / `ArbSimReg`**: simulation invariant between `FrameState X86_64` and
  `RegFrameState` sound for arbitrary demonic `pickInt` addresses chosen by `BasicMemory.allocate`.
- **`regEvalVal_sim`**: value-evaluation equivalence and scalar representability under `CoreExprWf`
  and `CoreExprUnsignedDiv`.
- **`funcWp_of_regFuncWp`**: transfers `RegFuncWp` on `BasicMemory.new` to `FuncWp X86_64`.
- **`funcWp_toSafeSteps`**: lifts call-free `FuncWp X86_64` to coinductive `Specr.SafeRun`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr
open LeanQbe.T (Tup Sym)

public section

/-! ## 1. `NdResultM.wp` & `BasicMemory.allocate` Helpers -/

private theorem ndResultM_wp_pure {α : Type} {Q : α → Prop} {A : Prop} (x : α) (hx : Q x) :
    NdResultM.wp Q A (pure x) :=
  hx

private theorem ndResultM_wp_bind {α β : Type} {Q : β → Prop} {A : Prop}
    {m : NdResultM BasicProv α} {f : α → NdResultM BasicProv β}
    (h : NdResultM.wp (fun a => NdResultM.wp Q A (f a)) A m) :
    NdResultM.wp Q A (m >>= f) := by
  unfold NdResultM.wp at h ⊢
  change SpecTree.wp _ (ITree.bind m.run (ExceptT.bindCont f))
  apply SpecTree.wp_bind
  refine SpecTree.wp_mono ?_ h
  intro r hr
  cases r with
  | ok a => exact hr
  | error e =>
      dsimp only [ExceptT.bindCont, Pure.pure, ITree.pure, SpecTree.wp]
      cases e <;> exact hr

private theorem ndResultM_wp_liftPanic_ok {α : Type} {Q : α → Prop} {A : Prop}
    {m : ResultPanicM α} {x : α} (hm : m.run = .ret (.ok x)) (hx : Q x) :
    NdResultM.wp Q A (liftM m) := by
  unfold NdResultM.wp
  change SpecTree.wp _ (ITree.liftPanic m.run)
  rw [hm]
  exact hx

private theorem validSize_of_le_eight {sz : Size} (h8 : sz.raw ≤ 8) :
    Target.validSize X86_64 sz = true := by
  unfold Target.validSize Target.valid_size instTargetX86_64
  unfold SpecInt.inBounds SpecInt.bringInBounds Size.fromBytesConst Size.isZero Size.bytes
  dsimp only
  have hlo : (0 : Int) ≤ Int.ofNat sz.raw := Int.natCast_nonneg _
  have hhi : Int.ofNat sz.raw < Int.ofNat (2 ^ (8 * 8)) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hmod : (Int.ofNat sz.raw).emod (Int.ofNat (2 ^ (8 * 8))) = Int.ofNat sz.raw := by
    change Int.ofNat sz.raw % Int.ofNat (2 ^ (8 * 8)) = _
    exact Int.emod_eq_of_lt hlo hhi
  rw [hmod]
  simp
  omega

private theorem basicMem_allocate_wp (mm : BasicMem X86_64) (sz : Size) (al : Align)
    {Q : ThinPointer BasicProv × BasicMem X86_64 → Prop} {A : Prop}
    (hvalid : Target.validSize X86_64 sz = true)
    (hk : ∀ (addr : Int),
      al.isAligned addr = true →
      let a : Allocation Unit Unit := {
        data := List.replicate sz.raw .Uninit
        addr := addr
        align := al
        kind := .Stack
        live := true
        extra := ()
      }
      Q ({ addr := addr, provenance := some (⟨Int.ofNat mm.allocations.length⟩, ()) },
         { allocations := mm.allocations ++ [a] })) :
    NdResultM.wp Q A (mm.allocate .Stack sz al () ()) := by
  unfold BasicMemory.allocate
  rw [hvalid]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold NdResultM.wp
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, MonadLift.monadLift,
    ExceptT.lift, Pure.pure, ExceptT.pure, pickInt, ITree.bind, SpecTree.wp,
    ExceptT.bindCont]
  intro x
  have hal : al.isAligned x.val = true := by
    have hp := x.property
    dsimp only at hp
    by_cases hle : x.val ≤ 0
    · simp [hle] at hp
    · simp only [hle, ↓reduceIte] at hp
      by_cases ha : al.isAligned x.val = true
      · exact ha
      · have haf : al.isAligned x.val = false := Bool.eq_false_iff.mpr ha
        simp [haf] at hp
  exact hk x.val hal

private theorem list_set_append_singleton {α : Type} :
    ∀ (xs : List α) (a a' : α),
      (xs ++ [a]).set xs.length a' = xs ++ [a']
  | [], _, _ => rfl
  | x :: tl, a, a' => by
      simp only [List.cons_append, List.length_cons, List.set_cons_succ]
      exact congrArg (x :: ·) (list_set_append_singleton tl a a')

/-! ## 2. `LocalName` / `SpecMap` / `parseFn` Lookup Helpers -/

private theorem localName_beq_eq (a b : LocalName) : (a == b) = true ↔ a = b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  constructor
  · intro h
    have hr : (r1 == r2) = true := h
    rw [beq_iff_eq.mp hr]
  · intro h; cases h; change (r1 == r1) = true; exact beq_iff_eq.mpr rfl

private theorem localName_compare_eq (a b : LocalName) : (compare a b == .eq) = true ↔ a = b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  change (compare r1 r2 == .eq) = true ↔ LocalName.mk (Name.mk r1) = LocalName.mk (Name.mk r2)
  simp only [beq_iff_eq, compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt]
  by_cases hlt : r1.toNat < r2.toNat
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro h; injection h with h1; injection h1 with h2; subst h2; omega
  · by_cases heq : r1 = r2
    · subst heq; simp [hlt]
    · simp only [hlt, heq, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; injection h with h1; injection h1 with h2; exact (heq h2).elim

private theorem intType_beq_eq (a b : IntType) : (a == b) = true ↔ a = b := by
  rcases a with ⟨s1, ⟨n1⟩⟩; rcases b with ⟨s2, ⟨n2⟩⟩
  cases s1 <;> cases s2
  · change (true && (n1 == n2)) = true ↔ _
    simp only [Bool.true_and, beq_iff_eq]
    exact ⟨fun h => by subst h; rfl, fun h => by cases h; rfl⟩
  · change (false && (n1 == n2)) = true ↔ _; simp
  · change (false && (n1 == n2)) = true ↔ _; simp
  · change (true && (n1 == n2)) = true ↔ _
    simp only [Bool.true_and, beq_iff_eq]
    exact ⟨fun h => by subst h; rfl, fun h => by cases h; rfl⟩

private theorem specMap_get_of_mem_entries {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) {nm : LocalName} {v : V} (hmem : (nm, v) ∈ m.entries) :
    m.get nm = some v := by
  unfold LocalKeysSorted at hs
  unfold SpecMap.get
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      (nm, v) ∈ xs →
      xs.find? (fun (ek, _) => compare ek nm == .eq) = some (nm, v) := by
    intro xs
    induction xs with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
        intro hpw hm
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        rcases List.mem_cons.mp hm with heq | htl
        · cases heq
          have ht : (compare nm nm == .eq) = true := (localName_compare_eq nm nm).mpr rfl
          simp [List.find?, ht]
        · have hlt : lnNat ek < lnNat nm := hpw.1 nm (List.mem_map.mpr ⟨(nm, v), htl, rfl⟩)
          have hf : (compare ek nm == .eq) = false :=
            Bool.eq_false_iff.mpr fun hb => by
              have he := (localName_compare_eq ek nm).mp hb
              subst he; exact Nat.lt_irrefl _ hlt
          simp only [List.find?, hf]
          exact ih hpw.2 htl
  rw [go m.entries hs hmem]

private theorem parseFn_findLocalIdx_locals_get {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf) {nm : LocalName} {idx : Nat} {s : STy}
    (hfind : findLocalIdx pf.localEntries nm = some (idx, s)) :
    ∃ ty, pf.fn.locals.get nm = some ty ∧ STy.ofTy ty = some s := by
  unfold parseFn at hparse
  cases hlocs : fn.locals.entries.mapM (fun (k, ty) => do let s ← STy.ofTy ty; some (k, s)) with
  | none => rw [hlocs] at hparse; cases hparse
  | some localEntries =>
      rw [hlocs] at hparse
      simp only [Bind.bind, Option.bind] at hparse
      cases hargs : fn.args.mapM (fun nm => findLocalIdx localEntries nm) with
      | none => rw [hargs] at hparse; cases hparse
      | some argIdxs =>
          rw [hargs] at hparse
          cases hret : findLocalIdx localEntries fn.ret with
          | none => rw [hret] at hparse; cases hparse
          | some retPair =>
              rw [hret] at hparse
              rcases retPair with ⟨retIdx, retSTy⟩
              cases hstart : findBbIdx fn.blocks.entries fn.start with
              | none => rw [hstart] at hparse; cases hparse
              | some startBbIdx =>
                  rw [hstart] at hparse; cases hparse
                  dsimp only at hfind ⊢
                  unfold findLocalIdx at hfind
                  unfold SpecMap.get
                  have go : ∀ (es : List (LocalName × Ty)) (les : List (LocalName × STy)) (i : Nat),
                      es.mapM (fun (k, ty) => do let s' ← STy.ofTy ty; some (k, s')) = some les →
                      findLocalIdx.go nm i les = some (idx, s) →
                      ∃ k0 ty,
                        es.find? (fun (ek, _) => compare ek nm == .eq) = some (k0, ty) ∧
                        STy.ofTy ty = some s := by
                    intro es
                    induction es with
                    | nil =>
                        intro les i hm hf
                        simp at hm; subst hm; simp [findLocalIdx.go] at hf
                    | cons hd tl ih =>
                        intro les i hm hf
                        rcases hd with ⟨k, ty0⟩
                        rw [List.mapM_cons] at hm
                        dsimp only at hm
                        cases hs0 : STy.ofTy ty0 with
                        | none => rw [hs0] at hm; cases hm
                        | some s0 =>
                            rw [hs0] at hm
                            cases htl : tl.mapM
                                (fun (k, ty) => do let s' ← STy.ofTy ty; some (k, s')) with
                            | none => rw [htl] at hm; cases hm
                            | some tlLes =>
                                rw [htl] at hm; cases hm
                                dsimp only [findLocalIdx.go, List.find?] at hf ⊢
                                by_cases hk : k = nm
                                · subst hk
                                  have hb1 : (k == k) = true := (localName_beq_eq k k).mpr rfl
                                  have hb2 : (compare k k == .eq) = true :=
                                    (localName_compare_eq k k).mpr rfl
                                  rw [hb1] at hf
                                  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
                                  rcases hf with ⟨_, rfl⟩
                                  rw [hb2]; exact ⟨k, ty0, rfl, hs0⟩
                                · have hb1 : (k == nm) = false :=
                                    Bool.eq_false_iff.mpr fun h => hk ((localName_beq_eq k nm).mp h)
                                  have hb2 : (compare k nm == .eq) = false :=
                                    Bool.eq_false_iff.mpr fun h =>
                                      hk ((localName_compare_eq k nm).mp h)
                                  rw [hb1] at hf; simp only [Bool.false_eq_true, ↓reduceIte] at hf
                                  rw [hb2]
                                  exact ih tlLes (i + 1) htl hf
                  obtain ⟨k0, ty, hfindE, hsty⟩ := go fn.locals.entries localEntries 0 hlocs hfind
                  rw [hfindE]
                  exact ⟨ty, rfl, hsty⟩

/-! ## 3. Scalar Value Validity & Codec Bridges -/

private def ScalarValValid (ty : Ty) (v : Value BasicProv) : Prop :=
  match ty with
  | .Int it => ∃ x, v = .Int x ∧ it.canRepresent x = true
  | .Bool => ∃ b, v = .Bool b
  | _ => True

private theorem scalarValValid_of_decodeVal {ty : Ty} {bytes : List (AbstractByte BasicProv)}
    {v : Value BasicProv} (hdec : decodeVal X86_64 ty bytes = some v) :
    ScalarValValid ty v := by
  cases ty with
  | Int it =>
      unfold decodeVal decodeValAux at hdec
      dsimp only [ScalarValValid]
      split at hdec
      · cases hdec
      · cases hmb : bytes.mapM AbstractByte.data with
        | none => rw [hmb] at hdec; cases hdec
        | some bs =>
            rw [hmb] at hdec; dsimp only at hdec
            cases hrp : runPanic ((Target.endianness X86_64).decode it.signed bs) with
            | error _ => rw [hrp] at hdec; cases hdec
            | ok x =>
                rw [hrp] at hdec; dsimp only at hdec
                by_cases hrep : it.canRepresent x = true
                · rw [hrep] at hdec; simp only [↓reduceIte, Option.some.injEq] at hdec
                  exact ⟨x, hdec.symm, hrep⟩
                · have hf : it.canRepresent x = false := Bool.eq_false_iff.mpr hrep
                  rw [hf] at hdec; cases hdec
  | Bool =>
      unfold decodeVal decodeValAux at hdec
      dsimp only [ScalarValValid]
      cases bytes with
      | nil => cases hdec
      | cons b0 rest =>
          cases b0 with
          | Uninit => cases hdec
          | Init byte _ =>
              cases rest with
              | cons _ _ => cases hdec
              | nil =>
                  dsimp only at hdec
                  by_cases h0 : (byte == 0) = true
                  · rw [h0] at hdec; cases hdec; exact ⟨false, rfl⟩
                  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hdec
                    by_cases h1 : (byte == 1) = true
                    · rw [h1] at hdec; cases hdec; exact ⟨true, rfl⟩
                    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hdec
                      cases hdec
  | _ => trivial

private theorem encodeVal_of_scalarValValid {ty : Ty} {v : Value BasicProv}
    (hrt : ScalarRoundTrip ty) (hv : ScalarValValid ty v) :
    ∃ bs, encodeVal X86_64 (Prov := BasicProv) ty v = some bs := by
  rcases hrt.1 with rfl | rfl
  · obtain ⟨x, rfl, hrep⟩ := hv
    obtain ⟨bs, henc, _, _⟩ := decodeVal_encodeVal_u64 hrep
    exact ⟨bs, henc⟩
  · obtain ⟨b, rfl⟩ := hv
    exact ⟨[.Init (if b then 1 else 0) none], by unfold encodeVal encodeValAux; rfl⟩

private theorem scalarValValid_of_valRel {ty : Ty} {s : STy} {v : Value BasicProv}
    {qv : Tup QVal s.flatTys}
    (hrt : ScalarRoundTrip ty) (hsty : STy.ofTy ty = some s) (hrel : ValRel s v qv) :
    ScalarValValid ty v := by
  rcases hrt.1 with rfl | rfl
  · have hu64 : STy.ofTy (.Int IntType.U64) = some (.int IntType.U64 validSize8) := rfl
    rw [hu64] at hsty
    cases hsty
    cases v with
    | Int x =>
        rcases qv with ⟨_, _⟩
        exact ⟨x, rfl, hrel.1⟩
    | _ => exact hrel.elim
  · dsimp only [STy.ofTy] at hsty
    cases hsty
    cases v with
    | Bool b => exact ⟨b, rfl⟩
    | _ => exact hrel.elim

/-! ## 4. Arbitrary-Address Simulation Invariant (`ArbSlotOk`, `ArbLocalsSim`, `ArbSimReg`) -/

private def ArbSlotOk (pf : ParsedFn) (mm : BasicMem X86_64)
    (nm : LocalName) (ptr : ThinPointer BasicProv) (optV : Option (Value BasicProv)) : Prop :=
  ∃ (ty : Ty) (sz : Size) (al : Align) (k : Nat) (hk : k < mm.allocations.length),
    pf.fn.locals.get nm = some ty ∧
    ty.layout? X86_64 = some (.Sized sz al) ∧
    ptr = ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩ ∧
    let a := mm.allocations[k]'hk
    a.live = true ∧
    al.isAligned a.addr = true ∧
    a.align = al ∧
    a.kind = .Stack ∧
    a.data.length = sz.raw ∧
    decodeVal X86_64 ty a.data = optV

private def LocalsInj (locals : SpecMap LocalName (ThinPointer BasicProv)) : Prop :=
  ∀ nm1 nm2 p1 p2 (k1 k2 : Nat),
    locals.get nm1 = some p1 →
    locals.get nm2 = some p2 →
    p1.provenance = some (⟨Int.ofNat k1⟩, ()) →
    p2.provenance = some (⟨Int.ofNat k2⟩, ()) →
    k1 = k2 →
    nm1 = nm2

private def ArbLocalsSim (pf : ParsedFn) (mm : BasicMem X86_64)
    (mLocs : SpecMap LocalName (ThinPointer BasicProv))
    (rLocs : SpecMap LocalName (Option (Value BasicProv))) : Prop :=
  LocalKeysSorted mLocs ∧
  LocalKeysSorted rLocs ∧
  LocalsInj mLocs ∧
  ∀ nm : LocalName,
    (mLocs.get nm = none ∧ rLocs.get nm = none) ∨
    (∃ ptr optV,
      mLocs.get nm = some ptr ∧
      rLocs.get nm = some optV ∧
      ArbSlotOk pf mm nm ptr optV)

private def ArbSimReg (pf : ParsedFn) (stM : FrameState X86_64) (stR : RegFrameState) : Prop :=
  stM.bb = stR.bb ∧
  stM.stmtIdx = stR.stmtIdx ∧
  ArbLocalsSim pf stM.mem stM.locals stR.locals

private theorem arbLocalsSim_empty (pf : ParsedFn) :
    ArbLocalsSim pf BasicMemory.new SpecMap.empty SpecMap.empty := by
  refine ⟨localKeysSorted_empty, localKeysSorted_empty, ?_, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  intro _ _ _ _ _ _ h1
  cases h1

private theorem arbLocalsSim_congr {pf : ParsedFn} {mm : BasicMem X86_64}
    {m1 m2 : SpecMap LocalName (ThinPointer BasicProv)}
    {r1 r2 : SpecMap LocalName (Option (Value BasicProv))}
    (h : ArbLocalsSim pf mm m1 r1)
    (hsm2 : LocalKeysSorted m2) (hsr2 : LocalKeysSorted r2)
    (hm : ∀ nm, m2.get nm = m1.get nm)
    (hr : ∀ nm, r2.get nm = r1.get nm) :
    ArbLocalsSim pf mm m2 r2 := by
  refine ⟨hsm2, hsr2, ?_, ?_⟩
  · intro nm1 nm2 p1 p2 k1 k2 hg1 hg2 hp1 hp2 hk
    rw [hm] at hg1 hg2
    exact h.2.2.1 nm1 nm2 p1 p2 k1 k2 hg1 hg2 hp1 hp2 hk
  · intro nm
    rw [hm, hr]
    exact h.2.2.2 nm

private theorem arbSlotOk_append_old {pf : ParsedFn} {mm : BasicMem X86_64}
    {nm : LocalName} {ptr : ThinPointer BasicProv} {optV : Option (Value BasicProv)}
    (aNew : Allocation Unit Unit) (hok : ArbSlotOk pf mm nm ptr optV) :
    ArbSlotOk pf ⟨mm.allocations ++ [aNew]⟩ nm ptr optV := by
  obtain ⟨ty, sz, al, k, hk, hty, hlay, hptr, hlive, hal, halign, hkind, hlen, hdec⟩ := hok
  have hk' : k < (mm.allocations ++ [aNew]).length := by
    rw [List.length_append]; omega
  have hget : (mm.allocations ++ [aNew])[k]'hk' = mm.allocations[k]'hk :=
    List.getElem_append_left hk
  refine ⟨ty, sz, al, k, hk', hty, hlay, ?_, ?_⟩
  · rw [hget]; exact hptr
  · dsimp only; rw [hget]
    exact ⟨hlive, hal, halign, hkind, hlen, hdec⟩

private theorem arbLocalsSim_push_slot {pf : ParsedFn} {mm : BasicMem X86_64}
    {mLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (hsim : ArbLocalsSim pf mm mLocs rLocs)
    {nm : LocalName} {ty : Ty} {sz : Size} {al : Align}
    {addr : Int} {bs : List (AbstractByte BasicProv)} {optV : Option (Value BasicProv)}
    (hty : pf.fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hal : al.isAligned addr = true)
    (hbsLen : bs.length = sz.raw)
    (hdec : decodeVal X86_64 ty bs = optV) :
    let aNew : Allocation Unit Unit := {
      data := bs
      addr := addr
      align := al
      kind := .Stack
      live := true
      extra := ()
    }
    let ptrNew : ThinPointer BasicProv :=
      ⟨addr, some (⟨Int.ofNat mm.allocations.length⟩, ())⟩
    ArbLocalsSim pf ⟨mm.allocations ++ [aNew]⟩
      (mLocs.insertOnly nm ptrNew) (rLocs.insertOnly nm optV) := by
  intro aNew ptrNew
  obtain ⟨hsm, hsr, hinj, hall⟩ := hsim
  have hkNew : mm.allocations.length < (mm.allocations ++ [aNew]).length := by
    rw [List.length_append]; simp
  have hgetNew : (mm.allocations ++ [aNew])[mm.allocations.length]'hkNew = aNew := by
    simp
  have hprov_lt : ∀ nm' p' (k' : Nat), nm' ≠ nm →
      (mLocs.insertOnly nm ptrNew).get nm' = some p' →
      p'.provenance = some (⟨Int.ofNat k'⟩, ()) →
      k' < mm.allocations.length := by
    intro nm' p' k' hne hg hp
    rw [specMap_get_insertOnly_ne _ hne] at hg
    rcases hall nm' with ⟨hnone, _⟩ | ⟨p0, opt0, hg0, _, hok0⟩
    · rw [hnone] at hg; cases hg
    · rw [hg0] at hg; cases hg
      obtain ⟨_, _, _, k0, hk0, _, _, rfl, _⟩ := hok0
      dsimp only at hp
      cases hp with | refl => exact hk0
  refine ⟨localKeysSorted_insertOnly hsm nm ptrNew,
    localKeysSorted_insertOnly hsr nm optV, ?_, ?_⟩
  · intro nm1 nm2 p1 p2 k1 k2 hg1 hg2 hp1 hp2 hkEq
    by_cases h1 : nm1 = nm
    · by_cases h2 : nm2 = nm
      · exact h1.trans h2.symm
      · subst h1
        rw [specMap_get_insertOnly_eq] at hg1; cases hg1
        dsimp only [ptrNew] at hp1
        have hk1 : k1 = mm.allocations.length := by
          injection hp1 with hpair; injection hpair with hid _
          injection hid with hi; exact Int.ofNat.inj hi.symm
        have hk2 : k2 < mm.allocations.length := hprov_lt nm2 p2 k2 h2 hg2 hp2
        omega
    · by_cases h2 : nm2 = nm
      · subst h2
        rw [specMap_get_insertOnly_eq] at hg2; cases hg2
        dsimp only [ptrNew] at hp2
        have hk2 : k2 = mm.allocations.length := by
          injection hp2 with hpair; injection hpair with hid _
          injection hid with hi; exact Int.ofNat.inj hi.symm
        have hk1 : k1 < mm.allocations.length := hprov_lt nm1 p1 k1 h1 hg1 hp1
        omega
      · rw [specMap_get_insertOnly_ne _ h1] at hg1
        rw [specMap_get_insertOnly_ne _ h2] at hg2
        exact hinj nm1 nm2 p1 p2 k1 k2 hg1 hg2 hp1 hp2 hkEq
  · intro nm'
    by_cases heq : nm' = nm
    · subst heq
      right
      refine ⟨ptrNew, optV, specMap_get_insertOnly_eq .., specMap_get_insertOnly_eq ..,
        ty, sz, al, mm.allocations.length, hkNew, hty, hlay, ?_, ?_⟩
      · rw [hgetNew]
      · dsimp only; rw [hgetNew]
        exact ⟨rfl, hal, rfl, rfl, hbsLen, hdec⟩
    · rw [specMap_get_insertOnly_ne _ heq, specMap_get_insertOnly_ne _ heq]
      rcases hall nm' with hnone | ⟨p', opt', hgm, hgr, hok'⟩
      · exact Or.inl hnone
      · exact Or.inr ⟨p', opt', hgm, hgr, arbSlotOk_append_old aNew hok'⟩

private theorem arbLocalsSim_update_slot {pf : ParsedFn} {mm : BasicMem X86_64}
    {mLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (hsim : ArbLocalsSim pf mm mLocs rLocs)
    {nm : LocalName} {ty : Ty} {sz : Size} {al : Align}
    {k : Nat} (hk : k < mm.allocations.length)
    {bs : List (AbstractByte BasicProv)} {optV' : Option (Value BasicProv)}
    (hmGet : mLocs.get nm = some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩)
    (hty : pf.fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hlive : (mm.allocations[k]'hk).live = true)
    (hal : al.isAligned (mm.allocations[k]'hk).addr = true)
    (halign : (mm.allocations[k]'hk).align = al)
    (hkind : (mm.allocations[k]'hk).kind = .Stack)
    (hbsLen : bs.length = sz.raw)
    (hdec : decodeVal X86_64 ty bs = optV') :
    ArbLocalsSim pf ⟨mm.allocations.set k { (mm.allocations[k]'hk) with data := bs }⟩
      mLocs (rLocs.insertOnly nm optV') := by
  obtain ⟨hsm, hsr, hinj, hall⟩ := hsim
  let a' := { (mm.allocations[k]'hk) with data := bs }
  have hkSet : k < (mm.allocations.set k a').length := by rw [List.length_set]; exact hk
  refine ⟨hsm, localKeysSorted_insertOnly hsr nm optV', hinj, ?_⟩
  intro nm'
  by_cases heq : nm' = nm
  · subst heq
    right
    refine ⟨_, optV', hmGet, specMap_get_insertOnly_eq ..,
      ty, sz, al, k, hkSet, hty, hlay, ?_, ?_⟩
    · simp only [List.getElem_set_self]
    · simp only [List.getElem_set_self]
      exact ⟨hlive, hal, halign, hkind, hbsLen, hdec⟩
  · rw [specMap_get_insertOnly_ne _ heq]
    rcases hall nm' with hnone | ⟨p', opt', hgm', hgr', hok'⟩
    · exact Or.inl hnone
    · right
      obtain ⟨ty', sz', al', k', hk', hty', hlay', hptr',
        hlive', hal', halign', hkind', hlen', hdec'⟩ := hok'
      have hneK : k ≠ k' := by
        intro hkEq
        apply heq
        exact (hinj nm nm' _ p' k k' hmGet hgm' rfl (by rw [hptr']) hkEq).symm
      have hkSet' : k' < (mm.allocations.set k a').length := by rw [List.length_set]; exact hk'
      have hgetNe : (mm.allocations.set k a')[k']'hkSet' = mm.allocations[k']'hk' := by
        simp [hneK]
      refine ⟨p', opt', hgm', hgr', ty', sz', al', k', hkSet', hty', hlay', ?_, ?_⟩
      · rw [hgetNe]; exact hptr'
      · dsimp only; rw [hgetNe]
        exact ⟨hlive', hal', halign', hkind', hlen', hdec'⟩

private theorem arbLocalsSim_remove_live {pf : ParsedFn} {mm : BasicMem X86_64}
    {mLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (hsim : ArbLocalsSim pf mm mLocs rLocs)
    {nm : LocalName} {k : Nat} (hk : k < mm.allocations.length)
    (hmGet : mLocs.get nm = some ⟨(mm.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩) :
    ArbLocalsSim pf ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩
      (mLocs.remove nm).2 (rLocs.remove nm).2 := by
  obtain ⟨hsm, hsr, hinj, hall⟩ := hsim
  let a' := { (mm.allocations[k]'hk) with live := false }
  refine ⟨localKeysSorted_remove hsm nm, localKeysSorted_remove hsr nm, ?_, ?_⟩
  · intro nm1 nm2 p1 p2 k1 k2 hg1 hg2 hp1 hp2 hkEq
    exact hinj nm1 nm2 p1 p2 k1 k2
      (specMap_get_remove_sub hsm nm nm1 p1 hg1)
      (specMap_get_remove_sub hsm nm nm2 p2 hg2)
      hp1 hp2 hkEq
  · intro nm'
    by_cases heq : nm' = nm
    · subst nm'
      exact Or.inl ⟨specMap_get_remove_self hsm nm, specMap_get_remove_self hsr nm⟩
    · rw [specMap_get_remove_ne hsm heq, specMap_get_remove_ne hsr heq]
      rcases hall nm' with hnone | ⟨p', opt', hgm', hgr', hok'⟩
      · exact Or.inl hnone
      · right
        obtain ⟨ty', sz', al', k', hk', hty', hlay', hptr',
          hlive', hal', halign', hkind', hlen', hdec'⟩ := hok'
        have hneK : k ≠ k' := by
          intro hkEq
          apply heq
          exact (hinj nm nm' _ p' k k' hmGet hgm' rfl (by rw [hptr']) hkEq).symm
        have hkSet' : k' < (mm.allocations.set k a').length := by rw [List.length_set]; exact hk'
        have hgetNe : (mm.allocations.set k a')[k']'hkSet' = mm.allocations[k']'hk' := by
          simp [hneK]
        refine ⟨p', opt', hgm', hgr', ty', sz', al', k', hkSet', hty', hlay', ?_, ?_⟩
        · rw [hgetNe]; exact hptr'
        · dsimp only; rw [hgetNe]
          exact ⟨hlive', hal', halign', hkind', hlen', hdec'⟩

/-! ## 5. Expression Evaluation Equivalence & Representability (`regEvalVal_sim`) -/

private theorem evalIntBinOp_canRepresent {op : IntBinOp} {it : IntType}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    (hok : CoreBinOpOk op it)
    {l r res : Int} (hl : it.canRepresent l = true) (hr : it.canRepresent r = true)
    (heval : evalIntBinOp op it l r = some res) :
    it.canRepresent res = true := by
  cases op with
  | Add =>
      dsimp only [evalIntBinOp] at heval; cases heval
      exact canRepresent_bringInBounds it (l + r) hsz
  | Sub =>
      dsimp only [evalIntBinOp] at heval; cases heval
      exact canRepresent_bringInBounds it (l - r) hsz
  | Mul =>
      dsimp only [evalIntBinOp] at heval; cases heval
      exact canRepresent_bringInBounds it (l * r) hsz
  | AddUnchecked | SubUnchecked | MulUnchecked =>
      dsimp only [evalIntBinOp] at heval
      split at heval
      · rename_i hrep; cases heval; exact hrep
      · cases heval
  | Div | DivExact =>
      dsimp only [evalIntBinOp] at heval
      split at heval
      · cases heval
      · split at heval
        · rename_i hrep; cases heval; exact hrep
        · cases heval
  | Rem =>
      dsimp only [CoreBinOpOk] at hok
      dsimp only [evalIntBinOp] at heval
      split at heval
      · cases heval
      · split at heval
        · cases heval
          obtain ⟨hll, hlh, _⟩ := intToBitVec_toNat_unsigned it l hok hl
          obtain ⟨hrl, _, _⟩ := intToBitVec_toNat_unsigned it r hok hr
          have htmod : SpecInt.tmod l r = Int.ofNat (l.toNat % r.toNat) := by
            unfold SpecInt.tmod
            rw [← Int.toNat_of_nonneg hll, ← Int.toNat_of_nonneg hrl]; rfl
          rw [htmod]
          have hlt : l.toNat % r.toNat < 2 ^ (it.size.raw * 8) :=
            Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
          exact canRepresent_ofNat_unsigned it hok hsz hlt
        · cases heval
  | Shl | ShlUnchecked | Shr | ShrUnchecked | BitAnd | BitOr | BitXor =>
      exact hok.elim

private theorem regEvalVal_sim {pf : ParsedFn}
    {mm : BasicMem X86_64}
    {mLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {rMem : BasicMem X86_64}
    (hpure : PureLocalScalarFn pf)
    (hsim : ArbLocalsSim pf mm mLocs rLocs) :
    ∀ (f1 f2 : Nat) (ve : ValueExpr) (tv : TypedValue),
      CoreExprWf f1 ve = true →
      f1 + 1 ≤ f2 →
      CoreExprUnsignedDiv pf rLocs rMem ve →
      regEvalVal pf.fn rLocs rMem ve = some tv →
      evalExprAux X86_64 pf.fn mLocs mm f2 (.inr ve) = some (.inr tv) ∧
      ScalarValValid tv.ty tv.val ∧
      (STy.ofTy tv.ty = some .unit ∨
       (∃ it, tv.ty = .Int it) ∨
       tv.ty = .Bool ∨
       (∃ pt, tv.ty = .Ptr pt))
  | 0, _, _, _, hwf, _, _, _ => by cases hwf
  | _ + 1, f2, .Constant c ty, tv, _, hfuel, _, heval => by
      match f2 with
      | 0 => omega
      | f2' + 1 =>
          cases c with
          | Int i =>
              cases ty with
              | Int it =>
                  dsimp only [regEvalVal] at heval
                  by_cases hrep : it.canRepresent i = true
                  · rw [hrep] at heval; simp only [↓reduceIte, Option.some.injEq] at heval
                    subst heval
                    dsimp only [evalExprAux]
                    rw [hrep]
                    exact ⟨rfl, ⟨i, rfl, hrep⟩, Or.inr (Or.inl ⟨it, rfl⟩)⟩
                  · have hf : it.canRepresent i = false := Bool.eq_false_iff.mpr hrep
                    rw [hf] at heval; cases heval
              | _ => cases heval
          | Bool b =>
              cases ty with
              | Bool =>
                  dsimp only [regEvalVal] at heval; cases heval
                  exact ⟨rfl, ⟨b, rfl⟩, Or.inr (Or.inr (Or.inl rfl))⟩
              | _ => cases heval
          | PointerWithoutProvenance addr =>
              cases ty with
              | Ptr pt =>
                  dsimp only [regEvalVal] at heval
                  by_cases hinb : SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8) = true
                  · rw [hinb] at heval; simp only [↓reduceIte, Option.some.injEq] at heval
                    subst heval
                    dsimp only [evalExprAux]
                    have hps : Target.ptrSize X86_64 = Size.fromBytesConst 8 := rfl
                    rw [hps, hinb]
                    exact ⟨rfl, trivial, Or.inr (Or.inr (Or.inr ⟨pt, rfl⟩))⟩
                  · have hf : SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8) = false :=
                      Bool.eq_false_iff.mpr hinb
                    rw [hf] at heval; cases heval
              | _ => cases heval
          | FnPointer _ => cases heval
  | _ + 1, f2, .Tuple elems ty, tv, _, hfuel, _, heval => by
      match f2 with
      | 0 => omega
      | f2' + 1 =>
          cases elems with
          | cons _ _ => cases heval
          | nil =>
              dsimp only [regEvalVal] at heval
              cases hs : STy.ofTy ty with
              | none => rw [hs] at heval; cases heval
              | some s =>
                  rw [hs] at heval
                  cases s with
                  | unit =>
                      cases heval
                      have hsc : ScalarValValid ty (.Tuple []) := by
                        cases ty with
                        | Int it =>
                            obtain ⟨_, hEq⟩ := sty_ofTy_int_inv hs
                            cases hEq
                        | Bool => cases hs
                        | _ => trivial
                      exact ⟨rfl, hsc, Or.inl hs⟩
                  | _ => cases heval
  | _ + 1, f2, .Load pe, tv, hwf, hfuel, _, heval => by
      cases pe with
      | Local nm =>
          match f2 with
          | 0 | 1 => omega
          | f3 + 2 =>
              dsimp only [regEvalVal] at heval
              cases hrl : rLocs.get nm with
              | none => rw [hrl] at heval; cases heval
              | some optV =>
                  rw [hrl] at heval
                  cases optV with
                  | none => cases heval
                  | some v =>
                      cases hty : pf.fn.locals.get nm with
                      | none => rw [hty] at heval; cases heval
                      | some ty =>
                          rw [hty] at heval; cases heval
                          rcases hsim.2.2.2 nm with ⟨_, hrNone⟩ | ⟨ptr, optV', hml, hrl', hok⟩
                          · rw [hrl] at hrNone; cases hrNone
                          · rw [hrl] at hrl'; cases hrl'
                            obtain ⟨ty0, sz, al, k, hk, hty0, hlay, hptr,
                              hlive, hal, _, _, hlen, hdec⟩ := hok
                            rw [hty] at hty0; cases hty0
                            have hrt := hpure.2.2.2.2 nm ty hty
                            obtain ⟨sz', al', hlay', hszPos, _, _, _, _, _⟩ := hrt.2
                            rw [hlay] at hlay'; cases hlay'
                            dsimp only [evalExprAux]
                            rw [hml, hty]
                            dsimp only [Bind.bind, Option.bind, ThinPointer.widen]
                            rw [hptr, basicMem_load_at_slot hk hlay hszPos hlive hlen hal, hdec]
                            have hshape : (∃ it, ty = .Int it) ∨ ty = .Bool := by
                              rcases hrt.1 with rfl | rfl
                              · exact Or.inl ⟨IntType.U64, rfl⟩
                              · exact Or.inr rfl
                            refine ⟨rfl, scalarValValid_of_decodeVal hdec, ?_⟩
                            rcases hshape with ⟨it, rfl⟩ | rfl
                            · exact Or.inr (Or.inl ⟨it, rfl⟩)
                            · exact Or.inr (Or.inr (Or.inl rfl))
      | _ => cases hwf
  | f1' + 1, f2, .UnOp op arg, tv, hwf, hfuel, hud, heval => by
      match f2 with
      | 0 => omega
      | f2' + 1 =>
          cases op with
          | Cast _ => cases hwf
          | Int iop =>
              cases iop with
              | BitNot => cases hwf
              | Neg =>
                  dsimp only [regEvalVal] at heval
                  cases harg : regEvalVal pf.fn rLocs rMem arg with
                  | none => rw [harg] at heval; cases heval
                  | some atv =>
                      rw [harg] at heval
                      rcases atv with ⟨av, aty⟩
                      cases av with
                      | Int v =>
                          cases aty with
                          | Int it =>
                              cases heval
                              have hle' : f1' + 1 ≤ f2' := by omega
                              obtain ⟨hevalM, _, _⟩ :=
                                regEvalVal_sim hpure hsim f1' f2' arg ⟨.Int v, .Int it⟩
                                  hwf hle' hud harg
                              obtain ⟨s, hs⟩ := regEvalVal_hasSTy hpure.1.1 f1' arg hwf harg
                              obtain ⟨hsz, _⟩ := sty_ofTy_int_inv hs
                              dsimp only [evalExprAux]
                              rw [hevalM]
                              exact ⟨rfl,
                                ⟨evalIntUnOp .Neg it v, rfl,
                                 canRepresent_bringInBounds it (-v) hsz⟩,
                                Or.inr (Or.inl ⟨it, rfl⟩)⟩
                          | _ => cases heval
                      | _ => cases heval
  | f1' + 1, f2, .BinOp op lhs rhs, tv, hwf, hfuel, hud, heval => by
      match f2 with
      | 0 => omega
      | f2' + 1 =>
          have hle' : f1' + 1 ≤ f2' := by omega
          cases op with
          | IntWithOverflow _ | PtrOffset _ => cases hwf
          | Int iop =>
              dsimp only [CoreExprWf] at hwf
              simp only [Bool.and_eq_true] at hwf
              rcases hwf with ⟨⟨_, hwfL⟩, hwfR⟩
              rcases hud with ⟨hudL, hudR, hokOp⟩
              dsimp only [regEvalVal] at heval
              cases hl : regEvalVal pf.fn rLocs rMem lhs with
              | none => rw [hl] at heval; cases heval
              | some ltv =>
                  rw [hl] at heval
                  cases hr : regEvalVal pf.fn rLocs rMem rhs with
                  | none => rw [hr] at heval; cases heval
                  | some rtv =>
                      rw [hr] at heval
                      rcases ltv with ⟨lv, lty⟩; rcases rtv with ⟨rv, rty⟩
                      cases lv with
                      | Int li =>
                          cases lty with
                          | Int it1 =>
                              cases rv with
                              | Int ri =>
                                  cases rty with
                                  | Int it2 =>
                                      simp only [Bind.bind, Option.bind] at heval
                                      by_cases heq : (it2 == it1) = true
                                      · have hit : it2 = it1 := (intType_beq_eq it2 it1).mp heq
                                        subst hit
                                        simp only [heq, ↓reduceIte] at heval
                                        cases hres : evalIntBinOp iop it2 li ri with
                                        | none => rw [hres] at heval; cases heval
                                        | some res =>
                                            rw [hres] at heval; cases heval
                                            obtain ⟨hlM, hlV, _⟩ :=
                                              regEvalVal_sim hpure hsim f1' f2' lhs
                                                ⟨.Int li, .Int it2⟩ hwfL hle' hudL hl
                                            obtain ⟨hrM, hrV, _⟩ :=
                                              regEvalVal_sim hpure hsim f1' f2' rhs
                                                ⟨.Int ri, .Int it2⟩ hwfR hle' hudR hr
                                            obtain ⟨_, hlEq, hlRep⟩ := hlV
                                            obtain ⟨_, hrEq, hrRep⟩ := hrV
                                            injection hlEq with hliEq; subst hliEq
                                            injection hrEq with hriEq; subst hriEq
                                            obtain ⟨s, hs⟩ :=
                                              regEvalVal_hasSTy hpure.1.1 f1' lhs hwfL hl
                                            obtain ⟨hsz, _⟩ := sty_ofTy_int_inv hs
                                            have hneF : (it2 != it2) = false := by
                                              simpa [bne] using heq
                                            dsimp only [evalExprAux]
                                            rw [hlM, hrM]
                                            dsimp only [Bind.bind, Option.bind]
                                            rw [hneF, hres]
                                            exact ⟨rfl,
                                              ⟨res, rfl, evalIntBinOp_canRepresent hsz
                                                (hokOp _ it2 hl) hlRep hrRep hres⟩,
                                              Or.inr (Or.inl ⟨it2, rfl⟩)⟩
                                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at heval
                                        cases heval
                                  | _ => cases heval
                              | _ => cases heval
                          | _ => cases heval
                      | _ => cases heval
          | Rel rop =>
              dsimp only [CoreExprWf] at hwf
              simp only [Bool.and_eq_true] at hwf
              rcases hwf with ⟨hwfL, hwfR⟩
              rcases hud with ⟨hudL, hudR⟩
              dsimp only [regEvalVal] at heval
              cases hl : regEvalVal pf.fn rLocs rMem lhs with
              | none => rw [hl] at heval; cases heval
              | some ltv =>
                  rw [hl] at heval
                  cases hr : regEvalVal pf.fn rLocs rMem rhs with
                  | none => rw [hr] at heval; cases heval
                  | some rtv =>
                      rw [hr] at heval
                      obtain ⟨hlM, _, _⟩ :=
                        regEvalVal_sim hpure hsim f1' f2' lhs ltv hwfL hle' hudL hl
                      obtain ⟨hrM, _, _⟩ :=
                        regEvalVal_sim hpure hsim f1' f2' rhs rtv hwfR hle' hudR hr
                      rcases ltv with ⟨lv, lty⟩; rcases rtv with ⟨rv, rty⟩
                      cases lv with
                      | Int li =>
                          cases lty with
                          | Int it1 =>
                              cases rv with
                              | Int ri =>
                                  cases rty with
                                  | Int it2 =>
                                      simp only [Bind.bind, Option.bind] at heval
                                      by_cases heq : (it2 == it1) = true
                                      · simp only [heq, ↓reduceIte, Option.some.injEq] at heval
                                        subst heval
                                        have hneF : (it2 != it1) = false := by
                                          simpa [bne] using heq
                                        dsimp only [evalExprAux]
                                        rw [hlM, hrM]
                                        dsimp only [Bind.bind, Option.bind]
                                        rw [hneF]
                                        exact ⟨rfl, ⟨_, rfl⟩, Or.inr (Or.inr (Or.inl rfl))⟩
                                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at heval
                                        cases heval
                                  | _ => cases heval
                              | _ => cases heval
                          | _ => cases heval
                      | Ptr lp =>
                          cases lty with
                          | Ptr pt1 =>
                              cases rv with
                              | Ptr rp =>
                                  cases rty with
                                  | Ptr pt2 =>
                                      cases heval
                                      dsimp only [evalExprAux]
                                      rw [hlM, hrM]
                                      exact ⟨rfl, ⟨_, rfl⟩, Or.inr (Or.inr (Or.inl rfl))⟩
                                  | _ => cases heval
                              | _ => cases heval
                          | _ => cases heval
                      | _ => cases heval
  | _ + 1, _, .Variant _ _ _, _, hwf, _, _, _ => by cases hwf
  | _ + 1, _, .GetDiscriminant _, _, hwf, _, _, _ => by cases hwf
  | _ + 1, _, .AddrOf _ _, _, hwf, _, _, _ => by cases hwf

private theorem ty_eq_of_sty_eq_scalar {tvTy dstTy : Ty}
    (hrt : ScalarRoundTrip dstTy)
    (hsty : STy.ofTy tvTy = STy.ofTy dstTy)
    (hshape : STy.ofTy tvTy = some .unit ∨ (∃ it, tvTy = .Int it) ∨
      tvTy = .Bool ∨ (∃ pt, tvTy = .Ptr pt)) :
    tvTy = dstTy := by
  rcases hrt.1 with rfl | rfl
  · have hdst : STy.ofTy (.Int IntType.U64) = some (.int IntType.U64 validSize8) := rfl
    rw [hdst] at hsty
    rcases hshape with hu | ⟨it, rfl⟩ | rfl | ⟨pt, rfl⟩
    · rw [hu] at hsty; cases hsty
    · obtain ⟨_, hEq⟩ := sty_ofTy_int_inv hsty
      injection hEq with hit; subst hit; rfl
    · cases hsty
    · dsimp only [STy.ofTy] at hsty; split at hsty <;> cases hsty
  · have hdst : STy.ofTy .Bool = some .bool := rfl
    rw [hdst] at hsty
    rcases hshape with hu | ⟨it, rfl⟩ | rfl | ⟨pt, rfl⟩
    · rw [hu] at hsty; cases hsty
    · obtain ⟨_, hEq⟩ := sty_ofTy_int_inv hsty; cases hEq
    · rfl
    · dsimp only [STy.ofTy] at hsty; split at hsty <;> cases hsty

/-! ## 6. Statement, Terminator, Body & `initFrame` Simulation -/

private theorem arbLocalsSim_of_containsKey {pf : ParsedFn} {mm : BasicMem X86_64}
    {mLocs : SpecMap LocalName (ThinPointer BasicProv)}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (hsim : ArbLocalsSim pf mm mLocs rLocs) {nm : LocalName}
    (hc : rLocs.containsKey nm = true) :
    ∃ ptr optV,
      mLocs.get nm = some ptr ∧
      rLocs.get nm = some optV ∧
      ArbSlotOk pf mm nm ptr optV := by
  unfold SpecMap.containsKey at hc
  rcases hsim.2.2.2 nm with ⟨_, hrNone⟩ | hlive
  · rw [hrNone] at hc; cases hc
  · exact hlive

private theorem stepStmt_sim {pf : ParsedFn} {stM : FrameState X86_64}
    {stR stR' : RegFrameState} {s : Statement} {A : Prop}
    (hpure : PureLocalScalarFn pf)
    (hsim : ArbSimReg pf stM stR)
    (hwf : CoreStmtWf s = true)
    (hud : CoreStmtUnsignedDiv pf stR.locals stR.mem s)
    (hstepR : regStepStmt pf.fn stR s = some stR') :
    NdResultM.wp (fun stM' => ArbSimReg pf stM' stR') A (stepStmt X86_64 pf.fn stM s) := by
  obtain ⟨hbb, hidx, hlocsSim⟩ := hsim
  cases s with
  | PlaceMention pe =>
      cases pe with
      | Local nm =>
          dsimp only [regStepStmt] at hstepR
          by_cases hc : stR.locals.containsKey nm = true
          · rw [hc] at hstepR; simp only [↓reduceIte, Option.some.injEq] at hstepR
            subst hstepR
            obtain ⟨ptr, _, hml, _, ty, _, _, _, _, hty, _⟩ :=
              arbLocalsSim_of_containsKey hlocsSim hc
            dsimp only [stepStmt, evalPlace, evalExprAux]
            rw [hml, hty]
            dsimp only [Bind.bind, Option.bind]
            apply ndResultM_wp_pure
            exact ⟨hbb, congrArg (· + 1) hidx, hlocsSim⟩
          · simp [hc] at hstepR
      | _ => cases hwf
  | Validate pe _ =>
      cases pe with
      | Local nm =>
          dsimp only [regStepStmt] at hstepR
          cases hrl : stR.locals.get nm with
          | none => rw [hrl] at hstepR; cases hstepR
          | some optV =>
              rw [hrl] at hstepR
              cases optV with
              | none => cases hstepR
              | some v =>
                  cases hstepR
                  rcases hlocsSim.2.2.2 nm with ⟨_, hrNone⟩ | ⟨ptr, optV', hml, hrl', hok⟩
                  · rw [hrl] at hrNone; cases hrNone
                  · rw [hrl] at hrl'; cases hrl'
                    obtain ⟨ty, sz, al, k, hk, hty, hlay, hptr,
                      hlive, hal, _, _, hlen, hdec⟩ := hok
                    obtain ⟨_, _, hlay', hszPos, _, _, _, _, _⟩ := (hpure.2.2.2.2 nm ty hty).2
                    rw [hlay] at hlay'; cases hlay'
                    dsimp only [stepStmt, evalPlace, evalExprAux]
                    rw [hml, hty]
                    dsimp only [Bind.bind, Option.bind, ThinPointer.widen]
                    rw [hptr, basicMem_load_at_slot hk hlay hszPos hlive hlen hal, hdec]
                    dsimp only
                    apply ndResultM_wp_pure
                    exact ⟨hbb, congrArg (· + 1) hidx, hlocsSim⟩
      | _ => cases hwf
  | Deinit pe =>
      cases pe with
      | Local nm =>
          dsimp only [regStepStmt] at hstepR
          by_cases hc : stR.locals.containsKey nm = true
          · rw [hc] at hstepR; simp only [↓reduceIte, Option.some.injEq] at hstepR
            subst hstepR
            obtain ⟨ptr, _, hml, _, ty, sz, al, k, hk, hty, hlay, hptr,
              hlive, hal, halign, hkind, hlen, _⟩ :=
              arbLocalsSim_of_containsKey hlocsSim hc
            obtain ⟨_, _, hlay', hszPos, _, _, _, _, hdecUninit⟩ := (hpure.2.2.2.2 nm ty hty).2
            rw [hlay] at hlay'; cases hlay'
            dsimp only [stepStmt, evalPlace, evalExprAux]
            rw [hml, hty]
            dsimp only [Bind.bind, Option.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              ThinPointer.widen]
            rw [hlay]
            dsimp only
            apply ndResultM_wp_bind
            have huninitLen :
                (List.replicate sz.bytesNat (.Uninit : AbstractByte BasicProv)).length = sz.raw :=
              List.length_replicate
            have hstore := basicMem_raw_store_at_slot hk hszPos huninitLen hlive hlen hal
            rw [← hptr] at hstore
            refine ndResultM_wp_liftPanic_ok hstore ?_
            apply ndResultM_wp_pure
            exact ⟨hbb, congrArg (· + 1) hidx,
              arbLocalsSim_update_slot hlocsSim hk (hptr ▸ hml) hty hlay hlive hal halign hkind
                huninitLen hdecUninit⟩
          · simp [hc] at hstepR
      | _ => cases hwf
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          dsimp only [regStepStmt] at hstepR
          by_cases hc : stR.locals.containsKey nm = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstepR
            cases hty : pf.fn.locals.get nm with
            | none => rw [hty] at hstepR; cases hstepR
            | some dstTy =>
                rw [hty] at hstepR
                cases hrhs : regEvalVal pf.fn stR.locals stR.mem rhs with
                | none => rw [hrhs] at hstepR; cases hstepR
                | some tv =>
                    rw [hrhs] at hstepR
                    simp only [Bind.bind, Option.bind] at hstepR
                    by_cases hneS : (STy.ofTy tv.ty != STy.ofTy dstTy) = true
                    · rw [hneS] at hstepR; cases hstepR
                    · simp only [hneS, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstepR
                      subst hstepR
                      have hstyEq : STy.ofTy tv.ty = STy.ofTy dstTy := by
                        have hb : (STy.ofTy tv.ty == STy.ofTy dstTy) = true := by
                          cases h : STy.ofTy tv.ty == STy.ofTy dstTy
                          · exfalso; apply hneS; simp [bne, h]
                          · rfl
                        exact beq_iff_eq.mp hb
                      have hrt := hpure.2.2.2.2 nm dstTy hty
                      obtain ⟨hevalM, hsc, hshape⟩ :=
                        regEvalVal_sim hpure hlocsSim 32 64 rhs tv hwf (by omega) hud hrhs
                      have htyEq : tv.ty = dstTy := ty_eq_of_sty_eq_scalar hrt hstyEq hshape
                      obtain ⟨ptr, _, hml, _, ty0, sz, al, k, hk, hty0, hlay, hptr,
                        hlive, hal, halign, hkind, hlen, _⟩ :=
                        arbLocalsSim_of_containsKey hlocsSim hc
                      rw [hty] at hty0; cases hty0
                      obtain ⟨_, _, hlay', hszPos, _, _, hbeqRefl, hround, _⟩ := hrt.2
                      rw [hlay] at hlay'; cases hlay'
                      obtain ⟨bs, henc⟩ := encodeVal_of_scalarValValid hrt (htyEq ▸ hsc)
                      obtain ⟨hbsLen, hdecBs⟩ := hround tv.val bs henc
                      have hneTyF : (dstTy != tv.ty) = false := by
                        rw [htyEq]
                        have ht : (dstTy == dstTy) = true := (hbeqRefl dstTy).mpr rfl
                        simpa [bne] using ht
                      dsimp only [stepStmt, evalPlace, evalValue]
                      have hevalPl : evalExprAux X86_64 pf.fn stM.locals stM.mem 64
                          (.inl (.Local nm)) = some (.inl ⟨⟨ptr.widen none, true⟩, dstTy⟩) := by
                        dsimp only [evalExprAux]; rw [hml, hty]; rfl
                      rw [hevalPl, hevalM]
                      dsimp only [ThinPointer.widen]
                      rw [hneTyF]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hptr,
                        basicMem_store_at_slot hk hlay hszPos henc hbsLen hlive hlen hal]
                      dsimp only
                      apply ndResultM_wp_pure
                      exact ⟨hbb, congrArg (· + 1) hidx,
                        arbLocalsSim_update_slot hlocsSim hk (hptr ▸ hml) hty hlay hlive hal
                          halign hkind hbsLen hdecBs⟩
          · simp [hc] at hstepR
      | _ => cases hwf
  | StorageDead nm =>
      dsimp only [regStepStmt] at hstepR; cases hstepR
      dsimp only [stepStmt]
      cases hrem : stM.locals.remove nm with
      | mk prev mLocs' =>
          have hfst : prev = stM.locals.get nm := by
            have := specMap_remove_fst_eq_get hlocsSim.1 nm
            rw [hrem] at this; exact this
          cases prev with
          | none =>
              have hmNone : stM.locals.get nm = none := hfst.symm
              have hrNone : stR.locals.get nm = none := by
                rcases hlocsSim.2.2.2 nm with ⟨_, hr⟩ | ⟨_, _, hm, _⟩
                · exact hr
                · rw [hmNone] at hm; cases hm
              dsimp only
              apply ndResultM_wp_pure
              refine ⟨hbb, congrArg (· + 1) hidx,
                arbLocalsSim_congr hlocsSim hlocsSim.1
                  (localKeysSorted_remove hlocsSim.2.1 nm) (fun _ => rfl) ?_⟩
              intro nm'
              by_cases heq : nm' = nm
              · subst nm'; rw [specMap_get_remove_self hlocsSim.2.1 nm, hrNone]
              · exact specMap_get_remove_ne hlocsSim.2.1 heq
          | some ptr =>
              have hmSome : stM.locals.get nm = some ptr := hfst.symm
              rcases hlocsSim.2.2.2 nm with ⟨hmN, _⟩ | ⟨ptr', _, hmS, _, hok⟩
              · rw [hmSome] at hmN; cases hmN
              · rw [hmSome] at hmS; cases hmS
                obtain ⟨ty, sz, al, k, hk, hty, hlay, hptr,
                  hlive, _, halign, hkind, hlen, _⟩ := hok
                dsimp only
                rw [hty]; dsimp only
                rw [hlay]; dsimp only
                apply ndResultM_wp_bind
                have hdealloc := basicMem_dealloc_at_slot hk hlive hkind hlen halign
                rw [← hptr] at hdealloc
                refine ndResultM_wp_liftPanic_ok hdealloc ?_
                apply ndResultM_wp_pure
                have hmLocsEq : mLocs' = (stM.locals.remove nm).2 := by rw [hrem]
                rw [hmLocsEq]
                exact ⟨hbb, congrArg (· + 1) hidx,
                  arbLocalsSim_remove_live hlocsSim hk (hptr ▸ hmSome)⟩
  | StorageLive nm =>
      dsimp only [regStepStmt] at hstepR
      cases hty : pf.fn.locals.get nm with
      | none => rw [hty] at hstepR; cases hstepR
      | some ty =>
          rw [hty] at hstepR
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hstepR
          subst hstepR
          have hrt := hpure.2.2.2.2 nm ty hty
          obtain ⟨sz, al, hlay, _, hszLe, _, _, _, hdecUninit⟩ := hrt.2
          dsimp only [stepStmt]
          rw [hty]; dsimp only
          rw [hlay]; dsimp only
          have halloc : ∀ (mem0 : BasicMem X86_64)
              (locs0 : SpecMap LocalName (ThinPointer BasicProv))
              (rMid : SpecMap LocalName (Option (Value BasicProv))),
              ArbLocalsSim pf mem0 locs0 rMid →
              (∀ nm', nm' ≠ nm → rMid.get nm' = stR.locals.get nm') →
              NdResultM.wp
                (fun stM' => ArbSimReg pf stM'
                  { stR with stmtIdx := stR.stmtIdx + 1,
                             locals := stR.locals.insertOnly nm none })
                A
                (do
                  let p ← pure (mem0, locs0)
                  let (ptr, mem') ← p.1.allocate .Stack sz al () ()
                  pure { stM with stmtIdx := stM.stmtIdx + 1,
                                  locals := p.2.insertOnly nm ptr, mem := mem' }) := by
            intro mem0 locs0 rMid hsim0 hrMidEq
            dsimp only [Pure.pure, Bind.bind]
            apply ndResultM_wp_bind
            apply ndResultM_wp_pure
            apply ndResultM_wp_bind
            refine basicMem_allocate_wp mem0 sz al (validSize_of_le_eight hszLe) ?_
            intro addr hal
            apply ndResultM_wp_pure
            have hpush := arbLocalsSim_push_slot hsim0 hty hlay hal
              (bs := List.replicate sz.raw .Uninit) List.length_replicate hdecUninit (addr := addr)
            refine ⟨hbb, congrArg (· + 1) hidx,
              arbLocalsSim_congr hpush hpush.1
                (localKeysSorted_insertOnly hlocsSim.2.1 nm none) (fun _ => rfl) ?_⟩
            intro nm'
            by_cases heq : nm' = nm
            · subst nm'; rw [specMap_get_insertOnly_eq, specMap_get_insertOnly_eq]
            · rw [specMap_get_insertOnly_ne _ heq, specMap_get_insertOnly_ne _ heq]
              exact (hrMidEq nm' heq).symm
          cases hrem : stM.locals.remove nm with
          | mk prev locs0 =>
              have hfst : prev = stM.locals.get nm := by
                have := specMap_remove_fst_eq_get hlocsSim.1 nm
                rw [hrem] at this; exact this
              have hlocs0Eq : locs0 = (stM.locals.remove nm).2 := by rw [hrem]
              cases prev with
              | none =>
                  have hmNone : stM.locals.get nm = none := hfst.symm
                  dsimp only
                  refine halloc stM.mem locs0 stR.locals ?_ (fun _ _ => rfl)
                  rw [hlocs0Eq]
                  refine arbLocalsSim_congr hlocsSim (localKeysSorted_remove hlocsSim.1 nm)
                    hlocsSim.2.1 ?_ (fun _ => rfl)
                  intro nm'
                  by_cases heq : nm' = nm
                  · subst nm'; rw [specMap_get_remove_self hlocsSim.1 nm, hmNone]
                  · exact specMap_get_remove_ne hlocsSim.1 heq
              | some oldPtr =>
                  have hmSome : stM.locals.get nm = some oldPtr := hfst.symm
                  rcases hlocsSim.2.2.2 nm with ⟨hmN, _⟩ | ⟨ptr', _, hmS, _, hok⟩
                  · rw [hmSome] at hmN; cases hmN
                  · rw [hmSome] at hmS; cases hmS
                    obtain ⟨ty0, sz0, al0, k, hk, hty0, hlay0, hptr,
                      hlive, _, halign, hkind, hlen, _⟩ := hok
                    rw [hty] at hty0; cases hty0
                    rw [hlay] at hlay0; cases hlay0
                    dsimp only
                    apply ndResultM_wp_bind
                    have hdealloc := basicMem_dealloc_at_slot hk hlive hkind hlen halign
                    rw [← hptr] at hdealloc
                    refine ndResultM_wp_liftPanic_ok hdealloc ?_
                    refine halloc _ locs0 (stR.locals.remove nm).2 ?_
                      (fun nm' hne => specMap_get_remove_ne hlocsSim.2.1 hne)
                    rw [hlocs0Eq]
                    exact arbLocalsSim_remove_live hlocsSim hk (hptr ▸ hmSome)
  | SetDiscriminant _ _ => cases hwf

private theorem freeAll_ok (pf : ParsedFn) :
    ∀ (xs : List (LocalName × ThinPointer BasicProv)) (mm : BasicMem X86_64),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      (∀ nm ptr, (nm, ptr) ∈ xs → ∃ optV, ArbSlotOk pf mm nm ptr optV) →
      (∀ nm1 nm2 p1 p2 (k1 k2 : Nat),
        (nm1, p1) ∈ xs → (nm2, p2) ∈ xs →
        p1.provenance = some (⟨Int.ofNat k1⟩, ()) →
        p2.provenance = some (⟨Int.ofNat k2⟩, ()) →
        k1 = k2 → nm1 = nm2) →
      ∃ mm', (stepTerm.freeAll X86_64 pf.fn mm xs).run = .ret (.ok mm')
  | [], mm, _, _, _ => ⟨mm, rfl⟩
  | (nm, ptr) :: rest, mm, hpw, hslots, hinj => by
      rw [List.map_cons, List.pairwise_cons] at hpw
      obtain ⟨_, ty, sz, al, k, hk, hty, hlay, hptr, hlive, _, halign, hkind, hlen, _⟩ :=
        hslots nm ptr (List.mem_cons_self ..)
      have hdealloc := basicMem_dealloc_at_slot hk hlive hkind hlen halign
      rw [← hptr] at hdealloc
      let mm1 : BasicMem X86_64 :=
        ⟨mm.allocations.set k { (mm.allocations[k]'hk) with live := false }⟩
      have hslots' : ∀ nm' ptr', (nm', ptr') ∈ rest → ∃ optV', ArbSlotOk pf mm1 nm' ptr' optV' := by
        intro nm' ptr' hmem
        have hlt : lnNat nm < lnNat nm' := hpw.1 nm' (List.mem_map.mpr ⟨(nm', ptr'), hmem, rfl⟩)
        have hneNm : nm ≠ nm' := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        obtain ⟨optV', ty', sz', al', k', hk', hty', hlay', hptr',
          hlive', hal', halign', hkind', hlen', hdec'⟩ :=
          hslots nm' ptr' (List.mem_cons_of_mem _ hmem)
        have hneK : k ≠ k' := fun hkEq =>
          hneNm (hinj nm nm' ptr ptr' k k'
            (List.mem_cons_self ..) (List.mem_cons_of_mem _ hmem)
            (by rw [hptr]) (by rw [hptr']) hkEq)
        have hk1 : k' < mm1.allocations.length := by
          dsimp only [mm1]; rw [List.length_set]; exact hk'
        have hgetNe : mm1.allocations[k']'hk1 = mm.allocations[k']'hk' := by
          simp [mm1, hneK]
        refine ⟨optV', ty', sz', al', k', hk1, hty', hlay', ?_, ?_⟩
        · rw [hgetNe]; exact hptr'
        · dsimp only; rw [hgetNe]
          exact ⟨hlive', hal', halign', hkind', hlen', hdec'⟩
      have hinj' : ∀ nm1 nm2 p1 p2 (k1 k2 : Nat),
          (nm1, p1) ∈ rest → (nm2, p2) ∈ rest →
          p1.provenance = some (⟨Int.ofNat k1⟩, ()) →
          p2.provenance = some (⟨Int.ofNat k2⟩, ()) →
          k1 = k2 → nm1 = nm2 :=
        fun nm1 nm2 p1 p2 k1 k2 h1 h2 =>
          hinj nm1 nm2 p1 p2 k1 k2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
      obtain ⟨mm', hrest⟩ := freeAll_ok pf rest mm1 hpw.2 hslots' hinj'
      refine ⟨mm', ?_⟩
      unfold stepTerm.freeAll
      rw [hty]; dsimp only
      rw [hlay]; dsimp only
      change ITree.bind (mm.deallocate ptr .Stack sz al).run _ = _
      rw [hdealloc]
      exact hrest

private theorem stepTerm_sim {pf : ParsedFn} {stM : FrameState X86_64}
    {stR : RegFrameState} {blk : BasicBlock}
    {Q : Value BasicProv → Prop} {A : Prop}
    ( Next : RegFrameState → Prop )
    (hpure : PureLocalScalarFn pf)
    (hblk : pf.fn.blocks.get stR.bb = some blk)
    (hwf : CoreTermWf blk.terminator = true)
    (hsim : ArbSimReg pf stM stR)
    (hstepR : match regStepTerm pf.fn stR blk.terminator with
      | .next stR' => Next stR'
      | .call callee args dest nb locals mem =>
          ∃ P E, FnSpecEnv.empty X86_64 callee args mem P E ∧
            (∀ rv mem', P rv mem' →
              Next ⟨nb, 0, locals.insertOnly dest (some rv), mem'⟩) ∧
            (∀ mem', E mem' → A)
      | .returned v _ => Q v
      | .abort _ => A
      | .ub => False)
    (hNext : ∀ stM' stR', ArbSimReg pf stM' stR' → Next stR' →
      SafeExec X86_64 (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Q v) (fun _ => A) stM') :
    NdResultM.wp
      (fun out =>
        match out with
        | .next stM' =>
            SafeExec X86_64 (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Q v) (fun _ => A) stM'
        | .call callee args retPlace nextBb locals mem =>
            ∃ P E, FnSpecEnv.empty X86_64 callee args mem P E ∧
              (∀ rv mem', P rv mem' →
                ∃ nb mem'', nextBb = some nb ∧
                  memStoreVal X86_64 mem' retPlace.place retPlace.ty rv = some mem'' ∧
                  SafeExec X86_64 (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Q v) (fun _ => A)
                    ⟨nb, 0, locals, mem''⟩) ∧
              (∀ mem', E mem' → A)
        | .returned v _ => Q v)
      A
      (stepTerm X86_64 pf.fn stM blk.terminator) := by
  have hudTerm := hpure.1.2.2.2.2 stR blk hblk
  obtain ⟨_, _, hlocsSim⟩ := hsim
  cases ht : blk.terminator with
  | Goto target =>
      rw [ht] at hstepR
      dsimp only [regStepTerm] at hstepR
      dsimp only [stepTerm]
      apply ndResultM_wp_pure
      exact hNext _ { stR with bb := target, stmtIdx := 0 } ⟨rfl, rfl, hlocsSim⟩ hstepR
  | Unreachable =>
      rw [ht] at hstepR
      simp [regStepTerm] at hstepR
  | Call _ _ _ _ _ =>
      rw [ht] at hwf; cases hwf
  | Intrinsic intr args ret nextBb =>
      rw [ht] at hstepR hwf hudTerm
      cases intr with
      | Abort =>
          dsimp only [regStepTerm] at hstepR
          dsimp only [stepTerm]
          exact hstepR
      | Assume =>
          cases args with
          | nil => cases hwf
          | cons condExpr rest =>
              cases rest with
              | cons _ _ => cases hwf
              | nil =>
                  cases nextBb with
                  | none => cases hwf
                  | some nb =>
                      dsimp only [regStepTerm] at hstepR
                      cases hcond : regEvalVal pf.fn stR.locals stR.mem condExpr with
                      | none => rw [hcond] at hstepR; simp at hstepR
                      | some tv =>
                          rw [hcond] at hstepR
                          rcases tv with ⟨cv, cty⟩
                          cases cv with
                          | Bool b =>
                              cases cty with
                              | Bool =>
                                  cases b with
                                  | false => simp at hstepR
                                  | true =>
                                      dsimp only at hstepR
                                      obtain ⟨hevalM, _, _⟩ :=
                                        regEvalVal_sim hpure hlocsSim 32 64 condExpr
                                          ⟨.Bool true, .Bool⟩ hwf (by omega) hudTerm hcond
                                      dsimp only [stepTerm, evalValue]
                                      rw [hevalM]
                                      dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                      apply ndResultM_wp_pure
                                      exact hNext _ { stR with bb := nb, stmtIdx := 0 }
                                        ⟨rfl, rfl, hlocsSim⟩ hstepR
                              | _ => simp at hstepR
                          | _ => simp at hstepR
  | Switch val cases fallback =>
      rw [ht] at hstepR hwf hudTerm
      dsimp only [regStepTerm] at hstepR
      cases hval : regEvalVal pf.fn stR.locals stR.mem val with
      | none => rw [hval] at hstepR; simp at hstepR
      | some tv =>
          rw [hval] at hstepR
          rcases tv with ⟨dv, dty⟩
          cases dv with
          | Int i =>
              cases dty with
              | Int it =>
                  dsimp only at hstepR
                  obtain ⟨hevalM, _, _⟩ :=
                    regEvalVal_sim hpure hlocsSim 32 64 val ⟨.Int i, .Int it⟩
                      hwf (by omega) hudTerm.1 hval
                  dsimp only [stepTerm, evalValue]
                  rw [hevalM]
                  dsimp only
                  have hgetD : (match cases.get i with | some bb => bb | none => fallback) =
                      (cases.get i).getD fallback := by
                    cases cases.get i <;> rfl
                  apply ndResultM_wp_pure
                  exact hNext _ { stR with bb := (cases.get i).getD fallback, stmtIdx := 0 }
                    ⟨hgetD, rfl, hlocsSim⟩ hstepR
              | _ => simp at hstepR
          | _ => simp at hstepR
  | Return =>
      rw [ht] at hstepR
      dsimp only [regStepTerm] at hstepR
      cases hretR : stR.locals.get pf.fn.ret with
      | none => rw [hretR] at hstepR; simp at hstepR
      | some optV =>
          rw [hretR] at hstepR
          cases optV with
          | none => simp at hstepR
          | some rv =>
              dsimp only at hstepR
              rcases hlocsSim.2.2.2 pf.fn.ret with ⟨_, hrNone⟩ | ⟨retPtr, optV', hml, hrl', hok⟩
              · rw [hretR] at hrNone; cases hrNone
              · rw [hretR] at hrl'; cases hrl'
                obtain ⟨retTy, retSz, retAl, k, hk, hty, hlay, hptr,
                  hlive, hal, _, _, hlen, hdec⟩ := hok
                obtain ⟨_, _, hlay', hszPos, _, _, _, _, _⟩ :=
                  (hpure.2.2.2.2 pf.fn.ret retTy hty).2
                rw [hlay] at hlay'; cases hlay'
                dsimp only [stepTerm, ThinPointer.widen]
                rw [hml, hty]
                dsimp only
                rw [hptr, basicMem_load_at_slot hk hlay hszPos hlive hlen hal, hdec]
                dsimp only
                have hslots : ∀ nm ptr, (nm, ptr) ∈ stM.locals.entries →
                    ∃ opt, ArbSlotOk pf stM.mem nm ptr opt := by
                  intro nm ptr hmem
                  have hgm := specMap_get_of_mem_entries hlocsSim.1 hmem
                  rcases hlocsSim.2.2.2 nm with ⟨hmN, _⟩ | ⟨p', opt, hmS, _, hok'⟩
                  · rw [hgm] at hmN; cases hmN
                  · rw [hgm] at hmS; cases hmS; exact ⟨opt, hok'⟩
                have hinjEntries : ∀ nm1 nm2 p1 p2 (k1 k2 : Nat),
                    (nm1, p1) ∈ stM.locals.entries → (nm2, p2) ∈ stM.locals.entries →
                    p1.provenance = some (⟨Int.ofNat k1⟩, ()) →
                    p2.provenance = some (⟨Int.ofNat k2⟩, ()) →
                    k1 = k2 → nm1 = nm2 :=
                  fun nm1 nm2 p1 p2 k1 k2 h1 h2 =>
                    hlocsSim.2.2.1 nm1 nm2 p1 p2 k1 k2
                      (specMap_get_of_mem_entries hlocsSim.1 h1)
                      (specMap_get_of_mem_entries hlocsSim.1 h2)
                obtain ⟨mmFinal, hfree⟩ :=
                  freeAll_ok pf stM.locals.entries stM.mem hlocsSim.1 hslots hinjEntries
                apply ndResultM_wp_bind
                refine ndResultM_wp_liftPanic_ok hfree ?_
                apply ndResultM_wp_pure
                exact hstepR

private theorem safeExec_of_regSafeExec {pf : ParsedFn} {stM0 : FrameState X86_64}
    {stR0 : RegFrameState} {Q : Value BasicProv → Prop} {A : Prop}
    (hpure : PureLocalScalarFn pf)
    (hsim0 : ArbSimReg pf stM0 stR0)
    (hReg : RegSafeExec (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Q v) (fun _ => A) stR0) :
    SafeExec X86_64 (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Q v) (fun _ => A) stM0 := by
  let Inv : RegFrameState → Prop := fun stR =>
    ∀ stM, ArbSimReg pf stM stR →
      SafeExec X86_64 (FnSpecEnv.empty X86_64) pf.fn (fun v _ => Q v) (fun _ => A) stM
  refine hReg Inv ?_ stM0 hsim0
  intro stR hstepR stM hsim
  apply SafeExec.step_intro
  have hbb := hsim.1
  have hidx := hsim.2.1
  unfold regStep at hstepR
  unfold step
  rw [hbb]
  cases hblk : pf.fn.blocks.get stR.bb with
  | none => rw [hblk] at hstepR; exact hstepR.elim
  | some blk =>
      rw [hblk] at hstepR
      dsimp only at hstepR ⊢
      obtain ⟨_, _, hgetBb⟩ := hpure.1.2.1 stR.bb blk hblk
      obtain ⟨hwfStmts, hwfTerm⟩ := hpure.1.2.2.1 (stR.bb, blk) (List.mem_of_getElem? hgetBb)
      rw [hidx]
      cases hstmt : blk.statements[stR.stmtIdx]? with
      | some s =>
          rw [hstmt] at hstepR
          dsimp only at hstepR ⊢
          cases hst' : regStepStmt pf.fn stR s with
          | none => rw [hst'] at hstepR; exact hstepR.elim
          | some stR' =>
              rw [hst'] at hstepR
              have hsMem : s ∈ blk.statements := List.mem_of_getElem? hstmt
              apply ndResultM_wp_bind
              refine NdResultM.wp_mono ?_ id
                (stepStmt_sim hpure hsim (hwfStmts s hsMem)
                  (hpure.1.2.2.2.1 stR blk s hblk hsMem) hst')
              intro stM' hsim'
              apply ndResultM_wp_pure
              exact hstepR stM' hsim'
      | none =>
          rw [hstmt] at hstepR
          dsimp only at hstepR ⊢
          refine NdResultM.wp_mono (fun out h => by cases out <;> exact h) id
            (stepTerm_sim Inv hpure hblk hwfTerm hsim hstepR
              (fun stM' _ hs hn => hn stM' hs))

private theorem initFrame_sim {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {A : Prop}
    (hArgsRel : ValsRel pf.argSTys args qArgs) :
    NdResultM.wp
      (fun stM0 => ArbSimReg pf stM0 (initRegFrame pf.fn args BasicMemory.new))
      A
      (initFrame X86_64 pf.fn args BasicMemory.new) := by
  obtain ⟨_, hargsLen, hargsMatch, hretIdx, _⟩ := parseFn_props hparse
  obtain ⟨retTy, hretTy, _⟩ := parseFn_findLocalIdx_locals_get hparse hretIdx
  have hretRt := hpure.2.2.2.2 pf.fn.ret retTy hretTy
  obtain ⟨retSz, retAl, hretLay, _, hretSzLe, _, _, _, hretUninit⟩ := hretRt.2
  unfold initFrame initRegFrame
  rw [hretTy]; dsimp only
  rw [hretLay]; dsimp only
  apply ndResultM_wp_bind
  refine basicMem_allocate_wp BasicMemory.new retSz retAl (validSize_of_le_eight hretSzLe) ?_
  intro retAddr hretAl
  have hsim0 := arbLocalsSim_push_slot (arbLocalsSim_empty pf) hretTy hretLay hretAl
    (bs := List.replicate retSz.raw .Uninit) List.length_replicate hretUninit (addr := retAddr)
  have goArgs : ∀ (argNms : List LocalName) (argIdxs : List (Nat × STy))
      (vs : List (Value BasicProv)) (qvs : Tup QVal (flatTysList (argIdxs.map Prod.snd)))
      (mm : BasicMem X86_64)
      (mLocs : SpecMap LocalName (ThinPointer BasicProv))
      (rLocs : SpecMap LocalName (Option (Value BasicProv))),
      argNms.length = argIdxs.length →
      (∀ i (h1 : i < argNms.length) (h2 : i < argIdxs.length),
        findLocalIdx pf.localEntries argNms[i] = some argIdxs[i]) →
      ValsRel (argIdxs.map Prod.snd) vs qvs →
      ArbLocalsSim pf mm mLocs rLocs →
      NdResultM.wp
        (fun (p : SpecMap LocalName (ThinPointer BasicProv) × BasicMem X86_64) =>
          ArbLocalsSim pf p.2 p.1
            ((argNms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) rLocs))
        A
        (initFrame.allocArgs X86_64 pf.fn mLocs mm argNms vs) := by
    intro argNms
    induction argNms with
    | nil =>
        intro argIdxs vs qvs mm mLocs rLocs hlen _ hvr hsim
        cases argIdxs with
        | cons _ _ => simp at hlen
        | nil =>
            cases vs with
            | cons _ _ => exact hvr.elim
            | nil =>
                dsimp only [initFrame.allocArgs, List.zip_nil_left, List.foldl_nil]
                exact ndResultM_wp_pure _ hsim
    | cons nm restNms ih =>
        intro argIdxs vs qvs mm mLocs rLocs hlen hmatch hvr hsim
        cases argIdxs with
        | nil => simp at hlen
        | cons pair restIdxs =>
            rcases pair with ⟨idx0, s0⟩
            cases vs with
            | nil => exact hvr.elim
            | cons v0 restVs =>
                dsimp only [ValsRel, List.map_cons, List.zip_cons_cons, List.foldl_cons] at hvr ⊢
                rcases hvr with ⟨hv0, hrest⟩
                have hfind0 : findLocalIdx pf.localEntries nm = some (idx0, s0) :=
                  hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                obtain ⟨ty, hty, hsty⟩ := parseFn_findLocalIdx_locals_get hparse hfind0
                have hrt := hpure.2.2.2.2 nm ty hty
                obtain ⟨sz, al, hlay, hszPos, hszLe, _, _, hround, _⟩ := hrt.2
                have hsc := scalarValValid_of_valRel hrt hsty hv0
                obtain ⟨bs, henc⟩ := encodeVal_of_scalarValValid hrt hsc
                obtain ⟨hbsLen, hdecBs⟩ := hround v0 bs henc
                unfold initFrame.allocArgs
                rw [hty]; dsimp only
                rw [hlay]; dsimp only
                apply ndResultM_wp_bind
                refine basicMem_allocate_wp mm sz al (validSize_of_le_eight hszLe) ?_
                intro addr hal
                let aUninit : Allocation Unit Unit := {
                  data := List.replicate sz.raw .Uninit
                  addr := addr
                  align := al
                  kind := .Stack
                  live := true
                  extra := ()
                }
                let m1 : BasicMem X86_64 := ⟨mm.allocations ++ [aUninit]⟩
                have hk1 : mm.allocations.length < m1.allocations.length := by
                  dsimp only [m1]; rw [List.length_append]; simp
                have hget1 : m1.allocations[mm.allocations.length]'hk1 = aUninit := by
                  simp [m1]
                have hstore := basicMem_store_at_slot (mm := m1) hk1 hlay hszPos henc hbsLen
                  (by rw [hget1]) (by rw [hget1]; exact List.length_replicate)
                  (by rw [hget1]; exact hal)
                have hptrEq : (m1.allocations[mm.allocations.length]'hk1).addr = addr := by
                  rw [hget1]
                rw [hptrEq, hget1] at hstore
                dsimp only [m1, aUninit] at hstore
                rw [list_set_append_singleton] at hstore
                dsimp only [ThinPointer.widen]
                rw [hstore]
                dsimp only
                have hsim1 := arbLocalsSim_push_slot hsim hty hlay hal hbsLen hdecBs (addr := addr)
                exact ih restIdxs restVs (tupSplit s0.flatTys qvs).2 _ _ _
                  (Nat.succ.inj hlen)
                  (fun i h1 h2 => hmatch (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
                  hrest hsim1
  apply ndResultM_wp_bind
  refine NdResultM.wp_mono ?_ id
    (goArgs pf.fn.args pf.argIdxs args qArgs _ _ _ hargsLen hargsMatch hArgsRel hsim0)
  rintro ⟨locs1, mem1⟩ hsim1
  apply ndResultM_wp_pure
  exact ⟨rfl, rfl, hsim1⟩

/-! ## 7. Main Public Theorems (`funcWp_of_regFuncWp`, `funcWp_toSafeSteps`) -/

/-- Simulation theorem lifting promoted-local `RegFuncWp` on `BasicMemory.new` to
full demonic `BasicMem X86_64` `FuncWp` (`<= std3`, `0` sorry, `0` axiom). -/
theorem funcWp_of_regFuncWp {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {Q : Value BasicProv → Prop} {A : Prop}
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hRegWp : RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new
      (fun v _ => Q v) (fun _ => A)) :
    FuncWp X86_64 (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new
      (fun v _ => Q v) (fun _ => A) :=
  NdResultM.wp_mono
    (fun _ hsim => safeExec_of_regSafeExec hpure hsim hRegWp)
    id
    (initFrame_sim hparse hpure hArgsRel)

/-- Direct convergence bridge from call-free `FuncWp X86_64` (`A = fun _ => False`) to
upstream coinductive `Specr.SafeRun` starting from `initFrame X86_64 fn args mem`. -/
theorem funcWp_toSafeSteps {fn : Function} {args : List (Value BasicProv)}
    {mem : BasicMem X86_64} {Q : Value BasicProv → BasicMem X86_64 → Prop}
    (hwp : FuncWp X86_64 (FnSpecEnv.empty X86_64) fn args mem Q (fun _ => False)) :
    NdResultM.wp
      (fun st0 => SafeRun (leafStepForSafeSteps fn)
        (fun res => match res with | some (v, m) => Q v m | none => False) st0)
      False
      (initFrame X86_64 fn args mem) :=
  NdResultM.wp_mono (fun _ hsafe => SafeExec.toSafeSteps hsafe) id hwp

end

end LeanQbe.T.Frontend.MiniRustSpec
