module

public import LeanQbe.T.Interp.Spec
public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.Interp.BridgeBase
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Zero-Reproof Bridge to `InterpRealization`, `QbeCallSpec`, & `ByteSem` (`LeanQbe.T.Interp.Bridge`)

Tier-0 (`<= std3`, `0` ISA imports, `0` `FastInterp`/`LeanQbeNative` imports, `0` `unsafe`)
equivalence and soundness bridge connecting `LeanQbe.T.Interp.Spec` to LeanQbe's existing
verification infrastructure with **zero re-proofs**:

1. **Wire Codec & Linear Arena Equivalence:**
   - `decodeFlatBytes_of_decodeFlatModule`: exact correspondence between `decodeFlatBytes` and
     `Native.InterpCodec.decodeFlatModule` on valid `SizedBytes`.
   - `decodeFlatBytes_encodeFlatFnListSized`, `decodeFlatBytes_encodeModuleToSizedBytes`
     (`M.rodata = []`), `decodeLqb0FlatBytes_encodeLqb0FlatFnList`, &
     `decodeLqb0FlatBytes_encodeLqb0Module` (`M.rodata = []`): unconditional full-module roundtrips
     on plain (`M.rodata = []`) modules; `decodeRodataListAux_emitRodataElems` &
     `decodeRodataSection_emitOptionalRodata` prove unconditional roundtrips of the trailing `0x52`
     `.rodata` section table for arbitrary `ro : List SpecRodataEntry`.
   - `SpecArena.toArenaMem`: exact simulation between pure structurally-recursive `SpecArena`
     (in plain `roRegions = [] ∧ stackRegions = []` state) and `ArenaMem` / `Kraken.Mem 64`.
2. **Bidirectional `interpBackedge` ↔ `specInterpFlat` ↔ `interpFlatNatResult` (Plain Subset):**
   - `interpFlatBytesBackedge_of_interpFlatNatResult` (exact same `fuel`, unconditional on plain
     `M.rodata = []` blobs).
   - `interpFlatNatResult_exists_of_interpFlatBytesBackedge` &
     `interpFlatBytesBackedge_iff_interpFlatNatResult` (on plain `M.rodata = []`,
     `ModuleNoStackAlloc` modules).
3. **Zero-Reproof Bridge to `InterpRealization`, `QbeCallSpec`, & `FlatInterpDet.wp_terminates`:**
   - Covers the plain (`M.rodata = []`, `ModuleNoStackAlloc M`) subset for BOTH raw `FlatModule`
     wire (`returns_of_runVerifiedFlatNat`, `post_of_runVerifiedFlatNat`,
     `returns_of_runSafeFlatNat`, `post_of_runSafeFlatNat`, `flatCallSafe_of_interpRealization`,
     `flatCallSafe_of_wp_terminates`) and `LQB0\x01`-framed wire (`interpLqb0BytesBackedge_eq_raw`,
     `runSafeLqb0Nat_eq_raw`, `returns_of_runVerifiedLqb0Nat`, `post_of_runVerifiedLqb0Nat`,
     `returns_of_runSafeLqb0Nat`, `post_of_runSafeLqb0Nat`, `lqb0CallSafe_of_interpRealization`).
   - `.rodata` SLRO and guard-gapped `.stackalloc` are executed and proven monotone +
     Mode-S→V-consistent in `Spec.lean`; full `ByteSemRo`/`.stackalloc` semantic bridges are scoped
     to `LK-2`/`LK-4`.
4. **Operational `ByteSem` Step-Upper-Bound Bridge Contract (`JitStepUbRefines`):**
   - `JitStatus` (with `trapped (kind : SfiTrapKind)`), `JitObs`, `JitStepUbRefines`,
     `JitSfiStepUbRefines` (certifying both `.ok` and `.trapped kind`),
     `jit_bytesem_implies_interpSpec`, `jit_bytesem_implies_runVerifiedFlatNat`,
     `jit_bytesem_implies_runSafeFlatNat`, `jit_bytesem_implies_runSafeFlatNat_trapped`, and
     `jit_bytesem_implies_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Interp

open LeanQbe.T LeanQbe.T.Native

open InterpBridgeBase

/-! ## 3. Bidirectional `interpBackedge` ↔ `specInterpFlat` ↔ `interpFlatNatResult` -/

/-- Simulation relation between `BackedgeResult` (over plain `SpecArena`) and `InterpResult`
(over `Kraken.Mem 64`), mediated by `MemInv base sa.toArenaMem m ∧ sa.IsPlain`. -/
private def BackedgeResult.Refines (base : ArenaMem) {rs : List Ty} :
    BackedgeResult rs → InterpResult rs → Prop
  | .ok res sa, .ok res' m' => res = res' ∧ MemInv base sa.toArenaMem m' ∧ sa.IsPlain
  | .outOfFuel, .outOfFuel => True
  | .ub, .ub => True
  | .exit f (as := as) args sa, .exit f' (as := as') args' m' =>
    ∃ (_hf : f = f') (has : as = as'),
      (has ▸ args) = args' ∧ MemInv base sa.toArenaMem m' ∧ sa.IsPlain
  | _, _ => False

/-- Predicate asserting that every function in `fm` is free of `.stackalloc` nodes. -/
@[expose] public def FlatModuleNoStackAlloc (fm : FlatModule) : Prop :=
  ∀ fn ∈ fm.fns.toList, fn.body.noStackAlloc = true

private theorem flatModuleNoStackAlloc_of_refines {fm : FlatModule} {M : Module}
    [hnoM : ModuleNoStackAlloc M] (href : fm.Refines M) : FlatModuleNoStackAlloc fm := by
  intro fn hmem; rw [href, List.mem_map] at hmem; rcases hmem with ⟨f, hf, rfl⟩
  exact hnoM.fn_noStackAlloc hf

private theorem lookupFnLinear_noStackAlloc {fm : FlatModule} (hno : FlatModuleNoStackAlloc fm)
    {f : Sym} {as bs : List Ty} {body : TFlat bs}
    (hlook : lookupFnLinear fm f as bs = some body) : body.noStackAlloc = true := by
  rw [← lookupFnList_eq_lookupFnLinear] at hlook
  have haux : ∀ (fns : List FlatFn), (∀ fn ∈ fns, fn.body.noStackAlloc = true) →
      lookupFnList fns f as bs = some body → body.noStackAlloc = true := by
    intro fns hall hl
    induction fns with
    | nil => cases hl
    | cons fn rest ih =>
      unfold lookupFnList at hl
      by_cases hnm : (fn.name == f) = true
      · rw [ite_true_of hnm] at hl
        by_cases hsig : (Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = true
        · rw [ite_true_of hsig] at hl
          cases hdec : listTyDecEq fn.rs bs with
          | isFalse _ => rw [hdec] at hl; cases hl
          | isTrue hrs => rw [hdec] at hl; cases hl; subst hrs; exact hall fn List.mem_cons_self
        · rw [ite_false_of hsig] at hl; cases hl
      · rw [ite_false_of hnm] at hl; exact ih (fun g hg => hall g (List.mem_cons_of_mem _ hg)) hl
  exact haux fm.fns.toList hno hlook

private theorem specInterpFlat_mono_local (fm : FlatModule) :
    ∀ {fuel₁ fuel₂ : Nat}, fuel₁ ≤ fuel₂ →
      ∀ {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
        (tf : TFlat rs) (m : Mem 64),
        specInterpFlat fm fuel₁ ls vs tf m ≠ .outOfFuel →
        specInterpFlat fm fuel₂ ls vs tf m = specInterpFlat fm fuel₁ ls vs tf m
  | 0, _, _, _, _, _, _, _, hne => False.elim (hne rfl)
  | fuel₁ + 1, 0, hle, _, _, _, _, _, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, hle, _, ls, vs, tf, m, hne => by
    have hf : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
    have hcall : ∀ {as bs rs' : List Ty} (f : Sym) (vargs : Tup Val as) (k : TFlat rs')
        (ls' : List (GroupFrame rs')) (vs' : List ((t : Ty) × Val t)),
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm fuel₁ [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm fuel₁ ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) ≠ .outOfFuel →
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm fuel₂ [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm fuel₂ ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) =
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm fuel₁ [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm fuel₁ ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) := by
      intro as bs rs' f vargs k ls' vs' hcne
      cases hl : lookupFnLinear fm f as bs with
      | none => rfl
      | some calleeTf =>
        rw [hl] at hcne; dsimp only at hcne ⊢
        cases hc : specInterpFlat fm fuel₁ [] (pushTup vargs []) calleeTf m with
        | outOfFuel => rw [hc] at hcne; exact False.elim (hcne rfl)
        | ub | exit _ _ _ =>
          rw [specInterpFlat_mono_local fm hf [] _ calleeTf m (by rw [hc]; intro h; cases h), hc]
        | ok rets m' =>
          rw [hc] at hcne
          rw [specInterpFlat_mono_local fm hf [] _ calleeTf m (by rw [hc]; intro h; cases h), hc]
          exact specInterpFlat_mono_local fm hf ls' _ k m' hcne
    cases tf with
    | let_ op k =>
      dsimp only [specInterpFlat] at hne ⊢
      cases h : specEvalOp vs op with
      | none => rfl
      | some r => rw [h] at hne; exact specInterpFlat_mono_local fm hf ls _ k m hne
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | ret _ | exit _ _ | hlt => rfl
    | load t a k =>
      dsimp only [specInterpFlat] at hne ⊢
      cases ha : specEvalArg vs a with
      | none => rfl
      | some av =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : loadVal m t av with
        | none => rfl
        | some v => rw [hl] at hne; exact specInterpFlat_mono_local fm hf ls _ k m hne
    | @store t v a k =>
      dsimp only [specInterpFlat] at hne ⊢
      cases hv : specEvalArg vs v with
      | none => rfl
      | some vv =>
        cases ha : specEvalArg vs a with
        | none => rfl
        | some av =>
          rw [hv, ha] at hne; dsimp only at hne ⊢
          cases hl : m.loadInt av _ with
          | none => rfl
          | some _ => rw [hl] at hne; exact specInterpFlat_mono_local fm hf ls vs k _ hne
    | @call f as bs args k _ =>
      dsimp only [specInterpFlat] at hne ⊢
      cases ha : specEvalArgs vs args with
      | none => rfl
      | some vargs => rw [ha] at hne; exact hcall f vargs k ls vs hne
    | @callTable tbl as bs idx args k =>
      dsimp only [specInterpFlat] at hne ⊢
      cases hi : specEvalArg vs idx with
      | none => rfl
      | some vidx =>
        cases ha : specEvalArgs vs args with
        | none => rfl
        | some vargs =>
          rw [hi, ha] at hne; dsimp only at hne ⊢
          cases htgt : tbl.targets[vidx.toNat]? with
          | none => rfl
          | some f => rw [htgt] at hne; exact hcall f vargs k ls vs hne
    | stackalloc _ _ _ _ _ => dsimp only [specInterpFlat] at hne; exact False.elim (hne rfl)
    | jnz c t e =>
      dsimp only [specInterpFlat] at hne ⊢
      cases hc : specEvalArg vs c with
      | none => rfl
      | some b => rw [hc] at hne; cases b <;> exact specInterpFlat_mono_local fm hf ls vs _ m hne
    | @jump ts j args =>
      dsimp only [specInterpFlat] at hne ⊢
      cases ha : specEvalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : specLookupLabel ls j with
        | none => rfl
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at hne; dsimp only at hne ⊢
          cases hdec : listTyDecEq ts' _ with
          | isFalse _ => rfl
          | isTrue hts =>
            rw [hdec] at hne; dsimp only at hne ⊢
            exact specInterpFlat_mono_local fm hf ls_tgt _ b m hne
    | group bodies k =>
      dsimp only [specInterpFlat] at hne ⊢
      exact specInterpFlat_mono_local fm hf (specGroupFrame bodies vs :: ls) vs k m hne

/-- Every block body stored in lexical frames `ls` is free of `.stackalloc` nodes. -/
private def FramesNoStackAlloc {rs : List Ty} (ls : List (GroupFrame rs)) : Prop :=
  ∀ fr ∈ ls, ∀ e ∈ fr.entries, e.2.noStackAlloc = true

private theorem specPushTBlocks_noStackAlloc {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bodies : TBlocks rs sig) (acc : List ((_ts : List Ty) × TFlat rs)),
      bodies.noStackAlloc = true → (∀ e ∈ acc, e.2.noStackAlloc = true) →
      ∀ e ∈ specPushTBlocks bodies acc, e.2.noStackAlloc = true
  | [], .nil, _, _, hacc, e, he => hacc e he
  | _ :: _, .cons b bs, acc, hno, hacc, e, he => by
    simp only [TBlocks.noStackAlloc, Bool.and_eq_true] at hno
    exact specPushTBlocks_noStackAlloc bs _ hno.2
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hno.1
        · exact hacc x hx') e he

private theorem specLookupLabel_noStackAlloc {rs : List Ty} :
    ∀ (ls : List (GroupFrame rs)) (j : Nat) {ts : List Ty} {b : TFlat rs}
      {vs_tgt : List ((t : Ty) × Val t)} {ls_tgt : List (GroupFrame rs)},
      FramesNoStackAlloc ls →
      specLookupLabel ls j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
      b.noStackAlloc = true ∧ FramesNoStackAlloc ls_tgt
  | [], _, _, _, _, _, _, h => by cases h
  | fr :: rest, j, ts, b, vs_tgt, ls_tgt, hno, h => by
    unfold specLookupLabel at h
    by_cases hj : j < fr.entries.length
    · rw [ite_true_of hj] at h
      cases hg : listGet? fr.entries j with
      | none => rw [hg] at h; cases h
      | some e =>
        rw [hg] at h; cases h
        rw [listGet?_eq_getElem?_local] at hg
        exact ⟨hno fr List.mem_cons_self _ (List.mem_of_getElem? hg), hno⟩
    · rw [ite_false_of hj] at h
      exact specLookupLabel_noStackAlloc rest (j - fr.entries.length)
        (fun f hf => hno f (List.mem_cons_of_mem _ hf)) h

private theorem call_to_specInterpFlat (fm : FlatModule) (base : ArenaMem) {rs : List Ty}
    {as bs : List Ty} (f : Sym) (vargs : Tup Val as) (k : TFlat rs) (ls : List (GroupFrame rs))
    (vs : List ((t : Ty) × Val t)) (sa : SpecArena) (m : Mem 64)
    {onJump : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) → TFlat rs →
      SpecArena → BackedgeResult rs}
    {onCall : Sym → (as bs : List Ty) → Tup Val as → SpecArena → BackedgeResult bs}
    (hk : ∀ (rets : Tup Val bs) sa' m', MemInv base sa'.toArenaMem m' → sa'.IsPlain →
      evalStraight onJump onCall none ls (pushTup rets vs) sa' k ≠ .outOfFuel →
      ∃ sf, specInterpFlat fm sf ls (pushTup rets vs) k m' ≠ .outOfFuel ∧
        (evalStraight onJump onCall none ls (pushTup rets vs) sa' k).Refines base
          (specInterpFlat fm sf ls (pushTup rets vs) k m'))
    (hCall : onCall f as bs vargs sa ≠ .outOfFuel →
      match lookupFnLinear fm f as bs with
      | some calleeTf =>
        ∃ sf, specInterpFlat fm sf [] (pushTup vargs []) calleeTf m ≠ .outOfFuel ∧
          (onCall f as bs vargs sa).Refines base
            (specInterpFlat fm sf [] (pushTup vargs []) calleeTf m)
      | none => onCall f as bs vargs sa = .ub)
    (hne : (match onCall f as bs vargs sa with
      | .ok rets arena' => evalStraight onJump onCall none ls (pushTup rets vs) arena' k
      | .done _ _ _ => .ub | .outOfFuel => .outOfFuel | .ub => .ub
      | .exit sym eargs arena' => .exit sym eargs arena') ≠ .outOfFuel) :
    ∃ sf,
      (match lookupFnLinear fm f as bs with
       | some calleeTf =>
         match specInterpFlat fm sf [] (pushTup vargs []) calleeTf m with
         | .ok rets m' => specInterpFlat fm sf ls (pushTup rets vs) k m'
         | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
       | none => .ub) ≠ .outOfFuel ∧
      (match onCall f as bs vargs sa with
       | .ok rets arena' => evalStraight onJump onCall none ls (pushTup rets vs) arena' k
       | .done _ _ _ => .ub | .outOfFuel => .outOfFuel | .ub => .ub
       | .exit sym eargs arena' => .exit sym eargs arena').Refines base
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm sf [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm sf ls (pushTup rets vs) k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) := by
  have hne_c : onCall f as bs vargs sa ≠ .outOfFuel := by intro hof; rw [hof] at hne; exact hne rfl
  have hc := hCall hne_c
  cases hlook : lookupFnLinear fm f as bs with
  | none => rw [hlook] at hc; refine ⟨0, by simp, ?_⟩; simp [hc, BackedgeResult.Refines]
  | some calleeTf =>
    rw [hlook] at hc; obtain ⟨sfc, _, hrefc⟩ := hc
    cases hrc : onCall f as bs vargs sa with
    | outOfFuel => exact False.elim (hne_c hrc)
    | done _ _ _ =>
      cases hsc : specInterpFlat fm sfc [] (pushTup vargs []) calleeTf m <;>
        rw [hrc, hsc] at hrefc <;> exact False.elim hrefc
    | ub =>
      cases hsc : specInterpFlat fm sfc [] (pushTup vargs []) calleeTf m with
      | ub => refine ⟨sfc, by simp [hsc], by simp [hsc, BackedgeResult.Refines]⟩
      | outOfFuel | ok _ _ | exit _ _ _ => rw [hrc, hsc] at hrefc; exact False.elim hrefc
    | exit sym eargs sa' =>
      cases hsc : specInterpFlat fm sfc [] (pushTup vargs []) calleeTf m with
      | exit _ _ _ =>
        rw [hrc, hsc] at hrefc
        refine ⟨sfc, by simp [hsc], ?_⟩
        dsimp only [BackedgeResult.Refines] at hrefc ⊢
        simpa [hsc] using hrefc
      | outOfFuel | ub | ok _ _ => rw [hrc, hsc] at hrefc; exact False.elim hrefc
    | ok rets sa' =>
      rw [hrc] at hne
      cases hsc : specInterpFlat fm sfc [] (pushTup vargs []) calleeTf m with
      | ok rets' m' =>
        rw [hrc, hsc] at hrefc; rcases hrefc with ⟨rfl, hmem', hpl'⟩
        obtain ⟨sfk, hsfk, hrefk⟩ := hk rets sa' m' hmem' hpl' hne
        have hsc_m := specInterpFlat_mono_local fm (Nat.le_max_left sfc sfk) []
          (pushTup vargs []) calleeTf m (by rw [hsc]; intro h; cases h)
        have hsk_m := specInterpFlat_mono_local fm (Nat.le_max_right sfc sfk) ls
          (pushTup rets vs) k m' hsfk
        exact ⟨max sfc sfk, by simp [hsc_m, hsc, hsk_m, hsfk], by simp [hsc_m, hsc, hsk_m, hrefk]⟩
      | outOfFuel | ub | exit _ _ _ => rw [hrc, hsc] at hrefc; exact False.elim hrefc

private theorem evalStraight_to_specInterpFlat (fm : FlatModule) (base : ArenaMem) {rs : List Ty}
    {onJump : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) → TFlat rs →
      SpecArena → BackedgeResult rs}
    {onCall : Sym → (as bs : List Ty) → Tup Val as → SpecArena → BackedgeResult bs}
    (hJump : ∀ ls vs b sa m, FramesNoStackAlloc ls → b.noStackAlloc = true →
      MemInv base sa.toArenaMem m → sa.IsPlain → onJump none ls vs b sa ≠ .outOfFuel →
      ∃ sf, specInterpFlat fm sf ls vs b m ≠ .outOfFuel ∧
        (onJump none ls vs b sa).Refines base (specInterpFlat fm sf ls vs b m))
    (hCall : ∀ f as bs vargs sa m, MemInv base sa.toArenaMem m → sa.IsPlain →
      onCall f as bs vargs sa ≠ .outOfFuel →
      match lookupFnLinear fm f as bs with
      | some calleeTf =>
        ∃ sf, specInterpFlat fm sf [] (pushTup vargs []) calleeTf m ≠ .outOfFuel ∧
          (onCall f as bs vargs sa).Refines base
            (specInterpFlat fm sf [] (pushTup vargs []) calleeTf m)
      | none => onCall f as bs vargs sa = .ub) :
    ∀ (tf : TFlat rs) (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (sa : SpecArena) (m : Mem 64),
      FramesNoStackAlloc ls → tf.noStackAlloc = true →
      MemInv base sa.toArenaMem m → sa.IsPlain →
      evalStraight onJump onCall none ls vs sa tf ≠ .outOfFuel →
      ∃ sf, specInterpFlat fm sf ls vs tf m ≠ .outOfFuel ∧
        (evalStraight onJump onCall none ls vs sa tf).Refines base
          (specInterpFlat fm sf ls vs tf m)
  | .let_ op k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases h : specEvalOp vs op with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, h, BackedgeResult.Refines]
    | some r =>
      rw [h] at hne
      obtain ⟨sf, hsf, href⟩ :=
        evalStraight_to_specInterpFlat fm base hJump hCall k ls _ sa m hls hno hmem hpl hne
      refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, h, hsf, href]
  | .roAddr sym k, ls, vs, sa, m, _, _, _, hpl, _ => by
    have hro : sa.lookupRoAddr sym = none := by unfold SpecArena.lookupRoAddr; rw [hpl.1]; rfl
    refine ⟨1, by simp [specInterpFlat], ?_⟩
    simp [evalStraight, hro, specInterpFlat, BackedgeResult.Refines]
  | .load t a k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases ha : specEvalArg vs a with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some av =>
      rw [ha] at hne; dsimp only at hne ⊢
      have hld_eq : sa.loadVal t av = loadVal m t av := by
        rw [specArena_loadVal_eq_arenaMem hpl hmem.1.1 hmem.1.2.1, arenaLoad_eq hmem.1]
      rw [hld_eq] at hne ⊢
      cases hl : loadVal m t av with
      | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, BackedgeResult.Refines]
      | some v =>
        rw [hl] at hne
        obtain ⟨sf, hsf, href⟩ :=
          evalStraight_to_specInterpFlat fm base hJump hCall k ls _ sa m hls hno hmem hpl hne
        refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, hsf, href]
  | .store (t := t) v a k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases hv : specEvalArg vs v with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hv, BackedgeResult.Refines]
    | some vv =>
      cases ha : specEvalArg vs a with
      | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hv, ha, BackedgeResult.Refines]
      | some av =>
        rw [hv, ha] at hne; dsimp only at hne ⊢
        have hst_am := arenaStore_eq hmem.1 t av vv
        obtain ⟨hst_sa, hpl_pres⟩ :=
          specArena_storeMem_eq_arenaMem hpl hmem.1.1 hmem.1.2.1 t av vv
        cases hs : sa.storeMem t av vv with
        | none =>
          have ham_none : sa.toArenaMem.storeMem t av vv = none := by rw [← hst_sa, hs]; rfl
          have hnotok : ¬ storeOk m t av := by rw [← hst_am.1, ham_none]; simp
          cases hli : m.loadInt av t.bytes with
          | none =>
            refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hv, ha, hli, BackedgeResult.Refines]
          | some i => exact absurd ⟨i, hli⟩ hnotok
        | some sa' =>
          rw [hs] at hne
          have ham_some : sa.toArenaMem.storeMem t av vv = some sa'.toArenaMem := by
            rw [← hst_sa, hs]; rfl
          obtain ⟨i, hli⟩ := hst_am.1.mp (by rw [ham_some]; rfl)
          obtain ⟨href', hsb'⟩ := hst_am.2 sa'.toArenaMem ham_some
          have hmem' : MemInv base sa'.toArenaMem (storeMem m t av vv) :=
            ⟨href', ArenaSameBases.trans hmem.2 hsb'⟩
          obtain ⟨sf, hsf, href⟩ := evalStraight_to_specInterpFlat fm base hJump hCall k ls vs sa' _
            hls hno hmem' (hpl_pres sa' hs) hne
          refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, hv, ha, hli, hsf, href]
  | .call f (as := as) bs args k _, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases ha : specEvalArgs vs args with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some vargs =>
      rw [ha] at hne; dsimp only at hne ⊢
      obtain ⟨sf, hsf, href⟩ := call_to_specInterpFlat fm base f vargs k ls vs sa m
        (fun rets sa' m' hm' hpl' hne' =>
          evalStraight_to_specInterpFlat fm base hJump hCall k ls (pushTup rets vs) sa' m'
            hls hno hm' hpl' hne')
        (hCall f as bs vargs sa m hmem hpl) hne
      exact ⟨sf + 1,
        by dsimp only [specInterpFlat]; rw [ha]; exact hsf,
        by dsimp only [specInterpFlat]; rw [ha]; exact href⟩
  | .callTable tbl (as := as) bs idx args k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases hi : specEvalArg vs idx with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hi, BackedgeResult.Refines]
    | some vidx =>
      cases ha : specEvalArgs vs args with
      | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hi, ha, BackedgeResult.Refines]
      | some vargs =>
        rw [hi, ha] at hne; dsimp only at hne ⊢; rw [listGet?_eq_getElem?_local] at hne ⊢
        cases htgt : tbl.targets[vidx.toNat]? with
        | none =>
          refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hi, ha, htgt, BackedgeResult.Refines]
        | some f =>
          rw [htgt] at hne; dsimp only at hne ⊢
          obtain ⟨sf, hsf, href⟩ := call_to_specInterpFlat fm base f vargs k ls vs sa m
            (fun rets sa' m' hm' hpl' hne' =>
              evalStraight_to_specInterpFlat fm base hJump hCall k ls (pushTup rets vs) sa' m'
                hls hno hm' hpl' hne')
            (hCall f as bs vargs sa m hmem hpl) hne
          exact ⟨sf + 1,
            by dsimp only [specInterpFlat]; rw [hi, ha]; dsimp only; rw [htgt]; exact hsf,
            by dsimp only [specInterpFlat]; rw [hi, ha]; dsimp only; rw [htgt]; exact href⟩
  | .stackalloc _ _ _ _ _, _, _, _, _, _, hno, _, _, _ => by cases hno
  | .jnz c t e, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno; dsimp only [evalStraight] at hne ⊢
    cases hc : specEvalArg vs c with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hc, BackedgeResult.Refines]
    | some b =>
      rw [hc] at hne
      cases b with
      | true =>
        obtain ⟨sf, hsf, href⟩ :=
          evalStraight_to_specInterpFlat fm base hJump hCall t ls vs sa m hls hno.1 hmem hpl hne
        refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, hc, hsf, href]
      | false =>
        obtain ⟨sf, hsf, href⟩ :=
          evalStraight_to_specInterpFlat fm base hJump hCall e ls vs sa m hls hno.2 hmem hpl hne
        refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, hc, hsf, href]
  | .jump (ts := ts) j args, ls, vs, sa, m, hls, _, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases ha : specEvalArgs vs args with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some vargs =>
      rw [ha] at hne; dsimp only at hne ⊢
      cases hl : specLookupLabel ls j with
      | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, BackedgeResult.Refines]
      | some entry =>
        rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩; rw [hl] at hne; dsimp only at hne ⊢
        obtain ⟨hno_b, hls_tgt⟩ := specLookupLabel_noStackAlloc ls j hls hl
        cases hdec : listTyDecEq ts' ts with
        | isFalse _ =>
          refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, hdec, BackedgeResult.Refines]
        | isTrue hts =>
          rw [hdec] at hne; dsimp only at hne ⊢
          obtain ⟨sf, hsf, href⟩ :=
            hJump ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b sa m hls_tgt hno_b hmem hpl hne
          refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, hdec, hsf, href]
  | .ret vs', ls, vs, sa, m, _, _, hmem, hpl, _ => by
    dsimp only [evalStraight]
    cases ha : specEvalArgs vs vs' with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some _ =>
      refine ⟨1, by simp [specInterpFlat, ha],
        by simp [specInterpFlat, ha, BackedgeResult.Refines, hmem, hpl]⟩
  | .exit _ args, ls, vs, sa, m, _, _, hmem, hpl, _ => by
    dsimp only [evalStraight]
    cases ha : specEvalArgs vs args with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some _ =>
      refine ⟨1, by simp [specInterpFlat, ha], ?_⟩
      dsimp only [specInterpFlat]; rw [ha]; exact ⟨rfl, rfl, rfl, hmem, hpl⟩
  | .hlt, _, _, _, _, _, _, _, _, _ | .fnAddr _ _, _, _, _, _, _, _, _, _, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, _ =>
    ⟨1, by simp [specInterpFlat], by simp [evalStraight, specInterpFlat, BackedgeResult.Refines]⟩
  | .group bodies k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno; dsimp only [evalStraight] at hne ⊢
    have hls' : FramesNoStackAlloc (specGroupFrame bodies vs :: ls) := fun fr hfr => by
      rcases List.mem_cons.mp hfr with rfl | hrest
      · exact specPushTBlocks_noStackAlloc bodies [] hno.1 (fun _ hx => nomatch hx)
      · exact hls fr hrest
    obtain ⟨sf, hsf, href⟩ := evalStraight_to_specInterpFlat fm base hJump hCall k
      (specGroupFrame bodies vs :: ls) vs sa m hls' hno.2 hmem hpl hne
    refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, hsf, href]

/-- Forward simulation: any non-`.outOfFuel` backedge-fuelled run on a plain `noStackAlloc`
module yields a matching step-fuelled `specInterpFlat` run at some finite step fuel `sf`. -/
private theorem interpBackedge_to_specInterpFlat (fm : FlatModule)
    (hnoM : FlatModuleNoStackAlloc fm) (base : ArenaMem) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (sa : SpecArena) (m : Mem 64),
      FramesNoStackAlloc ls → tf.noStackAlloc = true →
      MemInv base sa.toArenaMem m → sa.IsPlain →
      interpBackedge fm.fns.toList fuel none ls vs tf sa ≠ .outOfFuel →
      ∃ sf, specInterpFlat fm sf ls vs tf m ≠ .outOfFuel ∧
        (interpBackedge fm.fns.toList fuel none ls vs tf sa).Refines base
          (specInterpFlat fm sf ls vs tf m)
  | 0, _, ls, vs, tf, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [interpBackedge] at hne ⊢
    exact evalStraight_to_specInterpFlat fm base
      (fun _ _ _ _ _ _ _ _ _ h => False.elim (h rfl))
      (fun _ _ _ _ _ _ _ _ h => False.elim (h rfl)) tf ls vs sa m hls hno hmem hpl hne
  | fuel + 1, _, ls, vs, tf, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [interpBackedge] at hne ⊢
    refine evalStraight_to_specInterpFlat fm base
      (fun ls' vs' b' sa' m' hls' hno' hm' hpl' h =>
        interpBackedge_to_specInterpFlat fm hnoM base fuel ls' vs' b' sa' m' hls' hno' hm' hpl' h)
      (fun f as bs vargs sa' m' hm' hpl' h => ?_) tf ls vs sa m hls hno hmem hpl hne
    rw [lookupFnList_eq_lookupFnLinear] at h ⊢
    cases hl : lookupFnLinear fm f as bs with
    | none => rfl
    | some calleeTf =>
      rw [hl] at h
      exact interpBackedge_to_specInterpFlat fm hnoM base fuel [] (pushTup vargs []) calleeTf
        sa' m' (fun _ hx => nomatch hx) (lookupFnLinear_noStackAlloc hnoM hl) hm' hpl' h

/-- Backward simulation: any non-`.outOfFuel` step-fuelled `specInterpFlat` run at `stepFuel`
is simulated identically by `interpBackedge` at the EXACT SAME `stepFuel` (unconditional!). -/
private theorem specInterpFlat_to_interpBackedge (fm : FlatModule) (base : ArenaMem) :
    ∀ (stepFuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (sa : SpecArena) (m : Mem 64),
      MemInv base sa.toArenaMem m → sa.IsPlain →
      specInterpFlat fm stepFuel ls vs tf m ≠ .outOfFuel →
      (interpBackedge fm.fns.toList stepFuel none ls vs tf sa).Refines base
        (specInterpFlat fm stepFuel ls vs tf m)
  | 0, _, _, _, _, _, _, _, _, hne => False.elim (hne rfl)
  | stepFuel + 1, _, ls, vs, tf, sa, m, hmem, hpl, hne => by
    have hstep_mono : ∀ {rs' : List Ty} (ls' : List (GroupFrame rs'))
        (vs' : List ((t : Ty) × Val t)) (tf' : TFlat rs') (sa' : SpecArena) (m' : Mem 64),
        MemInv base sa'.toArenaMem m' → sa'.IsPlain →
        specInterpFlat fm stepFuel ls' vs' tf' m' ≠ .outOfFuel →
        (interpBackedge fm.fns.toList (stepFuel + 1) none ls' vs' tf' sa').Refines base
          (specInterpFlat fm stepFuel ls' vs' tf' m') := by
      intro rs' ls' vs' tf' sa' m' hm' hpl' hne'
      have ih := specInterpFlat_to_interpBackedge fm base stepFuel ls' vs' tf' sa' m' hm' hpl' hne'
      have hne_be : interpBackedge fm.fns.toList stepFuel none ls' vs' tf' sa' ≠ .outOfFuel := by
        intro hof; rw [hof] at ih
        cases hs : specInterpFlat fm stepFuel ls' vs' tf' m' with
        | outOfFuel => exact hne' hs
        | ok _ _ | ub | exit _ _ _ => rw [hs] at ih; exact ih
      rw [interpBackedge_mono fm.fns.toList (Nat.le_succ stepFuel) none ls' vs' tf' sa' hne_be]
      exact ih
    have hcall_case : ∀ {as bs rs' : List Ty} (f : Sym) (vargs : Tup Val as) (k : TFlat rs')
        (ls' : List (GroupFrame rs')) (vs' : List ((t : Ty) × Val t)),
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm stepFuel [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm stepFuel ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) ≠ .outOfFuel →
        (match match lookupFnList fm.fns.toList f as bs with
          | some calleeTf =>
            interpBackedge fm.fns.toList stepFuel none [] (pushTup vargs []) calleeTf sa
          | none => .ub with
         | .ok rets a' =>
           evalStraight
             (fun d' l' v' b' a'' => interpBackedge fm.fns.toList stepFuel d' l' v' b' a'')
             (fun f' a b va a'' => match lookupFnList fm.fns.toList f' a b with
               | some ct => interpBackedge fm.fns.toList stepFuel none [] (pushTup va []) ct a''
               | none => .ub)
             none ls' (pushTup rets vs') a' k
         | .done _ _ _ => .ub | .outOfFuel => .outOfFuel | .ub => .ub
         | .exit sym eargs a' => .exit sym eargs a').Refines base
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm stepFuel [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm stepFuel ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) := by
      intro as bs rs' f vargs k ls' vs' hcne
      rw [lookupFnList_eq_lookupFnLinear]
      cases hl : lookupFnLinear fm f as bs with
      | none => trivial
      | some calleeTf =>
        rw [hl] at hcne; dsimp only at hcne ⊢
        cases hsc : specInterpFlat fm stepFuel [] (pushTup vargs []) calleeTf m with
        | outOfFuel => rw [hsc] at hcne; exact False.elim (hcne rfl)
        | ub =>
          have ihc := specInterpFlat_to_interpBackedge fm base stepFuel [] (pushTup vargs [])
            calleeTf sa m hmem hpl (by rw [hsc]; intro h; cases h)
          rw [hsc] at ihc
          cases hbc : interpBackedge fm.fns.toList stepFuel none [] (pushTup vargs []) calleeTf sa
            <;> rw [hbc] at ihc <;> first | trivial | exact False.elim ihc
        | exit _ _ _ =>
          have ihc := specInterpFlat_to_interpBackedge fm base stepFuel [] (pushTup vargs [])
            calleeTf sa m hmem hpl (by rw [hsc]; intro h; cases h)
          rw [hsc] at ihc
          cases hbc : interpBackedge fm.fns.toList stepFuel none [] (pushTup vargs []) calleeTf sa
            <;> rw [hbc] at ihc <;> first | exact ihc | exact False.elim ihc
        | ok rets m' =>
          rw [hsc] at hcne
          have ihc := specInterpFlat_to_interpBackedge fm base stepFuel [] (pushTup vargs [])
            calleeTf sa m hmem hpl (by rw [hsc]; intro h; cases h)
          rw [hsc] at ihc
          cases hbc : interpBackedge fm.fns.toList stepFuel none [] (pushTup vargs []) calleeTf sa
          with
          | ok rets' sa' =>
            rw [hbc] at ihc; rcases ihc with ⟨rfl, hmem', hpl'⟩
            exact hstep_mono ls' (pushTup rets' vs') k sa' m' hmem' hpl' hcne
          | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hbc] at ihc; exact False.elim ihc
    cases tf with
    | let_ op k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases h : specEvalOp vs op with
      | none => trivial
      | some r => rw [h] at hne; exact hstep_mono ls (pushTup r vs) k sa m hmem hpl hne
    | roAddr sym _ =>
      have hro : sa.lookupRoAddr sym = none := by unfold SpecArena.lookupRoAddr; rw [hpl.1]; rfl
      simp [interpBackedge, evalStraight, hro, specInterpFlat, BackedgeResult.Refines]
    | fnAddr _ _ | callInd _ _ _ _ =>
      simp [interpBackedge, evalStraight, specInterpFlat, BackedgeResult.Refines]
    | load t a k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases ha : specEvalArg vs a with
      | none => trivial
      | some av =>
        rw [ha] at hne; dsimp only at hne ⊢
        rw [specArena_loadVal_eq_arenaMem hpl hmem.1.1 hmem.1.2.1, arenaLoad_eq hmem.1]
        cases hl : loadVal m t av with
        | none => trivial
        | some v => rw [hl] at hne; exact hstep_mono ls (⟨t, v⟩ :: vs) k sa m hmem hpl hne
    | @store t v a k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases hv : specEvalArg vs v with
      | none => trivial
      | some vv =>
        cases ha : specEvalArg vs a with
        | none => trivial
        | some av =>
          rw [hv, ha] at hne; dsimp only at hne ⊢
          have hst_am := arenaStore_eq hmem.1 t av vv
          obtain ⟨hst_sa, hpl_pres⟩ :=
            specArena_storeMem_eq_arenaMem hpl hmem.1.1 hmem.1.2.1 t av vv
          cases hs : sa.storeMem t av vv with
          | none =>
            have ham_none : sa.toArenaMem.storeMem t av vv = none := by rw [← hst_sa, hs]; rfl
            have hnotok : ¬ storeOk m t av := by rw [← hst_am.1, ham_none]; simp
            cases hli : m.loadInt av t.bytes with
            | none => trivial
            | some i => exact absurd ⟨i, hli⟩ hnotok
          | some sa' =>
            have ham_some : sa.toArenaMem.storeMem t av vv = some sa'.toArenaMem := by
              rw [← hst_sa, hs]; rfl
            obtain ⟨i, hli⟩ := hst_am.1.mp (by rw [ham_some]; rfl)
            obtain ⟨href', hsb'⟩ := hst_am.2 sa'.toArenaMem ham_some
            rw [hli] at hne ⊢
            exact hstep_mono ls vs k sa' (storeMem m t av vv)
              ⟨href', ArenaSameBases.trans hmem.2 hsb'⟩ (hpl_pres sa' hs) hne
    | @call f as bs args k _ =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases ha : specEvalArgs vs args with
      | none => trivial
      | some vargs => rw [ha] at hne; exact hcall_case f vargs k ls vs hne
    | @callTable tbl as bs idx args k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases hi : specEvalArg vs idx with
      | none => trivial
      | some vidx =>
        cases ha : specEvalArgs vs args with
        | none => trivial
        | some vargs =>
          rw [hi, ha] at hne; dsimp only at hne ⊢; rw [listGet?_eq_getElem?_local]
          cases htgt : tbl.targets[vidx.toNat]? with
          | none => trivial
          | some f => rw [htgt] at hne; exact hcall_case f vargs k ls vs hne
    | stackalloc _ _ _ _ _ => dsimp only [specInterpFlat] at hne; exact False.elim (hne rfl)
    | jnz c t e =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases hc : specEvalArg vs c with
      | none => trivial
      | some b => rw [hc] at hne; cases b <;> exact hstep_mono ls vs _ sa m hmem hpl hne
    | @jump ts j args =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases ha : specEvalArgs vs args with
      | none => trivial
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : specLookupLabel ls j with
        | none => trivial
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at hne; dsimp only at hne ⊢
          cases hdec : listTyDecEq ts' ts with
          | isFalse _ => trivial
          | isTrue hts =>
            rw [hdec] at hne; dsimp only at hne ⊢
            exact specInterpFlat_to_interpBackedge fm base stepFuel ls_tgt
              (pushTup (hts ▸ vargs) vs_tgt) b sa m hmem hpl hne
    | ret vs' =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat]
      cases ha : specEvalArgs vs vs' with
      | none => trivial
      | some _ => exact ⟨rfl, hmem, hpl⟩
    | exit _ args =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat]
      cases ha : specEvalArgs vs args with
      | none => trivial
      | some _ => exact ⟨rfl, rfl, rfl, hmem, hpl⟩
    | hlt => trivial
    | group bodies k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      exact hstep_mono (specGroupFrame bodies vs :: ls) vs k sa m hmem hpl hne

private theorem sizedInputs_toList_eq (ins : Array SizedBytes) :
    (ins.toList.map SizedBytes.toList).toArray = sizedInputs ins := by
  apply Array.ext'; simp [sizedInputs]

private theorem arenaReadsOuts_of_sameBases_local {arena0 arena' : ArenaMem} {m' : Mem 64}
    {numInputs : Nat} {outsSpec : Array (Nat × Nat)} {outs : NativeOutputs}
    (hsb : ArenaSameBases arena0 arena')
    (hreads : ArenaReadsOuts m' (arena'.scrBufs numInputs) outsSpec outs) :
    ArenaReadsOuts m' (arena0.scrBufs numInputs) outsSpec outs := by
  refine ⟨hreads.1, fun k hk => ?_⟩
  have hget := hreads.2 k hk; let j := outsSpec[k].1; obtain ⟨hsz, hsame⟩ := hsb
  by_cases hj : numInputs + j < arena0.regions.size
  · have hlen0 : j < (arena0.scrBufs numInputs).length := by
      simp [ArenaMem.scrBufs, arenaMemRegionList]; omega
    have hlen' : j < (arena'.scrBufs numInputs).length := by
      simp [ArenaMem.scrBufs, arenaMemRegionList]; omega
    have hfst : ((arena'.scrBufs numInputs).getD j (0#64, [])).1 =
        ((arena0.scrBufs numInputs).getD j (0#64, [])).1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen', Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen0, Option.getD_some]
      simp only [ArenaMem.scrBufs, arenaMemRegionList, List.getElem_map, List.getElem_drop,
        Array.getElem_toList]; rw [(hsame (numInputs + j) hj).1]
    rwa [hfst] at hget
  · have hnone0 : (arena0.scrBufs numInputs)[j]? = none :=
      List.getElem?_eq_none (by simp [ArenaMem.scrBufs, arenaMemRegionList]; omega)
    have hnone' : (arena'.scrBufs numInputs)[j]? = none :=
      List.getElem?_eq_none (by simp [ArenaMem.scrBufs, arenaMemRegionList]; omega)
    have hfst : ((arena'.scrBufs numInputs).getD j (0#64, [])).1 =
        ((arena0.scrBufs numInputs).getD j (0#64, [])).1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hnone', hnone0]
    rwa [hfst] at hget

private theorem arenaHasSizes_of_sameBases_local {arena0 arena' : ArenaMem}
    {inputs : Array ByteArray} {scratch : ScratchSpec}
    (hs0 : ArenaHasSizes arena0 inputs scratch) (hsb : ArenaSameBases arena0 arena') :
    ArenaHasSizes arena' inputs scratch := by
  obtain ⟨hsz, hsame⟩ := hsb
  refine ⟨hsz.trans hs0.size_eq,
    fun i hi => by
      have hi0 := hs0.size_eq ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
      rw [(hsame i hi0).2, hs0.in_size i hi],
    fun j hj => by
      have hj0 := hs0.size_eq ▸ Nat.add_lt_add_left hj _
      rw [(hsame (inputs.size + j) hj0).2, hs0.scr_size j hj]⟩

private theorem outsWellFormed_of_wf_local {abi : NativeAbi} {n : Nat}
    (h : abi.wellFormed n = true) : abi.outsWellFormed = true := by
  unfold NativeAbi.wellFormed at h; simp only [Bool.and_eq_true] at h; exact h.2.2

private theorem arenaFitsWithRodata_nil (ins : NativeInputs) (scratch : ScratchSpec) :
    arenaFitsWithRodata ins scratch [] = arenaFitsList ins scratch := rfl

private theorem plainArenaInitSetup (ins : Array SizedBytes) (scratch : ScratchSpec)
    (hfit : arenaFitsList (sizedInputs ins) scratch = true) (args : List NativeArg) :
    let sa0 := SpecArena.init (ins.toList.map SizedBytes.toList) scratch.toList []
    let am0 := ArenaMem.init (inputsToByteArrays (sizedInputs ins)) scratch
    sa0.IsPlain ∧ sa0.toArenaMem = am0 ∧ ArenaRefines sa0.toArenaMem am0.toMem ∧
    ArenaHasSizes am0 (inputsToByteArrays (sizedInputs ins)) scratch ∧
    (ins.toList.map SizedBytes.toList).length = (sizedInputs ins).size ∧
    sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length args =
      nativeArgs (am0.inBufs (sizedInputs ins).size) (am0.scrBufs (sizedInputs ins).size) args := by
  intro sa0 am0
  have hfit' : arenaFits (inputsToByteArrays (sizedInputs ins)) scratch = true := by
    rw [arenaFits_inputsToByteArrays]; exact hfit
  have htoam : sa0.toArenaMem = am0 := by
    rw [show sa0 = SpecArena.init (sizedInputs ins).toList scratch.toList [] by
      simp [sa0, sizedInputs]]
    exact specArenaInit_toArenaMem (sizedInputs ins) scratch
  have hs0 := arenaInit_hasSizes (inputsToByteArrays (sizedInputs ins)) scratch
  have hlen : (ins.toList.map SizedBytes.toList).length = (sizedInputs ins).size := by
    simp [sizedInputs]
  refine ⟨⟨rfl, rfl⟩, htoam, htoam.symm ▸ arenaInit_refines _ _ hfit', hs0, hlen, ?_⟩
  rw [specArena_evalNativeArgs_eq, hlen, htoam]
  have heq := evalNativeArgsArena_eq am0 (inputsToByteArrays (sizedInputs ins)).size
    (by rw [hs0.size_eq]; exact Nat.le_add_right _ _) args
  rwa [inputsToByteArrays_size] at heq

/-- Call-level forward simulation on `noStackAlloc` plain modules. -/
private theorem interpFlatCall_exists_of_interpBackedgeCall {fm : FlatModule}
    (hnoM : FlatModuleNoStackAlloc fm) {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    {fuel : Nat} {obs : NativeObs}
    (h : interpBackedgeCall ⟨fm.fns.toList, []⟩ fn abi ins fuel = .ok obs) :
    ∃ stepFuel, interpFlatCall fm fn abi (sizedInputs ins) stepFuel = .ok obs := by
  unfold interpBackedgeCall at h; dsimp only at h
  rw [sizedInputs_toList_eq, arenaFitsWithRodata_nil] at h
  by_cases hguard : (abi.wellFormed (sizedInputs ins).size &&
      arenaFitsList (sizedInputs ins) abi.scratch) = true
  · have hguard' : abi.wellFormed (sizedInputs ins).size = true ∧
        arenaFitsList (sizedInputs ins) abi.scratch = true := by
      simpa only [Bool.and_eq_true] using hguard
    rw [ite_true_of hguard, lookupFnList_eq_lookupFnLinear] at h
    cases hlook : lookupFnLinear fm fn (nativeSig abi.args.toList) [i64] with
    | none => rw [hlook] at h; cases h
    | some body =>
      rw [hlook] at h; dsimp only at h
      let sa0 := SpecArena.init (ins.toList.map SizedBytes.toList) abi.scratch.toList []
      obtain ⟨hpl0, htoam, href0, _, hlen_eq, hargs⟩ :=
        plainArenaInitSetup ins abi.scratch hguard'.2 abi.args.toList
      cases hrun : interpBackedge fm.fns.toList fuel none []
          (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length abi.args.toList)
            [])
          body sa0 with
      | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hrun] at h; cases h
      | ok rets sa' =>
        rw [hrun] at h; dsimp only at h
        cases hro : sa'.readOuts (ins.toList.map SizedBytes.toList).length abi.outs with
        | none => rw [hro] at h; cases h
        | some outs =>
          rw [hro] at h; cases h
          obtain ⟨sf, _, href⟩ := interpBackedge_to_specInterpFlat fm hnoM sa0.toArenaMem fuel []
            (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length abi.args.toList)
              [])
            body sa0 (ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).toMem
            (fun _ hx => nomatch hx) (lookupFnLinear_noStackAlloc hnoM hlook)
            ⟨href0, ArenaSameBases.refl _⟩ hpl0 (by rw [hrun]; intro h'; cases h')
          rw [hrun] at href
          cases hsp : specInterpFlat fm sf []
              (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length
                abi.args.toList) [])
              body (ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).toMem with
          | outOfFuel | ub | exit _ _ _ => rw [hsp] at href; exact False.elim href
          | ok rets_s m' =>
            rw [hsp] at href; rcases href with ⟨rfl, ⟨href', hsb'⟩, _⟩
            rw [specArena_readOuts_eq, hlen_eq] at hro
            have hreads0 := arenaReadsOuts_of_sameBases_local (htoam ▸ hsb')
              (arenaReadOuts_eq href' (sizedInputs ins).size abi.outs hro)
            refine ⟨sf, ?_⟩
            unfold interpFlatCall; rw [ite_true_of hguard, hlook]; dsimp only
            rw [← hargs, hsp]; dsimp only; rw [readOutsMem_of_arenaReadsOuts hreads0]
  · rw [ite_false_of hguard] at h; cases h

/-- Call-level backward simulation: `interpFlatCall = .ok obs` at `fuel` implies
`interpBackedgeCall = .ok obs` at the EXACT SAME `fuel` (unconditional!). -/
private theorem interpBackedgeCall_of_interpFlatCall {fm : FlatModule} {fn : Sym}
    {abi : NativeAbi} {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (h : interpFlatCall fm fn abi (sizedInputs ins) fuel = .ok obs) :
    interpBackedgeCall ⟨fm.fns.toList, []⟩ fn abi ins fuel = .ok obs := by
  unfold interpFlatCall at h; unfold interpBackedgeCall; dsimp only at h ⊢
  rw [sizedInputs_toList_eq, arenaFitsWithRodata_nil]
  by_cases hguard : (abi.wellFormed (sizedInputs ins).size &&
      arenaFitsList (sizedInputs ins) abi.scratch) = true
  · rw [ite_true_of hguard] at h
    rw [ite_true_of hguard, lookupFnList_eq_lookupFnLinear]
    cases hlook : lookupFnLinear fm fn (nativeSig abi.args.toList) [i64] with
    | none => rw [hlook] at h; cases h
    | some body =>
      rw [hlook] at h; dsimp only at h ⊢
      have hguard' : abi.wellFormed (sizedInputs ins).size = true ∧
          arenaFitsList (sizedInputs ins) abi.scratch = true := by
        simpa only [Bool.and_eq_true] using hguard
      let sa0 := SpecArena.init (ins.toList.map SizedBytes.toList) abi.scratch.toList []
      obtain ⟨hpl0, htoam, href0, hs0, hlen_eq, hargs⟩ :=
        plainArenaInitSetup ins abi.scratch hguard'.2 abi.args.toList
      cases hsp : specInterpFlat fm fuel []
          (pushTup (nativeArgs
            ((ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).inBufs
              (sizedInputs ins).size)
            ((ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).scrBufs
              (sizedInputs ins).size)
            abi.args.toList) [])
          body (ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).toMem with
      | outOfFuel | ub | exit _ _ _ => rw [hsp] at h; cases h
      | ok rets m' =>
        rw [hsp] at h; dsimp only at h
        cases hro : readOutsMem m'
            ((ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).scrBufs
              (sizedInputs ins).size) abi.outs with
        | none => rw [hro] at h; cases h
        | some outs =>
          rw [hro] at h; cases h; rw [← hargs] at hsp
          have hsim := specInterpFlat_to_interpBackedge fm sa0.toArenaMem fuel []
            (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length abi.args.toList)
              [])
            body sa0 (ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).toMem
            ⟨href0, ArenaSameBases.refl _⟩ hpl0 (by rw [hsp]; intro h'; cases h')
          rw [hsp] at hsim
          cases hbe : interpBackedge fm.fns.toList fuel none []
              (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length
                abi.args.toList) [])
              body sa0 with
          | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hbe] at hsim; exact False.elim hsim
          | ok rets' sa' =>
            rw [hbe] at hsim; rcases hsim with ⟨rfl, ⟨href', hsb'⟩, _⟩; dsimp only
            rw [specArena_readOuts_eq, hlen_eq]
            rcases arenaReadOuts_some_of_wf sa'.toArenaMem (inputsToByteArrays (sizedInputs ins))
              abi (arenaHasSizes_of_sameBases_local hs0 (htoam ▸ hsb'))
              (outsWellFormed_of_wf_local hguard'.1) with ⟨outs', houts'⟩
            rw [inputsToByteArrays_size] at houts'; rw [houts']
            have hreads0 := arenaReadsOuts_of_sameBases_local (htoam ▸ hsb')
              (arenaReadOuts_eq href' (sizedInputs ins).size abi.outs houts')
            rw [ArenaReadsOuts.unique hreads0 (readOutsMem_spec hro)]
  · rw [ite_false_of hguard] at h; cases h

/-- Forward equivalence on a decoded `noStackAlloc` `FlatModule`: `interpFlatBytesBackedge = .ok`
implies `∃ stepFuel, interpFlatNatResult prog.n ... stepFuel = .ok obs`. -/
private theorem interpFlatNatResult_exists_of_interpFlatBytesBackedge
    {prog : SizedBytes} {fm : FlatModule} (hval : prog.Valid)
    (hdec : decodeFlatModule prog.n = some fm) (hnoM : FlatModuleNoStackAlloc fm)
    {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (h : interpFlatBytesBackedge prog fn abi ins fuel = .ok obs) :
    ∃ stepFuel, interpFlatNatResult prog.n fn abi (sizedInputs ins) stepFuel = .ok obs := by
  unfold interpFlatBytesBackedge at h; rw [decodeFlatBytes_of_decodeFlatModule hval hdec] at h
  obtain ⟨sf, hsf⟩ := interpFlatCall_exists_of_interpBackedgeCall hnoM h
  refine ⟨sf, ?_⟩
  unfold interpFlatNatResult; rw [hdec]; dsimp only; rw [interpFlatCallBA_eq_interpFlatCall, hsf]

/-- Backward equivalence (unconditional!): `interpFlatNatResult prog.n ... fuel = .ok obs` implies
`interpFlatBytesBackedge prog ... fuel = .ok obs` at the EXACT SAME `fuel`. -/
private theorem interpFlatBytesBackedge_of_interpFlatNatResult
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    {fuel : Nat} {obs : NativeObs} (hval : prog.Valid)
    (h : interpFlatNatResult prog.n fn abi (sizedInputs ins) fuel = .ok obs) :
    interpFlatBytesBackedge prog fn abi ins fuel = .ok obs := by
  unfold interpFlatNatResult at h; unfold interpFlatBytesBackedge
  cases hdec : decodeFlatModule prog.n with
  | none => rw [hdec] at h; cases h
  | some fm =>
    rw [hdec] at h; dsimp only at h
    rw [decodeFlatBytes_of_decodeFlatModule hval hdec]
    rw [interpFlatCallBA_eq_interpFlatCall] at h; exact interpBackedgeCall_of_interpFlatCall h

/-- Exact bidirectional equivalence between backedge/call-fuelled `interpFlatBytesBackedge` and
step-fuelled `Native.InterpCodec.interpFlatNatResult`. -/
public theorem interpFlatBytesBackedge_iff_interpFlatNatResult
    {prog : SizedBytes} {fm : FlatModule} (hval : prog.Valid)
    (hdec : decodeFlatModule prog.n = some fm) (hnoM : FlatModuleNoStackAlloc fm)
    (fn : Sym) (abi : NativeAbi) (ins : Array SizedBytes) (obs : NativeObs) :
    (∃ fuel, interpFlatBytesBackedge prog fn abi ins fuel = .ok obs) ↔
      (∃ stepFuel, interpFlatNatResult prog.n fn abi (sizedInputs ins) stepFuel = .ok obs) :=
  ⟨fun ⟨_, h⟩ => interpFlatNatResult_exists_of_interpFlatBytesBackedge hval hdec hnoM h,
   fun ⟨f, h⟩ => ⟨f, interpFlatBytesBackedge_of_interpFlatNatResult hval h⟩⟩

/-! ## 4. Zero-Reproof Bridge to `InterpRealization`, `QbeCallSpec`, & `wp_terminates` -/

/-- **Zero-Reproof Mode V Soundness (`returns_of_runVerifiedFlatNat`):**
Any `.ok obs` evaluation of `runVerifiedFlatNat` on an `InterpRealization` lifts directly to
`P.Returns (sizedInputs ins) obs` with ZERO re-proofs for all existing `QbeUnit` checkers! -/
public theorem returns_of_runVerifiedFlatNat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog : SizedBytes} (hval : prog.Valid)
    (hnat : prog.n = ir.flatNat) {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true) (hSafe : FlatCallSafe prog P.fn P.abi ins)
    (hrun : runVerifiedFlatNat prog P.fn P.abi ins fuel hSafe = .ok obs) :
    P.Returns (sizedInputs ins) obs := by
  obtain ⟨fm, hdec, href⟩ := ir.refines
  obtain ⟨sf, hsf⟩ := interpFlatNatResult_exists_of_interpFlatBytesBackedge hval (hnat ▸ hdec)
    (flatModuleNoStackAlloc_of_refines href) hrun
  rw [hnat] at hsf; exact ir.returns hdom hsf

/-- Direct postcondition extraction from `runVerifiedFlatNat` via `InterpRealization`. -/
public theorem post_of_runVerifiedFlatNat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog : SizedBytes} (hval : prog.Valid)
    (hnat : prog.n = ir.flatNat) {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true) (hSafe : FlatCallSafe prog P.fn P.abi ins)
    (hrun : runVerifiedFlatNat prog P.fn P.abi ins fuel hSafe = .ok obs) :
    P.post (sizedInputs ins) obs :=
  NativeProc.post_of_returns (returns_of_runVerifiedFlatNat ir hval hnat hdom hSafe hrun)

/-- Zero-reproof Mode S soundness: any `.ok obs` from `runSafeFlatNat` lifts to `P.Returns`. -/
public theorem returns_of_runSafeFlatNat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog : SizedBytes} (hval : prog.Valid)
    (hnat : prog.n = ir.flatNat) {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true)
    (hrun : runSafeFlatNat prog P.fn P.abi ins fuel = .ok obs) :
    P.Returns (sizedInputs ins) obs :=
  returns_of_runVerifiedFlatNat ir hval hnat hdom (flatCallSafe_of_runSafeFlatNat_ok hrun)
    (runSafeFlatNat_ok_implies_backedge hrun)

/-- Zero-reproof Mode S postcondition extraction via `InterpRealization`. -/
private theorem post_of_runSafeFlatNat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog : SizedBytes} (hval : prog.Valid)
    (hnat : prog.n = ir.flatNat) {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true)
    (hrun : runSafeFlatNat prog P.fn P.abi ins fuel = .ok obs) :
    P.post (sizedInputs ins) obs :=
  NativeProc.post_of_returns (returns_of_runSafeFlatNat ir hval hnat hdom hrun)

/-- **Automatic Mode V UB-Freedom Discharge (`flatCallSafe_of_interpRealization`):**
Every verified `NativeProc` with `[ModuleNoStackAlloc P.unit.mod]` and `InterpRealization P.unit`
automatically discharges `FlatCallSafe` on every admitted input. -/
public theorem flatCallSafe_of_interpRealization {P : NativeProc}
    [ModuleNoStackAlloc P.unit.mod] (ir : InterpRealization P.unit)
    {prog : SizedBytes} (hval : prog.Valid) (hnat : prog.n = ir.flatNat)
    {ins : Array SizedBytes} (hdom : P.dom (sizedInputs ins) = true)
    (hfit : arenaFitsList (sizedInputs ins) P.abi.scratch = true) :
    FlatCallSafe prog P.fn P.abi ins := by
  obtain ⟨fm, hdec, href⟩ := ir.refines
  have hfm_eq : fm = FlatModule.ofModule P.unit.mod := by
    cases fm with
    | mk fns idx eq =>
      have hfns : fns = (FlatModule.ofModule P.unit.mod).fns := Array.ext' href
      subst hfns; subst eq; rfl
  subst hfm_eq
  obtain ⟨fuel, obs, hcall, _, _⟩ := interpFlatCallBA_exists_of_dom ir.noExterns hdom hfit
  exact ⟨fuel, obs, interpFlatBytesBackedge_of_interpFlatNatResult hval
    (by unfold interpFlatNatResult; rw [hnat, hdec]; exact hcall)⟩

/-- `LQB0\x01`-framed Mode V execution agrees identically with raw `interpFlatBytesBackedge`. -/
public theorem interpLqb0BytesBackedge_eq_raw {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid) (hlist : prog.toList = lqb0Magic ++ raw.toList)
    (fn : Sym) (abi : NativeAbi) (ins : Array SizedBytes) (fuel : Nat) :
    interpLqb0BytesBackedge prog fn abi ins fuel = interpFlatBytesBackedge raw fn abi ins fuel := by
  unfold interpLqb0BytesBackedge interpFlatBytesBackedge
  rw [decodeLqb0FlatBytes_eq_raw hvalP hvalR hlist]

/-- `LQB0\x01`-framed Mode S execution agrees identically with raw `runSafeFlatNat`. -/
public theorem runSafeLqb0Nat_eq_raw {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid) (hlist : prog.toList = lqb0Magic ++ raw.toList)
    (fn : Sym) (abi : NativeAbi) (ins : Array SizedBytes) (fuel : Nat) :
    runSafeLqb0Nat prog fn abi ins fuel = runSafeFlatNat raw fn abi ins fuel := by
  unfold runSafeLqb0Nat runSafeFlatNat interpLqb0BytesSfiBackedge interpFlatBytesSfiBackedge
  rw [decodeLqb0FlatBytes_eq_raw hvalP hvalR hlist]

/-- Zero-reproof `LQB0\x01` Mode V soundness: any `.ok obs` lifts to `P.Returns`. -/
public theorem returns_of_runVerifiedLqb0Nat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true) (hSafe : Lqb0CallSafe prog P.fn P.abi ins)
    (hrun : runVerifiedLqb0Nat prog P.fn P.abi ins fuel hSafe = .ok obs) :
    P.Returns (sizedInputs ins) obs := by
  have hraw : interpFlatBytesBackedge raw P.fn P.abi ins fuel = .ok obs := by
    rwa [← interpLqb0BytesBackedge_eq_raw hvalP hvalR hlist]
  exact returns_of_runVerifiedFlatNat ir hvalR hnat hdom ⟨fuel, obs, hraw⟩ hraw

/-- Zero-reproof `LQB0\x01` Mode V postcondition extraction via `InterpRealization`. -/
public theorem post_of_runVerifiedLqb0Nat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true) (hSafe : Lqb0CallSafe prog P.fn P.abi ins)
    (hrun : runVerifiedLqb0Nat prog P.fn P.abi ins fuel hSafe = .ok obs) :
    P.post (sizedInputs ins) obs :=
  NativeProc.post_of_returns
    (returns_of_runVerifiedLqb0Nat ir hvalP hvalR hlist hnat hdom hSafe hrun)

/-- Zero-reproof `LQB0\x01` Mode S soundness: any `.ok obs` lifts to `P.Returns`. -/
public theorem returns_of_runSafeLqb0Nat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true)
    (hrun : runSafeLqb0Nat prog P.fn P.abi ins fuel = .ok obs) :
    P.Returns (sizedInputs ins) obs := by
  rw [runSafeLqb0Nat_eq_raw hvalP hvalR hlist] at hrun
  exact returns_of_runSafeFlatNat ir hvalR hnat hdom hrun

/-- Zero-reproof `LQB0\x01` Mode S postcondition extraction via `InterpRealization`. -/
public theorem post_of_runSafeLqb0Nat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true)
    (hrun : runSafeLqb0Nat prog P.fn P.abi ins fuel = .ok obs) :
    P.post (sizedInputs ins) obs :=
  NativeProc.post_of_returns (returns_of_runSafeLqb0Nat ir hvalP hvalR hlist hnat hdom hrun)

/-- Automatic `LQB0\x01` Mode V UB-freedom discharge (`Lqb0CallSafe`) from `InterpRealization`. -/
public theorem lqb0CallSafe_of_interpRealization {P : NativeProc}
    [ModuleNoStackAlloc P.unit.mod] (ir : InterpRealization P.unit)
    {prog raw : SizedBytes} (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} (hdom : P.dom (sizedInputs ins) = true)
    (hfit : arenaFitsList (sizedInputs ins) P.abi.scratch = true) :
    Lqb0CallSafe prog P.fn P.abi ins := by
  obtain ⟨k, obs, hk⟩ := flatCallSafe_of_interpRealization ir hvalR hnat hdom hfit
  exact ⟨k, obs, by rwa [interpLqb0BytesBackedge_eq_raw hvalP hvalR hlist]⟩

private theorem lookupFnLinear_ofModule_eq_lookupFn {M : Module} (hnd : M.namesNodup)
    (f : Sym) (as bs : List Ty) :
    lookupFnLinear (FlatModule.ofModule M) f as bs = (lookupFn M f as bs).map reifyFunc := by
  unfold lookupFn
  cases hfind : M.fns.find?
      (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) with
  | none =>
    rw [← lookupFnList_eq_lookupFnLinear]; simp only [FlatModule.ofModule, List.toList_toArray]
    have hnone : ∀ (fns : List Fn),
        (fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs)) = none →
        lookupFnList (fns.map FlatFn.ofFn) f as bs = none := by
      intro fns hf
      induction fns with
      | nil => rfl
      | cons fn rest ih =>
        dsimp only [List.map, lookupFnList, FlatFn.ofFn]; rw [List.find?_cons] at hf
        by_cases hnm : (fn.name == f) = true
        · rw [ite_true_of hnm]
          by_cases hsig : (Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = true
          · rw [show (fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = true by
              simp [hnm, hsig]] at hf; cases hf
          · rw [ite_false_of hsig]
        · rw [ite_false_of hnm]
          rw [show (fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = false by
            simp [Bool.eq_false_iff.mpr hnm]] at hf; exact ih hf
    exact hnone M.fns hfind
  | some fn =>
    have hpred := List.find?_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨⟨hnm, has_b⟩, hrs_b⟩
    have has := Ty.listBeq_iff_eq.mp has_b; have hrs := Ty.listBeq_iff_eq.mp hrs_b
    subst hnm has hrs
    rw [lookupFnLinear_of_mem (FlatModule.ofModule_refines M) hnd (List.mem_of_find?_eq_some hfind)]
    dsimp only
    cases listTyDecEq fn.as fn.as with
    | isFalse hne => exact absurd rfl hne
    | isTrue _ =>
      cases listTyDecEq fn.rs fn.rs with | isFalse hne => exact absurd rfl hne | isTrue _ => rfl

private theorem specPushTBlocks_eq_pushTBlocks {rs : List Ty} :
    ∀ {sig : List (List Ty)} (b : TBlocks rs sig) (acc : List ((_ts : List Ty) × TFlat rs)),
      specPushTBlocks b acc = pushTBlocks b acc
  | [], .nil, _ => rfl
  | _ :: _, .cons _ bs, _ => specPushTBlocks_eq_pushTBlocks bs _

private theorem specInterpFlat_eq_interpFlat {M : Module} (hnd : M.namesNodup) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (m : Mem 64),
      specInterpFlat (FlatModule.ofModule M) fuel ls vs tf m = interpFlat M fuel ls vs tf m
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, rs, ls, vs, tf, m => by
    have hevalArg : ∀ {t} (a : Arg K t), specEvalArg vs a = evalArg vs a := fun _ => rfl
    have hevalArgs : ∀ {ts} (args : Tup (Arg K) ts), specEvalArgs vs args = evalArgs vs args := by
      intro ts args
      induction ts with
      | nil => cases args; rfl
      | cons _ _ ih => rcases args with ⟨a, as⟩; simp [specEvalArgs, evalArgs, hevalArg, ih]
    have hevalOp : ∀ {rs'} (op : Op K rs'), specEvalOp vs op = evalOp vs op := by
      intro rs' op; unfold specEvalOp evalOp; rw [hevalArgs]
    have hlookLbl : ∀ (j : Nat), specLookupLabel ls j = lookupLabel ls j := by
      intro j
      induction ls generalizing j with
      | nil => rfl
      | cons fr rest ih =>
        dsimp only [specLookupLabel, lookupLabel]
        by_cases hj : j < fr.entries.length
        · rw [ite_true_of hj, ite_true_of hj]; rfl
        · rw [ite_false_of hj, ite_false_of hj, ih]
    cases tf with
    | let_ op k =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalOp]
      cases evalOp vs op with
      | none => rfl | some r => exact specInterpFlat_eq_interpFlat hnd fuel ls (pushTup r vs) k m
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt => rfl
    | load t a k =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArg]
      cases evalArg vs a with
      | none => rfl
      | some av =>
        dsimp only; cases loadVal m t av with
        | none => rfl | some v => exact specInterpFlat_eq_interpFlat hnd fuel ls (⟨t, v⟩ :: vs) k m
    | @store t v a k =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArg, hevalArg]
      cases evalArg vs v with
      | none => rfl
      | some vv =>
        cases evalArg vs a with
        | none => rfl
        | some av =>
          dsimp only; cases m.loadInt av t.bytes with
          | none => rfl
          | some _ => exact specInterpFlat_eq_interpFlat hnd fuel ls vs k (storeMem m t av vv)
    | @call f as bs args k _ =>
      dsimp only [specInterpFlat, interpFlat]
      rw [hevalArgs, lookupFnLinear_ofModule_eq_lookupFn hnd]
      cases evalArgs vs args with
      | none => rfl
      | some vargs =>
        dsimp only; cases lookupFn M f as bs with
        | none => rfl
        | some callee =>
          dsimp only [Option.map]
          rw [specInterpFlat_eq_interpFlat hnd fuel [] (pushTup vargs []) (reifyFunc callee) m]
          cases interpFlat M fuel [] (pushTup vargs []) (reifyFunc callee) m with
          | ok rets m' => exact specInterpFlat_eq_interpFlat hnd fuel ls (pushTup rets vs) k m'
          | outOfFuel | ub | exit _ _ _ => rfl
    | @callTable tbl as bs idx args k =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArg, hevalArgs]
      cases evalArg vs idx with
      | none => rfl
      | some vidx =>
        cases evalArgs vs args with
        | none => rfl
        | some vargs =>
          dsimp only; cases tbl.targets[vidx.toNat]? with
          | none => rfl
          | some f =>
            dsimp only; rw [lookupFnLinear_ofModule_eq_lookupFn hnd]
            cases lookupFn M f as bs with
            | none => rfl
            | some callee =>
              dsimp only [Option.map]
              rw [specInterpFlat_eq_interpFlat hnd fuel [] (pushTup vargs []) (reifyFunc callee) m]
              cases interpFlat M fuel [] (pushTup vargs []) (reifyFunc callee) m with
              | ok rets m' => exact specInterpFlat_eq_interpFlat hnd fuel ls (pushTup rets vs) k m'
              | outOfFuel | ub | exit _ _ _ => rfl
    | jnz c t e =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArg]
      cases evalArg vs c with
      | none => rfl | some b => cases b <;> exact specInterpFlat_eq_interpFlat hnd fuel ls vs _ m
    | @jump ts j args =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArgs, hlookLbl]
      cases evalArgs vs args with
      | none => rfl
      | some vargs =>
        dsimp only; cases lookupLabel ls j with
        | none => rfl
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩; dsimp only
          cases listTyDecEq ts' ts with
          | isFalse _ => rfl
          | isTrue hts =>
            exact specInterpFlat_eq_interpFlat hnd fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b m
    | ret vs' | exit _ vs' => dsimp only [specInterpFlat, interpFlat]; rw [hevalArgs]; rfl
    | group bodies k =>
      dsimp only [specInterpFlat, interpFlat]
      rw [show specGroupFrame bodies vs = GroupFrame.ofTBlocks bodies vs from by
        unfold specGroupFrame GroupFrame.ofTBlocks; rw [specPushTBlocks_eq_pushTBlocks]]
      exact specInterpFlat_eq_interpFlat hnd fuel (GroupFrame.ofTBlocks bodies vs :: ls) vs k m

/-- **Direct `FlatInterpDet.wp_terminates` Discharge of Mode V UB-Freedom (`FlatCallSafe`):**
Any `ModuleOk` entry function satisfying `Func.wp` on the initial page-strided arena terminates
cleanly by `FlatInterpDet.wp_terminates` (`interpFn_terminates_of_wp`), discharging `FlatCallSafe`
directly! -/
public theorem flatCallSafe_of_wp_terminates {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {prog : SizedBytes} (hval : prog.Valid)
    (hdec : decodeFlatModule prog.n = some (FlatModule.ofModule M))
    {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    (hwf_abi : abi.wellFormed (sizedInputs ins).size = true)
    (hfit : arenaFitsList (sizedInputs ins) abi.scratch = true)
    {body : Func (nativeSig abi.args.toList) [i64]}
    (hmem : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ M.fns)
    (hwp : let arena0 := ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch
      Func.wp (Env.ofModule M Γ) body
        (nativeArgs (arena0.inBufs (sizedInputs ins).size)
          (arena0.scrBufs (sizedInputs ins).size) abi.args.toList)
        arena0.toMem
        (fun _ m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' (arena0.scrBufs (sizedInputs ins).size) abi.outs outs)
        (fun _ _ _ _ => False)) :
    FlatCallSafe prog fn abi ins := by
  let arena0 := ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch
  obtain ⟨fuel, rets, m', hfn_ok, ⟨outs, hreads⟩⟩ :=
    interpFn_terminates_of_wp hM hext (fn := ⟨fn, nativeSig abi.args.toList, [i64], body⟩)
      hmem hwp
  have hsp : specInterpFlat (FlatModule.ofModule M) fuel []
      (pushTup (nativeArgs (arena0.inBufs (sizedInputs ins).size)
        (arena0.scrBufs (sizedInputs ins).size) abi.args.toList) [])
      (reifyFunc body) arena0.toMem = .ok rets m' := by
    rw [specInterpFlat_eq_interpFlat hM.nodup]; exact hfn_ok
  have hcall : interpFlatCall (FlatModule.ofModule M) fn abi (sizedInputs ins) fuel =
      .ok ⟨rets.1, outs⟩ := by
    unfold interpFlatCall
    rw [ite_true_of (by simp [hwf_abi, hfit] :
      (abi.wellFormed (sizedInputs ins).size && arenaFitsList (sizedInputs ins) abi.scratch) =
        true)]
    rw [lookupFnLinear_of_mem (FlatModule.ofModule_refines M) hM.nodup hmem]
    dsimp only; rw [hsp]; dsimp only; rw [readOutsMem_of_arenaReadsOuts hreads]
  have hnat_run :
      interpFlatNatResult prog.n fn abi (sizedInputs ins) fuel = .ok ⟨rets.1, outs⟩ := by
    unfold interpFlatNatResult; rw [hdec]; dsimp only
    rw [interpFlatCallBA_eq_interpFlatCall, hcall]
  exact ⟨fuel, ⟨rets.1, outs⟩, interpFlatBytesBackedge_of_interpFlatNatResult hval hnat_run⟩

/-! ## 5. Operational `ByteSem` Step-Upper-Bound Bridge Contract (`JitStepUbRefines`) -/

/-- Execution status returned by an instrumented JIT-compiled native image (`LK-4..LK-6`). -/
public inductive JitStatus where
  | ok
  | trapped (kind : SfiTrapKind)
  | outOfFuel
  | err
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Decoded observation of an instrumented JIT invocation carrying its runtime `stepUb` counter
(upper-bounding backedge jumps + function calls executed by native code). -/
public structure JitObs where
  status : JitStatus
  stepUb : Nat
  obs : NativeObs
  deriving Repr, BEq, DecidableEq, Inhabited

/-- **Mode V Operational `ByteSem` Step-Upper-Bound Contract (`JitStepUbRefines`):**
A compiled `CodeImage` under `sem : NativeSem` (`Amd64.Native.byteSem` / `Arm64.Native.byteSem`)
refines `interpFlatBytesBackedge` when every domain-valid run decoding to `status = .ok` at step
upper-bound `stepUb` matches `interpFlatBytesBackedge` at fuel `stepUb`. -/
@[expose] public def JitStepUbRefines (sem : NativeSem) (img : CodeImage)
    (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (domOk : NativeDom) (abiStep : NativeAbi) (decodeObs : NativeObs → JitObs) : Prop :=
  img.Spec sem domOk fn abiStep fun ins rawObs =>
    let j := decodeObs rawObs
    j.status = .ok →
      ∀ (sins : Array SizedBytes), sizedInputs sins = ins →
        interpFlatBytesBackedge prog fn abi sins j.stepUb = .ok j.obs

/-- **Mode S Operational `ByteSem` Step-Upper-Bound Contract (`JitSfiStepUbRefines`):**
SFI counterpart certifying BOTH `.ok` outcomes AND exact `.trapped kind` outcomes against
`runSafeFlatNat` at fuel `stepUb`. -/
@[expose] public def JitSfiStepUbRefines (sem : NativeSem) (img : CodeImage)
    (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (domOk : NativeDom) (abiStep : NativeAbi) (decodeObs : NativeObs → JitObs) : Prop :=
  img.Spec sem domOk fn abiStep fun ins rawObs =>
    let j := decodeObs rawObs
    (j.status = .ok →
      ∀ (sins : Array SizedBytes), sizedInputs sins = ins →
        runSafeFlatNat prog fn abi sins j.stepUb = .ok j.obs) ∧
    (∀ kind, j.status = .trapped kind →
      ∀ (sins : Array SizedBytes), sizedInputs sins = ins →
        runSafeFlatNat prog fn abi sins j.stepUb = .trapped kind)

/-- **Layer 3 Step 3b (Mode V):** Any operational `ByteSem` return with `status = .ok` and
`stepUb ≤ fuel` implies `interpFlatBytesBackedge prog fn abi ins fuel = .ok j.obs`. -/
public theorem jit_bytesem_implies_interpSpec {sem : NativeSem} {img : CodeImage}
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    interpFlatBytesBackedge prog fn abi ins fuel = .ok (decodeObs rawObs).obs := by
  have hat := CodeImage.post_of_returns href hdom hret hok ins rfl
  rw [interpFlatBytesBackedge_mono hle (by rw [hat]; intro h; cases h), hat]

/-- Mode V `runVerifiedFlatNat` corollary of `jit_bytesem_implies_interpSpec`. -/
public theorem jit_bytesem_implies_runVerifiedFlatNat {sem : NativeSem} {img : CodeImage}
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel)
    (hSafe : FlatCallSafe prog fn abi ins) :
    runVerifiedFlatNat prog fn abi ins fuel hSafe = .ok (decodeObs rawObs).obs :=
  jit_bytesem_implies_interpSpec href hdom hret hok hle

/-- **Layer 3 Step 3b (Mode S, `.ok`):** Any operational `ByteSem` return of a Mode S SFI image
with `status = .ok` and `stepUb ≤ fuel` implies `runSafeFlatNat ... = .ok j.obs`. -/
public theorem jit_bytesem_implies_runSafeFlatNat {sem : NativeSem} {img : CodeImage}
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitSfiStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    runSafeFlatNat prog fn abi ins fuel = .ok (decodeObs rawObs).obs := by
  have hat := (CodeImage.post_of_returns href hdom hret).1 hok ins rfl
  exact runSafeFlatNat_mono hle (by intro h; cases h) hat

/-- **Layer 3 Step 3b (Mode S, `.trapped`):** Any operational `ByteSem` return of a Mode S SFI
image with `status = .trapped kind` and `stepUb ≤ fuel` implies
`runSafeFlatNat prog fn abi ins fuel = .trapped kind`. -/
public theorem jit_bytesem_implies_runSafeFlatNat_trapped {sem : NativeSem} {img : CodeImage}
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitSfiStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs} {kind : SfiTrapKind}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (htrap : (decodeObs rawObs).status = .trapped kind)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    runSafeFlatNat prog fn abi ins fuel = .trapped kind := by
  have hat := (CodeImage.post_of_returns href hdom hret).2 kind htrap ins rfl
  exact runSafeFlatNat_mono hle (by intro h; cases h) hat

/-- Composing `JitStepUbRefines` with `InterpRealization` lifts an operational `ByteSem` return
directly into `P.Returns` and `P.post`. -/
public theorem jit_bytesem_implies_returns {sem : NativeSem} {img : CodeImage}
    {P : NativeProc} [ModuleNoStackAlloc P.unit.mod] (ir : InterpRealization P.unit)
    {prog : SizedBytes} (hval : prog.Valid) (hnat : prog.n = ir.flatNat)
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitStepUbRefines sem img prog P.fn P.abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdomJit : domOk (sizedInputs ins) = true)
    (hdomP : P.dom (sizedInputs ins) = true)
    (hret : img.Returns sem P.fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    P.Returns (sizedInputs ins) (decodeObs rawObs).obs ∧
    P.post (sizedInputs ins) (decodeObs rawObs).obs := by
  have hev := jit_bytesem_implies_interpSpec href hdomJit hret hok hle
  have hSafe : FlatCallSafe prog P.fn P.abi ins := ⟨fuel, (decodeObs rawObs).obs, hev⟩
  have hP := returns_of_runVerifiedFlatNat ir hval hnat hdomP hSafe hev
  exact ⟨hP, NativeProc.post_of_returns hP⟩

end LeanQbe.T.Interp
