/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Proofs3
public import LeanQbe.T.Examples.Vibesat.Sym.GuestBytes
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.LayoutLemmas
public import LeanQbe.T.Wasm.Pipeline
import LeanQbe.T.Wasm.Safety
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# `Vibesat.Sym.Linked`: Closed Wasm+C0 `ModuleOk` & `FastInterp` Equisatisfiability for `VSB1`

Links any acyclic lowered freestanding C++20 `wasm32` `VSB1` symmetry-finder guest (both
`validSymBreakWasmBytes` and `hostileSymBreakWasmBytes`) beneath `vsb1HostMod` via
`ModuleOk.link`, discharging `vibesat_wasm_symbreak` via `Wasm.Safety` (`WasmSandboxEnv` +
`lowerModule_moduleSccOk`), and packages end-to-end `FastInterp` (`Spec6At`, `Verified6`,
`runFastInterp`) bidirectional equisatisfiability (`SatExists outCls ↔ SatExists inCls`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.LinkScc
open LeanQbe.T.Examples.Vibesat.Xor

/-! ## 1. Standalone Topological Sort for Lowered Wasm Functions -/

@[expose] public def vsb1TopoSortFnsAux (fuel : Nat) (allowed : List SigEntry)
    (acc rest : List Fn) : List Fn :=
  match fuel, rest with
  | 0, _ => acc ++ rest
  | _, [] => acc
  | k + 1, _ =>
    let ready := rest.filter (fun f => f.checkCallsOk allowed [])
    let later := rest.filter (fun f => !(f.checkCallsOk allowed []))
    if ready.isEmpty then acc ++ rest
    else vsb1TopoSortFnsAux k (allowed ++ ready.map Fn.sig) (acc ++ ready) later

@[expose] public def vsb1TopoSortFns (fns : List Fn) : List Fn :=
  vsb1TopoSortFnsAux (fns.length + 1) [] [] fns

private theorem vsb1TopoSortFnsAux_mem :
    ∀ fuel allowed acc rest (f : Fn),
      f ∈ vsb1TopoSortFnsAux fuel allowed acc rest → f ∈ acc ∨ f ∈ rest
  | 0, _, acc, rest, _, hf => List.mem_append.mp hf
  | k + 1, allowed, acc, rest, f, hf => by
    cases hrest : rest with
    | nil =>
      rw [hrest] at hf; simp only [vsb1TopoSortFnsAux] at hf; exact .inl hf
    | cons x xs =>
      rw [hrest] at hf; dsimp only [vsb1TopoSortFnsAux] at hf
      split at hf
      · simpa [hrest] using List.mem_append.mp hf
      · rcases vsb1TopoSortFnsAux_mem k _ _ _ f hf with hacc | hlater
        · rcases List.mem_append.mp hacc with ha | hr
          · exact .inl ha
          · exact .inr (by simpa [hrest] using (List.mem_filter.mp hr).1)
        · exact .inr (by simpa [hrest] using (List.mem_filter.mp hlater).1)

public theorem vsb1TopoSortFns_mem {fns : List Fn} {f : Fn} (hf : f ∈ vsb1TopoSortFns fns) :
    f ∈ fns := by
  rcases vsb1TopoSortFnsAux_mem (fns.length + 1) [] [] fns f hf with hacc | hrest
  · nomatch hacc
  · exact hrest

/-- Closed topological Wasm guest module (`externs := []`, `exits := []`). -/
@[expose] public def vsb1TopoGuestMod (guestFns : List Fn) : Module :=
  { fns := vsb1TopoSortFns guestFns, externs := [], exits := [] }

/-- Closed linked `VSB1` module (`guest ++ vsb1HostMod`, `externs := []`, `exits := []`). -/
@[expose] public def vsb1LinkedModOf (guestFns : List Fn) : Module :=
  (vsb1TopoGuestMod guestFns).link vsb1HostMod

/-- Closed `VSB1` module linked against `validSymBreakLoweredRes`. -/
@[expose] public def validVsb1LinkedMod? : Except String (WModule × Module × Module) := do
  let (wm, qm) ← validSymBreakLoweredRes
  pure (wm, qm, vsb1LinkedModOf qm.fns)

/-- Closed `VSB1` module linked against `hostileSymBreakLoweredRes`. -/
@[expose] public def hostileVsb1LinkedMod? : Except String (WModule × Module × Module) := do
  let (wm, qm) ← hostileSymBreakLoweredRes
  pure (wm, qm, vsb1LinkedModOf qm.fns)

/-! ## 2. Acyclic Wasm Guest `ModuleOk` & `WasmSandboxEnv` Extern Bridge -/

private theorem botEnv_noExit : ∀ f as bs xs m Q X X',
    (fun _ _ _ _ _ _ _ => False : Env) f as bs xs m Q X →
    (fun _ _ _ _ _ _ _ => False : Env) f as bs xs m Q X' :=
  fun _ _ _ _ _ _ _ _ h => h.elim

private theorem sccOp_mono_calls_vsb {M : Module} {fn : Fn} {extSigs : List SigEntry}
    (hcalls : fn.callsOk (M.fns.map Fn.sig ++ extSigs) M.exits) (hwf : fn.Wf)
    {Γ₁ Γ₂ : Env} (hle : ∀ sig ∈ M.fns.map Fn.sig ++ extSigs, ∀ xs m Q X,
      Γ₁ sig.1 sig.2.1 sig.2.2 xs m Q X → Γ₂ sig.1 sig.2.1 sig.2.2 xs m Q X)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hwp : Func.wp Γ₁ fn.body xs m Q X) : Func.wp Γ₂ fn.body xs m Q X :=
  wp_env_agree_of_callsOk (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hcalls (fun f as bs hsig => hle (f, as, bs) hsig) m hwp

public theorem vsb1_wasm_guest_moduleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) (topoMod : Module)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) :
    let bot : Env := fun _ _ _ _ _ _ _ => False
    let Γg := Env.sccStep topoMod (Env.semScc topoMod bot) bot
    ModuleOk Γg topoMod ∧
      ∀ i, ((WasmSandboxEnv wm i).restrict (topoMod.fns.map Fn.sig)).le
        (Env.ofModule topoMod Γg) := by
  let bot : Env := fun _ _ _ _ _ _ _ => False
  have hnd : topoMod.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
  have hcalls : ∀ fn ∈ topoMod.fns,
      fn.callsOk (topoMod.fns.map Fn.sig ++ topoMod.externs.map Extern.sig) [] := by
    intro fn hfn
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
    have hc := Module.checkFnsCallsOk_ok topoMod.exits (topoMod.externs.map Extern.sig) []
      topoMod.fns pre fn post (Bool.and_eq_true_iff.mp hacyc).2 hsplit
    rw [hexits] at hc
    refine Fn.callsOk_mono (fun s hg => ?_) hc
    rcases List.mem_append.mp hg with h1 | h2
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ h1)
    · exact List.mem_append_right _ h2
  have hSccOk := lowerModule_moduleSccOk hv haux bot
  have hLex : ∀ k : Nat × Nat,
      ((WasmSandboxEnv wm k.2).restrict (topoMod.fns.map Fn.sig)).le
        (Env.semScc topoMod bot) := by
    intro k
    induction k using wasmLexRecIdx.wf.induction with
    | h k ih =>
      intro f as bs xs m Q X ⟨hsig, hspec⟩
      obtain ⟨fn, hfn, hfnSig⟩ := List.mem_map.mp hsig
      cases hfnSig
      have hfnLower := hSccOk.fnsOk fn (hsub fn hfn)
      have hwpRec := hfnLower.2.2 k xs m Q X hspec
      have hstep : ∀ sig ∈ topoMod.fns.map Fn.sig ++ topoMod.externs.map Extern.sig,
          ∀ xs' m' Q' X',
            LinkScc.Env.stepIdx wasmLexRecIdx ((lowerModule wm).fns.map Fn.sig)
              ((lowerModule wm).externs.map Extern.sig)
              (WasmSandboxLexEnv wm) bot false k sig.1 sig.2.1 sig.2.2 xs' m' Q' X' →
            Env.sccStep topoMod (Env.semScc topoMod bot) bot
              sig.1 sig.2.1 sig.2.2 xs' m' Q' X' := by
        intro sig hmem xs' m' Q' X' hrec
        rcases hrec with ⟨_, j, hj, _, hws⟩ | ⟨_, hbot⟩
        · rcases List.mem_append.mp hmem with hM | hE
          · exact Or.inl ⟨hM, ih j hj sig.1 sig.2.1 sig.2.2 xs' m' Q' X' ⟨hM, hws⟩⟩
          · simp [hext] at hE
        · exact hbot.elim
      have hwpM := sccOp_mono_calls_vsb (hexits ▸ hcalls fn hfn) hfnLower.1 hstep hwpRec
      exact Env.lfp_pre (sccOp_mono topoMod bot) fn.name fn.as fn.rs xs m Q X
        ⟨hsig, fn, hfn, rfl, rfl, rfl, hwpM⟩
  let Γg := Env.sccStep topoMod (Env.semScc topoMod bot) bot
  have hModOk : ModuleOk Γg topoMod := by
    refine Module.moduleOk_of_checkAcyclic hacyc
      (fun fn hfn => lowerModule_wf wm fn (hsub fn hfn)) ?_
    intro fn hfn xs m Q X hΓ
    rcases hΓ with ⟨_, hsem⟩ | ⟨hmemE, _⟩
    · rcases Env.lfp_post (sccOp_mono topoMod bot) fn.name fn.as fn.rs xs m Q X hsem with
        ⟨_, fn', hfn', hnm, _, _, hwp⟩
      have heq := fn_eq_of_mem_nodup (List.nodup_append.mp hnd).1 hfn hfn' hnm.symm
      subst heq; exact hwp
    · simp [hext] at hmemE
  refine ⟨hModOk, fun i f as bs xs m Q X ⟨hsig, hws⟩ => ?_⟩
  exact ⟨List.mem_append_left _ hsig, Or.inl ⟨hsig, hLex (0, i) f as bs xs m Q X ⟨hsig, hws⟩⟩⟩

private theorem wasmFnSpec_vsb1 {hasMem : Bool} {ft : WFuncTy}
    (hm : hasMem = true)
    (ht : ft = { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (ha : [i64, i64, i32, i32, i32] = wasmAbiParams ft)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (vmCtx fuel : BitVec 64) (a b c : BitVec 32) {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vsb1WasmExternSpec (vmCtx, fuel, a, b, c, ()) m Q X) :
    WasmFnSpec hasMem ft fuel.toNat
      (ha ▸ ((vmCtx, fuel, a, b, c, ()) : Tup Val [i64, i64, i32, i32, i32]))
      m (hb ▸ Q) X := by
  subst hm ht
  have ha' : ha = rfl := rfl
  have hb' : hb = rfl := rfl
  subst ha' hb'
  rcases hspec with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  exact ⟨Nat.le_refl _, memBase, memLen, memCap, R, hinv, hpost⟩

public theorem vsb1_wasmSandboxEnv_satisfies_extern (wm : WModule) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_symbreak")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vsb1WasmExternSpec xs m Q X) :
    WasmSandboxEnv wm xs.2.1.toNat "vibesat_wasm_symbreak"
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, a, b, c, ⟨⟩⟩
  have ha : [i64, i64, i32, i32, i32] = wasmAbiParams (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiParams, hty]
  have hb : [i32, i64, i32] = wasmAbiResults (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiResults, wasmRetSig, hty]
  exact ⟨wf, hwf, ha, hb, hnm.symm, wasmFnSpec_vsb1 hmem hty ha hb vmCtx fuel a b c hspec⟩

/-! ## 3. Computable Guest-Linkability Check & Closed `ModuleOk.link` -/

@[expose] public def checkVsb1GuestLinkable (wm : WModule) (guestFns : List Fn) : Bool :=
  let topo := vsb1TopoGuestMod guestFns
  wm.memory.isSome &&
  topo.checkAcyclic &&
  (vsb1HostMod.fns.map Fn.name).all (fun s => !(topo.names.contains s)) &&
  decide (vsb1_wasm_extern.sig ∈ topo.sigs) &&
  wm.funcs.any (fun wf =>
    wf.name == "vibesat_wasm_symbreak" &&
    decide ((wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] }))

@[expose] public def vsb1LinkedEnv (guestFns : List Fn) : Env :=
  let topo := vsb1TopoGuestMod guestFns
  let bot : Env := fun _ _ _ _ _ _ _ => False
  let Γg := Env.sccStep topo (Env.semScc topo bot) bot
  Env.linkUnion topo Γg vsb1HostMod vsb1HostEnv

public theorem vsb1LinkedMod_ok_of_lowered {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm vsb1WNormCfg bs = .ok (wm, qm))
    (hchk : checkVsb1GuestLinkable wm qm.fns = true) :
    ModuleOk (vsb1LinkedEnv qm.fns) (vsb1LinkedModOf qm.fns) := by
  obtain ⟨hv, hqmEq⟩ := decodeNormalizeAndLowerWasm_ok hlow
  have haux : wm.auxBytes = 0 := decodeNormalizeAndLowerWasm_auxBytes_of_false rfl hlow
  unfold checkVsb1GuestLinkable at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hmem, hacyc⟩, hdisjB⟩, hextsig⟩, wf, hwf, hnm, hty⟩
  have hsub : ∀ f ∈ (vsb1TopoGuestMod qm.fns).fns, f ∈ (lowerModule wm).fns := by
    intro f hf; rw [← hqmEq]; exact vsb1TopoSortFns_mem hf
  obtain ⟨hGuestOk, hGuestLe⟩ :=
    vsb1_wasm_guest_moduleOk hv haux (vsb1TopoGuestMod qm.fns) hsub hacyc rfl rfl
  refine ModuleOk.link hGuestOk vsb1HostMod_ok rfl rfl ?_ ?_ ?_
  · intro s hs hmemT
    have hfalse := hdisjB s hs
    simp [hmemT] at hfalse
  · intro s hs
    simp only [vsb1HostMod, List.map_cons, List.map_nil, List.mem_singleton] at hs
    subst hs; exact hextsig
  · intro e he xs m Q X hspec
    simp only [vsb1HostMod, List.mem_singleton] at he
    subst he
    have hfnSig : vsb1_wasm_extern.sig ∈ (vsb1TopoGuestMod qm.fns).fns.map Fn.sig := by
      simpa [Module.sigs, vsb1TopoGuestMod] using hextsig
    have hws := vsb1_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty (X := X) hspec
    exact (hGuestLe xs.2.1.toNat _ _ _ xs m Q X ⟨hfnSig, hws⟩).2

/-! ## 4. Concrete Valid & Hostile Wasm Guest Instantiations (`<= std3`) -/

public theorem validVsb1LinkedMod_ok {wm : WModule} {qm : Module}
    (hlow : validSymBreakLoweredRes = .ok (wm, qm))
    (hchk : checkVsb1GuestLinkable wm qm.fns = true) :
    ModuleOk (vsb1LinkedEnv qm.fns) (vsb1LinkedModOf qm.fns) :=
  vsb1LinkedMod_ok_of_lowered hlow hchk

public theorem hostileVsb1LinkedMod_ok {wm : WModule} {qm : Module}
    (hlow : hostileSymBreakLoweredRes = .ok (wm, qm))
    (hchk : checkVsb1GuestLinkable wm qm.fns = true) :
    ModuleOk (vsb1LinkedEnv qm.fns) (vsb1LinkedModOf qm.fns) :=
  vsb1LinkedMod_ok_of_lowered hlow hchk

/-! ## 5. `FastInterp` Base-0 `Spec6At`, `Verified6`, and End-to-End Equisatisfiability -/

private theorem get?_of_loadVal_i8 {m : Mem 64} {a : BitVec 64} {b : UInt8}
    (h : loadVal m i8 a = some (BitVec.ofNat 8 b.toNat)) :
    m.get? a = some b := by
  have hb1 : i8.bytes = 1 := rfl
  simp only [loadVal, mem_loadInt_def, mem_loadBytes_def, hb1, List.range_one, List.map_cons,
    List.map_nil, List.mapM_cons, List.mapM_nil, id, BitVec.add_zero] at h
  cases hx : m.get? a with
  | none =>
    rw [hx] at h; simp at h
  | some x =>
    rw [hx] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.map_some,
      Option.some.injEq] at h
    have hxb : x = b := by
      have h1 := congrArg BitVec.toNat h
      simp only [ofBits, Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add,
        BitVec.toNat_ofInt, BitVec.toNat_ofNat] at h1
      have hlt1 := x.toNat_lt
      have hlt2 := b.toNat_lt
      have h2 : x.toNat = b.toNat := by
        have : ((x.toNat : Int) % 256).toNat = x.toNat := by omega
        omega
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h2)
    rw [hxb]

public theorem loadBytes_of_bytes_sep {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    m.loadBytes base bs.length = some bs := by
  rw [mem_loadBytes_def]
  have hget : ∀ i (hi : i < bs.length), m.get? (base + BitVec.ofNat 64 i) = some bs[i] :=
    fun i hi => get?_of_loadVal_i8 (load_bytes_at hi hlen hm)
  suffices ∀ (k : Nat) (hk : k ≤ bs.length),
      ((List.range k).map (fun i => m.get? (base + BitVec.ofNat 64 i))).mapM id =
        some (bs.take k) from by
    simpa [List.take_of_length_le (Nat.le_refl _)] using this bs.length (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkLt : k < bs.length := hk
    have hkGet : m[base + BitVec.ofNat 64 k]? = some bs[k] := hget k hkLt
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.take_add_one, List.getElem?_eq_getElem hkLt, Option.toList_some,
      List.mapM_append, ih (Nat.le_of_lt hk)]
    simp [hkGet]

/-- Relational base-0 postcondition for `vsb1_symbreak_bytes` at `FastInterp.po`. -/
public def Vsb1Base0Post (bs1 bs2 : List UInt8) (n : Nat) (r : BitVec 64) (m' : Mem 64) : Prop :=
  (r = 0#64 ∨ r = 1#64) ∧
  (r = 1#64 → 1048576 ≤ n ∧
    ∃ (inWs outWs : List (BitVec 32)) (inNv outNv : Nat) (inCls outCls : List (List Nat)),
      bytesOf (t := i32) inWs = bs1 ∧
      outWs.length = 16384 ∧
      Cnf1Decoded inWs inNv inCls ∧
      Cnf1Decoded outWs outNv outCls ∧
      (SatExists outCls ↔ SatExists inCls) ∧
      m'.loadBytes (FastInterp.po bs1.length bs2.length) 65536 = some (bytesOf (t := i32) outWs))

public theorem vsb1_symbreak_mem_fns (guestFns : List Fn) :
    vsb1_symbreak_bytes ∈ (vsb1LinkedModOf guestFns).fns := by
  simp [vsb1LinkedModOf, Module.link, vsb1HostMod, vsb1_fns]

public theorem vsb1SymbreakSpec6At {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm vsb1WNormCfg bs = .ok (wm, qm))
    (hchk : checkVsb1GuestLinkable wm qm.fns = true) :
    FastInterp.Spec6At (vsb1LinkedEnv qm.fns) (vsb1LinkedModOf qm.fns) vsb1_symbreak_bytes
      (fun _ _ _ => True) Vsb1Base0Post := by
  have hModOk := (vsb1LinkedMod_ok_of_lowered hlow hchk).ofModule
  have hfnMem := vsb1_symbreak_mem_fns qm.fns
  have hfnSig : vsb1_symbreak_bytes.sig ∈ (vsb1LinkedModOf qm.fns).sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hfnMem)
  have hfnHost : vsb1_symbreak_bytes.sig ∈ vsb1HostMod.fns.map Fn.sig :=
    List.mem_map_of_mem (by simp [vsb1HostMod, vsb1_fns])
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  let p1' := FastInterp.p1
  let p2' := FastInterp.p2 bs1.length
  let po' := FastInterp.po bs1.length bs2.length
  have h0 : p1'.toNat + bs1.length < 2 ^ 64 := by change 0 + bs1.length < 2 ^ 64; omega
  have h1 : p2'.toNat + bs2.length < 2 ^ 64 := by
    dsimp only [p2']; rw [FastInterp.p2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : po'.toNat + n < 2 ^ 64 := by
    dsimp only [po']; rw [FastInterp.po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hlen1N : (FastInterp.p2 bs1.length).toNat = bs1.length := by
    rw [FastInterp.p2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen2N : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnN : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlay : (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
      region (FastInterp.po bs1.length bs2.length) (BitVec.ofNat 64 n).toNat ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [hnN, sep_emp]
    simpa [FastInterp.p1] using FastInterp.layout_sep bs1 bs2 n (by omega)
  have hspec : vsb1SymbreakBytesSpec (FastInterp.canonArgs bs1.length bs2.length n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
      (fun r m' => Vsb1Base0Post bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
    refine ⟨bs1, bs2, emp, hlay, hlen1N, hlen2N, h0, h1, ?_, fun r m' hr01 _ hr1 => ?_⟩
    · rw [hnN]; exact h2
    · refine ⟨hr01, fun h1eq => ?_⟩
      obtain ⟨hnGe, inWs, outWs, inNv, outNv, inCls, outCls,
        hinB, houtL, hinD, houtD, heq, hmOut⟩ := hr1 h1eq
      rw [hnN] at hnGe hmOut
      have houtBL : (bytesOf (t := i32) outWs).length = 65536 := by
        rw [bytesOf_length (t := i32), houtL]; rfl
      rw [array32_eq_bytes_s po' outWs (by rw [houtL]; decide)] at hmOut
      have hmOut' : (bytes po' (bytesOf (t := i32) outWs) ⋆
          (bytes FastInterp.p1 bs1 ⋆ bytes (FastInterp.p2 bs1.length) bs2 ⋆
            region (po' + 65536#64) (n - 65536))) m' := by
        rw [sep_emp] at hmOut
        exact sep_cast hmOut (by dsimp only [po']; ac_rfl)
      have hld := loadBytes_of_bytes_sep (by rw [houtBL]; decide) hmOut'
      rw [houtBL] at hld
      exact ⟨hnGe, inWs, outWs, inNv, outNv, inCls, outCls,
        hinB, houtL, hinD, houtD, heq, hld⟩
  exact hModOk.wp_mem hfnMem ⟨hfnSig, Env.linkUnion_inr hfnHost hspec⟩

/-- Build a `FastInterp.Verified6` bundle for any linkable lowered `VSB1` Wasm guest. -/
@[expose] public def vsb1Verified6Of {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm vsb1WNormCfg bs = .ok (wm, qm))
    (hchk : checkVsb1GuestLinkable wm qm.fns = true)
    {P : FastInterp.Prog} (hc : FastInterp.compile (vsb1LinkedModOf qm.fns) = .ok P) :
    FastInterp.Verified6 :=
  FastInterp.Verified6.ofSpec
    (vsb1LinkedMod_ok_of_lowered hlow hchk) rfl
    (vsb1_symbreak_mem_fns qm.fns)
    (vsb1SymbreakSpec6At hlow hchk) hc

/-- Runtime-compiled `Verified6` bundle for `validSymBreakWasmBytes`. -/
@[expose] public def validVsb1Verified6? :
    Except String { V : FastInterp.Verified6 // V.Pre = fun _ _ _ => True } :=
  match hlow : validSymBreakLoweredRes with
  | .error e => .error e
  | .ok (wm, qm) =>
    if hchk : checkVsb1GuestLinkable wm qm.fns = true then
      match hc : FastInterp.compile (vsb1LinkedModOf qm.fns) with
      | .error e => .error (reprStr e)
      | .ok _ => .ok ⟨vsb1Verified6Of hlow hchk hc, rfl⟩
    else
      .error "validVsb1Verified6?: guest linkability check failed"

/-- Runtime-compiled `Verified6` bundle for `hostileSymBreakWasmBytes`. -/
@[expose] public def hostileVsb1Verified6? :
    Except String { V : FastInterp.Verified6 // V.Pre = fun _ _ _ => True } :=
  match hlow : hostileSymBreakLoweredRes with
  | .error e => .error e
  | .ok (wm, qm) =>
    if hchk : checkVsb1GuestLinkable wm qm.fns = true then
      match hc : FastInterp.compile (vsb1LinkedModOf qm.fns) with
      | .error e => .error (reprStr e)
      | .ok _ => .ok ⟨vsb1Verified6Of hlow hchk hc, rfl⟩
    else
      .error "hostileVsb1Verified6?: guest linkability check failed"

/-- **End-to-End `VSB1` `FastInterp` Equisatisfiability Theorem (`<= std3`)**:
For ANY validated Wasm guest (including `validSymBreakWasmBytes` and `hostileSymBreakWasmBytes`),
whenever `FastInterp.runFastInterp` returns `rc = 1`, the first `65,536` bytes (`16,384` `u32`
words) of the output buffer decode as a well-formed `CNF1` formula `outCls` that is
**bidirectionally equisatisfiable** with the input `CNF1` formula `inCls`
(`SatExists outCls ↔ SatExists inCls`). -/
public theorem vsb1_runFastInterp_equisat
    {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm vsb1WNormCfg bs = .ok (wm, qm))
    (hchk : checkVsb1GuestLinkable wm qm.fns = true)
    {P : FastInterp.Prog} (hc : FastInterp.compile (vsb1LinkedModOf qm.fns) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := vsb1Verified6Of hlow hchk hc
    let res := FastInterp.runFastInterp V bs1 bs2 n trivial hFit
    (res.1 = 0 ∨ res.1 = 1) ∧
    (res.1 = 1 → 1048576 ≤ n ∧
      ∃ (inWs outWs : List (BitVec 32)) (inNv outNv : Nat) (inCls outCls : List (List Nat)),
        bytesOf (t := i32) inWs = bs1.data.toList ∧
        outWs.length = 16384 ∧
        Native.baSlice res.2 0 65536 = bytesOf (t := i32) outWs ∧
        Cnf1Decoded inWs inNv inCls ∧
        Cnf1Decoded outWs outNv outCls ∧
        (SatExists outCls ↔ SatExists inCls)) := by
  let V := vsb1Verified6Of hlow hchk hc
  obtain ⟨mem', m', houtEq, hsz, href, hr01, hr1⟩ :=
    FastInterp.runFastInterp_post V bs1 bs2 n trivial hFit
  have hrc01 : (FastInterp.runFastInterp V bs1 bs2 n trivial hFit).1 = 0 ∨
      (FastInterp.runFastInterp V bs1 bs2 n trivial hFit).1 = 1 := by
    rcases hr01 with h0 | h1
    · exact Or.inl (UInt64.eq_of_toBitVec_eq h0)
    · exact Or.inr (UInt64.eq_of_toBitVec_eq h1)
  refine ⟨hrc01, fun hrc1 => ?_⟩
  have hbv1 : (FastInterp.runFastInterp V bs1 bs2 n trivial hFit).1.toBitVec = 1#64 := by
    rw [hrc1]; rfl
  obtain ⟨hnGe, inWs, outWs, inNv, outNv, inCls, outCls,
    hinB, houtL, hinD, houtD, heq, hld⟩ := hr1 hbv1
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  rw [hl1, hl2] at hld
  have hmemSz : mem'.size < USize.size := by omega
  have hpoNat : (FastInterp.po bs1.size bs2.size).toNat = bs1.size + bs2.size := by
    have := USize.size_le
    rw [FastInterp.po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ⟨_, hsliceMem⟩ := FastInterp.memRefines_loadBytes href hmemSz (by decide) hld
  rw [hpoNat] at hsliceMem
  have hsliceOut : Native.baSlice (FastInterp.extractOut bs1.size bs2.size n mem') 0 65536 =
      Native.baSlice mem' (bs1.size + bs2.size) 65536 := by
    apply List.ext_getElem
    · rw [Native.baSlice_length, Native.baSlice_length]
    · intro j hj1 _
      rw [Native.baSlice_length] at hj1
      rw [Native.baSlice_getElem _ 0 65536 j hj1,
        Native.baSlice_getElem _ _ 65536 j hj1, Nat.zero_add]
      unfold FastInterp.extractOut
      have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
      simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      have hexSz : (mem'.extract (bs1.size + bs2.size) (bs1.size + bs2.size + n)).size = n := by
        rw [ByteArray.size_extract]; omega
      rw [Native.ba_get!_eq _ j (by rw [hexSz]; omega),
        Native.ba_get!_eq mem' _ (by omega), ByteArray.getElem_extract]
  refine ⟨hnGe, inWs, outWs, inNv, outNv, inCls, outCls, hinB, houtL, ?_, hinD, houtD, heq⟩
  rw [houtEq, hsliceOut, hsliceMem]

end LeanQbe.T.Examples.Vibesat.Sym
