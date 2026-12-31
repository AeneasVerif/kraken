/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free SLRO Native Procedures & Realization (`LeanQbe.T.Native.RoPortable`)

SLRO `.rodata`-equipped sibling of `LeanQbe.T.Native.Portable` (`0` ISA imports, `0` `@[extern]`,
`0` `unsafe`, `<= std3`, `0` diff on `LeanQbe/Claims/*`), connecting `ModuleOkRo`, `RoCodeImage`,
and `RoNativeSem` (`Amd64.Native.byteSemRo` / `Arm64.Native.byteSemRo`):

* `QbeUnitRo`: verified SLRO QBE module (`ModuleOkRo env mod`) with `bodyEnv` / `bodyEnv_ok` and
  `nativeSpecRo`.
* `QbeCallSpecRo U fn abi dom post`: arch-free byte-buffer contract parameterized over every
  conforming read-only state `ro` (`RoState.Conforms U.mod ro`) disjoint from mutable `m`.
* `NativeProcRo` & `NativeProcRo.Returns`: arch-free, `Prop`-only observation judgment with
  `post_of_returns`, `dom_of_returns`, `weaken`.
* `RealizationRo sem U`: per-architecture certificate lifting `QbeCallSpecRo` to
  `RoCodeImage.Spec sem`, yielding `returns`, `consistent`, `consistent_input`, `exists_returns`.
* `ExecCertRo U`: backend-agnostic SLRO execution contract (`ExecCertRo.ofRealizationRo`,
  `post_of_run`, `consistent`, `exists_post`, `agree_of_func`).
* `RoImgConforms` & `checkRoImgConforms`: decidable layout checker bridging any 4 KiB-aligned
  `RoCodeImage` to `RoState.Conforms M (img.roStateAt baseAddr)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. SLRO Verified Module Unit & Byte-Buffer Procedure Contracts -/

/-- A verified SLRO QBE module (`ModuleOkRo env mod`), supporting `.rodata`, `.callTable`,
`.stackalloc`, and `externs`. -/
public structure QbeUnitRo where
  mod : Module
  env : RoState → Env
  modOk : ModuleOkRo env mod

/-- Arch-free SLRO contract of exported function `fn` of `U` over byte buffers, parameterized over
every read-only state `ro` conforming to `U.mod` and disjoint from the mutable arena `m`. -/
@[expose] public def QbeCallSpecRo (U : QbeUnitRo) (fn : Sym) (abi : NativeAbi) (dom : NativeDom)
    (post : NativePost) : Prop :=
  ∃ body : Func (nativeSig abi.args.toList) [i64],
    (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ U.mod.fns ∧
    abi.scratchWellFormed = true ∧
    (∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true) ∧
    ∀ (ro : RoState), RoState.Conforms U.mod ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
          ro.mem.inter m = ∅ →
          Func.wpRo ro (U.env ro) body (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)

/-- A verified SLRO native procedure: one exported function of a `QbeUnitRo` together with its
byte-buffer ABI, decidable input domain, postcondition, and SLRO contract proof. -/
public structure NativeProcRo where
  unit : QbeUnitRo
  fn : Sym
  abi : NativeAbi
  dom : NativeDom
  post : NativePost
  spec : QbeCallSpecRo unit fn abi dom post

/-- Arch-free, `Prop`-only SLRO observation judgment: `obs` satisfies every `QbeCallSpecRo`
postcondition provable for `P`'s function, ABI, and domain. -/
@[expose] public def NativeProcRo.Returns (P : NativeProcRo) (ins : NativeInputs)
    (obs : NativeObs) : Prop :=
  P.dom ins = true ∧ ∀ post', QbeCallSpecRo P.unit P.fn P.abi P.dom post' → post' ins obs

/-- Per-architecture SLRO realization certificate: under the closed NX `.rodata` machine semantics
`sem` (`Amd64.Native.byteSemRo` / `Arm64.Native.byteSemRo`), `image` realizes every export of `U`
parametrically in the ABI, domain, and postcondition. -/
public structure RealizationRo (sem : RoNativeSem) (U : QbeUnitRo) where
  image : RoCodeImage
  exports : List Sym
  lift : ∀ {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost},
    fn ∈ exports → QbeCallSpecRo U fn abi dom post → image.Spec sem dom fn abi post

/-! ## 2. Elimination, Soundness, Consistency, & Monotonicity -/

public theorem NativeProcRo.post_of_returns {P : NativeProcRo} {ins : NativeInputs}
    {obs : NativeObs} (h : P.Returns ins obs) : P.post ins obs :=
  h.2 _ P.spec

public theorem NativeProcRo.dom_of_returns {P : NativeProcRo} {ins : NativeInputs}
    {obs : NativeObs} (h : P.Returns ins obs) : P.dom ins = true :=
  h.1

public theorem QbeCallSpecRo.arenaDom_of_dom {U : QbeUnitRo} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (h : QbeCallSpecRo U fn abi dom post)
    {ins : NativeInputs} (hdom : dom ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true := by
  obtain ⟨_, _, _, harena, _⟩ := h
  exact harena ins hdom

public theorem QbeCallSpecRo.abi_wellFormed_of_dom {U : QbeUnitRo} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (h : QbeCallSpecRo U fn abi dom post)
    {ins : NativeInputs} (hdom : dom ins = true) : abi.wellFormed ins.size = true :=
  NativeAbi.wellFormed_of_guardDom (h.arenaDom_of_dom hdom)

public theorem QbeCallSpecRo.scratchWellFormed {U : QbeUnitRo} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (h : QbeCallSpecRo U fn abi dom post) :
    abi.scratchWellFormed = true := by
  obtain ⟨_, _, hscr, _⟩ := h
  exact hscr

public theorem QbeCallSpecRo.mono {U : QbeUnitRo} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post post' : NativePost}
    (himpl : ∀ ins obs, dom ins = true → post ins obs → post' ins obs)
    (h : QbeCallSpecRo U fn abi dom post) : QbeCallSpecRo U fn abi dom post' := by
  obtain ⟨body, hmem, hsw, hwf, hwp⟩ := h
  refine ⟨body, hmem, hsw, hwf,
    fun ro hconf ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj => ?_⟩
  exact wpRo_mono
    (fun (rets : Tup Val [i64]) _ ⟨outs, houts, hq⟩ =>
      ⟨outs, houts, himpl ins ⟨rets.1, outs⟩ hdom hq⟩)
    (fun _ _ _ _ hx => hx) _ m
    (hwp ro hconf ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj)

public theorem QbeCallSpecRo.monoDom {U : QbeUnitRo} {fn : Sym} {abi : NativeAbi}
    {dom dom' : NativeDom} {post : NativePost}
    (himp : ∀ ins, dom' ins = true → dom ins = true)
    (h : QbeCallSpecRo U fn abi dom post) : QbeCallSpecRo U fn abi dom' post := by
  obtain ⟨body, hmem, hsw, harena, hwp⟩ := h
  exact ⟨body, hmem, hsw, fun ins hd => harena ins (himp ins hd),
    fun ro hconf ins hd => hwp ro hconf ins (himp ins hd)⟩

@[expose] public def NativeProcRo.weaken (P : NativeProcRo) {post' : NativePost}
    (himpl : ∀ ins obs, P.dom ins = true → P.post ins obs → post' ins obs) : NativeProcRo :=
  { P with post := post', spec := P.spec.mono himpl }

public theorem NativeProcRo.returns_weaken_iff (P : NativeProcRo) {post' : NativePost}
    (himpl : ∀ ins obs, P.dom ins = true → P.post ins obs → post' ins obs)
    (ins : NativeInputs) (obs : NativeObs) :
    (P.weaken himpl).Returns ins obs ↔ P.Returns ins obs :=
  Iff.rfl

public theorem RealizationRo.returns {sem : RoNativeSem} {P : NativeProcRo}
    (R : RealizationRo sem P.unit) (hfn : P.fn ∈ R.exports)
    {ins : NativeInputs} {obs : NativeObs} (hdom : P.dom ins = true)
    (r : R.image.Returns sem P.fn P.abi ins obs) : P.Returns ins obs :=
  ⟨hdom, fun _ h => RoCodeImage.post_of_returns (R.lift hfn h) hdom r⟩

public theorem RealizationRo.consistent {sem : RoNativeSem} {P : NativeProcRo}
    (R : RealizationRo sem P.unit) (hfn : P.fn ∈ R.exports)
    {ins : NativeInputs} (hdom : P.dom ins = true) :
    ¬ QbeCallSpecRo P.unit P.fn P.abi P.dom (fun _ _ => False) := by
  intro hfalse
  obtain ⟨_, _, hf⟩ := RoCodeImage.total_of_spec (R.lift hfn hfalse) hdom
  exact hf

public theorem RealizationRo.consistent_input {sem : RoNativeSem} {P : NativeProcRo}
    (R : RealizationRo sem P.unit) (hfn : P.fn ∈ R.exports)
    {ins : NativeInputs} (hdom : P.dom ins = true) :
    ¬ QbeCallSpecRo P.unit P.fn P.abi P.dom (fun ins' _ => ins' ≠ ins) := by
  intro hne
  obtain ⟨_, _, h⟩ := RoCodeImage.total_of_spec (R.lift hfn hne) hdom
  exact h rfl

public theorem RealizationRo.exists_returns {sem : RoNativeSem} {P : NativeProcRo}
    (R : RealizationRo sem P.unit) (hfn : P.fn ∈ R.exports)
    {ins : NativeInputs} (hdom : P.dom ins = true) :
    ∃ obs, R.image.Returns sem P.fn P.abi ins obs ∧
      P.Returns ins obs ∧ P.post ins obs := by
  obtain ⟨obs, hret, _⟩ := RoCodeImage.total_of_spec (R.lift hfn P.spec) hdom
  have h := R.returns hfn hdom hret
  exact ⟨obs, hret, h, NativeProcRo.post_of_returns h⟩

/-! ## 3. `bodyEnv` and `nativeSpecRo` Bridge to `Mix.RoLink` -/

/-- `U.env` extended with the SLRO body semantics of every function of `U.mod`. -/
@[expose] public def QbeUnitRo.bodyEnv (U : QbeUnitRo) : RoState → Env :=
  fun ro g as bs xs m Q X =>
    U.env ro g as bs xs m Q X ∨
      ∃ body : Func as bs, (⟨g, as, bs, body⟩ : Fn) ∈ U.mod.fns ∧
        Func.wpRo ro (U.env ro) body xs m Q X

private theorem fn_eq_of_name_eq_ro : ∀ {fns : List Fn}, (fns.map Fn.name).Nodup →
    ∀ {f g : Fn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | _ :: _, hnd, f, g, hf, hg, hnm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd hnm.symm (hnd.1 g hg')
    · exact absurd hnm (hnd.1 f hf')
    · exact fn_eq_of_name_eq_ro hnd.2 hf' hg' hnm

/-- `U.bodyEnv` is again a sound SLRO contract environment for `U.mod`. -/
public theorem QbeUnitRo.bodyEnv_ok (U : QbeUnitRo) : ModuleOkRo U.bodyEnv U.mod := by
  have hmono : RoEnvMono U.bodyEnv := by
    intro ro₁ ro₂ hext g as bs xs m Q X h
    rcases h with h1 | ⟨body, hmem, hbody⟩
    · exact Or.inl (U.modOk.roMono ro₁ ro₂ hext g as bs xs m Q X h1)
    · exact Or.inr ⟨body, hmem,
        Func.wpRo_mono_ro hext
          (fun _ _ _ _ _ _ _ h' => U.modOk.roMono ro₁ ro₂ hext _ _ _ _ _ _ _ h')
          hbody⟩
  refine ⟨U.modOk.allNodup, U.modOk.roWf, hmono, fun ro hconf pre fn post hsplit => ?_⟩
  obtain ⟨hwf, hcalls, hroOk, hwp⟩ := U.modOk.fnsOk ro hconf pre fn post hsplit
  refine ⟨hwf, hcalls, hroOk, fun xs m Q X hΓ => ?_⟩
  have hle : ∀ g as bs ys m' P E,
      U.env ro g as bs ys m' P E → U.bodyEnv ro g as bs ys m' P E :=
    fun _ _ _ _ _ _ _ h => Or.inl h
  rcases hΓ with hΓ | ⟨body, hmem, hbody⟩
  · exact wpRo_mono_ro (RoState.Extends.refl ro) hle _ m (hwp xs m Q X hΓ)
  · have hfn : fn ∈ U.mod.fns := hsplit ▸ List.mem_append_right _ List.mem_cons_self
    have hnd : (U.mod.fns.map Fn.name).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp U.modOk.allNodup).1).1
    have hb : body = fn.body := by
      have heq := fn_eq_of_name_eq_ro hnd hmem hfn rfl
      cases fn
      simpa using heq
    exact hb ▸ wpRo_mono_ro (RoState.Extends.refl ro) hle _ m hbody

/-- SLRO QBE-level contract of native entry `fn` of `U` at read-only state `ro`. -/
@[expose] public def QbeUnitRo.nativeSpecRo (U : QbeUnitRo) (ro : RoState) (fn : Sym)
    (l : List NativeArg) : Spec (nativeSig l) [i64] :=
  fun xs m Q _ => ∃ body : Func (nativeSig l) [i64],
    (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ U.mod.fns ∧
    Func.wpRo ro (U.env ro) body xs m Q (fun _ _ _ _ => False)

public theorem QbeUnitRo.bodyEnv_of_nativeSpecRo {U : QbeUnitRo} {ro : RoState} {fn : Sym}
    {l : List NativeArg} {xs : Tup Val (nativeSig l)} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : U.nativeSpecRo ro fn l xs m Q X) :
    U.bodyEnv ro fn (nativeSig l) [i64] xs m Q (fun _ _ _ _ => False) := by
  obtain ⟨body, hmem, hwp⟩ := h
  exact Or.inr ⟨body, hmem, hwp⟩

public theorem QbeCallSpecRo.to_bodyEnv {U : QbeUnitRo} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (h : QbeCallSpecRo U fn abi dom post)
    {ro : RoState} (hconf : RoState.Conforms U.mod ro)
    {ins : NativeInputs} (hdom : dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs abi.scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m)
    (hdisj : ro.mem.inter m = ∅) :
    U.bodyEnv ro fn (nativeSig abi.args.toList) [i64]
      (nativeArgs inBufs scrBufs abi.args.toList) m
      (fun rets m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  obtain ⟨body, hmem, _, _, hwp⟩ := h
  exact Or.inr ⟨body, hmem, hwp ro hconf ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj⟩

/-! ## 4. Backend-Agnostic SLRO Execution Certificate (`ExecCertRo`) -/

/-- Backend-agnostic SLRO execution certificate mirroring `LeanQbe.T.Exec.ExecCert`. -/
public structure ExecCertRo (U : QbeUnitRo) where
  exports : List Sym
  mayReturn : Sym → NativeAbi → NativeInputs → NativeObs → Prop
  sound : ∀ {P : NativeProcRo}, P.unit = U → P.fn ∈ exports →
    ∀ {ins : NativeInputs} {obs : NativeObs},
      P.dom ins = true → mayReturn P.fn P.abi ins obs → P.Returns ins obs
  total : ∀ {P : NativeProcRo}, P.unit = U → P.fn ∈ exports →
    ∀ {ins : NativeInputs},
      P.dom ins = true → ∃ obs, mayReturn P.fn P.abi ins obs

/-- Lift ANY `RealizationRo sem U` (x86-64 or AArch64 `byteSemRo`) into `ExecCertRo U`. -/
@[expose] public def ExecCertRo.ofRealizationRo {sem : RoNativeSem} {U : QbeUnitRo}
    (R : RealizationRo sem U) : ExecCertRo U where
  exports := R.exports
  mayReturn := fun fn abi ins obs => R.image.Returns sem fn abi ins obs
  sound := by
    intro P hU hfn ins obs hdom hret
    subst hU
    exact R.returns hfn hdom hret
  total := by
    intro P hU hfn ins hdom
    subst hU
    obtain ⟨obs, hret, _⟩ := R.exists_returns hfn hdom
    exact ⟨obs, hret⟩

public theorem ExecCertRo.post_of_run {U : QbeUnitRo} (C : ExecCertRo U) {P : NativeProcRo}
    (hU : P.unit = U) (hfn : P.fn ∈ C.exports) {ins : NativeInputs} {obs : NativeObs}
    (hdom : P.dom ins = true) (hrun : C.mayReturn P.fn P.abi ins obs) :
    P.post ins obs :=
  NativeProcRo.post_of_returns (C.sound hU hfn hdom hrun)

public theorem ExecCertRo.consistent {U : QbeUnitRo} (C : ExecCertRo U) {P : NativeProcRo}
    (hU : P.unit = U) (hfn : P.fn ∈ C.exports) {ins : NativeInputs}
    (hdom : P.dom ins = true) :
    ¬ QbeCallSpecRo P.unit P.fn P.abi P.dom (fun _ _ => False) := by
  intro hfalse
  obtain ⟨obs, hrun⟩ := C.total hU hfn hdom
  exact (C.sound hU hfn hdom hrun).2 _ hfalse

public theorem ExecCertRo.exists_post {U : QbeUnitRo} (C : ExecCertRo U) {P : NativeProcRo}
    (hU : P.unit = U) (hfn : P.fn ∈ C.exports) {ins : NativeInputs}
    (hdom : P.dom ins = true) :
    ∃ obs, C.mayReturn P.fn P.abi ins obs ∧ P.Returns ins obs ∧ P.post ins obs := by
  obtain ⟨obs, hrun⟩ := C.total hU hfn hdom
  have hret := C.sound hU hfn hdom hrun
  exact ⟨obs, hrun, hret, NativeProcRo.post_of_returns hret⟩

public theorem ExecCertRo.agree_of_func {U : QbeUnitRo} (C₁ C₂ : ExecCertRo U) {P : NativeProcRo}
    (hU : P.unit = U) (hfn₁ : P.fn ∈ C₁.exports) (hfn₂ : P.fn ∈ C₂.exports)
    (expected : NativeInputs → NativeObs)
    (hFunc : ∀ ins obs, P.dom ins = true → P.post ins obs → obs = expected ins)
    {ins : NativeInputs} {obs₁ obs₂ : NativeObs} (hdom : P.dom ins = true)
    (h₁ : C₁.mayReturn P.fn P.abi ins obs₁) (h₂ : C₂.mayReturn P.fn P.abi ins obs₂) :
    obs₁ = obs₂ :=
  (hFunc ins obs₁ hdom (C₁.post_of_run hU hfn₁ hdom h₁)).trans
    (hFunc ins obs₂ hdom (C₂.post_of_run hU hfn₂ hdom h₂)).symm

/-! ## 5. Decidable `RoCodeImage` → `RoState.Conforms` Layout Bridge -/

/-- Decidable check that `ds` appear in strictly non-overlapping ascending order inside
`img`'s `.rodata` slice `[img.rodataOff, img.text.size)`, with alignment dividing `4096` and
matching `img.roEntry?` offsets and exact `d.evalBytes` contents. -/
@[expose] public def checkRoDefsInImg (img : RoCodeImage) (roBytes : List UInt8) :
    Nat → List RodataDef → Bool
  | _, [] => true
  | cursor, d :: ds =>
    match img.roEntry? d.name with
    | none => false
    | some off =>
      let rel := off - img.rodataOff
      let sz := d.byteSize
      !d.hasRelocs &&
      decide (0 < d.align ∧ 4096 % d.align = 0 ∧ off % d.align = 0 ∧
        img.rodataOff ≤ off ∧ cursor ≤ rel ∧ rel + sz ≤ roBytes.length) &&
      ((roBytes.drop rel).take sz == d.evalBytes) &&
      checkRoDefsInImg img roBytes (rel + sz) ds

/-- Decidable check that `img` conforms to module `.rodata` definitions `ds` at every
4 KiB-aligned non-wrapping base address. -/
@[expose] public def checkRoImgConforms (img : RoCodeImage) (ds : List RodataDef) : Bool :=
  decide (img.rodataOff ≤ img.text.size) &&
  listNodup (ds.map RodataDef.name) &&
  checkRoDefsInImg img img.rodataList 0 ds

/-- Proposition asserting that `img.roStateAt baseAddr` conforms to `M` at every 4 KiB-aligned,
non-wrapping `baseAddr`. -/
@[expose] public def RoImgConforms (img : RoCodeImage) (M : Module) : Prop :=
  ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    RoState.Conforms M (img.roStateAt baseAddr)

private theorem rodataList_length (img : RoCodeImage) (hle : img.rodataOff ≤ img.text.size) :
    img.rodataList.length = img.text.size - img.rodataOff := by
  change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
  rw [ByteArray.size_extract]; omega

private theorem list_at_split_drop {bs : List UInt8} (base : BitVec 64) {k : Nat}
    (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    (Eq ((bs.take k).At base) ⋆ Eq ((bs.drop k).At (base + BitVec.ofNat 64 k))) (bs.At base) := by
  have hcat : bs.take k ++ bs.drop k = bs := List.take_append_drop k bs
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have hlenSum : (bs.take k).length + (bs.drop k).length ≤ 2 ^ 64 := by
    rw [← List.length_append, hcat]; exact hfit
  have hsep := Mem.At_append_sep (bs.take k) (bs.drop k) base hlenSum
  rw [hcat, hlen] at hsep
  exact (congrFun hsep (bs.At base)).mp rfl

private theorem rodataMem_of_checkRoDefsInImg (img : RoCodeImage) (baseAddr : Int64)
    (hAlign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hFit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hRoLe : img.rodataOff ≤ img.text.size) :
    ∀ (ds : List RodataDef) (cursor : Nat),
      cursor ≤ img.rodataList.length →
      checkRoDefsInImg img img.rodataList cursor ds = true →
      ∃ R, (rodataMem (img.roStateAt baseAddr).addr ds ⋆ R)
        ((img.rodataList.drop cursor).At
          (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor)))
  | [], cursor, _, _ =>
    ⟨Eq ((img.rodataList.drop cursor).At
      (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))), by
      rw [show rodataMem (img.roStateAt baseAddr).addr [] = emp from rfl, emp_sep]⟩
  | d :: ds, cursor, hcurLe, hchk => by
    unfold checkRoDefsInImg at hchk
    cases hoff : img.roEntry? d.name with
    | none => simp [hoff] at hchk
    | some off =>
      rw [hoff] at hchk
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨_, ⟨halPos, h4kDvd, hoffDvd, hgeRo, hcurRel, hrelEnd⟩⟩, hbytesEq⟩, hrest⟩
      let rel := off - img.rodataOff
      let sz := d.byteSize
      have hroLen : img.rodataList.length = img.text.size - img.rodataOff :=
        rodataList_length img hRoLe
      have hdropLen : (img.rodataList.drop cursor).length = img.rodataList.length - cursor :=
        List.length_drop
      have hfitDrop : (img.rodataList.drop cursor).length ≤ 2 ^ 64 := by omega
      have hpadLe : rel - cursor ≤ (img.rodataList.drop cursor).length := by omega
      have hsplit1 := list_at_split_drop
        (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor)) hpadLe hfitDrop
      have hdrop2 : (img.rodataList.drop cursor).drop (rel - cursor) = img.rodataList.drop rel := by
        rw [List.drop_drop, show cursor + (rel - cursor) = rel by omega]
      rw [hdrop2] at hsplit1
      have hfit2 : (img.rodataList.drop rel).length ≤ 2 ^ 64 := by
        rw [List.length_drop]; omega
      have hszLe : sz ≤ (img.rodataList.drop rel).length := by
        rw [List.length_drop]; omega
      have hsplit2 := list_at_split_drop
        (baseAddr.toBitVec + BitVec.ofNat 64 off) hszLe hfit2
      rw [hbytesEq, List.drop_drop] at hsplit2
      have hbase1 :
          (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor)) +
            BitVec.ofNat 64 (rel - cursor) =
          baseAddr.toBitVec + BitVec.ofNat 64 off := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; omega
      have hbase2 :
          (baseAddr.toBitVec + BitVec.ofNat 64 off) + BitVec.ofNat 64 sz =
          baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + (rel + sz)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; omega
      rw [hbase1] at hsplit1
      rw [hbase2] at hsplit2
      obtain ⟨Rrest, hRrest⟩ :=
        rodataMem_of_checkRoDefsInImg img baseAddr hAlign hFit hRoLe ds (rel + sz) hrelEnd hrest
      have hpAddr : (img.roStateAt baseAddr).addr d.name =
          some (baseAddr.toBitVec + BitVec.ofNat 64 off) := by
        simp [RoCodeImage.roStateAt, hoff]
      have hpToNat : (baseAddr.toBitVec + BitVec.ofNat 64 off).toNat =
          baseAddr.toUInt64.toNat + off := by
        have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hdvdP : d.align ∣ (baseAddr.toBitVec + BitVec.ofNat 64 off).toNat := by
        rw [hpToNat]
        have h1 : d.align ∣ 4096 := Nat.dvd_of_mod_eq_zero h4kDvd
        have h2 : 4096 ∣ baseAddr.toUInt64.toNat := Nat.dvd_of_mod_eq_zero hAlign
        exact Nat.dvd_add (Nat.dvd_trans h1 h2) (Nat.dvd_of_mod_eq_zero hoffDvd)
      have hltP : (baseAddr.toBitVec + BitVec.ofNat 64 off).toNat + d.byteSize < 2 ^ 64 := by
        rw [hpToNat]; omega
      -- Combine `(Eq pad ⋆ (Eq dBytes ⋆ (rodataMem ds ⋆ Rrest)))` into
      -- `(rodataMem (d :: ds) ⋆ (Eq pad ⋆ Rrest))`
      have hcomb1 : (Eq (d.evalBytes.At (baseAddr.toBitVec + BitVec.ofNat 64 off)) ⋆
          (rodataMem (img.roStateAt baseAddr).addr ds ⋆ Rrest))
          ((img.rodataList.drop rel).At (baseAddr.toBitVec + BitVec.ofNat 64 off)) :=
        sep_mono_r (fun _ he => he ▸ hRrest) hsplit2
      have hcomb2 : (Eq (((img.rodataList.drop cursor).take (rel - cursor)).At
            (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) ⋆
          (Eq (d.evalBytes.At (baseAddr.toBitVec + BitVec.ofNat 64 off)) ⋆
            (rodataMem (img.roStateAt baseAddr).addr ds ⋆ Rrest)))
          ((img.rodataList.drop cursor).At
            (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) :=
        sep_mono_r (fun _ he => he ▸ hcomb1) hsplit1
      have hreassoc :
          ((Eq (d.evalBytes.At (baseAddr.toBitVec + BitVec.ofNat 64 off)) ⋆
              rodataMem (img.roStateAt baseAddr).addr ds) ⋆
            (Eq (((img.rodataList.drop cursor).take (rel - cursor)).At
              (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) ⋆ Rrest))
          ((img.rodataList.drop cursor).At
            (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) :=
        sep_cast hcomb2 (by ac_rfl)
      refine ⟨Eq (((img.rodataList.drop cursor).take (rel - cursor)).At
          (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) ⋆ Rrest, ?_⟩
      exact sep_mono (fun _ hm => ⟨baseAddr.toBitVec + BitVec.ofNat 64 off,
        hpAddr, halPos, hdvdP, hltP, hm⟩) hreassoc

private theorem noRelocs_of_checkRoDefsInImg (img : RoCodeImage) (roBytes : List UInt8) :
    ∀ (ds : List RodataDef) (cursor : Nat),
      checkRoDefsInImg img roBytes cursor ds = true →
      ∀ d ∈ ds, d.hasRelocs = false
  | [], _, _, _, hd => nomatch hd
  | d :: ds, cursor, hchk, d', hd' => by
    unfold checkRoDefsInImg at hchk
    cases hoff : img.roEntry? d.name with
    | none => simp [hoff] at hchk
    | some off =>
      rw [hoff] at hchk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      rcases List.mem_cons.mp hd' with rfl | hmem
      · exact hchk.1.1.1
      · exact noRelocs_of_checkRoDefsInImg img roBytes ds _ hchk.2 d' hmem

/-- Soundness of `checkRoImgConforms`: discharges `RoImgConforms img M` by kernel evaluation. -/
public theorem RoImgConforms.of_check {img : RoCodeImage} {M : Module}
    (h : checkRoImgConforms img M.rodata = true) : RoImgConforms img M := by
  unfold checkRoImgConforms at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hRoLe, hnd⟩, hdefs⟩
  intro baseAddr hAlign hFit
  refine ⟨listNodup_nodup hnd,
    noRelocs_of_checkRoDefsInImg img img.rodataList M.rodata 0 hdefs, ?_⟩
  obtain ⟨R, hR⟩ := rodataMem_of_checkRoDefsInImg img baseAddr hAlign hFit hRoLe
    M.rodata 0 (Nat.zero_le _) hdefs
  simpa [RoCodeImage.roStateAt, RoCodeImage.roMemAt] using ⟨R, hR⟩

/-! ## 6. Relocated `.data.rel.ro` (`fnAddr` / `callInd`) Contracts & Layout Bridge -/

/-- Relocated SLRO conformance predicate matching `RoState.ConformsAt` without importing
`MainLinkGen`. -/
@[expose] public def RoConformsAt (M : Module) (ro : RoState) : Prop :=
  M.roNames.Nodup ∧ ∃ R : Mem 64 → Prop, (rodataMemAt ro.addr ro.codeAddr M.rodata ⋆ R) ro.mem

/-- Arch-free byte-buffer contract for a relocated SLRO + `fnAddr` + `callInd` exported function
under `(env, codeSpec)`. -/
@[expose] public def QbeCallSpecRoAt (M : Module) (env : RoState → Env)
    (codeSpec : RoState → CodeSpecEnv) (fn : Sym) (abi : NativeAbi) (dom : NativeDom)
    (post : NativePost) : Prop :=
  ∃ body : Func (nativeSig abi.args.toList) [i64],
    (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ M.fns ∧
    abi.scratchWellFormed = true ∧
    (∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true) ∧
    ∀ (ro : RoState), RoConformsAt M ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
          ro.mem.inter m = ∅ →
          Func.wpRoInd ro (env ro) (codeSpec ro) body (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)

public theorem QbeCallSpecRoAt.arenaDom_of_dom {M : Module} {env : RoState → Env}
    {codeSpec : RoState → CodeSpecEnv} {fn : Sym} {abi : NativeAbi} {dom : NativeDom}
    {post : NativePost} (h : QbeCallSpecRoAt M env codeSpec fn abi dom post)
    {ins : NativeInputs} (hdom : dom ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true := by
  obtain ⟨_, _, _, harena, _⟩ := h
  exact harena ins hdom

/-- Per-architecture closed relocated `.data.rel.ro` + `fnAddr` + `callInd` realization certificate
targeting `sem` (`Amd64.Native.byteSemRoRel` / `Arm64.Native.byteSemRoRel`). -/
public structure RealizationRoAt (sem : RoNativeSem) (M : Module)
    (env : RoState → Env) (codeSpec : RoState → CodeSpecEnv) where
  image : RoCodeImage
  exports : List Sym
  lift : ∀ {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost},
    fn ∈ exports → QbeCallSpecRoAt M env codeSpec fn abi dom post →
    image.Spec sem dom fn abi post

public theorem RealizationRoAt.exists_returns {sem : RoNativeSem} {M : Module}
    {env : RoState → Env} {codeSpec : RoState → CodeSpecEnv}
    (R : RealizationRoAt sem M env codeSpec) {fn : Sym} {abi : NativeAbi} {dom : NativeDom}
    {post : NativePost} (hfn : fn ∈ R.exports)
    (hspec : QbeCallSpecRoAt M env codeSpec fn abi dom post)
    {ins : NativeInputs} (hdom : dom ins = true) :
    ∃ obs, R.image.Returns sem fn abi ins obs ∧ post ins obs :=
  RoCodeImage.total_of_spec (R.lift hfn hspec) hdom

/-- Check that `r`'s 8-byte patch range `[r.offset, r.offset + 8)` is disjoint from `[lo, hi)`. -/
@[expose] public def relocDisjoint (r : RoReloc) (lo hi : Nat) : Bool :=
  decide (hi ≤ r.offset ∨ r.offset + 8 ≤ lo)

/-- Check that `r0` appears in `relocs` and no distinct relocation in `relocs` overlaps
`[r0.offset, r0.offset + 8)`. -/
@[expose] public def relocMatchesAt (relocs : List RoReloc) (r0 : RoReloc) : Bool :=
  relocs.any (fun r => decide (r = r0)) &&
  relocs.all (fun r => decide (r = r0) || relocDisjoint r r0.offset (r0.offset + 8))

/-- Decidable check that `items` starting at offset `pos` inside `img.rodataBytes` match
either verbatim unpatched bytes (`.bytes`/`.zero`, disjoint from all `img.roRelocs`) or a unique
64-bit relocation in `img.roRelocs` (`.fnPtr`/`.roPtr`). -/
@[expose] public def checkRoItemsInImg (img : RoCodeImage) (roBytes : List UInt8) :
    Nat → List RodataItem → Bool
  | _, [] => true
  | pos, .bytes d :: rest =>
    decide (pos + d.size ≤ roBytes.length) &&
    img.roRelocs.all (fun r => relocDisjoint r pos (pos + d.size)) &&
    ((roBytes.drop pos).take d.size == d.data.toList) &&
    checkRoItemsInImg img roBytes (pos + d.size) rest
  | pos, .zero n :: rest =>
    decide (pos + n ≤ roBytes.length) &&
    img.roRelocs.all (fun r => relocDisjoint r pos (pos + n)) &&
    ((roBytes.drop pos).take n == List.replicate n 0) &&
    checkRoItemsInImg img roBytes (pos + n) rest
  | pos, .fnPtr sym :: rest =>
    decide (pos + 8 ≤ roBytes.length) &&
    (img.entry? sym).isSome &&
    relocMatchesAt img.roRelocs { offset := pos, target := sym, addend := 0, isCode := true } &&
    checkRoItemsInImg img roBytes (pos + 8) rest
  | pos, .roPtr sym add :: rest =>
    decide (pos + 8 ≤ roBytes.length) &&
    (img.entry? sym).isNone &&
    (img.roEntry? sym).isSome &&
    relocMatchesAt img.roRelocs { offset := pos, target := sym, addend := add, isCode := false } &&
    checkRoItemsInImg img roBytes (pos + 8) rest

/-- Decidable check that `ds` appear in ascending non-overlapping order inside `img`'s
relocatable `.rodata`/`.data.rel.ro` tail with alignment dividing 4096 and matching items. -/
@[expose] public def checkRoDefsInImgAt (img : RoCodeImage) (roBytes : List UInt8) :
    Nat → List RodataDef → Bool
  | _, [] => true
  | cursor, d :: ds =>
    match img.roEntry? d.name with
    | none => false
    | some off =>
      let rel := off - img.rodataOff
      let sz := d.byteSize
      decide (0 < d.align ∧ 4096 % d.align = 0 ∧ off % d.align = 0 ∧
        img.rodataOff ≤ off ∧ cursor ≤ rel ∧ rel + sz ≤ roBytes.length) &&
      checkRoItemsInImg img roBytes rel d.items &&
      checkRoDefsInImgAt img roBytes (rel + sz) ds

/-- Decidable check that `img` conforms to relocatable `.rodata`/`.data.rel.ro` definitions `ds`
at every 4 KiB-aligned non-wrapping `baseAddr` (`extAddr = fun _ => none`). -/
@[expose] public def checkRoImgConformsAt (img : RoCodeImage) (ds : List RodataDef) : Bool :=
  decide (img.rodataOff ≤ img.text.size) &&
  listNodup (ds.map RodataDef.name) &&
  checkRoDefsInImgAt img img.rodataList 0 ds

/-- Proposition asserting `RoConformsAt M (img.roStateAtWith baseAddr (fun _ => none))` at every
4 KiB-aligned non-wrapping `baseAddr`. -/
@[expose] public def RoImgConformsAt (img : RoCodeImage) (M : Module) : Prop :=
  ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    RoConformsAt M (img.roStateAtWith baseAddr (fun _ => none))

private theorem list_take_drop_eq_of_getElem? {xs ys : List UInt8} {pos len : Nat}
    (_hfit : pos + len ≤ xs.length) (hylen : ys.length = len)
    (hget : ∀ j < len, xs[pos + j]? = ys[j]?) :
    (xs.drop pos).take len = ys := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < len
  · rw [List.getElem?_take_of_lt hj, List.getElem?_drop, hget j hj]
  · rw [List.getElem?_take, List.getElem?_eq_none (l := ys) (by omega)]; simp [hj]

private theorem list_take_drop_append {xs : List UInt8} {pos n1 n2 : Nat} :
    (xs.drop pos).take (n1 + n2) =
      (xs.drop pos).take n1 ++ (xs.drop (pos + n1)).take n2 := by
  rw [List.take_add, List.drop_drop]

private theorem roItems_evalBytesAt_of_check (img : RoCodeImage) (baseAddr : Int64) :
    ∀ (items : List RodataItem) (pos : Nat),
      checkRoItemsInImg img img.rodataList pos items = true →
      ∃ bs : List UInt8,
        RodataItem.listEvalBytesAt (img.roStateAtWith baseAddr (fun _ => none)).addr
          (img.roStateAtWith baseAddr (fun _ => none)).codeAddr items = some bs ∧
        ((img.roListAtWith baseAddr (fun _ => none)).drop pos).take
          (RodataItem.listByteSize items) = bs
  | [], _, _ => ⟨[], rfl, rfl⟩
  | .bytes d :: rest, pos, hchk => by
    unfold checkRoItemsInImg at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hfit, hdisj⟩, hbytes⟩, hrest⟩
    obtain ⟨bsRest, hevRest, hslRest⟩ := roItems_evalBytesAt_of_check img baseAddr rest
      (pos + d.size) hrest
    refine ⟨d.data.toList ++ bsRest, ?_, ?_⟩
    · change Option.bind (RodataItem.listEvalBytesAt _ _ rest)
          (fun rs => some (d.data.toList ++ rs)) =
        some (d.data.toList ++ bsRest)
      rw [hevRest]; rfl
    · change ((img.roListAtWith baseAddr (fun _ => none)).drop pos).take
          (d.size + RodataItem.listByteSize rest) = d.data.toList ++ bsRest
      rw [list_take_drop_append, hslRest]
      congr 1
      apply list_take_drop_eq_of_getElem? (by rw [img.roListAtWith_length]; exact hfit) rfl
      intro j hj
      have hj' : j < d.size := hj
      have hpat := patchRelocsAt_getElem?_disj img.rodataBytes img.roRelocs
        (img.resolveRelocAt (fun _ => none) baseAddr) (i := pos + j) fun r hr => by
          have hd := hdisj r hr
          simp only [relocDisjoint, decide_eq_true_eq] at hd
          omega
      change (patchRelocsAt img.rodataBytes img.roRelocs
        (img.resolveRelocAt (fun _ => none) baseAddr)).data.toList[pos + j]? = d.data.toList[j]?
      rw [hpat]
      change img.rodataList[pos + j]? = d.data.toList[j]?
      rw [← hbytes, List.getElem?_take_of_lt hj', List.getElem?_drop]
  | .zero n :: rest, pos, hchk => by
    unfold checkRoItemsInImg at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hfit, hdisj⟩, hbytes⟩, hrest⟩
    obtain ⟨bsRest, hevRest, hslRest⟩ := roItems_evalBytesAt_of_check img baseAddr rest
      (pos + n) hrest
    refine ⟨List.replicate n 0 ++ bsRest, ?_, ?_⟩
    · change Option.bind (RodataItem.listEvalBytesAt _ _ rest)
          (fun rs => some (List.replicate n 0 ++ rs)) =
        some (List.replicate n 0 ++ bsRest)
      rw [hevRest]; rfl
    · change ((img.roListAtWith baseAddr (fun _ => none)).drop pos).take
          (n + RodataItem.listByteSize rest) = List.replicate n 0 ++ bsRest
      rw [list_take_drop_append, hslRest]
      congr 1
      apply list_take_drop_eq_of_getElem? (by rw [img.roListAtWith_length]; exact hfit)
        (List.length_replicate)
      intro j hj
      have hpat := patchRelocsAt_getElem?_disj img.rodataBytes img.roRelocs
        (img.resolveRelocAt (fun _ => none) baseAddr) (i := pos + j) fun r hr => by
          have hd := hdisj r hr
          simp only [relocDisjoint, decide_eq_true_eq] at hd
          omega
      change (patchRelocsAt img.rodataBytes img.roRelocs
        (img.resolveRelocAt (fun _ => none) baseAddr)).data.toList[pos + j]? =
          (List.replicate n 0)[j]?
      rw [hpat]
      change img.rodataList[pos + j]? = (List.replicate n 0)[j]?
      rw [← hbytes, List.getElem?_take_of_lt hj, List.getElem?_drop]
  | .fnPtr sym :: rest, pos, hchk => by
    unfold checkRoItemsInImg at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hfit, hentSome⟩, hrelMatch⟩, hrest⟩
    cases hent : img.entry? sym with
    | none => rw [hent] at hentSome; cases hentSome
    | some fnOff =>
      obtain ⟨bsRest, hevRest, hslRest⟩ := roItems_evalBytesAt_of_check img baseAddr rest
        (pos + 8) hrest
      let addr : BitVec 64 := baseAddr.toBitVec + BitVec.ofNat 64 fnOff
      refine ⟨u64ToLeBytes addr ++ bsRest, ?_, ?_⟩
      · change Option.bind
            (((img.roStateAtWith baseAddr (fun _ => none)).codeAddr sym).map u64ToLeBytes)
            (fun bs => Option.bind (RodataItem.listEvalBytesAt _ _ rest)
              (fun rs => some (bs ++ rs))) =
          some (u64ToLeBytes addr ++ bsRest)
        rw [hevRest]
        simp only [RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt, hent, Option.map_some, addr]
        rfl
      · change ((img.roListAtWith baseAddr (fun _ => none)).drop pos).take
            (8 + RodataItem.listByteSize rest) = u64ToLeBytes addr ++ bsRest
        rw [list_take_drop_append, hslRest]
        congr 1
        let r0 : RoReloc := { offset := pos, target := sym, addend := 0, isCode := true }
        unfold relocMatchesAt at hrelMatch
        simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hrelMatch
        obtain ⟨⟨r1, hr1Mem, hr1Eq⟩, hrelAll⟩ := hrelMatch
        have hmem : r0 ∈ img.roRelocs := by rwa [hr1Eq] at hr1Mem
        have hres : img.resolveRelocAt (fun _ => none) baseAddr r0.isCode r0.target =
            some addr := by
          simp [RoCodeImage.resolveRelocAt, RoCodeImage.codeAddrAt, r0, hent, addr]
        apply list_take_drop_eq_of_getElem? (by rw [img.roListAtWith_length]; exact hfit)
          (by dsimp only [u64ToLeBytes]; rfl)
        intro j hj
        have hhit := patchRelocsAt_getElem?_hit img.rodataBytes img.roRelocs
          (img.resolveRelocAt (fun _ => none) baseAddr) (r0 := r0) (addr := addr) (j := j)
          hmem hfit hj hres
          fun r hr hne => by
            rcases hrelAll r hr with heq | hdisj
            · exact absurd heq hne
            · simp only [relocDisjoint, decide_eq_true_eq] at hdisj; dsimp only [r0]; omega
        simpa [RoCodeImage.roListAtWith, RoCodeImage.roBytesAtWith, r0, Int64.toBitVec_zero,
          BitVec.add_zero] using hhit
  | .roPtr sym add :: rest, pos, hchk => by
    unfold checkRoItemsInImg at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hfit, hentNone⟩, hroSome⟩, hrelMatch⟩, hrest⟩
    cases hent : img.entry? sym with
    | some _ => rw [hent] at hentNone; cases hentNone
    | none =>
      cases hro : img.roEntry? sym with
      | none => rw [hro] at hroSome; cases hroSome
      | some roOff =>
        obtain ⟨bsRest, hevRest, hslRest⟩ := roItems_evalBytesAt_of_check img baseAddr rest
          (pos + 8) hrest
        let addr : BitVec 64 := baseAddr.toBitVec + BitVec.ofNat 64 roOff
        refine ⟨u64ToLeBytes (addr + add.toBitVec) ++ bsRest, ?_, ?_⟩
        · change Option.bind
              (((img.roStateAtWith baseAddr (fun _ => none)).addr sym).map
                fun p => u64ToLeBytes (p + add.toBitVec))
              (fun bs => Option.bind (RodataItem.listEvalBytesAt _ _ rest)
                (fun rs => some (bs ++ rs))) =
            some (u64ToLeBytes (addr + add.toBitVec) ++ bsRest)
          rw [hevRest]
          simp only [RoCodeImage.roStateAtWith, hro, Option.map_some, addr]
          rfl
        · change ((img.roListAtWith baseAddr (fun _ => none)).drop pos).take
              (8 + RodataItem.listByteSize rest) = u64ToLeBytes (addr + add.toBitVec) ++ bsRest
          rw [list_take_drop_append, hslRest]
          congr 1
          let r0 : RoReloc := { offset := pos, target := sym, addend := add, isCode := false }
          unfold relocMatchesAt at hrelMatch
          simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hrelMatch
          obtain ⟨⟨r1, hr1Mem, hr1Eq⟩, hrelAll⟩ := hrelMatch
          have hmem : r0 ∈ img.roRelocs := by rwa [hr1Eq] at hr1Mem
          have hres : img.resolveRelocAt (fun _ => none) baseAddr r0.isCode r0.target =
              some addr := by
            simp [RoCodeImage.resolveRelocAt, r0, hro, addr]
          apply list_take_drop_eq_of_getElem? (by rw [img.roListAtWith_length]; exact hfit)
            (by dsimp only [u64ToLeBytes]; rfl)
          intro j hj
          have hhit := patchRelocsAt_getElem?_hit img.rodataBytes img.roRelocs
            (img.resolveRelocAt (fun _ => none) baseAddr) (r0 := r0) (addr := addr) (j := j)
            hmem hfit hj hres
            fun r hr hne => by
              rcases hrelAll r hr with heq | hdisj
              · exact absurd heq hne
              · simp only [relocDisjoint, decide_eq_true_eq] at hdisj; dsimp only [r0]; omega
          simpa [RoCodeImage.roListAtWith, RoCodeImage.roBytesAtWith, r0] using hhit

private theorem rodataMemAt_of_checkRoDefsInImgAt (img : RoCodeImage) (baseAddr : Int64)
    (hAlign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hFit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hRoLe : img.rodataOff ≤ img.text.size) :
    ∀ (ds : List RodataDef) (cursor : Nat),
      cursor ≤ (img.roListAtWith baseAddr (fun _ => none)).length →
      checkRoDefsInImgAt img img.rodataList cursor ds = true →
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      ∃ R, (rodataMemAt ro.addr ro.codeAddr ds ⋆ R)
        (((img.roListAtWith baseAddr (fun _ => none)).drop cursor).At
          (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor)))
  | [], cursor, _, _ =>
    ⟨Eq (((img.roListAtWith baseAddr (fun _ => none)).drop cursor).At
      (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))), by
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      rw [show rodataMemAt ro.addr ro.codeAddr [] = emp from rfl, emp_sep]⟩
  | d :: ds, cursor, hcurLe, hchk => by
    unfold checkRoDefsInImgAt at hchk
    cases hoff : img.roEntry? d.name with
    | none => simp [hoff] at hchk
    | some off =>
      rw [hoff] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨halPos, h4kDvd, hoffDvd, hgeRo, hcurRel, hrelEnd⟩, hitems⟩, hrest⟩
      let rel := off - img.rodataOff
      let sz := d.byteSize
      let patched := img.roListAtWith baseAddr (fun _ => none)
      have hpatLen : patched.length = img.rodataList.length := img.roListAtWith_length _ _
      have hroLen : img.rodataList.length = img.text.size - img.rodataOff :=
        rodataList_length img hRoLe
      have hdropLen : (patched.drop cursor).length = patched.length - cursor := List.length_drop
      have hfitDrop : (patched.drop cursor).length ≤ 2 ^ 64 := by omega
      have hpadLe : rel - cursor ≤ (patched.drop cursor).length := by omega
      have hsplit1 := list_at_split_drop
        (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor)) hpadLe hfitDrop
      have hdrop2 : (patched.drop cursor).drop (rel - cursor) = patched.drop rel := by
        rw [List.drop_drop, show cursor + (rel - cursor) = rel by omega]
      rw [hdrop2] at hsplit1
      have hfit2 : (patched.drop rel).length ≤ 2 ^ 64 := by rw [List.length_drop]; omega
      have hszLe : sz ≤ (patched.drop rel).length := by rw [List.length_drop]; omega
      have hsplit2 := list_at_split_drop
        (baseAddr.toBitVec + BitVec.ofNat 64 off) hszLe hfit2
      obtain ⟨bs, hevBs, hslBs⟩ := roItems_evalBytesAt_of_check img baseAddr d.items rel hitems
      change (patched.drop rel).take sz = bs at hslBs
      rw [hslBs, List.drop_drop] at hsplit2
      have hbase1 :
          (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor)) +
            BitVec.ofNat 64 (rel - cursor) =
          baseAddr.toBitVec + BitVec.ofNat 64 off := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      have hbase2 :
          (baseAddr.toBitVec + BitVec.ofNat 64 off) + BitVec.ofNat 64 sz =
          baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + (rel + sz)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [hbase1] at hsplit1
      rw [hbase2] at hsplit2
      obtain ⟨Rrest, hRrest⟩ :=
        rodataMemAt_of_checkRoDefsInImgAt img baseAddr hAlign hFit hRoLe ds (rel + sz)
          (show rel + sz ≤ patched.length by omega) hrest
      have hpAddr : (img.roStateAtWith baseAddr (fun _ => none)).addr d.name =
          some (baseAddr.toBitVec + BitVec.ofNat 64 off) := by
        simp [RoCodeImage.roStateAtWith, hoff]
      have hpToNat : (baseAddr.toBitVec + BitVec.ofNat 64 off).toNat =
          baseAddr.toUInt64.toNat + off := by
        have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hdvdP : d.align ∣ (baseAddr.toBitVec + BitVec.ofNat 64 off).toNat := by
        rw [hpToNat]
        exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h4kDvd)
          (Nat.dvd_of_mod_eq_zero hAlign)) (Nat.dvd_of_mod_eq_zero hoffDvd)
      have hltP : (baseAddr.toBitVec + BitVec.ofNat 64 off).toNat + d.byteSize < 2 ^ 64 := by
        rw [hpToNat]; omega
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      have hcomb1 : (Eq (bs.At (baseAddr.toBitVec + BitVec.ofNat 64 off)) ⋆
          (rodataMemAt ro.addr ro.codeAddr ds ⋆ Rrest))
          ((patched.drop rel).At (baseAddr.toBitVec + BitVec.ofNat 64 off)) :=
        sep_mono_r (fun _ he => he ▸ hRrest) hsplit2
      have hcomb2 : (Eq (((patched.drop cursor).take (rel - cursor)).At
            (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) ⋆
          (Eq (bs.At (baseAddr.toBitVec + BitVec.ofNat 64 off)) ⋆
            (rodataMemAt ro.addr ro.codeAddr ds ⋆ Rrest)))
          ((patched.drop cursor).At
            (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) :=
        sep_mono_r (fun _ he => he ▸ hcomb1) hsplit1
      have hreassoc :
          ((Eq (bs.At (baseAddr.toBitVec + BitVec.ofNat 64 off)) ⋆
              rodataMemAt ro.addr ro.codeAddr ds) ⋆
            (Eq (((patched.drop cursor).take (rel - cursor)).At
              (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) ⋆ Rrest))
          ((patched.drop cursor).At
            (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) :=
        sep_cast hcomb2 (by ac_rfl)
      refine ⟨Eq (((patched.drop cursor).take (rel - cursor)).At
          (baseAddr.toBitVec + BitVec.ofNat 64 (img.rodataOff + cursor))) ⋆ Rrest, ?_⟩
      exact sep_mono (fun _ hm => ⟨baseAddr.toBitVec + BitVec.ofNat 64 off, bs,
        hpAddr, hevBs, halPos, hdvdP, hltP, hm⟩) hreassoc

/-- Soundness of `checkRoImgConformsAt`: discharges `RoImgConformsAt img M` by kernel evaluation. -/
public theorem RoImgConformsAt.of_check {img : RoCodeImage} {M : Module}
    (h : checkRoImgConformsAt img M.rodata = true) : RoImgConformsAt img M := by
  unfold checkRoImgConformsAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hRoLe, hnd⟩, hdefs⟩
  intro baseAddr hAlign hFit
  refine ⟨listNodup_nodup hnd, ?_⟩
  obtain ⟨R, hR⟩ := rodataMemAt_of_checkRoDefsInImgAt img baseAddr hAlign hFit hRoLe
    M.rodata 0 (Nat.zero_le _) hdefs
  simpa [RoCodeImage.roStateAtWith, RoCodeImage.roMemAtWith] using ⟨R, hR⟩

end LeanQbe.T.Native
