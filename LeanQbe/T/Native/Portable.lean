module

public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Module
import LeanQbe.T.WPLemmas

/-!
# Arch-Free Native Procedures (`LeanQbe.T.Native.Portable`)

The portable common denominator of in-process native execution: zero ISA imports, `0` `@[extern]`,
`0` custom axioms, `<= std3`. One object and one judgment are shared by every architecture:

- `QbeUnit`: a verified QBE module (`ModuleOk env mod`), the unit of compilation and of `mmap`.
- `QbeCallSpec U fn abi dom post`: the QBE-level contract of one exported function over byte
  buffers. For every `dom`-admitted input and every arena laid out as the loader lays it out,
  `Func.wp` of the function body returns a word `rc` and final scratch outputs `outs`
  (`ArenaReadsOuts`) with `post ins ⟨rc, outs⟩` and never exits.
- `NativeProc`: `QbeUnit` + entry name + ABI + domain + postcondition + a proof of `QbeCallSpec`.
- `NativeProc.Returns P ins obs`: THE observation judgment. Arch-free, `Prop`-only, domain-gated
  strongest postcondition: `obs` satisfies every postcondition provable for `P`'s function.
  `NativeProc.post_of_returns` eliminates it.
- `Realization sem U`: the per-architecture certificate that one loaded image realizes every
  export of `U` under the closed machine semantics `sem`, parametrically in the postcondition.
  `sem` is the architecture's pinned byte-fetching semantics (`Amd64.Native.byteSem` /
  `Arm64.Native.byteSem`), so the type names the pin with no `host` parameter in the trusted
  statement.
  `Realization.returns`: every return value the machine semantics admits is a true `Returns`.
  `Realization.consistent`: a realized procedure has no vacuous contract on an admitted input,
  so `Returns` is satisfiable there (`Realization.exists_returns`).

## Trusted definitions

An observation axiom `P.Returns ins rc` means what §1 says and nothing else: `QbeUnit`,
`nativeSig`, `nativeArgs`, `QbeCallSpec`, `NativeProc`, `NativeProc.Returns` (plus `Func.wp`,
`ModuleOk`, the arena predicates of `Arena.lean`, and the type `Realization sem U`, whose
parameter `sem` names the pinned host-free machine semantics). Everything from §2 on is a
kernel-checked consequence.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Trusted Definitions -/

/-- A verified QBE module: the unit of compilation and of `mmap`. -/
public structure QbeUnit where
  /-- The QBE module. -/
  mod : Module
  /-- Contracts of the module's functions. -/
  env : Env
  /-- Every function body satisfies its contract in `env` (acyclic call graph, unique names). -/
  modOk : ModuleOk env mod

/-- QBE parameter signature of a native entry point: one `i64` per register argument. -/
@[expose] public def nativeSig (args : List NativeArg) : List Ty :=
  args.map fun _ => i64

/-- QBE argument values of a native call: each register argument evaluated against the input
buffers `inBufs` and scratch buffers `scrBufs` (pointer or length of a buffer, or an immediate). -/
@[expose] public def nativeArgs (inBufs scrBufs : List (BitVec 64 × List UInt8)) :
    (args : List NativeArg) → Tup Val (nativeSig args)
  | [] => ()
  | a :: rest => (evalNativeArg inBufs scrBufs a, nativeArgs inBufs scrBufs rest)

/-- Arch-free contract of exported function `fn` of `U` over byte buffers.

`U.mod` defines `fn` with one `i64` parameter per `abi` argument and one `i64` result; `abi`
references only scratch buffers and output slices it declares; `dom` admits only inputs the loader
can lay out (`nativeArenaDom`: buffer counts fit `abi`, input plus scratch bytes `≤ 2^40`); and
for every admitted `ins`, every placement of the input buffers (`inBufs`, holding exactly `ins`)
and zero-filled scratch buffers (`scrBufs`, sized by `abi.scratch`) at non-wrapping addresses,
running the body from a memory `m` that consists of exactly those buffers returns a word `rc` and
final memory `m'` reading `outs` (`ArenaReadsOuts m' scrBufs abi.outs outs`) with
`post ins ⟨rc, outs⟩` and never takes an abnormal exit. -/
@[expose] public def QbeCallSpec (U : QbeUnit) (fn : Sym) (abi : NativeAbi) (dom : NativeDom)
    (post : NativePost) : Prop :=
  ∃ body : Func (nativeSig abi.args.toList) [i64],
    (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ U.mod.fns ∧
    abi.scratchWellFormed = true ∧
    (∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true) ∧
    ∀ ins, dom ins = true → ∀ inBufs scrBufs,
      ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
      ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        Func.wp U.env body (nativeArgs inBufs scrBufs abi.args.toList) m
          (fun rets m' => ∃ outs : NativeOutputs,
            ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
          (fun _ _ _ _ => False)

/-- A verified native procedure: one exported function of a verified QBE module together with
its byte-buffer ABI, decidable input domain, postcondition, and contract proof. Arch-free: the
same term serves every architecture. -/
public structure NativeProc where
  unit : QbeUnit
  fn : Sym
  abi : NativeAbi
  dom : NativeDom
  post : NativePost
  spec : QbeCallSpec unit fn abi dom post

/-- **The observation judgment.** A native run of `P` on the admitted input `ins` produced
observation `obs` (`rc` and read-back scratch outputs `outs`): `obs` satisfies every postcondition
that can be proved for `P`'s function, ABI and domain.

Arch-free and `Prop`-only. The `dom` conjunct keeps out-of-domain inputs out of the judgment;
on admitted inputs of a realized procedure `Realization.consistent` rules out the vacuous
postcondition, and `Realization.returns` shows the judgment true of every machine-level run. -/
@[expose] public def NativeProc.Returns (P : NativeProc) (ins : NativeInputs) (obs : NativeObs) :
    Prop :=
  P.dom ins = true ∧ ∀ post', QbeCallSpec P.unit P.fn P.abi P.dom post' → post' ins obs

/-- Per-architecture certificate: under the closed machine semantics `sem`, the loaded `image`
realizes every function in `exports` of `U`. `sem` is the architecture's pinned host-free
byte-fetching semantics (`Amd64.Native.byteSem` / `Arm64.Native.byteSem`), so the type
`Realization sem U` names the pin with no `host` field. `lift` is parametric in the ABI, domain
and postcondition, so one realization serves every `NativeProc` over `U`. -/
public structure Realization (sem : NativeSem) (U : QbeUnit) where
  image : CodeImage
  exports : List Sym
  lift : ∀ {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost},
    fn ∈ exports → QbeCallSpec U fn abi dom post → image.Spec sem dom fn abi post

/-- Kernel-evaluated export membership check. Its `BEq String` instance is fixed here. -/
@[expose] public def exported (fn : Sym) (es : List Sym) : Bool := es.contains fn

public theorem mem_of_exported {fn : Sym} {es : List Sym} (h : exported fn es = true) : fn ∈ es :=
  List.mem_of_elem_eq_true h

/-! ## 2. Elimination, Soundness and Consistency of `Returns` -/

/-- Eliminate an observation: the observed `obs` satisfies `P`'s own postcondition. -/
public theorem NativeProc.post_of_returns {P : NativeProc} {ins : NativeInputs} {obs : NativeObs}
    (h : P.Returns ins obs) : P.post ins obs :=
  h.2 _ P.spec

public theorem NativeProc.dom_of_returns {P : NativeProc} {ins : NativeInputs} {obs : NativeObs}
    (h : P.Returns ins obs) : P.dom ins = true :=
  h.1

/-- Every `dom`-admitted input lies in the default length-only arena domain. -/
public theorem QbeCallSpec.arenaDom_of_dom {U : QbeUnit} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (h : QbeCallSpec U fn abi dom post)
    {ins : NativeInputs} (hdom : dom ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true := by
  obtain ⟨_, _, _, harena, _⟩ := h
  exact harena ins hdom

/-- Every `dom`-admitted input fits the ABI's buffer counts. -/
public theorem QbeCallSpec.abi_wellFormed_of_dom {U : QbeUnit} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (h : QbeCallSpec U fn abi dom post)
    {ins : NativeInputs} (hdom : dom ins = true) : abi.wellFormed ins.size = true :=
  NativeAbi.wellFormed_of_guardDom (h.arenaDom_of_dom hdom)

public theorem QbeCallSpec.scratchWellFormed {U : QbeUnit} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (h : QbeCallSpec U fn abi dom post) :
    abi.scratchWellFormed = true := by
  obtain ⟨_, _, hscr, _⟩ := h
  exact hscr

/-- **Soundness of minting.** If `R` realizes `P`'s unit and exports `P.fn`, then every
observation `obs` that the machine semantics admits for the loaded image on an admitted input is
a true `P.Returns ins obs`. -/
public theorem Realization.returns {sem : NativeSem} {P : NativeProc}
    (R : Realization sem P.unit) (hfn : P.fn ∈ R.exports)
    {ins : NativeInputs} {obs : NativeObs} (hdom : P.dom ins = true)
    (r : R.image.Returns sem P.fn P.abi ins obs) : P.Returns ins obs :=
  ⟨hdom, fun _ h => CodeImage.post_of_returns (R.lift hfn h) hdom r⟩

/-- **Consistency.** A realized procedure has no vacuous contract on any admitted input: the
impredicative quantifier in `P.Returns ins obs` never ranges over a proof of the `False`
postcondition when `P.dom ins = true`. From `wp_total`. -/
public theorem Realization.consistent {sem : NativeSem} {P : NativeProc}
    (R : Realization sem P.unit) (hfn : P.fn ∈ R.exports)
    {ins : NativeInputs} (hdom : P.dom ins = true) :
    ¬ QbeCallSpec P.unit P.fn P.abi P.dom (fun _ _ => False) :=
  fun h => CodeImage.domOk_not_spec_false hdom (R.lift hfn h)

/-- Per-input consistency: no contract of a realized procedure excludes an admitted input. -/
public theorem Realization.consistent_input {sem : NativeSem} {P : NativeProc}
    (R : Realization sem P.unit) (hfn : P.fn ∈ R.exports)
    {ins : NativeInputs} (hdom : P.dom ins = true) :
    ¬ QbeCallSpec P.unit P.fn P.abi P.dom (fun ins' _ => ins' ≠ ins) :=
  fun h => CodeImage.domOk_consistent hdom (R.lift hfn h)

/-- Totality: on every admitted input the machine semantics has a run, and its observation is
a `P.Returns` observation satisfying `P.post`. -/
public theorem Realization.exists_returns {sem : NativeSem} {P : NativeProc}
    (R : Realization sem P.unit) (hfn : P.fn ∈ R.exports)
    {ins : NativeInputs} (hdom : P.dom ins = true) :
    ∃ obs, R.image.Returns sem P.fn P.abi ins obs ∧
      P.Returns ins obs ∧ P.post ins obs := by
  obtain ⟨obs, hret, _⟩ := CodeImage.exists_returns_of_spec (R.lift hfn P.spec) hdom
  have h := R.returns hfn hdom hret
  exact ⟨obs, hret, h, NativeProc.post_of_returns h⟩

/-! ## 3. Monotonicity and Weakening -/

/-- Postcondition monotonicity of `QbeCallSpec` on admitted inputs (from `wp_mono`). -/
public theorem QbeCallSpec.mono {U : QbeUnit} {fn : Sym} {abi : NativeAbi} {dom : NativeDom}
    {post post' : NativePost}
    (himpl : ∀ ins obs, dom ins = true → post ins obs → post' ins obs)
    (h : QbeCallSpec U fn abi dom post) : QbeCallSpec U fn abi dom post' := by
  obtain ⟨body, hmem, hsw, hwf, hwp⟩ := h
  refine ⟨body, hmem, hsw, hwf, fun ins hdom inBufs scrBufs hin hscr hnwi hnws m hm => ?_⟩
  exact wp_mono (fun (rets : Tup Val [i64]) _ ⟨outs, houts, hq⟩ =>
      ⟨outs, houts, himpl ins ⟨rets.1, outs⟩ hdom hq⟩)
    (fun _ _ _ _ hx => hx) _ m (hwp ins hdom inBufs scrBufs hin hscr hnwi hnws m hm)

/-- Weaken a `NativeProc`'s postcondition on admitted inputs. -/
@[expose] public def NativeProc.weaken (P : NativeProc) {post' : NativePost}
    (himpl : ∀ ins obs, P.dom ins = true → P.post ins obs → post' ins obs) : NativeProc :=
  { P with post := post', spec := P.spec.mono himpl }

/-- `Returns` does not depend on the stated postcondition, only on function, ABI and domain. -/
public theorem NativeProc.returns_weaken_iff (P : NativeProc) {post' : NativePost}
    (himpl : ∀ ins obs, P.dom ins = true → P.post ins obs → post' ins obs)
    (ins : NativeInputs) (obs : NativeObs) :
    (P.weaken himpl).Returns ins obs ↔ P.Returns ins obs :=
  Iff.rfl

/-! ## 4. Contract-Environment Form of `QbeCallSpec` (Bridge to Compiler Certificates) -/

/-- `QbeCallSpec` with the body triple replaced by the contract `Γ fn` of an environment: the
shape consumed by the compiler's `legalEnv`-based native-spec theorems. -/
@[expose] public def QbeCallSpecIn (Γ : Env) (M : Module) (fn : Sym) (abi : NativeAbi)
    (dom : NativeDom) (post : NativePost) : Prop :=
  (∃ f ∈ M.fns, f.sig = (fn, nativeSig abi.args.toList, [i64])) ∧
  abi.scratchWellFormed = true ∧
  (∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true) ∧
  ∀ ins, dom ins = true → ∀ inBufs scrBufs,
    ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
    ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
    ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
      Γ fn (nativeSig abi.args.toList) [i64] (nativeArgs inBufs scrBufs abi.args.toList) m
        (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False)

/-- `U.env` extended with the body semantics of every function of `U.mod`. -/
@[expose] public def QbeUnit.bodyEnv (U : QbeUnit) : Env :=
  fun g as bs xs m Q X => U.env g as bs xs m Q X ∨
    ∃ body : Func as bs, (⟨g, as, bs, body⟩ : Fn) ∈ U.mod.fns ∧ Func.wp U.env body xs m Q X

private theorem fn_eq_of_name_eq : ∀ {fns : List Fn}, (fns.map Fn.name).Nodup →
    ∀ {f g : Fn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | _ :: _, hnd, f, g, hf, hg, hnm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd hnm.symm (hnd.1 g hg')
    · exact absurd hnm (hnd.1 f hf')
    · exact fn_eq_of_name_eq hnd.2 hf' hg' hnm

/-- `U.bodyEnv` is again a sound contract environment for `U.mod`. -/
public theorem QbeUnit.bodyEnv_ok (U : QbeUnit) : ModuleOk U.bodyEnv U.mod := by
  refine ⟨U.modOk.nodup, fun pre fn post hsplit => ?_⟩
  obtain ⟨hwf, hcalls, hwp⟩ := U.modOk.fnsOk pre fn post hsplit
  refine ⟨hwf, hcalls, fun xs m Q X hΓ => ?_⟩
  have hle : ∀ g as bs ys m' P E, U.env g as bs ys m' P E → U.bodyEnv g as bs ys m' P E :=
    fun _ _ _ _ _ _ _ h => Or.inl h
  rcases hΓ with hΓ | ⟨body, hmem, hbody⟩
  · exact wp_env_mono hle _ m (hwp xs m Q X hΓ)
  · have hfn : fn ∈ U.mod.fns := hsplit ▸ List.mem_append_right _ List.mem_cons_self
    have hnd : (U.mod.fns.map Fn.name).Nodup := (List.nodup_append.mp U.modOk.nodup).1
    have hb : body = fn.body := by
      have heq := fn_eq_of_name_eq hnd hmem hfn rfl
      cases fn
      simpa using heq
    exact hb ▸ wp_env_mono hle _ m hbody

/-- The unit `U` re-packaged over `U.bodyEnv`. -/
@[expose] public def QbeUnit.withBodies (U : QbeUnit) : QbeUnit :=
  ⟨U.mod, U.bodyEnv, U.bodyEnv_ok⟩

/-- Every `QbeCallSpec` is a contract of the sound environment `U.bodyEnv`. -/
public theorem QbeCallSpec.toIn {U : QbeUnit} {fn : Sym} {abi : NativeAbi} {dom : NativeDom}
    {post : NativePost} (h : QbeCallSpec U fn abi dom post) :
    QbeCallSpecIn U.bodyEnv U.mod fn abi dom post := by
  obtain ⟨body, hmem, hsw, hwf, hwp⟩ := h
  exact ⟨⟨_, hmem, rfl⟩, hsw, hwf, fun ins hdom inBufs scrBufs hin hscr hnwi hnws m hm =>
    Or.inr ⟨body, hmem, hwp ins hdom inBufs scrBufs hin hscr hnwi hnws m hm⟩⟩

/-- A contract stated in `U.env` itself is a `QbeCallSpec` (via `U.modOk`). -/
public theorem QbeCallSpec.ofIn {U : QbeUnit} {fn : Sym} {abi : NativeAbi} {dom : NativeDom}
    {post : NativePost} (h : QbeCallSpecIn U.env U.mod fn abi dom post) :
    QbeCallSpec U fn abi dom post := by
  obtain ⟨⟨f, hmem, hsig⟩, hsw, hwf, hΓ⟩ := h
  obtain ⟨name, as, rs, body⟩ := f
  simp only [Fn.sig, Prod.mk.injEq] at hsig
  obtain ⟨rfl, rfl, rfl⟩ := hsig
  obtain ⟨pre, post', hsplit⟩ := List.mem_iff_append.mp hmem
  exact ⟨body, hmem, hsw, hwf, fun ins hdom inBufs scrBufs hin hscr hnwi hnws m hm =>
    (U.modOk.fnsOk pre _ post' hsplit).2.2 _ m _ _
      (hΓ ins hdom inBufs scrBufs hin hscr hnwi hnws m hm)⟩

/-! ## 5. Kernel-Fast Default Domain on `SizedBytes` Inputs -/

/-- The inputs denoted by an array of `SizedBytes` literals. -/
@[expose] public def sizedInputs (bs : Array SizedBytes) : NativeInputs :=
  bs.map SizedBytes.toList

/-- The read-back scratch outputs denoted by an array of `SizedBytes` literals. -/
@[expose] public def sizedOutputs (bs : Array SizedBytes) : NativeOutputs :=
  bs.map SizedBytes.toList

/-- Length-only evaluation of the default domain `nativeArenaDom` on `SizedBytes` literals: it
reads the `len` fields only and never decodes a byte. -/
@[expose] public def nativeArenaDomSized (abi : NativeAbi) (bs : Array SizedBytes)
    (maxBytes : Nat := maxNativeArenaBytes) : Bool :=
  abi.wellFormed bs.size &&
    decide ((bs.toList.map SizedBytes.len).sum + abi.scratch.toList.sum ≤ maxBytes)

/-- **Kernel-fast domain check**: on `SizedBytes` inputs the default length-only domain
`nativeArenaDom` equals its length-only evaluation, whatever the literals contain. -/
public theorem nativeArenaDom_sizedInputs (abi : NativeAbi) (bs : Array SizedBytes)
    (maxBytes : Nat) :
    nativeArenaDom abi maxBytes (sizedInputs bs) = nativeArenaDomSized abi bs maxBytes := by
  have hlen : (sizedInputs bs).toList.map List.length = bs.toList.map SizedBytes.len := by
    simp [sizedInputs, List.map_map, Function.comp_def, SizedBytes.toList_length]
  simp only [nativeArenaDom, NativeAbi.guardDom, nativeArenaDomSized, hlen]
  simp [sizedInputs]

/-- The form the hook uses: a length-only kernel evaluation admits the `SizedBytes` inputs. -/
public theorem nativeArenaDom_of_sized {abi : NativeAbi} {bs : Array SizedBytes}
    {maxBytes : Nat} (h : nativeArenaDomSized abi bs maxBytes = true) :
    nativeArenaDom abi maxBytes (sizedInputs bs) = true :=
  (nativeArenaDom_sizedInputs abi bs maxBytes).trans h

/-! ## 6. Satisfiability of the Arena Hypotheses -/

/-- Every input admitted by the default domain has an arena as `QbeCallSpec` quantifies it:
buffers holding exactly the inputs, zero-filled scratch, no address wraparound, and a memory
consisting of exactly those buffers. So the hypotheses of `QbeCallSpec` are never vacuous. -/
public theorem exists_arena_of_nativeArenaDom {abi : NativeAbi} {maxBytes : Nat}
    (hmax : maxBytes ≤ maxNativeArenaBytes) {ins : NativeInputs}
    (hdom : nativeArenaDom abi maxBytes ins = true) :
    ∃ (inBufs scrBufs : List (BitVec 64 × List UInt8)) (m : Mem 64),
      ArenaMatchesInputs inBufs ins ∧ ArenaMatchesScratch scrBufs abi.scratch ∧
      ArenaNoWrap inBufs ∧ ArenaNoWrap scrBufs ∧ (arenaMem inBufs ⋆ arenaMem scrBufs) m := by
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbi.extra_of_guardDom hdom; simpa using hx
  unfold maxNativeArenaBytes at hmax
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let scrPtr0 : BitVec 64 := 0x1000#64 + BitVec.ofNat 64 inList.flatten.length
  have hscrFlat : scrList.flatten.length = abi.scratch.toList.sum := by
    rw [list_flatten_length_eq_sum]; simp [scrList, List.map_map, Function.comp_def]
  have hinFlat : inList.flatten.length = (ins.toList.map List.length).sum :=
    list_flatten_length_eq_sum inList
  have hpay : (inList ++ scrList).flatten.length ≤ 2 ^ 40 := by
    simp only [List.flatten_append, List.length_append]; omega
  have hmem : (arenaMem (layoutBufs 0x1000#64 inList) ⋆ arenaMem (layoutBufs scrPtr0 scrList))
      ((inList ++ scrList).flatten.At 0x1000#64) := by
    have h1 := layoutBufs_arenaMem 0x1000#64 (inList ++ scrList) (by omega)
    rwa [layoutBufs_append, arenaMem_append] at h1
  have hscrPtr0 : scrPtr0.toNat = 0x1000 + inList.flatten.length := by
    change (0x1000#64 + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨layoutBufs 0x1000#64 inList, layoutBufs scrPtr0 scrList, _, ?_, ?_, ?_, ?_, hmem⟩
  · exact ⟨by simp [inList, layoutBufs_length], fun i hi => by
      have h := layoutBufs_getElem_snd 0x1000#64 inList i (by simpa [inList] using hi)
      simpa [inList] using h⟩
  · exact ⟨by simp [scrList, layoutBufs_length], fun j hj => by
      have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
      simpa [scrList] using h⟩
  · exact layoutBufs_noWrap 0x1000#64 inList (by
      change 0x1000 + inList.flatten.length < 2 ^ 64; omega)
  · exact layoutBufs_noWrap scrPtr0 scrList (by rw [hscrPtr0]; omega)

end LeanQbe.T.Native
