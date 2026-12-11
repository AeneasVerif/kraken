/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.DetBridgeLemmas
public import LeanQbe.T.FastInterp.LayoutLemmas
public import LeanQbe.T.FastInterp.Realization
public import LeanQbe.T.FastInterp.SlotAllocLemmas
public import LeanQbe.T.Native.InterpCodec

/-!
# Verified `Pack64` FastInterp Bridge for `LeanQbe.Attest` (`FastInterp.AttestBridge`)

Non-TCB bridge (`0` custom axioms, `<= std3`, zero `Lean` meta imports, zero `evalExpr`,
`M3`-clean) connecting `LeanQbe.Attest`'s `.interp` path to verified `Pack64` execution
(`Verified6.slotAlloc.fuse.pack64`):

1. **`canon3BufAbi` & `canon3BufNoOutAbi` equivalence bridges (`<= std3`):**
   - `pack64_eq_interpFlatCallBA_of_func`, `pack64_opt_eq_interpFlatCallBA_of_func`, and
     `pack64_eq_interpFlatNatResult_of_func`: wraps
     `DetBridgeLemmas.runFastInterp_eq_interpFlatCallBA_of_func` and `runFastInterpPacked_eq`
     (including `Verified6.slotAllocFuse.pack64`) to prove that `Pack64` returns the exact
     `(rc, outs)` observed by `interpFlatCallBA` / `interpFlatNatResult`.
   - `Spec6At.ofQbeCallSpecNoOut`, `pack64_noOut_qbeCallSpec_post`, and
     `pack64_noOut_eq_interpFlatCallBA_of_func`: extends the zero-axiom bridge to `outs := #[]`
     6-arg procedures such as `LratBytes.lratProc`.
   - `Spec6At.ofQbeCallSpecAtFn` & `Spec6At.ofQbeCallSpecNoOutAtFn` + poly variants: transport
     `QbeCallSpec` onto a concrete `fn ∈ U.mod.fns` without `Classical.choose`.
2. **Pre-compiled runtime `FastInterpUnitEntry` cache & `pack64InterpHook` dispatch:**
   - `registerFastInterpUnit` compiles `FastInterpRealization.compile` once per `QbeUnit` and
     registers a `FastInterpUnitEntry` (`CompiledProgram`) covering all exported symbols,
     `0..6`-arg `NativeAbi`s, and dynamic scratch capacities.
   - `pack64InterpHook` has direct callback signature
     (`Name → Nat → String → NativeAbi → Array ByteArray → IO (Option (UInt64 × Array ByteArray))`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. ABI Helpers & Zero-Output `Spec6At` / Computable `ofQbeCallSpecAtFn` Bridges -/

/-- Canonical 3-buffer 6-argument `NativeAbi` with no read-back output slice (`outs := #[]`),
matching procedures like `LratBytes.lratProc`. -/
@[expose] public def canon3BufNoOutAbi (n : Nat) : NativeAbi :=
  { args := #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    scratch := #[n]
    outs := #[] }

/-- Apply both verified `slotAlloc` and verified `fuse` passes to a `Verified6` bundle. -/
@[expose] public def Verified6.slotAllocFuse (V : Verified6) : Verified6 :=
  V.slotAlloc.fuse

/-- `Verified6.slotAllocFuse` preserves `Pre` definitionally. -/
public theorem Verified6.slotAllocFuse_pre (V : Verified6) : V.slotAllocFuse.Pre = V.Pre := rfl

/-- `Verified6.slotAllocFuse` preserves `Post` definitionally. -/
public theorem Verified6.slotAllocFuse_post (V : Verified6) : V.slotAllocFuse.Post = V.Post := rfl

/-- Apply verified `slotAlloc` and `fuse` passes to `V0`, automatically switching to
`Task.spawn`-parallel `slotAllocPar` / `fusePar` (via `slotAllocPar_eq` / `fusePar_eq`, `<= std3`)
whenever `P.fns.size ≥ defaultParThreshold`. -/
@[expose] public def Verified6.slotAllocFusePar (V0 : Verified6)
    (useSlotAlloc : Bool := true) (useFuse : Bool := true) : Verified6 :=
  let V1 :=
    if useSlotAlloc then
      if V0.P.fns.size ≥ defaultParThreshold then
        V0.slotAllocWith (FastInterp.slotAllocPar V0.P) (FastInterp.slotAllocPar_eq V0.P)
      else
        V0.slotAlloc
    else
      V0
  if useFuse then
    if V1.P.fns.size ≥ defaultParThreshold then
      V1.fuseWith (FastInterp.fusePar V1.P) (FastInterp.fusePar_eq V1.P)
    else
      V1.fuse
  else
    V1

/-- `Verified6.slotAllocFusePar` preserves `Pre`. -/
public theorem Verified6.slotAllocFusePar_pre (V0 : Verified6)
    (useSlotAlloc useFuse : Bool) :
    (V0.slotAllocFusePar useSlotAlloc useFuse).Pre = V0.Pre := by
  cases useSlotAlloc <;> cases useFuse <;>
    simp only [Verified6.slotAllocFusePar, Bool.false_eq_true, ↓reduceIte] <;>
    (try split) <;> (try split) <;> rfl

/-- `Verified6.slotAllocFusePar` preserves `Post`. -/
public theorem Verified6.slotAllocFusePar_post (V0 : Verified6)
    (useSlotAlloc useFuse : Bool) :
    (V0.slotAllocFusePar useSlotAlloc useFuse).Post = V0.Post := by
  cases useSlotAlloc <;> cases useFuse <;>
    simp only [Verified6.slotAllocFusePar, Bool.false_eq_true, ↓reduceIte] <;>
    (try split) <;> (try split) <;> rfl

private theorem bridgeArenaInputsTwo (bs1 bs2 : List UInt8) :
    ArenaMatchesInputs [(p1, bs1), (p2 bs1.length, bs2)] #[bs1, bs2] :=
  ⟨rfl, fun i hi => by
    rcases i with _ | _ | k
    · rfl
    · rfl
    · have : #[bs1, bs2].size = 2 := rfl; omega⟩

private theorem bridgeArenaScratchOne (po0 : BitVec 64) (n : Nat) :
    ArenaMatchesScratch [(po0, List.replicate n 0)] #[n] :=
  ⟨rfl, fun j hj => by
    rcases j with _ | k
    · rfl
    · have : #[n].size = 1 := rfl; omega⟩

private theorem bridgeArenaNoWrapTwo (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    ArenaNoWrap [(p1, bs1), (p2 bs1.length, bs2)] := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · change 0 + bs1.length < 2 ^ 64; omega
  · simp only [p2, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem bridgeArenaNoWrapOne (len1 len2 n : Nat)
    (hfit : len1 + len2 + n < 2 ^ 64) :
    ArenaNoWrap [(po len1 len2, List.replicate n 0)] := by
  intro b hb
  simp only [List.mem_singleton] at hb
  subst hb
  rw [po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.length_replicate]
  exact hfit

private theorem bridgeArenaMemBase0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    (arenaMem [(p1, bs1), (p2 bs1.length, bs2)] ⋆
      arenaMem [(po bs1.length bs2.length, List.replicate n 0)])
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  have h1 := Mem.At_append_sep bs1 bs2 p1 (by omega)
  have h2 := Mem.At_append_sep (bs1 ++ bs2) (List.replicate n 0) p1
    (by rw [List.length_append, List.length_replicate]; omega)
  have haddr : p1 + BitVec.ofNat 64 (bs1 ++ bs2).length = po bs1.length bs2.length := by
    simp only [p1, po, List.length_append]
    apply BitVec.eq_of_toNat_eq; simp
  have hp2 : p1 + BitVec.ofNat 64 bs1.length = p2 bs1.length := by
    simp only [p1, p2]
    apply BitVec.eq_of_toNat_eq; simp
  have hm0 : Eq ((bs1 ++ bs2 ++ List.replicate n 0).At p1)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := rfl
  rw [h2, h1, haddr, hp2] at hm0
  simp only [arenaMem, sep_emp]
  exact sep_cast hm0 (by ac_rfl)

private theorem bridgeNativeArgsCanon3 (bs1 bs2 : List UInt8) (n : Nat) :
    nativeArgs [(p1, bs1), (p2 bs1.length, bs2)] [(po bs1.length bs2.length, List.replicate n 0)]
      (canon3BufNoOutAbi n).args.toList =
    canonArgs bs1.length bs2.length n := by
  simp [canon3BufNoOutAbi, nativeArgs, evalNativeArg, canonArgs, List.getD, p2]
  rfl

private theorem bridgeArenaReadsOutsEmpty {m' : Mem 64} {len1 len2 n : Nat}
    {outs : NativeOutputs}
    (hreads : ArenaReadsOuts m' [(po len1 len2, List.replicate n 0)]
      (canon3BufNoOutAbi n).outs outs) :
    outs = #[] := by
  have hsz : outs.size = 0 := hreads.1
  exact Array.ext_iff.mpr ⟨hsz, fun i hi1 hi2 => by omega⟩

private theorem fn_eq_of_names_nodup :
    ∀ {fns : List Fn} {f1 f2 : Fn},
      (fns.map Fn.name).Nodup → f1 ∈ fns → f2 ∈ fns → f1.name = f2.name → f1 = f2
  | [], _, _, _, h1, _, _ => by cases h1
  | g :: gs, f1, f2, hnd, hf1, hf2, hnm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hf1 with rfl | hf1'
    · rcases List.mem_cons.mp hf2 with rfl | hf2'
      · rfl
      · exact False.elim (hnd.1 f2 hf2' hnm.symm)
    · rcases List.mem_cons.mp hf2 with rfl | hf2'
      · exact False.elim (hnd.1 f1 hf1' hnm)
      · exact fn_eq_of_names_nodup hnd.2 hf1' hf2' hnm

private theorem fn_eq_of_mod_nodup {U : QbeUnit} {f1 f2 : Fn}
    (hf1 : f1 ∈ U.mod.fns) (hf2 : f2 ∈ U.mod.fns) (hnm : f1.name = f2.name) : f1 = f2 :=
  fn_eq_of_names_nodup (List.nodup_append.mp U.modOk.nodup).1 hf1 hf2 hnm

/-- Lift any `QbeCallSpec` with `canon3BufNoOutAbi n` (`outs := #[]`) into a FastInterp
`Spec6At` without additional WP proofs (`<= std3`). -/
public theorem Spec6At.ofQbeCallSpecNoOut {U : QbeUnit} {fnNm : Sym} {n : Nat}
    {dom : NativeDom} {post : NativePost}
    (hspec : QbeCallSpec U fnNm (canon3BufNoOutAbi n) dom post) :
    ∃ body : Func [i64, i64, i64, i64, i64, i64] [i64],
      let fn : Fn := ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩
      fn ∈ U.mod.fns ∧
      Spec6At U.env U.mod fn
        (fun bs1 bs2 n' => n' = n ∧ dom #[bs1, bs2] = true)
        (fun bs1 bs2 _ rc _ => post #[bs1, bs2] ⟨rc, #[]⟩) := by
  rcases hspec with ⟨body, hmem, _, _, hwp⟩
  change { name := fnNm, as := [i64, i64, i64, i64, i64, i64], rs := [i64], body := body } ∈
    U.mod.fns at hmem
  refine ⟨body, hmem, ⟨⟨rfl, rfl⟩, ?_⟩⟩
  intro bs1 bs2 n' ⟨hn', hdom⟩ hfit
  cases hn'
  have hwp0 := hwp #[bs1, bs2] hdom [(p1, bs1), (p2 bs1.length, bs2)]
    [(po bs1.length bs2.length, List.replicate n 0)]
    (bridgeArenaInputsTwo bs1 bs2)
    (bridgeArenaScratchOne (po bs1.length bs2.length) n)
    (bridgeArenaNoWrapTwo bs1 bs2 n hfit)
    (bridgeArenaNoWrapOne bs1.length bs2.length n hfit)
    ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    (bridgeArenaMemBase0 bs1 bs2 n hfit)
  rw [bridgeNativeArgsCanon3] at hwp0
  unfold Func.wp at hwp0
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ :=
    U.modOk.fnsOk pre ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ post' hsplit
  have hwpMod : LeanQbe.T.wp (Env.ofModule U.mod U.env) (rs := [i64])
      (fun (rets : Tup Val [i64]) (m' : Mem 64) => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(po bs1.length bs2.length, List.replicate n 0)]
          (canon3BufNoOutAbi n).outs outs ∧
          post #[bs1, bs2] ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False)
      (body Val Cont (canonArgs bs1.length bs2.length n))
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
    wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) (canonArgs bs1.length bs2.length n)
        (Tup.units _))
      hcalls (fun g as bs hmem_g xs m Q X hg => ⟨by
        rcases List.mem_append.mp hmem_g with hp | he
        · exact List.mem_append_left _ (by
            rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
        · exact List.mem_append_right _ he, hg⟩)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) hwp0
  unfold Func.wp
  refine wp_mono
    (fun (r : Tup Val [i64]) m' ⟨outs, hreads, hpost⟩ => ?_)
    (fun _ _ _ _ h => h)
    (body Val Cont (canonArgs bs1.length bs2.length n))
    ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) hwpMod
  have hout := bridgeArenaReadsOutsEmpty hreads
  subst hout
  exact hpost

/-- Transport `QbeCallSpec U fnNm (canon3BufAbi n)` onto a concrete computably-looked-up `fn`
from `U.mod.fns` without `Classical.choose` (`<= std3`). -/
public theorem Spec6At.ofQbeCallSpecAtFn {U : QbeUnit} {fnNm : Sym} {n : Nat} {fn : Fn}
    (hmemFn : fn ∈ U.mod.fns) (hnameFn : fn.name = fnNm)
    {dom : NativeDom} {post : NativePost}
    (hspec : QbeCallSpec U fnNm (canon3BufAbi n) dom post) :
    Spec6At U.env U.mod fn
      (fun bs1 bs2 n' => n' = n ∧ dom #[bs1, bs2] = true)
      (fun bs1 bs2 n' rc m' =>
        ∃ out, m'.loadBytes (po bs1.length bs2.length) n' = some out ∧
          post #[bs1, bs2] ⟨rc, #[out]⟩) := by
  have hex := Spec6At.ofQbeCallSpec hspec
  obtain ⟨body, hmemEx, hspecEx⟩ := hex
  have heq : fn = ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ :=
    fn_eq_of_mod_nodup hmemFn hmemEx hnameFn
  cases heq
  exact hspecEx

/-- Transport `QbeCallSpec U fnNm (canon3BufNoOutAbi n)` onto a concrete computably-looked-up `fn`
from `U.mod.fns` without `Classical.choose` (`<= std3`). -/
public theorem Spec6At.ofQbeCallSpecNoOutAtFn {U : QbeUnit} {fnNm : Sym} {n : Nat} {fn : Fn}
    (hmemFn : fn ∈ U.mod.fns) (hnameFn : fn.name = fnNm)
    {dom : NativeDom} {post : NativePost}
    (hspec : QbeCallSpec U fnNm (canon3BufNoOutAbi n) dom post) :
    Spec6At U.env U.mod fn
      (fun bs1 bs2 n' => n' = n ∧ dom #[bs1, bs2] = true)
      (fun bs1 bs2 _ rc _ => post #[bs1, bs2] ⟨rc, #[]⟩) := by
  have hex := Spec6At.ofQbeCallSpecNoOut hspec
  obtain ⟨body, hmemEx, hspecEx⟩ := hex
  have heq : fn = ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ :=
    fn_eq_of_mod_nodup hmemFn hmemEx hnameFn
  cases heq
  exact hspecEx

/-- Polymorphic-`n` `Spec6At` lift for a fixed `(U, fn)` whose `dom`/`post` hold across all
`n : Nat` with `canon3BufAbi n` (compiles and packs ONCE for all scratch sizes `n`). -/
public theorem Spec6At.ofQbeCallSpecPoly {U : QbeUnit} {fnNm : Sym} {fn : Fn}
    (hmem : fn ∈ U.mod.fns) (hname : fn.name = fnNm)
    {dom : Nat → NativeDom} {post : Nat → NativePost}
    (hspec : ∀ n, QbeCallSpec U fnNm (canon3BufAbi n) (dom n) (post n)) :
    Spec6At U.env U.mod fn
      (fun bs1 bs2 n => dom n #[bs1, bs2] = true)
      (fun bs1 bs2 n rc m' =>
        ∃ out, m'.loadBytes (po bs1.length bs2.length) n = some out ∧
          post n #[bs1, bs2] ⟨rc, #[out]⟩) := by
  obtain ⟨b0, hmem0, hspec0⟩ := Spec6At.ofQbeCallSpec (hspec 0)
  have heq0 : fn = ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], b0⟩ :=
    fn_eq_of_mod_nodup hmem hmem0 hname
  cases heq0
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro bs1 bs2 n hdom hfit
  exact (Spec6At.ofQbeCallSpecAtFn hmem (by rfl) (hspec n)).2 bs1 bs2 n ⟨rfl, hdom⟩ hfit

/-- Polymorphic-`n` `Spec6At` lift for `canon3BufNoOutAbi n` (`outs := #[]`, compiling ONCE across
all scratch sizes `n`). -/
public theorem Spec6At.ofQbeCallSpecNoOutPoly {U : QbeUnit} {fnNm : Sym} {fn : Fn}
    (hmem : fn ∈ U.mod.fns) (hname : fn.name = fnNm)
    {dom : Nat → NativeDom} {post : Nat → NativePost}
    (hspec : ∀ n, QbeCallSpec U fnNm (canon3BufNoOutAbi n) (dom n) (post n)) :
    Spec6At U.env U.mod fn
      (fun bs1 bs2 n => dom n #[bs1, bs2] = true)
      (fun bs1 bs2 n rc _ => post n #[bs1, bs2] ⟨rc, #[]⟩) := by
  obtain ⟨b0, hmem0, hspec0⟩ := Spec6At.ofQbeCallSpecNoOut (hspec 0)
  have heq0 : fn = ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], b0⟩ :=
    fn_eq_of_mod_nodup hmem hmem0 hname
  cases heq0
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro bs1 bs2 n hdom hfit
  exact (Spec6At.ofQbeCallSpecNoOutAtFn hmem (by rfl) (hspec n)).2 bs1 bs2 n ⟨rfl, hdom⟩ hfit

/-! ## 2. Verified `Pack64` <-> `interpFlatCallBA` / `interpFlatNatResult` Bridges (`<= std3`) -/

/-- Exact `Pack64` equivalence bridge wrapping
`DetBridgeLemmas.runFastInterp_eq_interpFlatCallBA_of_func` together with `runFastInterpPacked_eq`:
proves that `runFastInterpPacked` matches both `interpFlatCallBA` and `np.Returns` with ZERO
new axioms (`<= std3`). -/
public theorem pack64_eq_interpFlatCallBA_of_func (np : NativeProc) (n : Nat)
    (hext : np.unit.mod.externs = []) (habi : np.abi = canon3BufAbi n)
    (expected : List UInt8 → List UInt8 → NativeObs)
    (hFunc : ∀ ins obs, np.post ins obs →
      ins = #[ins.getD 0 [], ins.getD 1 []] → obs = expected (ins.getD 0 []) (ins.getD 1 []))
    {P : Prog} (hc : compile np.unit.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : np.dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hArenaFit : arenaFitsList #[bs1.data.toList, bs2.data.toList] np.abi.scratch = true) :
    let hspec : QbeCallSpec np.unit np.fn (canon3BufAbi n) np.dom np.post := habi ▸ np.spec
    let h := Spec6At.ofQbeCallSpec hspec
    let V := Verified6.ofSpec np.unit.modOk hext h.choose_spec.1 h.choose_spec.2 hc
    let res := runFastInterpPacked V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
    ∃ fuel obs,
      (interpFlatCallBA (FlatModule.ofModule np.unit.mod) np.fn np.abi
        (inputsToByteArrays #[bs1.data.toList, bs2.data.toList]) fuel).toCallResult = .ok obs ∧
      np.Returns #[bs1.data.toList, bs2.data.toList] obs ∧
      obs = ⟨res.1.toBitVec, #[res.2.data.toList]⟩ := by
  intro hspec h V res
  have heq : res = runFastInterp V bs1 bs2 n ⟨rfl, hdom⟩ hFit :=
    runFastInterpPacked_eq V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
  rw [heq]
  exact runFastInterp_eq_interpFlatCallBA_of_func np n hext habi expected hFunc hc
    bs1 bs2 hdom hFit hArenaFit

/-- Same `Pack64` <-> `interpFlatCallBA` equivalence bridge for the full optimized
`Verified6.slotAllocFuse.pack64` pipeline. -/
public theorem pack64_opt_eq_interpFlatCallBA_of_func (np : NativeProc) (n : Nat)
    (hext : np.unit.mod.externs = []) (habi : np.abi = canon3BufAbi n)
    (expected : List UInt8 → List UInt8 → NativeObs)
    (hFunc : ∀ ins obs, np.post ins obs →
      ins = #[ins.getD 0 [], ins.getD 1 []] → obs = expected (ins.getD 0 []) (ins.getD 1 []))
    {P : Prog} (hc : compile np.unit.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : np.dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hArenaFit : arenaFitsList #[bs1.data.toList, bs2.data.toList] np.abi.scratch = true) :
    let hspec : QbeCallSpec np.unit np.fn (canon3BufAbi n) np.dom np.post := habi ▸ np.spec
    let h := Spec6At.ofQbeCallSpec hspec
    let V := (Verified6.ofSpec np.unit.modOk hext h.choose_spec.1 h.choose_spec.2 hc).slotAllocFuse
    let res := runFastInterpPacked V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
    ∃ fuel obs,
      (interpFlatCallBA (FlatModule.ofModule np.unit.mod) np.fn np.abi
        (inputsToByteArrays #[bs1.data.toList, bs2.data.toList]) fuel).toCallResult = .ok obs ∧
      np.Returns #[bs1.data.toList, bs2.data.toList] obs ∧
      obs = ⟨res.1.toBitVec, #[res.2.data.toList]⟩ := by
  intro hspec h V res
  let V0 := Verified6.ofSpec np.unit.modOk hext h.choose_spec.1 h.choose_spec.2 hc
  obtain ⟨fuel, obs, hcall, hret, hobs0⟩ :=
    runFastInterp_eq_interpFlatCallBA_of_func np n hext habi expected hFunc hc
      bs1 bs2 hdom hFit hArenaFit
  have hpostObs : np.post #[bs1.data.toList, bs2.data.toList] obs := np.post_of_returns hret
  have hobsExp : obs = expected bs1.data.toList bs2.data.toList :=
    hFunc #[bs1.data.toList, bs2.data.toList] obs hpostObs rfl
  let out0 := (runFastInterp V0 bs1 bs2 n ⟨rfl, hdom⟩ hFit).2.data.toList
  have hexpOuts : (expected bs1.data.toList bs2.data.toList).outs = #[out0] :=
    congrArg NativeObs.outs (hobsExp.symm.trans hobs0)
  let expPair : List UInt8 → List UInt8 → Nat → BitVec 64 × List UInt8 :=
    fun a b _ => ((expected a b).rc, (expected a b).outs.getD 0 [])
  have hresOpt : res =
      (UInt64.ofBitVec (expPair bs1.data.toList bs2.data.toList n).1,
        ⟨(expPair bs1.data.toList bs2.data.toList n).2.toArray⟩) := by
    refine runFastInterpPacked_eq_expected V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit expPair ?_
    intro r m' hPostV
    obtain ⟨out, hload, hnpPost⟩ := hPostV
    have hexp' : ⟨r, #[out]⟩ = expected bs1.data.toList bs2.data.toList :=
      hFunc #[bs1.data.toList, bs2.data.toList] ⟨r, #[out]⟩ hnpPost rfl
    refine ⟨out, hload, ?_⟩
    have hrc : r = (expected bs1.data.toList bs2.data.toList).rc := congrArg NativeObs.rc hexp'
    have houts1 : (#[out] : NativeOutputs).getD 0 [] =
        (expected bs1.data.toList bs2.data.toList).outs.getD 0 [] :=
      congrArg (fun x : NativeOutputs => x.getD 0 []) (congrArg NativeObs.outs hexp')
    have houts2 : out = (expPair bs1.data.toList bs2.data.toList n).2 := by
      simpa [expPair] using houts1
    exact Prod.ext hrc houts2
  refine ⟨fuel, obs, hcall, hret, ?_⟩
  rw [hresOpt, hobsExp]
  cases hExp : expected bs1.data.toList bs2.data.toList with
  | mk rcExp outsExp =>
    have houts1 : outsExp = #[out0] := by simpa [hExp] using hexpOuts
    subst houts1
    simp [expPair, hExp]

/-- Witness directly matching `LeanQbe.Attest`'s minted `interpFlatNatResult` proposition for
any functional `canon3BufAbi n` `NativeProc` under `slotAllocFuse` + `Pack64`. -/
public theorem pack64_eq_interpFlatNatResult_of_func (np : NativeProc) (n : Nat)
    (hext : np.unit.mod.externs = []) (habi : np.abi = canon3BufAbi n)
    (expected : List UInt8 → List UInt8 → NativeObs)
    (hFunc : ∀ ins obs, np.post ins obs →
      ins = #[ins.getD 0 [], ins.getD 1 []] → obs = expected (ins.getD 0 []) (ins.getD 1 []))
    {P : Prog} (hc : compile np.unit.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : np.dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hArenaFit : arenaFitsList #[bs1.data.toList, bs2.data.toList] np.abi.scratch = true) :
    let hspec : QbeCallSpec np.unit np.fn (canon3BufAbi n) np.dom np.post := habi ▸ np.spec
    let h := Spec6At.ofQbeCallSpec hspec
    let V := (Verified6.ofSpec np.unit.modOk hext h.choose_spec.1 h.choose_spec.2 hc).slotAllocFuse
    let res := runFastInterpPacked V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
    ∃ fuel obs,
      interpFlatNatResult (encodeModuleToNat np.unit.mod) np.fn np.abi
        #[bs1.data.toList, bs2.data.toList] fuel = .ok obs ∧
      np.Returns #[bs1.data.toList, bs2.data.toList] obs ∧
      obs = ⟨res.1.toBitVec, #[res.2.data.toList]⟩ := by
  intro hspec h V res
  obtain ⟨fuel, obs, hcall, hret, hobs⟩ :=
    pack64_opt_eq_interpFlatCallBA_of_func np n hext habi expected hFunc hc
      bs1 bs2 hdom hFit hArenaFit
  refine ⟨fuel, obs, ?_, hret, hobs⟩
  unfold interpFlatNatResult
  rw [decodeFlatModule_encodeModuleToNat]
  exact hcall

/-- Direct `NativeProc.post` soundness for `Verified6.slotAllocFuse` + `Pack64` via
`runFastInterpPacked_post` and `extractOut_of_loadBytes` (`<= std3`). -/
public theorem pack64_qbeCallSpec_post {U : QbeUnit} {fnNm : Sym} {n : Nat}
    {dom : Array (List UInt8) → Bool} {post : Array (List UInt8) → NativeObs → Prop}
    (hext : U.mod.externs = [])
    (hspec : QbeCallSpec U fnNm (canon3BufAbi n) dom post)
    {P : Prog} (hc : compile U.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let h := Spec6At.ofQbeCallSpec hspec
    let V := (Verified6.ofSpec U.modOk hext h.choose_spec.1 h.choose_spec.2 hc).slotAllocFuse
    let res := runFastInterpPacked V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
    post #[bs1.data.toList, bs2.data.toList] ⟨res.1.toBitVec, #[res.2.data.toList]⟩ := by
  intro h V res
  obtain ⟨mem', m', hout, hsz, href, out, hload, hpost⟩ :=
    runFastInterpPacked_post V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
  have hmemLt : mem'.size < USize.size := by omega
  have hle : bs1.size + bs2.size + n ≤ mem'.size := by omega
  have houtEq := extractOut_of_loadBytes href hmemLt hle hload
  have hr2 : res.2 = extractOut bs1.size bs2.size n mem' := hout
  rw [hr2, houtEq]
  exact hpost

/-- Direct `NativeProc.post` soundness for `canon3BufNoOutAbi n` (`outs := #[]`, e.g. `LratBytes`)
under `Verified6.slotAllocFuse` + `Pack64` (`<= std3`). -/
public theorem pack64_noOut_qbeCallSpec_post {U : QbeUnit} {fnNm : Sym} {n : Nat}
    {dom : Array (List UInt8) → Bool} {post : Array (List UInt8) → NativeObs → Prop}
    (hext : U.mod.externs = [])
    (hspec : QbeCallSpec U fnNm (canon3BufNoOutAbi n) dom post)
    {P : Prog} (hc : compile U.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let h := Spec6At.ofQbeCallSpecNoOut hspec
    let V := (Verified6.ofSpec U.modOk hext h.choose_spec.1 h.choose_spec.2 hc).slotAllocFuse
    let rc := runFastInterpPackedRc V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
    post #[bs1.data.toList, bs2.data.toList] ⟨rc.toBitVec, #[]⟩ := by
  intro h V rc
  obtain ⟨_, _, _, _, hpost⟩ :=
    runFastInterpPackedRc_post V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
  exact hpost

/-- `canon3BufNoOutAbi n` (`outs := #[]`) equivalence bridge against `interpFlatCallBA` and
`np.Returns` via `interpFlatCallBA_exists_of_dom` and `pack64_noOut_qbeCallSpec_post` (`std3`). -/
public theorem pack64_noOut_eq_interpFlatCallBA_of_func (np : NativeProc) (n : Nat)
    (hext : np.unit.mod.externs = []) (habi : np.abi = canon3BufNoOutAbi n)
    (expected : List UInt8 → List UInt8 → NativeObs)
    (hFunc : ∀ ins obs, np.post ins obs →
      ins = #[ins.getD 0 [], ins.getD 1 []] → obs = expected (ins.getD 0 []) (ins.getD 1 []))
    {P : Prog} (hc : compile np.unit.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : np.dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hArenaFit : arenaFitsList #[bs1.data.toList, bs2.data.toList] np.abi.scratch = true) :
    let hspec : QbeCallSpec np.unit np.fn (canon3BufNoOutAbi n) np.dom np.post := habi ▸ np.spec
    let h := Spec6At.ofQbeCallSpecNoOut hspec
    let V := (Verified6.ofSpec np.unit.modOk hext h.choose_spec.1 h.choose_spec.2 hc).slotAllocFuse
    let rc := runFastInterpPackedRc V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
    ∃ fuel obs,
      (interpFlatCallBA (FlatModule.ofModule np.unit.mod) np.fn np.abi
        (inputsToByteArrays #[bs1.data.toList, bs2.data.toList]) fuel).toCallResult = .ok obs ∧
      np.Returns #[bs1.data.toList, bs2.data.toList] obs ∧
      obs = ⟨rc.toBitVec, #[]⟩ := by
  intro hspec h V rc
  haveI : ModuleNoStackAlloc np.unit.mod := V.hComp.noStackAlloc
  obtain ⟨fuel, obs, hcall, hret, hpostObs⟩ :=
    interpFlatCallBA_exists_of_dom (P := np) hext hdom hArenaFit
  have hpostPack : np.post #[bs1.data.toList, bs2.data.toList] ⟨rc.toBitVec, #[]⟩ :=
    pack64_noOut_qbeCallSpec_post hext hspec hc bs1 bs2 hdom hFit
  have hobsExp : obs = expected bs1.data.toList bs2.data.toList :=
    hFunc #[bs1.data.toList, bs2.data.toList] obs hpostObs rfl
  have hpackExp : ⟨rc.toBitVec, #[]⟩ = expected bs1.data.toList bs2.data.toList :=
    hFunc #[bs1.data.toList, bs2.data.toList] ⟨rc.toBitVec, #[]⟩ hpostPack rfl
  exact ⟨fuel, obs, hcall, hret, hobsExp.trans hpackExp.symm⟩

/-- Witness directly matching `LeanQbe.Attest`'s minted `interpFlatNatResult` proposition for
`canon3BufNoOutAbi n` procedures (`outs := #[]`) under `slotAllocFuse` + `Pack64`. -/
public theorem pack64_noOut_eq_interpFlatNatResult_of_func (np : NativeProc) (n : Nat)
    (hext : np.unit.mod.externs = []) (habi : np.abi = canon3BufNoOutAbi n)
    (expected : List UInt8 → List UInt8 → NativeObs)
    (hFunc : ∀ ins obs, np.post ins obs →
      ins = #[ins.getD 0 [], ins.getD 1 []] → obs = expected (ins.getD 0 []) (ins.getD 1 []))
    {P : Prog} (hc : compile np.unit.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : np.dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hArenaFit : arenaFitsList #[bs1.data.toList, bs2.data.toList] np.abi.scratch = true) :
    let hspec : QbeCallSpec np.unit np.fn (canon3BufNoOutAbi n) np.dom np.post := habi ▸ np.spec
    let h := Spec6At.ofQbeCallSpecNoOut hspec
    let V := (Verified6.ofSpec np.unit.modOk hext h.choose_spec.1 h.choose_spec.2 hc).slotAllocFuse
    let rc := runFastInterpPackedRc V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
    ∃ fuel obs,
      interpFlatNatResult (encodeModuleToNat np.unit.mod) np.fn np.abi
        #[bs1.data.toList, bs2.data.toList] fuel = .ok obs ∧
      np.Returns #[bs1.data.toList, bs2.data.toList] obs ∧
      obs = ⟨rc.toBitVec, #[]⟩ := by
  intro hspec h V rc
  obtain ⟨fuel, obs, hcall, hret, hobs⟩ :=
    pack64_noOut_eq_interpFlatCallBA_of_func np n hext habi expected hFunc hc
      bs1 bs2 hdom hFit hArenaFit
  refine ⟨fuel, obs, ?_, hret, hobs⟩
  unfold interpFlatNatResult
  rw [decodeFlatModule_encodeModuleToNat]
  exact hcall

/-! ## 3. Computable `FastInterpUnitEntry` Cache & `pack64InterpHook` Dispatch -/

/-- Runtime statistics for `pack64InterpHook`. -/
public structure Pack64HookStats where
  hits : Nat := 0
  misses : Nat := 0
  unitCount : Nat := 0
  deriving Repr, Inhabited

/-- Universe-0 (`Type 0`) registered `QbeUnit` entry wrapping a `FastInterpRealization`
`CompiledProgram` across all exported functions, `0..6`-arg `NativeAbi`s, and scratch sizes. -/
public structure FastInterpUnitEntry : Type where
  unitName : Lean.Name := .anonymous
  flatNat? : Option Nat := none
  prog : LeanQbe.T.Exec.CompiledProgram

private structure RegistryState where
  units : Array FastInterpUnitEntry := #[]
  hits : Nat := 0
  misses : Nat := 0
  deriving Inhabited

private initialize registryRef : IO.Ref RegistryState ← IO.mkRef {}

/-- Register ANY verified `QbeUnit` (`hext : U.mod.externs = []`) into `pack64InterpHook` via
`FastInterpRealization.compile` — accelerating ALL `0..6`-arg `NativeAbi`s and ALL scratch sizes
with 0 edits to `LeanQbeAttest.lean`. -/
public def registerFastInterpUnit (unitName : Lean.Name) (U : QbeUnit)
    (hext : U.mod.externs = []) (flatNat? : Option Nat := none)
    (opts : FiCompileOpts := {})
    (guards : Array (FiProcGuard U) := #[]) :
    IO (Except LeanQbe.T.Exec.ExecError Unit) := do
  match FastInterpRealization.compile U hext opts with
  | .error e => return .error e
  | .ok fi =>
    let ent : FastInterpUnitEntry := {
      unitName
      flatNat?
      prog := fi.toCompiledProgram (guards := guards)
    }
    registryRef.modify fun st =>
      let kept := st.units.filter fun g =>
        !((unitName != .anonymous && g.unitName == unitName) ||
          (flatNat?.isSome && g.flatNat? == flatNat?))
      { st with units := kept.push ent }
    return .ok ()

/-- Clear all registered `FastInterp` unit entries and reset stats. -/
public def clearPack64Registry : IO Unit := registryRef.set {}

/-- Reset `Pack64HookStats` hit/miss counters while preserving registered entries. -/
public def resetPack64HookStats : IO Unit :=
  registryRef.modify fun st => { st with hits := 0, misses := 0 }

/-- Inspect current `FastInterp` accelerator hit/miss and registration counts. -/
public def getPack64HookStats : IO Pack64HookStats := do
  let st ← registryRef.get
  return ⟨st.hits, st.misses, st.units.size⟩

private def matchesUnitKey (uc : Lean.Name) (flatNat : Nat)
    (uName : Lean.Name) (fNat? : Option Nat) : Bool :=
  (uc != .anonymous && uName == uc) || fNat? == some flatNat

/-- Direct `FastInterp` backend dispatch helper: matches registered `FastInterpRealization` units
by unit/flatNat, falling back cleanly (`none`) for unregistered targets. -/
public def pack64InterpHook (uc : Lean.Name) (flatNat : Nat) (fn : String) (abi : NativeAbi)
    (inputs : Array ByteArray) : IO (Option (UInt64 × Array ByteArray)) := do
  let st ← registryRef.get
  for u in st.units do
    if matchesUnitKey uc flatNat u.unitName u.flatNat? && u.prog.exports.contains fn then
      match ← u.prog.runRaw fn abi inputs none with
      | .ok out =>
        registryRef.modify fun s => { s with hits := s.hits + 1 }
        return some (out.rc, out.outputs)
      | .error _ =>
        registryRef.modify fun s => { s with misses := s.misses + 1 }
        return none
  registryRef.modify fun s => { s with misses := s.misses + 1 }
  return none

end LeanQbe.T.FastInterp
