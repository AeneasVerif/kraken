module

public import WordLoopMemQbe
public import WordLoopMemDemo
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.Pack64
meta import WordLoopMemQbe
meta import WordLoopMemDemo

/-!
# FastInterp Soundness & Reference-Interpreter Equality for WordLoop (`WordLoopMemFastInterp`)

Delivers **Goal 3** and **Goal 4** (`0` sorry, `0` custom axioms):

1. **Goal 3 (`FastInterp` Soundness for WordLoop):**
   - Arbitrary-signature soundness (`fastInterp_sound_general` for `VM.runSafe`, and
     `fastInterp_pack64_sound_general` for checked `Pack64VM`): for ANY `sig : List FnTy`,
     ANY well-formed `WordLoopMem` module `mod`, and ANY `fn ∈ (toT mod).fns` with `ModuleOk` and
     `Func.wp` on base-0 linear memory `mem0`, `FastInterp` (`VM.runSafe` and checked `Pack64VM`)
     terminates and satisfies the postcondition.
   - 3-ByteArray call runners:
     * `fastInterpCall`: fuel-free `VM.runSafe` (zero fallback).
     * `fastInterpPack64CallChecked`: fuel-free `Pack64VM` (`runPackedSafe`) with checked
       `hchk : checkPacked P pp = true` (zero fallback to `VM.runSafe` or `refInterp`, no `< 2^40`
       cap via `Pack64VM.runPackedSafe_sound`).
     * `fastInterpPack64Call`: convenience wrapper checking `checkPacked` at runtime (falling
       back to `VM.runSafe` only if `checkPacked` returns `false`).
   - `fastInterpCall_sound`, `fastInterpPack64CallChecked_sound`, `fastInterpPack64Call_sound`,
     and computable `WordLoopMem.SoundCallInterp` instances `fastInterpCallInterp` (domain
     `FastInterpDom`) and `fastInterpPack64CallInterp` (domain `FastInterpPack64Dom`, zero
     fallback to `VM.runSafe`).
2. **Goal 4 (3-ByteArray Module Call Equality with Reference Interpreter):**
   - `fastInterpCallInterp_eq_refCallInterp`, `fastInterpPack64CallInterp_eq_refCallInterp`,
     `fastInterpCall_eq_refInterp`, `fastInterpPack64CallChecked_eq_refInterp`,
     `fastInterpPack64Call_eq_refInterp`, `fastInterpCall_eq_refRunCall_ok`,
     `fastInterpPack64CallChecked_eq_refRunCall_ok`, and `fastInterpPack64Call_eq_refRunCall_ok`.
3. **End-to-End Unconditional Witness (`WordLoopMem.Demo.demoMod`):**
   - `compile_isOk_eq_rb64` + `demoMod_compile_isOk : (FastInterp.compile demoModT).isOk = true`
     formally witnesses that `FastInterpDom` is inhabited (zero kernel unfolding of
     `RB64.slotAlloc` / `RB64.optProg`), yielding unconditional
     `demoMod_fastInterp_eq_refInterp_uncond` (no `hc` hypothesis!) on `Demo.demoMod` where
     `ndShift := 1#64 <<< 64#64` drives a live `.ifnz` branch (`FastInterp` takes the `then` arm,
     `refInterp` takes the `else` arm).
4. **Axiom & TCB Transparency:**
   - `WordLoopMem.toT_wf`, `WordLoopMem.toT_ok_of_moduleWp`, and `WordLoopMem.toT_ok_of_callSpec`
     pass full `#assert_std3` (`0` non-`Init` `@[extern]`).
   - All `FastInterp` bridge theorems pass kernel `#print axioms` (`[propext, Classical.choice,
     Quot.sound]`, `0` custom axioms); compiled runtime execution additionally trusts the 4
     `@[extern c inline]` little-endian `ByteArray` polyfills in `FastInterp/ByteArrayLE.lean`
     (whose pure Lean bodies are what the kernel proves against).
-/

set_option autoImplicit false

@[expose] public section

namespace WordLoopMem.FastInterpBridge

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard

/-! ## 1. Slice Extraction & Arbitrary-Signature `FastInterp` Soundness -/

/-- Extract `[off .. off + len)` from linear memory `mem'` (`ByteArray.empty` when `len = 0`). -/
def extractSlice (mem' : ByteArray) (off len : Nat) : ByteArray :=
  extractOut off 0 len mem'

theorem extractSlice_of_loadBytes {mem' : ByteArray} {m' : _root_.Mem 64}
    {off len : Nat} {bs : ByteArray}
    (href : MemRefines mem' m') (hsz : mem'.size < USize.size)
    (hfit : off + len ≤ mem'.size)
    (hload : m'.loadBytes (BitVec.ofNat 64 off) len = some bs.data.toList) :
    extractSlice mem' off len = bs := by
  have h1 := extractOut_of_loadBytes (len1 := off) (len2 := 0) (outlen := len)
    href hsz (by omega) (by simpa [po] using hload)
  change extractOut off 0 len mem' = bs
  rw [h1]

private theorem encTup_len : ∀ {ts : List Ty} (xs : Tup Val ts), (encTup xs).length = ts.length
  | [], () => rfl
  | _ :: _, (_, xs) => congrArg Nat.succ (encTup_len xs)

private theorem encTup_ret1_i64 {rs : List Ty} (h : rs = [i64]) (r : Tup Val rs) :
    encTup r = [UInt64.ofBitVec (h ▸ r).1] := by
  cases h
  rcases r with ⟨v, ⟨⟩⟩
  simp only [encTup, encVal]
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

/-- **Goal 3 (Arbitrary-Signature `FastInterp` `VM.runSafe` Soundness for `WordLoopMem`):**
For ANY signature `sig : List FnTy`, ANY well-formed `WordLoopMem` module `mod : PModuleTy sig`
compiled via `FastInterp.compile (toT mod) = .ok P`, ANY `fn ∈ (toT mod).fns` with `fn.rs = [i64]`
and `ModuleOk Γ (toT mod)`, and ANY base-0 `Func.wp` contract on `mem0` (`mem0.size < USize.size`),
`VM.runSafe` terminates safely and refines a post-state `(rc, m')` satisfying `PostFn`.
See `fastInterp_pack64_sound_general` immediately below for the checked `Pack64VM` counterpart. -/
theorem fastInterp_sound_general {sig : List FnTy} {mod : PModuleTy sig}
    {Γ : Env} (hModOk : ModuleOk Γ (toT mod))
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    {fn : Fn} (hfn : fn ∈ (toT mod).fns) (hRs : fn.rs = [i64])
    (args : Tup Val fn.as) (mem0 : ByteArray) (hFit : mem0.size < USize.size)
    {PostFn : BitVec 64 → _root_.Mem 64 → Prop}
    (hwp : Func.wp (Env.ofModule (toT mod) Γ) fn.body args (mem0.data.toList.At 0#64)
      (fun r m' => PostFn (hRs ▸ r).1 m') (fun _ _ _ _ => False)) :
    let entryIdx := (P.findFn fn.name).getD 0
    let entryInfo := P.fns[entryIdx]?.getD default
    let s0 := initVMState entryInfo (encTup args) mem0
    ∃ (hs : VM.SafeHalts P s0) (m' : _root_.Mem 64),
      let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      res.2.size = mem0.size ∧
      MemRefines res.2 m' ∧
      PostFn (res.1.headD 0).toBitVec m' := by
  have hMod : VerifiedModProp (toT mod) P := (VerifiedMod.ofCompile hc).hMod
  haveI : ModuleNoStackAlloc (toT mod) := hMod.noStackAlloc
  obtain ⟨fuel, rets, m', hrun, hPost⟩ :=
    interpFn_terminates_of_wp hModOk (toT_externs mod) hfn hwp
  obtain ⟨steps, hrunAVM⟩ := hMod.compileSound hfn hrun
  rw [encTup_ret1_i64 hRs rets] at hrunAVM
  obtain ⟨idx', info', hfind', hpfns', harEq⟩ := hMod.fnSpec hfn
  dsimp only
  let entryIdx := (P.findFn fn.name).getD 0
  let entryInfo := P.fns[entryIdx]?.getD default
  have hFind : P.findFn fn.name = some entryIdx := by
    dsimp only [entryIdx]; rw [hfind']; rfl
  have hidxEq : entryIdx = idx' := Option.some.inj (hFind.symm.trans hfind')
  have hEntry : P.fns[entryIdx]? = some entryInfo := by
    dsimp only [entryInfo]; rw [hidxEq, hpfns']; rfl
  have hinfoEq : entryInfo = info' := Option.some.inj ((hidxEq ▸ hEntry).symm.trans hpfns')
  have hargsLen : (encTup args).length ≤ entryInfo.arity.toNat := by
    rw [encTup_len, hinfoEq, harEq]
    exact Nat.le_refl _
  have hmem0Ref : MemRefines mem0 (mem0.data.toList.At 0#64) :=
    byteArray_refines_at0 mem0 hFit
  have hRel := stateRel_of_init hMod.wf hMod.closed hFind hEntry hargsLen hFit hmem0Ref
  obtain ⟨hs, hrs, href'⟩ := vm_refines hMod.wf hRel hrunAVM
  refine ⟨hs, m', ?_, href', ?_⟩
  · exact runSafe_mem_size (P := P) (s := initVMState entryInfo (encTup args) mem0) hs
  · have h1 : (VM.runSafe P (initVMState entryInfo (encTup args) mem0).pc
        (initVMState entryInfo (encTup args) mem0).lo
        (initVMState entryInfo (encTup args) mem0).hi
        (initVMState entryInfo (encTup args) mem0).mem
        (initVMState entryInfo (encTup args) mem0).stk
        (initVMState entryInfo (encTup args) mem0).retCount hs).1 =
        [UInt64.ofBitVec (hRs ▸ rets).1] := by
      rw [VM.runSafe_eq_slow]; exact hrs
    rw [h1]
    exact hPost

/-- **Goal 3 (Arbitrary-Signature Checked `Pack64VM` Soundness for `WordLoopMem`):**
For ANY signature `sig : List FnTy`, ANY well-formed `WordLoopMem` module `mod : PModuleTy sig`
compiled via `FastInterp.compile (toT mod) = .ok P` with `hchk : checkPacked P pp = true`, ANY
`fn ∈ (toT mod).fns` with `fn.rs = [i64]` and `ModuleOk Γ (toT mod)`, and ANY base-0 `Func.wp`
contract on `mem0` (`mem0.size < USize.size`), `runPackedSafe` terminates safely and refines a
post-state `(rc, m')` satisfying `PostFn`. -/
theorem fastInterp_pack64_sound_general {sig : List FnTy} {mod : PModuleTy sig}
    {Γ : Env} (hModOk : ModuleOk Γ (toT mod))
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg) (hchk : checkPacked P pp = true)
    {fn : Fn} (hfn : fn ∈ (toT mod).fns) (hRs : fn.rs = [i64])
    (args : Tup Val fn.as) (mem0 : ByteArray) (hFit : mem0.size < USize.size)
    {PostFn : BitVec 64 → _root_.Mem 64 → Prop}
    (hwp : Func.wp (Env.ofModule (toT mod) Γ) fn.body args (mem0.data.toList.At 0#64)
      (fun r m' => PostFn (hRs ▸ r).1 m') (fun _ _ _ _ => False)) :
    let entryIdx := (P.findFn fn.name).getD 0
    let entryInfo := P.fns[entryIdx]?.getD default
    let s0 := initVMState entryInfo (encTup args) mem0
    ∃ (hs : VM.SafeHalts P s0) (m' : _root_.Mem 64),
      let res := runPackedSafe P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      res.2.size = mem0.size ∧
      MemRefines res.2 m' ∧
      PostFn (res.1.headD 0).toBitVec m' := by
  obtain ⟨hs, m', hsz, href, hpost⟩ :=
    fastInterp_sound_general hModOk hc hfn hRs args mem0 hFit hwp
  refine ⟨hs, m', ?_, ?_, ?_⟩
  · simpa only [Pack64VM.runPackedSafe_sound] using hsz
  · simpa only [Pack64VM.runPackedSafe_sound] using href
  · simpa only [Pack64VM.runPackedSafe_sound] using hpost

private theorem encTup_cast_eq {ts : List Ty} (h : ts = [i64, i64, i64, i64, i64, i64])
    (xs : Tup Val [i64, i64, i64, i64, i64, i64]) :
    encTup (h ▸ xs) = encTup xs := by
  cases h; rfl

/-- Core 3-ByteArray `FastInterp` evaluation lemma: from `CallSpec mod bs₁ bs₂ bs₃ Q`,
`FastInterp.compile (toT mod) = .ok P`, and `hFit`, proves `VM.SafeHalts P s0` and shows that
running `VM.runSafe` yields `(bs₁', bs₂', bs₃', rc)` satisfying `Q`. -/
theorem fastInterp_vm_eval {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) {Q : ByteArrayRetTy → Prop}
    (hspec : CallSpec mod bs₁ bs₂ bs₃ Q)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    let g := (globBytes mod).size
    let entryIdx := (P.findFn (entrySym mod)).getD 0
    let entryInfo := P.fns[entryIdx]?.getD default
    let mem0 := callMemBase0 mod bs₁ bs₂ bs₃
    let args0 := callArgsBase0 g bs₁.size bs₂.size bs₃.size
    let s0 := initVMState entryInfo (encTup args0) mem0
    ∃ (hs : VM.SafeHalts P s0),
      let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      Q (extractSlice res.2 g bs₁.size,
         extractSlice res.2 (g + bs₁.size) bs₂.size,
         extractSlice res.2 (g + bs₁.size + bs₂.size) bs₃.size,
         (res.1.headD 0).toBitVec) := by
  obtain ⟨Γ, entryFn, hModOk, hentryMem, hnameEntry, ⟨hEqAs, hEqRs⟩, _, hwp⟩ :=
    toT_ok_of_callSpec hwf hspec
  rcases entryFn with ⟨eNm, eAs, eRs, eBody⟩
  dsimp only at hnameEntry hEqAs hEqRs hwp
  cases hnameEntry
  cases hEqAs
  cases hEqRs
  have hmem0Sz : (callMemBase0 mod bs₁ bs₂ bs₃).size < USize.size := by
    rw [callMemBase0_size]; exact hFit
  obtain ⟨hs, m', hsz, href', b₁', b₂', b₃', hr₁, hr₂, hr₃, hQ⟩ :=
    fastInterp_sound_general (PostFn := fun rc m' =>
      ∃ bs₁' bs₂' bs₃' : ByteArray,
        m'.loadBytes (BitVec.ofNat 64 (globBytes mod).size) bs₁.size = some bs₁'.data.toList ∧
        m'.loadBytes (BitVec.ofNat 64 ((globBytes mod).size + bs₁.size)) bs₂.size =
          some bs₂'.data.toList ∧
        m'.loadBytes (BitVec.ofNat 64 ((globBytes mod).size + bs₁.size + bs₂.size)) bs₃.size =
          some bs₃'.data.toList ∧
        Q (bs₁', bs₂', bs₃', rc))
      hModOk hc hentryMem rfl
      (callArgsBase0 (globBytes mod).size bs₁.size bs₂.size bs₃.size)
      (callMemBase0 mod bs₁ bs₂ bs₃) hmem0Sz hwp
  dsimp only at hs hsz href' ⊢
  refine ⟨hs, ?_⟩
  let g := (globBytes mod).size
  let entryIdx := (P.findFn (entrySym mod)).getD 0
  let entryInfo := P.fns[entryIdx]?.getD default
  let mem0 := callMemBase0 mod bs₁ bs₂ bs₃
  let args0 := callArgsBase0 g bs₁.size bs₂.size bs₃.size
  let s0 := initVMState entryInfo (encTup args0) mem0
  let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
  have hresSz : res.2.size = g + bs₁.size + bs₂.size + bs₃.size :=
    hsz.trans (callMemBase0_size mod bs₁ bs₂ bs₃)
  have hresSzLt : res.2.size < USize.size := hresSz ▸ hFit
  have hb1 : extractSlice res.2 g bs₁.size = b₁' :=
    extractSlice_of_loadBytes href' hresSzLt (by omega) hr₁
  have hb2 : extractSlice res.2 (g + bs₁.size) bs₂.size = b₂' :=
    extractSlice_of_loadBytes href' hresSzLt (by omega) hr₂
  have hb3 : extractSlice res.2 (g + bs₁.size + bs₂.size) bs₃.size = b₃' :=
    extractSlice_of_loadBytes href' hresSzLt (by omega) hr₃
  change Q (extractSlice res.2 g bs₁.size,
    extractSlice res.2 (g + bs₁.size) bs₂.size,
    extractSlice res.2 (g + bs₁.size + bs₂.size) bs₃.size,
    (res.1.headD 0).toBitVec)
  rw [hb1, hb2, hb3]
  exact hQ

/-! ## 2. Goal 3: 3-ByteArray `FastInterp` Execution API & Soundness -/

/-- Fuel-free `FastInterp` (`VM.runSafe`) 3-ByteArray call runner (zero fallback, zero custom
axioms, independent of `Q`/`y`). -/
def fastInterpCall (mod : PModuleTy byteArraySig) (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    ByteArrayRetTy :=
  let g := (globBytes mod).size
  let entryIdx := (P.findFn (entrySym mod)).getD 0
  let entryInfo := P.fns[entryIdx]?.getD default
  let mem0 := callMemBase0 mod bs₁ bs₂ bs₃
  let args0 := callArgsBase0 g bs₁.size bs₂.size bs₃.size
  let s0 := initVMState entryInfo (encTup args0) mem0
  have hs : VM.SafeHalts P s0 := (fastInterp_vm_eval hwf bs₁ bs₂ bs₃ hsafe hc hFit).1
  let res := VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
  (extractSlice res.2 g bs₁.size,
   extractSlice res.2 (g + bs₁.size) bs₂.size,
   extractSlice res.2 (g + bs₁.size + bs₂.size) bs₃.size,
   (res.1.headD 0).toBitVec)

/-- Fuel-free checked `Pack64VM` (`runPackedSafe`) 3-ByteArray call runner: takes an explicit
`hchk : checkPacked P pp = true` certificate and executes packed 8-byte `Pack64VM` directly with
**zero fallback** (no `VM.runSafe` fallback, no `< 2^40` cap). -/
def fastInterpPack64CallChecked (mod : PModuleTy byteArraySig) (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg) (hchk : checkPacked P pp = true)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    ByteArrayRetTy :=
  let g := (globBytes mod).size
  let entryIdx := (P.findFn (entrySym mod)).getD 0
  let entryInfo := P.fns[entryIdx]?.getD default
  let mem0 := callMemBase0 mod bs₁ bs₂ bs₃
  let args0 := callArgsBase0 g bs₁.size bs₂.size bs₃.size
  let s0 := initVMState entryInfo (encTup args0) mem0
  have hs : VM.SafeHalts P s0 := (fastInterp_vm_eval hwf bs₁ bs₂ bs₃ hsafe hc hFit).1
  let res := runPackedSafe P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
  (extractSlice res.2 g bs₁.size,
   extractSlice res.2 (g + bs₁.size) bs₂.size,
   extractSlice res.2 (g + bs₁.size + bs₂.size) bs₃.size,
   (res.1.headD 0).toBitVec)

/-- Convenience `Pack64VM` wrapper validating `checkPacked P pp` at runtime (executes
`fastInterpPack64CallChecked` when `checkPacked` succeeds, falling back to `VM.runSafe`
otherwise; zero fallback to `refInterp`). -/
def fastInterpPack64Call (mod : PModuleTy byteArraySig) (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg := packProg P)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    ByteArrayRetTy :=
  if hchk : checkPacked P pp = true then
    fastInterpPack64CallChecked mod hwf bs₁ bs₂ bs₃ hsafe hc pp hchk hFit
  else
    fastInterpCall mod hwf bs₁ bs₂ bs₃ hsafe hc hFit

/-- Exact observational equivalence between checked `Pack64VM` and `VM.runSafe` (unconditional via
`Pack64VM.runPackedSafe_sound`, no `< 2^40` cap). -/
theorem fastInterpPack64CallChecked_eq_fastInterpCall (mod : PModuleTy byteArraySig) (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg) (hchk : checkPacked P pp = true)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    fastInterpPack64CallChecked mod hwf bs₁ bs₂ bs₃ hsafe hc pp hchk hFit =
    fastInterpCall mod hwf bs₁ bs₂ bs₃ hsafe hc hFit := by
  unfold fastInterpPack64CallChecked fastInterpCall
  dsimp only
  rw [Pack64VM.runPackedSafe_sound _ _ hchk]

theorem fastInterpPack64Call_eq_fastInterpCall (mod : PModuleTy byteArraySig) (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    fastInterpPack64Call mod hwf bs₁ bs₂ bs₃ hsafe hc pp hFit =
    fastInterpCall mod hwf bs₁ bs₂ bs₃ hsafe hc hFit := by
  unfold fastInterpPack64Call
  split
  · next hchk =>
    exact fastInterpPack64CallChecked_eq_fastInterpCall mod hwf bs₁ bs₂ bs₃ hsafe hc pp hchk hFit
  · rfl

/-- **Goal 3a (`FastInterp` `VM.runSafe` Soundness for WordLoop).** -/
theorem fastInterpCall_sound {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size)
    {Q : ByteArrayRetTy → Prop} (hspec : CallSpec mod bs₁ bs₂ bs₃ Q) :
    Q (fastInterpCall mod hwf bs₁ bs₂ bs₃ hsafe hc hFit) := by
  obtain ⟨hs', hQ'⟩ := fastInterp_vm_eval hwf bs₁ bs₂ bs₃ hspec hc hFit
  dsimp only [fastInterpCall]
  have hs0 : VM.SafeHalts P _ := (fastInterp_vm_eval hwf bs₁ bs₂ bs₃ hsafe hc hFit).1
  rw [runSafe_irrel hs0 hs']
  exact hQ'

/-- **Goal 3b (Checked `Pack64VM` Soundness for WordLoop, zero fallback).** -/
theorem fastInterpPack64CallChecked_sound {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg) (hchk : checkPacked P pp = true)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size)
    {Q : ByteArrayRetTy → Prop} (hspec : CallSpec mod bs₁ bs₂ bs₃ Q) :
    Q (fastInterpPack64CallChecked mod hwf bs₁ bs₂ bs₃ hsafe hc pp hchk hFit) := by
  rw [fastInterpPack64CallChecked_eq_fastInterpCall]
  exact fastInterpCall_sound hwf hsafe hc hFit hspec

/-- **Goal 3c (Runtime-checked `Pack64VM` wrapper soundness).** -/
theorem fastInterpPack64Call_sound {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg := packProg P)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size)
    {Q : ByteArrayRetTy → Prop} (hspec : CallSpec mod bs₁ bs₂ bs₃ Q) :
    Q (fastInterpPack64Call mod hwf bs₁ bs₂ bs₃ hsafe hc pp hFit) := by
  rw [fastInterpPack64Call_eq_fastInterpCall]
  exact fastInterpCall_sound hwf hsafe hc hFit hspec

/-- Computable domain of calls supported directly by `FastInterp` (`VM.runSafe`): compilation
succeeds (for well-formed `WordLoopMem` modules, every emitted IR construct lies in the supported
`RB64S` fragment, so `FastInterp.compile` can only reject finite resource overflow `slotOverflow`
or `codeOverflow`) and the contiguous base-0 arena fits `< USize.size`. -/
abbrev FastInterpDom (mod : PModuleTy byteArraySig) (bs₁ bs₂ bs₃ : ByteArray) : Prop :=
  (FastInterp.compile (toT mod)).isOk = true ∧
  (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size

/-- Computable domain for zero-fallback packed `Pack64VM`: `FastInterp.compile (toT mod)` returns
`.ok P` with `checkPacked P (packProg P) = true`, and the arena fits `< USize.size`. -/
abbrev FastInterpPack64Dom (mod : PModuleTy byteArraySig) (bs₁ bs₂ bs₃ : ByteArray) : Prop :=
  (match FastInterp.compile (toT mod) with
   | .ok P => checkPacked P (packProg P)
   | .error _ => false) = true ∧
  (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size

/-- **Goal 3d (`FastInterp` `VM.runSafe` as a `WordLoopMem.SoundCallInterp`, zero fallback).** -/
def fastInterpCallInterp : SoundCallInterp where
  Dom := FastInterpDom
  run mod hwf bs₁ bs₂ bs₃ hsafe hdom :=
    match hc : FastInterp.compile (toT mod) with
    | .ok P => fastInterpCall mod hwf bs₁ bs₂ bs₃ hsafe hc hdom.2
    | .error _ => False.elim (by simpa [hc, Except.isOk, Except.toBool] using hdom.1)
  sound mod hwf bs₁ bs₂ bs₃ hsafe hdom Q hspec := by
    split
    · next P hc => exact fastInterpCall_sound hwf hsafe hc hdom.2 hspec
    · next e hc => exact False.elim (by simpa [hc, Except.isOk, Except.toBool] using hdom.1)

/-- **Goal 3e (Checked `Pack64VM` as a `WordLoopMem.SoundCallInterp`, strictly zero fallback).** -/
def fastInterpPack64CallInterp : SoundCallInterp where
  Dom := FastInterpPack64Dom
  run mod hwf bs₁ bs₂ bs₃ hsafe hdom :=
    match hc : FastInterp.compile (toT mod) with
    | .ok P =>
      have hchk : checkPacked P (packProg P) = true := by simpa [hc] using hdom.1
      fastInterpPack64CallChecked mod hwf bs₁ bs₂ bs₃ hsafe hc (packProg P) hchk hdom.2
    | .error _ => False.elim (by simpa [hc] using hdom.1)
  sound mod hwf bs₁ bs₂ bs₃ hsafe hdom Q hspec := by
    split
    · next P hc =>
      exact fastInterpPack64CallChecked_sound hwf hsafe hc (packProg P)
        (by simpa [hc] using hdom.1) hdom.2 hspec
    · next e hc => exact False.elim (by simpa [hc] using hdom.1)

/-! ## 3. Goal 4: 3-ByteArray Module Call Equality (`FastInterp` = Reference Interpreter) -/

/-- **Goal 4a (`SoundCallInterp` Equality for `VM.runSafe` via Goal 1's `soundCallInterp_det`).** -/
theorem fastInterpCallInterp_eq_refCallInterp
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    (hdom : FastInterpDom mod bs₁ bs₂ bs₃)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    fastInterpCallInterp.run mod hwf bs₁ bs₂ bs₃ hsafe hdom =
    refCallInterp.run mod hwf bs₁ bs₂ bs₃ hsafe trivial :=
  soundCallInterp_det fastInterpCallInterp refCallInterp hwf bs₁ bs₂ bs₃ hsafe hdom trivial hsingle

/-- **Goal 4b (`SoundCallInterp` Equality for zero-fallback `Pack64VM`).** -/
theorem fastInterpPack64CallInterp_eq_refCallInterp
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    (hdom : FastInterpPack64Dom mod bs₁ bs₂ bs₃)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    fastInterpPack64CallInterp.run mod hwf bs₁ bs₂ bs₃ hsafe hdom =
    refCallInterp.run mod hwf bs₁ bs₂ bs₃ hsafe trivial :=
  soundCallInterp_det fastInterpPack64CallInterp refCallInterp hwf bs₁ bs₂ bs₃ hsafe hdom trivial
    hsingle

/-- **Goal 4c (Direct `fastInterpCall` = `refEvalCall`).** -/
theorem fastInterpCall_eq_refInterp
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    fastInterpCall mod hwf bs₁ bs₂ bs₃ hsafe hc hFit =
    refEvalCall mod hwf.toParametric bs₁ bs₂ bs₃ hsafe :=
  soundOutcome_det
    (fun _ hQ => fastInterpCall_sound hwf hsafe hc hFit hQ)
    (fun _ hQ => refEvalCall_sound hwf.toParametric hsafe hQ)
    hsingle

/-- **Goal 4d (Direct checked `Pack64VM` = `refEvalCall`, zero fallback).** -/
theorem fastInterpPack64CallChecked_eq_refInterp
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg) (hchk : checkPacked P pp = true)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    fastInterpPack64CallChecked mod hwf bs₁ bs₂ bs₃ hsafe hc pp hchk hFit =
    refEvalCall mod hwf.toParametric bs₁ bs₂ bs₃ hsafe := by
  rw [fastInterpPack64CallChecked_eq_fastInterpCall]
  exact fastInterpCall_eq_refInterp hwf bs₁ bs₂ bs₃ hsafe hc hFit hsingle

/-- **Goal 4e (Convenience `fastInterpPack64Call` = `refEvalCall`).** -/
theorem fastInterpPack64Call_eq_refInterp
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    (bs₁ bs₂ bs₃ : ByteArray) (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg := packProg P)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    fastInterpPack64Call mod hwf bs₁ bs₂ bs₃ hsafe hc pp hFit =
    refEvalCall mod hwf.toParametric bs₁ bs₂ bs₃ hsafe := by
  rw [fastInterpPack64Call_eq_fastInterpCall]
  exact fastInterpCall_eq_refInterp hwf bs₁ bs₂ bs₃ hsafe hc hFit hsingle

/-- **Goal 4f (`fastInterpCall` = terminating `refRunCall`).** -/
theorem fastInterpCall_eq_refRunCall_ok
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} {fuel : Nat} {out : ByteArrayRetTy}
    (hrun : refRunCall mod fuel bs₁ bs₂ bs₃ = .ok out)
    (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    fastInterpCall mod hwf bs₁ bs₂ bs₃ hsafe hc hFit = out :=
  soundOutcome_det
    (fun _ hQ => fastInterpCall_sound hwf hsafe hc hFit hQ)
    (fun _ hQ => refRunCall_sound hwf.toParametric hQ hrun)
    hsingle

/-- **Goal 4g (Checked `Pack64VM` = terminating `refRunCall`, zero fallback).** -/
theorem fastInterpPack64CallChecked_eq_refRunCall_ok
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} {fuel : Nat} {out : ByteArrayRetTy}
    (hrun : refRunCall mod fuel bs₁ bs₂ bs₃ = .ok out)
    (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg) (hchk : checkPacked P pp = true)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    fastInterpPack64CallChecked mod hwf bs₁ bs₂ bs₃ hsafe hc pp hchk hFit = out := by
  rw [fastInterpPack64CallChecked_eq_fastInterpCall]
  exact fastInterpCall_eq_refRunCall_ok hwf hrun hsafe hc hFit hsingle

/-- **Goal 4h (Convenience `fastInterpPack64Call` = terminating `refRunCall`).** -/
theorem fastInterpPack64Call_eq_refRunCall_ok
    {mod : PModuleTy byteArraySig} (hwf : mod.Wf)
    {bs₁ bs₂ bs₃ : ByteArray} {fuel : Nat} {out : ByteArrayRetTy}
    (hrun : refRunCall mod fuel bs₁ bs₂ bs₃ = .ok out)
    (hsafe : CallSafe mod bs₁ bs₂ bs₃)
    {P : FastInterp.Prog} (hc : FastInterp.compile (toT mod) = .ok P)
    (pp : PackedProg := packProg P)
    (hFit : (globBytes mod).size + bs₁.size + bs₂.size + bs₃.size < USize.size)
    (hsingle : ∃ y, CallSpec mod bs₁ bs₂ bs₃ (Eq y)) :
    fastInterpPack64Call mod hwf bs₁ bs₂ bs₃ hsafe hc pp hFit = out := by
  rw [fastInterpPack64Call_eq_fastInterpCall]
  exact fastInterpCall_eq_refRunCall_ok hwf hrun hsafe hc hFit hsingle

/-! ## 4. End-to-End Unconditional Witness (`WordLoopMem.Demo.demoMod`) -/

/-- Lowered `LeanQbe.T.Module` for `Demo.demoMod`. -/
def demoModT : LeanQbe.T.Module := toT Demo.demoMod

/-- Static global footprint size of `Demo.demoMod` (`8` B `saltBytes` + `8` B `scratchPtr`). -/
theorem demoMod_globBytes_size : (globBytes Demo.demoMod).size = 16 := by
  decide

/-- Because `RB64.optRB64` and `RB64.Prog.toFI` are total, `FastInterp.compile M` succeeds iff
`QbeToRB64.compileModule M` succeeds — enabling compilation-success proofs with zero kernel
evaluation of `slotAlloc` or `optProg`. -/
theorem compile_isOk_eq_rb64 (M : LeanQbe.T.Module) :
    (FastInterp.compile M).isOk = (QbeToRB64.compileModule M).isOk := by
  unfold FastInterp.compile RB64.compileModuleOpt
  cases QbeToRB64.compileModule M <;> rfl

/-- Formal kernel witness that `FastInterp.compile demoModT` succeeds (non-vacuity of
`FastInterpDom`, zero kernel unfolding of `RB64.slotAlloc` / `RB64.optProg`). -/
theorem demoMod_compile_isOk : (FastInterp.compile demoModT).isOk = true := by
  rw [compile_isOk_eq_rb64]
  t_kernel_rfl

/-- Formal witness that `FastInterpDom Demo.demoMod bs₁ bs₂ bs₃` is inhabited for every triple of
`ByteArray`s with `16 + bs₁.size + bs₂.size + bs₃.size < USize.size`. -/
theorem demoMod_fastInterpDom (bs₁ bs₂ bs₃ : ByteArray)
    (hFit : 16 + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    FastInterpDom Demo.demoMod bs₁ bs₂ bs₃ :=
  ⟨demoMod_compile_isOk, by rw [demoMod_globBytes_size]; exact hFit⟩

/-- **Unconditional End-to-End Theorem on `Demo.demoMod` (zero `hc` assumption!):**
`Demo.demoMod` branches live on the underspecified overshift `ndShift := 1#64 <<< 64#64`
(`FastInterp` executes the `then` branch with `ndShift = 1`, while `refInterp` executes the
`else` branch with `ndShift = 0`). Yet for EVERY triple of input `ByteArray`s fitting
`< USize.size`, `fastInterpCallInterp` equals `refCallInterp` and both equal
`Demo.demoExpected bs₁ bs₂ bs₃`. -/
theorem demoMod_fastInterp_eq_refInterp_uncond (bs₁ bs₂ bs₃ : ByteArray)
    (hFit : 16 + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    have hFit64 : 16 + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hFit USize.size_le
    have hspec := Demo.demoMod_callSpec bs₁ bs₂ bs₃ hFit64
    have hsafe := hspec.toSafe Demo.demoMod_wf.toParametric
    let hdom := demoMod_fastInterpDom bs₁ bs₂ bs₃ hFit
    fastInterpCallInterp.run Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe hdom =
      refCallInterp.run Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe trivial ∧
    fastInterpCallInterp.run Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe hdom =
      Demo.demoExpected bs₁ bs₂ bs₃ := by
  intro hFit64 hspec hsafe hdom
  refine ⟨fastInterpCallInterp_eq_refCallInterp Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe hdom
      ⟨_, hspec⟩, ?_⟩
  exact (fastInterpCallInterp.sound Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe hdom
    _ hspec).symm

/-- Checked `Pack64VM` specialization on `Demo.demoMod` (given compiled `(P, hc)` and
`hchk : checkPacked P pp = true`). -/
theorem demoMod_fastInterp_eq_refInterp
    (bs₁ bs₂ bs₃ : ByteArray)
    {P : FastInterp.Prog} (hc : FastInterp.compile demoModT = .ok P)
    (pp : PackedProg) (hchk : checkPacked P pp = true)
    (hFit : 16 + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    have hFitG : (globBytes Demo.demoMod).size + bs₁.size + bs₂.size + bs₃.size < USize.size := by
      rw [demoMod_globBytes_size]; exact hFit
    have hFit64 : 16 + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hFit USize.size_le
    have hspec := Demo.demoMod_callSpec bs₁ bs₂ bs₃ hFit64
    have hsafe := hspec.toSafe Demo.demoMod_wf.toParametric
    fastInterpPack64CallChecked Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe hc pp hchk
        hFitG =
      refEvalCall Demo.demoMod Demo.demoMod_wf.toParametric bs₁ bs₂ bs₃ hsafe ∧
    fastInterpPack64CallChecked Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe hc pp hchk
        hFitG =
      Demo.demoExpected bs₁ bs₂ bs₃ := by
  intro hFitG hFit64 hspec hsafe
  refine ⟨fastInterpPack64CallChecked_eq_refInterp Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe
      hc pp hchk hFitG ⟨_, hspec⟩, ?_⟩
  exact (fastInterpPack64CallChecked_sound Demo.demoMod_wf hsafe hc pp hchk hFitG
    hspec).symm

/-- Checked `Pack64VM` `SoundCallInterp` corollary on `Demo.demoMod`: given the runtime
`checkPacked` validation condition `hpack` (verified at build time by the `#guard` below;
`Pack64.checkPacked` is intentionally non-exposed in Tier 0 for `.olean` size, whereas
`demoMod_fastInterp_eq_refInterp_uncond` above is fully kernel-unconditional for `VM.runSafe`),
`fastInterpPack64CallInterp` equals `refCallInterp` and `Demo.demoExpected`. -/
theorem demoMod_fastInterpPack64_eq_refInterp_of_checkPacked (bs₁ bs₂ bs₃ : ByteArray)
    (hpack : (match FastInterp.compile demoModT with
      | .ok P => checkPacked P (packProg P)
      | .error _ => false) = true)
    (hFit : 16 + bs₁.size + bs₂.size + bs₃.size < USize.size) :
    have hFit64 : 16 + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hFit USize.size_le
    have hspec := Demo.demoMod_callSpec bs₁ bs₂ bs₃ hFit64
    have hsafe := hspec.toSafe Demo.demoMod_wf.toParametric
    let hdom : FastInterpPack64Dom Demo.demoMod bs₁ bs₂ bs₃ :=
      ⟨hpack, by rw [demoMod_globBytes_size]; exact hFit⟩
    fastInterpPack64CallInterp.run Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe hdom =
      refCallInterp.run Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe trivial ∧
    fastInterpPack64CallInterp.run Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe hdom =
      Demo.demoExpected bs₁ bs₂ bs₃ := by
  intro hFit64 hspec hsafe hdom
  refine ⟨fastInterpPack64CallInterp_eq_refCallInterp Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe
      hdom ⟨_, hspec⟩, ?_⟩
  exact (fastInterpPack64CallInterp.sound Demo.demoMod Demo.demoMod_wf bs₁ bs₂ bs₃ hsafe
    hdom _ hspec).symm

-- Build-time witness that `FastInterpPack64Dom` is inhabited on `Demo.demoMod`
-- (`FastInterp.compile demoModT = .ok P` with `checkPacked P (packProg P) = true`).
#guard
  match FastInterp.compile demoModT with
  | .error _ => false
  | .ok P => checkPacked P (packProg P)

/-! ## 5. Purity & Axiom Audit (`#assert_std3` on QBE Lowering; `#print axioms` on FastInterp) -/

#assert_std3 WordLoopMem.toT_wf
#assert_std3 WordLoopMem.toT_ok_of_moduleWp
#assert_std3 WordLoopMem.toT_ok_of_callSpec

/-- info:
'WordLoopMem.FastInterpBridge.fastInterp_sound_general'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterp_sound_general

/-- info:
'WordLoopMem.FastInterpBridge.fastInterp_pack64_sound_general'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterp_pack64_sound_general

/-- info:
'WordLoopMem.FastInterpBridge.demoMod_fastInterpPack64_eq_refInterp_of_checkPacked'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.demoMod_fastInterpPack64_eq_refInterp_of_checkPacked

/-- info:
'WordLoopMem.FastInterpBridge.fastInterpCall_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterpCall_sound

/-- info:
'WordLoopMem.FastInterpBridge.fastInterpPack64CallChecked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterpPack64CallChecked_sound

/-- info:
'WordLoopMem.FastInterpBridge.fastInterpCallInterp_eq_refCallInterp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterpCallInterp_eq_refCallInterp

/-- info:
'WordLoopMem.FastInterpBridge.fastInterpPack64CallInterp_eq_refCallInterp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterpPack64CallInterp_eq_refCallInterp

/-- info:
'WordLoopMem.FastInterpBridge.fastInterpCall_eq_refInterp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterpCall_eq_refInterp

/-- info:
'WordLoopMem.FastInterpBridge.fastInterpPack64CallChecked_eq_refInterp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterpPack64CallChecked_eq_refInterp

/-- info:
'WordLoopMem.FastInterpBridge.fastInterpCall_eq_refRunCall_ok'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterpCall_eq_refRunCall_ok

/-- info:
'WordLoopMem.FastInterpBridge.fastInterpPack64CallChecked_eq_refRunCall_ok'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.fastInterpPack64CallChecked_eq_refRunCall_ok

/-- info:
'WordLoopMem.FastInterpBridge.demoMod_compile_isOk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.demoMod_compile_isOk

/-- info:
'WordLoopMem.FastInterpBridge.demoMod_fastInterp_eq_refInterp_uncond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.demoMod_fastInterp_eq_refInterp_uncond

/-- info:
'WordLoopMem.FastInterpBridge.demoMod_fastInterp_eq_refInterp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.FastInterpBridge.demoMod_fastInterp_eq_refInterp

end WordLoopMem.FastInterpBridge
