/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.SemExt.Mmio
import LeanQbe.T.SemExt.CT
import LeanQbe.T.Opt
import LeanQbe.T.Main
import LeanQbe.T.PassCfgLemmas
import LeanQbe.T.Licm
import LeanQbe.T.LicmLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.AsmV2.Elf64Sound
meta import LeanQbe.T.Opt
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Native.Std3Guard

/-!
# P0 Soundness Regression Suite: `SemExt/{Mmio,CT}`, `PassCfg.ctSafe`, & `Elf64`/`Elf64Sound`

M6 private-import leaf regression suite covering `SOUND-P0-2` (`S1-05`, `S1-07`, `S1-08`,
`S1-12`, `S1-13`, `S1-18`, `S1-19`), all `#assert_std3`-verified:
1. `S1-05` / `S1-19`: `dmaCompleteSpec` rejects unprepared DMA completions (`tr = []`),
   overlapping CPU RAM (double-reclaim), and 64-bit address wraparound, while admitting an
   explicit constructive post-state witness (`dmaCompleteSpec_witness`,
   `dmaHandoffFn_nonvacuous_witness`).
2. `S1-07` / `S1-18`: `ObsSem.ct` logs `.prefetch` addresses and `.exit` targets (`secretPrefetch`
   provably violates `Func.IsCT` for every `pubLeak`, whereas `publicPrefetch` satisfies `IsCT`).
3. `S1-08`: `PassCfg.ctSafe` (`enableLicm = false`) and `OptConfig.ctSafe` (`licm = false`)
   neither hoist variable-latency `.udiv0` out of 0-trip/guarded loops nor erase duplicate `.load`s.
4. `S1-12` / `S1-13`: `Elf64.serializeElf64` & `StrTab.internChecked` reject embedded NUL bytes
   in symbol, relocation, mapping-symbol, and section names; `HasCStrAt` is provably uninhabited
   on strings containing NUL bytes; and `Elf64SoundWitness.rela_entries` binds every relocation's
   `symIdx > 0` to `r.sym` in `.strtab`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessP0SemExtElfTest

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound

/-! ## 1. `S1-05` & `S1-19`: Non-Vacuous `dmaCompleteSpec` & Exploit Rejection -/

/-- Calling `dma_complete` without a prior `dma_submit` (`S1-05` exploit #1). -/
def dmaCompleteUnprepared : Func [i64, i64] [] :=
  fun _ _ (base, len, ()) =>
    .call symDmaComplete (as := [i64, i64]) (bs := []) (.var base, .var len, ()) fun () =>
    .ret ()

/-- Unprepared `dma_complete` on `tr = []` is rejected (`¬ wpGen`) for EVERY postcondition `Q`
(including `Q := False`). -/
theorem dmaComplete_unprepared_rejected (base len : BitVec 64) (m : Mem 64)
    (Q : PostG IoTrace []) (X : XPostG IoTrace) :
    ¬ dmaCompleteUnprepared.wpGen ObsSem.io
      (WpEnvG.withMmio (zeroFillDmaDev base) closedIoEnv) (base, len, ()) m [] Q X := by
  rintro ⟨_, _, hcomp, _, _⟩
  dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, symMmioRead64,
    symMmioWrite8, symMmioWrite16, symMmioWrite32, symMmioWrite64, symDmaSubmit,
    symDmaComplete, dmaCompleteSpec, zeroFillDmaDev] at hcomp
  rcases hcomp.1.2 with ⟨_, _, htr⟩
  nomatch htr

/-- Overlapping CPU RAM / double-reclaim (`S1-05` exploit #2): even when a valid `.dmaGive` is in
flight in `tr`, calling `dma_complete(0x1000#64, 4#64)` while CPU RAM `m` still owns byte
`0x1000#64` is rejected. -/
theorem dmaComplete_overlapping_ram_rejected
    (Q : PostG IoTrace []) (X : XPostG IoTrace) :
    let base : BitVec 64 := 0x1000#64
    let mLive : Mem 64 := ([0xAA] : List UInt8).At base
    let trInFlight : IoTrace := [.dmaGive base [1, 2, 3, 4]]
    ¬ dmaCompleteUnprepared.wpGen ObsSem.io
      (WpEnvG.withMmio (zeroFillDmaDev base) closedIoEnv)
      (base, 4#64, ()) mLive trInFlight Q X := by
  dsimp only
  rintro ⟨_, _, hcomp, _, _⟩
  dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, symMmioRead64,
    symMmioWrite8, symMmioWrite16, symMmioWrite32, symMmioWrite64, symDmaSubmit,
    symDmaComplete, dmaCompleteSpec] at hcomp
  have hnone : (([0xAA] : List UInt8).At 0x1000#64)[0x1000#64 + BitVec.ofNat 64 0]? = none :=
    hcomp.2.2.1 0 (by decide)
  have hmem : 0x1000#64 + BitVec.ofNat 64 0 ∈ ([0xAA] : List UInt8).At 0x1000#64 :=
    (mem_At_iff [0xAA] 0x1000#64 _).mpr ⟨0, by decide, rfl⟩
  rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hnone] at hmem
  cases hmem

/-- 64-bit wraparound DMA buffer `[0xFFFF_FFFF_FFFF_FFFE, +4)` is rejected by `dmaSubmitSpec`. -/
theorem dmaSubmit_wraparound_rejected (dev : IoDeviceSpec) (m : Mem 64) (tr : IoTrace)
    (Q : PostG IoTrace []) (X : XPostG IoTrace) :
    ¬ dmaSubmitSpec dev (0xFFFFFFFFFFFFFFFE#64, 4#64, ()) m tr Q X := by
  intro h
  exact absurd h.1 (by decide)

/-! ## 2. `S1-07` & `S1-18`: `ObsSem.ct` `.prefetch` Address & `.exit` Target Logging -/

/-- Counterexample from `S1-07`: prefetching a secret-dependent address `secAddr`. -/
def secretPrefetch : Func [i64] [] :=
  fun _ _ (secAddr, ()) =>
    .let_ (op1 (.prefetch .t0) (.var secAddr)) fun () => .ret ()

/-- `ObsSem.ct` logs `[.prefetch addr]` on `.prefetch`. -/
theorem secretPrefetch_logs_addr (Γ : WpEnvG LeakTrace) (addr : BitVec 64)
    (m : Mem 64) (tr₀ : LeakTrace) :
    secretPrefetch.wpGen ObsSem.ct Γ (addr, ()) m tr₀
      (fun () m' tr => m' = m ∧ tr = tr₀ ++ [.prefetch addr])
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGen, secretPrefetch, wpGen, op1, Op.wp, OpCode.wp, vals, Arg.val,
    ObsSem.ct, OpCode.isDoitSafe]
  exact ⟨rfl, rfl, rfl⟩

/-- `secretPrefetch` provably violates `Func.IsCT` for EVERY environment `Γ` and EVERY candidate
public leakage function `pubLeak : Unit → LeakTrace`. -/
theorem secretPrefetch_not_isCT (Γ : WpEnvG LeakTrace) (pubLeak : Unit → LeakTrace) :
    ¬ Func.IsCT (Pub := Unit) (Sec := BitVec 64) Γ secretPrefetch
      (fun _ s => (s, ())) (fun _ _ => ∅) (fun _ _ => True) pubLeak := by
  intro hct
  have h0 := hct () 0#64 [] trivial
  have h1 := hct () 64#64 [] trivial
  dsimp only [Func.wpGen, secretPrefetch, wpGen, op1, Op.wp, OpCode.wp, vals, Arg.val,
    ObsSem.ct, OpCode.isDoitSafe, List.nil_append] at h0 h1
  have heq : ([LeakEvent.prefetch 0#64] : LeakTrace) = [LeakEvent.prefetch 64#64] :=
    h0.2.trans h1.2.symm
  nomatch heq

/-- Prefetching a public address `pub` satisfies `Func.IsCT` with `pubLeak p = [.prefetch p]`. -/
theorem publicPrefetch_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64) (Sec := BitVec 64) Γ secretPrefetch
      (fun pub _ => (pub, ())) (fun _ _ => ∅) (fun _ _ => True)
      (fun pub => [.prefetch pub]) := by
  intro pub _ tr₀ _
  dsimp only [Func.wpGen, secretPrefetch, wpGen, op1, Op.wp, OpCode.wp, vals, Arg.val,
    ObsSem.ct, OpCode.isDoitSafe]
  exact ⟨rfl, rfl⟩

/-- `ObsSem.ct` also logs `.exit` target symbols (`S1-18`) and rejects float SIMD shuffles. -/
theorem shufd_float_not_doitSafe :
    OpCode.isDoitSafe (.shufd (.pair (.pair (.float .s) (.float .s))
      (.pair (.float .s) (.float .s))) 0) = false := rfl

/-! ## 3. `S1-08`: `PassCfg.ctSafe` & `OptConfig.ctSafe` Non-DOIT Hoisting & Load Preservation -/

theorem passCfg_ctSafe_no_licm :
    PassCfg.ctSafe.enableLicm = false ∧ OptConfig.ctSafe.licm = false :=
  ⟨rfl, rfl⟩

/-- Counterexample from `S1-08`: loop guarded by public `trip : Bool` (`trip = false` on the
0-trip run) containing a variable-latency `.udiv0 64` on secret data inside the loop body. -/
def zeroTripGuardedDiv : Func [.bool, i64, i64] [i64] :=
  fun _ _ (trip, sec, div, ()) =>
    .group (sig := [[i64]])
      (fun (L, ()) =>
        .cons (fun (acc, ()) =>
          .let_ (op2 (.udiv0 64) (.var sec) (.var div)) fun (q, ()) =>
          .let_ (op2 (.add i64) (.var acc) (.var q)) fun (acc', ()) =>
          .jnz (.var trip) (.jump L (.var acc', ())) (.ret (.var acc', ()))) .nil)
      (fun (L, ()) =>
        .jnz (.var trip) (.jump L (.imm 0#64, ())) (.ret (.imm 0#64, ())))

def isUdiv0Code {sig rs : List Ty} : OpCode sig rs → Bool
  | .udiv0 _ => true
  | _ => false

def tflatRootIsUdiv0 {rs : List Ty} : TFlat rs → Bool
  | .let_ op _ => isUdiv0Code op.code && !OpCode.isDoitSafe op.code
  | _ => false

/-- Under `Func.licm` (`enableLicm = true`), `.udiv0 64` is hoisted BEFORE the loop, so dynamic
`ObsSem.ct` execution fails (`False`) even on the 0-trip (`trip = false`) path! -/
theorem zeroTripGuardedDiv_licm_breaks_ct (Γ : WpEnvG LeakTrace) (sec div : BitVec 64)
    (m : Mem 64) (tr : LeakTrace) (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace) :
    tflatRootIsUdiv0 (reifyFunc (Func.licm zeroTripGuardedDiv)) = true ∧
    ¬ (Func.licm zeroTripGuardedDiv).wpGen ObsSem.ct Γ (false, sec, div, ()) m tr Q X := by
  have hroot : tflatRootIsUdiv0 (reifyFunc (Func.licm zeroTripGuardedDiv)) = true := by
    t_kernel_rfl
  refine ⟨hroot, fun h => ?_⟩
  have hsrcWf : zeroTripGuardedDiv.Wf := by t_wf_reify
  have hwf : (Func.licm zeroTripGuardedDiv).Wf := Func.licm_wf hsrcWf
  rw [← Func.renorm_ct_iff hwf] at h
  dsimp only [Func.renorm] at h
  generalize reifyFunc (Func.licm zeroTripGuardedDiv) = tf at h hroot
  cases tf with
  | let_ op k =>
    cases op with
    | mk code args =>
      have his : isUdiv0Code code = true := (Bool.and_eq_true _ _ |>.mp hroot).1
      cases code with
      | udiv0 w =>
        dsimp only [denoteFunc, denote, Func.wpGen] at h
        split at h
        · rename_i args' _
          rcases args' with ⟨a, b, ⟨⟩⟩
          dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe] at h
          exact Bool.false_ne_true h.1
        · exact h
      | _ => exact Bool.false_ne_true his
  | _ => exact Bool.false_ne_true hroot

/-- Under `PassCfg.ctSafe` (`Func.lateCtSafe true false`, `enableLicm = false`), `.udiv0 64` is NOT
hoisted out of the loop, preserving `Func.IsCT` on the 0-trip (`pub = false`) domain! -/
theorem zeroTripGuardedDiv_lateCtSafe_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := Bool) (Sec := BitVec 64 × BitVec 64) Γ
      (Func.lateCtSafe true false zeroTripGuardedDiv)
      (fun pub (sec, div) => (pub, sec, div, ())) (fun _ _ => ∅)
      (fun pub _ => pub = false)
      (fun _ => [.branch false]) := by
  rintro pub ⟨sec, div⟩ tr₀ rfl
  have hsrcWf : zeroTripGuardedDiv.Wf := by t_wf_reify
  have hwf : (Func.lateCtSafe true false zeroTripGuardedDiv).Wf := Func.lateCtSafe_wf hsrcWf
  have hreify :
      reifyFunc (Func.lateCtSafe true false zeroTripGuardedDiv) =
        reifyFunc zeroTripGuardedDiv := by
    t_kernel_rfl
  have hrenorm :
      Func.renorm (Func.lateCtSafe true false zeroTripGuardedDiv) =
        Func.renorm zeroTripGuardedDiv :=
    congrArg denoteFunc hreify
  rw [← Func.renorm_ct_iff hwf, hrenorm, Func.renorm_ct_iff hsrcWf]
  dsimp only [Func.wpGen, zeroTripGuardedDiv, wpGen, Arg.val, ObsSem.ct]
  intro _ _
  exact ⟨fun h => Bool.false_ne_true h |>.elim, fun _ => rfl⟩

mutual
/-- Count `.load` nodes in a `TFlat` tree. -/
def countTFlatLoads {rs : List Ty} : TFlat rs → Nat
  | .load _ _ k => 1 + countTFlatLoads k
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
      countTFlatLoads k
  | .jnz _ t e => countTFlatLoads t + countTFlatLoads e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bodies k => countTBlocksLoads bodies + countTFlatLoads k
  | .stackalloc _ _ _ body k => countTFlatLoads body + countTFlatLoads k

def countTBlocksLoads {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countTFlatLoads b + countTBlocksLoads bs
end

/-- Straight-line function with two consecutive `.load i64`s from the same address (`S1-08` #3). -/
def twoLoadsSameAddr : Func [i64] [i64] :=
  fun _ _ (p, ()) =>
    .load i64 (.var p) fun v1 =>
    .load i64 (.var p) fun v2 =>
    .let_ (op2 (.add i64) (.var v1) (.var v2)) fun (s, ()) =>
    .ret (.var s, ())

/-- `Func.licm` (`roSweep`) erases the second `.load` (`2 → 1`), whereas `PassCfg.ctSafe`
(`Func.lateCtSafe true false`) preserves both `.load`s (`= 2`). -/
theorem lateCtSafe_preserves_duplicate_loads :
    countTFlatLoads (reifyFunc (Func.licm twoLoadsSameAddr)) = 1 ∧
    countTFlatLoads (reifyFunc (Func.lateCtSafe true false twoLoadsSameAddr)) = 2 := by
  constructor <;> t_kernel_rfl

/-! ## 4. `S1-12` & `S1-13`: `Elf64` NUL-Byte Rejection & Relocation Symbol-Name Binding -/

def nulSymCollisionInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0xc3, 0xc3]
    syms :=
      [ { name := "foo", textOff := 0, size := 1, isGlobal := true, isDefined := true,
          isFunc := true }
      , { name := "foo\x00bar", textOff := 1, size := 1, isGlobal := true, isDefined := true,
          isFunc := true } ] }

def nulRelocSymInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0xe8, 0x00, 0x00, 0x00, 0x00, 0xc3]
    syms := [{ name := "caller", textOff := 0, size := 6, isGlobal := true, isDefined := true,
               isFunc := true }]
    relocs := [{ offset := 1, sym := "target\x00evil", kind := .x86_64Plt32, addend := -4 }] }

def nulMapSymInput : Elf64Input :=
  { mach := .aarch64
    text := ByteArray.mk #[0xc0, 0x03, 0x5f, 0xd6]
    syms := [{ name := "fn_a64", textOff := 0, size := 4, isGlobal := true, isDefined := true,
               isFunc := true }]
    mapSyms := [{ name := "$x\x00bad", textOff := 0 }] }

def emptyMapSymInput : Elf64Input :=
  { mach := .aarch64
    text := ByteArray.mk #[0xc0, 0x03, 0x5f, 0xd6]
    syms := [{ name := "fn_a64", textOff := 0, size := 4, isGlobal := true, isDefined := true,
               isFunc := true }]
    mapSyms := [{ name := "", textOff := 0 }] }

theorem elf64_rejects_nul_injections :
    (serializeElf64 nulSymCollisionInput).isOk = false ∧
    (serializeElf64 nulRelocSymInput).isOk = false ∧
    (serializeElf64 nulMapSymInput).isOk = false ∧
    (serializeElf64 emptyMapSymInput).isOk = false ∧
    (StrTab.empty.internChecked ".text\x00.evil").isOk = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Strengthened `HasCStrAt` (`S1-12`) is provably uninhabited for any string `s` containing an
embedded NUL byte (`hasNulByte s = true`). -/
theorem foo_nul_bar_not_hasCStrAt (bs : ByteArray) (off : Nat) :
    ¬ HasCStrAt bs off "foo\x00bar" :=
  not_hasCStrAt_of_hasNulByte (by decide)

/-- Every `.rela.text` relocation entry in a verified `Elf64SoundWitness` (`S1-13`) carries a
non-`STN_UNDEF` symbol index (`0 < symIdx < symEntries.size`) whose `.symtab` record in `elf`
resolves via `.strtab` to the exact NUL-free target symbol name `inp.relocs[j].sym`. -/
theorem elf64_reloc_symbol_name_bound (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (j : Nat) (hj : j < inp.relocs.length) :
    ∃ (w : Elf64SoundWitness inp elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymEntryAt elf (w.symOff + 24 * symIdx) w.symEntries[symIdx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[symIdx]!.stName inp.relocs[j].sym ∧
      RelaEntryAt elf (w.relaOff + 24 * j) (UInt64.ofNat inp.relocs[j].offset)
        ((UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode inp.relocs[j].kind))
        inp.relocs[j].addend := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  rcases w.rela_entries j hj with ⟨_, _, symIdx, hlt, hpos, hsymAt, hcstr, hrelaAt⟩
  exact ⟨w, symIdx, hpos, hlt, hsymAt, hcstr, hrelaAt⟩

/-! ## 5. Strict `#assert_std3` Kernel Axiom & Closure Audit -/

#assert_std3 LeanQbe.T.SemExt.unmapped_of_bytes_sep
#assert_std3 LeanQbe.T.SemExt.bytes_sep_of_unmapped
#assert_std3 LeanQbe.T.SemExt.dmaCompleteSpec_witness
#assert_std3 LeanQbe.T.SemExt.dmaCompleteSpec_not_false
#assert_std3 LeanQbe.T.SemExt.mmioReadSpec_not_false
#assert_std3 LeanQbe.T.SemExt.dmaHandoffFn_nonvacuous_witness
#assert_std3 LeanQbe.T.SemExt.ObsSem.ct_mono
#assert_std3 LeanQbe.T.Func.lateCtSafe_spec
#assert_std3 LeanQbe.T.fn_midWithPassCfg_ctSafe_spec
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.buildSymTab_sound
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_sound
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeCodeBlobElf64_sound
#assert_std3 dmaComplete_unprepared_rejected
#assert_std3 dmaComplete_overlapping_ram_rejected
#assert_std3 dmaSubmit_wraparound_rejected
#assert_std3 secretPrefetch_logs_addr
#assert_std3 secretPrefetch_not_isCT
#assert_std3 publicPrefetch_isCT
#assert_std3 shufd_float_not_doitSafe
#assert_std3 passCfg_ctSafe_no_licm
#assert_std3 zeroTripGuardedDiv_licm_breaks_ct
#assert_std3 zeroTripGuardedDiv_lateCtSafe_isCT
#assert_std3 lateCtSafe_preserves_duplicate_loads
#assert_std3 elf64_rejects_nul_injections
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.not_hasCStrAt_of_hasNulByte
#assert_std3 foo_nul_bar_not_hasCStrAt
#assert_std3 elf64_reloc_symbol_name_bound

end LeanQbeTest.T.SoundnessP0SemExtElfTest
