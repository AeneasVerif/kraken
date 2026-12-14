/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.AsmV2.NativeBridgeCommon
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Arch-Parametric Native Example Proof Kit (`LeanQbe.T.Native.ExampleKit`)

ISA-independent (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.{X64,AArch64}` imports, `<= std3`) shared
operational `byteSem` witness and arena/stack-framing proof machinery for dual-arch
`{Amd64,Arm64}/Examples/Native*` realization modules:

- `ArchBenchOps` / `ArchBenchOk`: arch-parametric bundle over `NativeMachine`,
  `AsmV2.LowInitStateOps`, `CodeLoaded`, and host-free `byteSem` operational lifting.
- `ArchBenchOk.returns_linkedCert_slab2In1Scr`: single closed theorem discharging 3-slice
  (`(work ++ in0) ++ in1`) arena splitting via `FrameCalc` V2.6 `fperm`, low-memory stack
  disjointness, `ConformingCall` assembly, `shrink_entryFrame` stack shrinking, and
  `LinkedCert` -> `byteSem` operational `CodeImage.Returns` lifting.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native.ExampleKit

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.AsmV2

private theorem mem_At_inter_empty (bs1 bs2 : List UInt8) (a1 a2 : BitVec 64)
    (h1 : a1.toNat + bs1.length ≤ a2.toNat) (h2 : a2.toNat + bs2.length < 2 ^ 64) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro p hp
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hp
  have h1' := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
  have h2' := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.2
  rw [get?_At bs1 a1 p (by omega)] at h1'
  rw [get?_At bs2 a2 p (by omega)] at h2'
  have hlt1 : (p - a1).toNat < bs1.length :=
    match Nat.lt_or_ge (p - a1).toNat bs1.length with
    | Or.inl h => h
    | Or.inr h => by rw [List.getElem?_eq_none h] at h1'; cases h1'
  have hlt2 : (p - a2).toNat < bs2.length :=
    match Nat.lt_or_ge (p - a2).toNat bs2.length with
    | Or.inl h => h
    | Or.inr h => by rw [List.getElem?_eq_none h] at h2'; cases h2'
  simp only [BitVec.toNat_sub] at hlt1 hlt2
  have := p.isLt; have := a1.isLt; have := a2.isLt
  omega

/-- Data/predicate fields of an architecture's native example realization & witness interface.
Kept separate from `ArchBenchOk : Prop` so Lean emits zero proof-projection boilerplate. -/
public structure ArchBenchOps where
  mach : NativeMachine
  initOps : LowInitStateOps mach.abi
  CodeLoaded : CodeImage → Int64 → mach.abi.T.mach.Host → Prop
  byteSem : NativeSem
  ProgClean : mach.abi.T.mach.Host → Prop

/-- Proof laws (`Prop`) for `ArchBenchOps`: loader/init validity, stack floor `≥ 0x18000`, and
operational `Eventually` -> `byteSem` `CodeImage.Returns` lifting at `baseAddr = 0x400000`,
`ra = 0x1234`. -/
public structure ArchBenchOk (S : ArchBenchOps) : Prop where
  hLoaded : LoadedOk S.mach S.CodeLoaded
  hInit : LowInitStateOk S.mach.addrEq S.initOps
  loAddr_ge : 0x18000 ≤ S.initOps.loAddr.toNat
  returns_byteSem :
    ∀ {hostOf : Int64 → S.mach.abi.T.mach.Host} {img : CodeImage}
      {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
      {ins : NativeInputs} {obs : NativeObs},
      img.Spec (S.mach.hostNativeSem S.CodeLoaded hLoaded hostOf maxNativeStack)
        dom fn abi post →
      img.text.size < 2 ^ 63 →
      dom ins = true →
      (∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
        S.ProgClean (hostOf base)) →
      (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 →
      S.CodeLoaded img 0x400000 (hostOf 0x400000) →
      ∀ (off : Nat), img.entry? fn = some off → off < img.text.size →
      ∀ (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : S.mach.abi.T.mach.MData) (R : Mem 64 → Prop),
        ConformingCall S.mach img 0x400000 abi ins inBufs scrBufs s 0x1234 maxNativeStack R →
        Eventually (S.mach.abi.T.mach.step (hostOf 0x400000))
          (fun st => S.mach.abi.T.mach.pc st = S.mach.toAddr 0x1234 ∧
            S.mach.abi.retGpr (S.mach.abi.T.mach.data st) = obs.rc ∧
            ArenaReadsOuts (S.mach.abi.T.mach.mem (S.mach.abi.T.mach.data st))
              scrBufs abi.outs obs.outs)
          (S.mach.abi.T.mach.mkState s (S.mach.toAddr ((0x400000 : Int64) + Int64.ofNat off))) →
        img.Returns S.byteSem fn abi ins obs

private theorem slab3_bounds {wLen l0 l1 : Nat} {workPtr in0Ptr in1Ptr : BitVec 64}
    (hptr0 : workPtr + BitVec.ofNat 64 wLen = in0Ptr)
    (hptr1 : workPtr + BitVec.ofNat 64 (wLen + l0) = in1Ptr)
    (hfit : workPtr.toNat + (wLen + l0 + l1) ≤ 0x18000) :
    ((wLen + l0) + l1 ≤ 2 ^ 64) ∧ (wLen + l0 ≤ 2 ^ 64) ∧
    (in0Ptr.toNat + l0 < 2 ^ 64) ∧ (in1Ptr.toNat + l1 < 2 ^ 64) ∧
    (workPtr.toNat + wLen < 2 ^ 64) := by
  have hp0 : in0Ptr.toNat = workPtr.toNat + wLen := by
    rw [← hptr0, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp1 : in1Ptr.toNat = workPtr.toNat + (wLen + l0) := by
    rw [← hptr1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

private theorem fit0_of_size_lt {sz : Nat} (hsz : sz < 2 ^ 63) :
    (0x400000 : Int64).toUInt64.toNat + sz < 2 ^ 64 := by
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega

private theorem matches_inputs_pair (p0 p1 : BitVec 64) (b0 b1 : List UInt8) :
    ArenaMatchesInputs [(p0, b0), (p1, b1)] #[b0, b1] :=
  ⟨rfl, fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl⟩

private theorem matches_scratch_rep (workPtr : BitVec 64) (workLen : Nat) :
    ArenaMatchesScratch [(workPtr, List.replicate workLen 0)] #[workLen] :=
  ⟨rfl, fun j hj => match j, hj with | 0, _ => rfl⟩

private theorem argsIn_2In1Scr (A : LeanQbe.T.BenchmarkCertKit.BenchAbi) {s : A.T.mach.MData}
    {in0Ptr in1Ptr workPtr : BitVec 64} {in0Bs in1Bs : List UInt8} {workLen : Nat}
    (e0 : A.argAt 0 s = in0Ptr)
    (e1 : A.argAt 1 s = BitVec.ofNat 64 in0Bs.length)
    (e2 : A.argAt 2 s = in1Ptr)
    (e3 : A.argAt 3 s = BitVec.ofNat 64 in1Bs.length)
    (e4 : A.argAt 4 s = workPtr)
    (e5 : A.argAt 5 s = BitVec.ofNat 64 workLen) :
    AbiArgsIn A
      (NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen])
      [(in0Ptr, in0Bs), (in1Ptr, in1Bs)] [(workPtr, List.replicate workLen 0)] s :=
  fun i hi h6 =>
    match i, hi, h6 with
    | 0, _, _ => e0 | 1, _, _ => e1 | 2, _, _ => e2 | 3, _, _ => e3 | 4, _, _ => e4
    | 5, _, _ => by
      change A.argAt 5 s = BitVec.ofNat 64 (List.replicate workLen (0 : UInt8)).length
      rw [List.length_replicate]; exact e5

private theorem slab3_arenaMem {workLen : Nat} {in0Bs in1Bs slabBytes : List UInt8}
    {workPtr in0Ptr in1Ptr : BitVec 64}
    (hslab : slabBytes = (List.replicate workLen 0 ++ in0Bs) ++ in1Bs)
    (hptr0 : workPtr + BitVec.ofNat 64 workLen = in0Ptr)
    (hptr1 : workPtr + BitVec.ofNat 64 (workLen + in0Bs.length) = in1Ptr)
    (hfit : workPtr.toNat + (workLen + in0Bs.length + in1Bs.length) ≤ 0x18000) :
    (arenaMem [(in0Ptr, in0Bs), (in1Ptr, in1Bs)] ⋆
      arenaMem [(workPtr, List.replicate workLen 0)]) (slabBytes.At workPtr) := by
  let workBs : List UInt8 := List.replicate workLen 0
  have hwLen : workBs.length = workLen := List.length_replicate
  obtain ⟨hb1, hb2, _⟩ := slab3_bounds hptr0 hptr1 hfit
  have hlen12 : (workBs ++ in0Bs).length = workLen + in0Bs.length := by
    rw [List.length_append, hwLen]
  have hsep1 := Mem.At_append_sep (workBs ++ in0Bs) in1Bs workPtr (hlen12 ▸ hb1)
  have hsep2 := Mem.At_append_sep workBs in0Bs workPtr (hwLen.symm ▸ hb2)
  have hpred : Eq (slabBytes.At workPtr) =
      ((Eq (workBs.At workPtr) ⋆ Eq (in0Bs.At in0Ptr)) ⋆ Eq (in1Bs.At in1Ptr)) := by
    rw [hslab, hsep1, hlen12, hptr1, hsep2, hwLen, hptr0]
  have hself : ((Eq (workBs.At workPtr) ⋆ Eq (in0Bs.At in0Ptr)) ⋆ Eq (in1Bs.At in1Ptr))
      (slabBytes.At workPtr) := by
    rw [← hpred]
  dsimp only [arenaMem]
  rw [sep_emp, sep_emp]
  fperm hself

private theorem initStack_entryFrame {S : ArchBenchOps} (hS : ArchBenchOk S)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) :
    S.mach.abi.entryFrame (S.initOps.mkInit [] a0 a1 a2 a3 a4 a5)
      (S.mach.toAddr 0x1234) maxNativeStack
      ((S.initOps.memBytes []).At S.initOps.loAddr) := by
  have hs := hS.hInit.mem_split (payload := []) (Nat.zero_le _) a0 a1 a2 a3 a4 a5
  dsimp only at hs
  rw [hS.hInit.mem_eq [] a0 a1 a2 a3 a4 a5, Nat.sub_self, List.take_zero,
    ← eq_nil_At S.initOps.arenaBase, ← eq_nil_At S.initOps.loAddr, emp_sep, sep_emp] at hs
  exact hs

private theorem slab_disj_initStack {S : ArchBenchOps} (hS : ArchBenchOk S)
    {slabBytes : List UInt8} {workPtr : BitVec 64}
    (hfit : workPtr.toNat + slabBytes.length ≤ 0x18000) :
    (slabBytes.At workPtr).inter ((S.initOps.memBytes []).At S.initOps.loAddr) = ∅ := by
  have hhi := hS.hInit.mem_below_2pow63 (payload := []) (Nat.zero_le _)
  have hlo := hS.loAddr_ge
  exact mem_At_inter_empty slabBytes (S.initOps.memBytes []) workPtr S.initOps.loAddr
    (by omega) (by omega)

/-- Lift an arch-parametric `BenchAbi` concrete `Eventually` witness over a 3-slice arena slab
`(List.replicate workLen 0 ++ in0Bs) ++ in1Bs` at `workPtr` (below `0x18000`) directly into an
operational `img.Returns S.byteSem fn abi #[in0Bs, in1Bs] { rc := retVal }` witness (`<= std3`). -/
public theorem ArchBenchOk.returns_linkedCert_slab2In1Scr
    {S : ArchBenchOps} [PostPairOk S.mach.abi.T] (hS : ArchBenchOk S)
    {U : QbeUnit} {nX maxBound : Nat}
    (cert : LinkedCert S.mach.abi.T S.mach.abi.L S.mach.abi.lt S.mach.abi.hcl
      U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → S.mach.abi.T.mach.Host}
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      cert.code.IsInfixAt (S.mach.abi.T.mach.prog (hostOf base)) 0 ∧
      S.CodeLoaded img base (hostOf base))
    (hclean : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      S.ProgClean (hostOf base))
    {fn : Sym} (hfn : fn ∈ exports)
    {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hcall : QbeCallSpec U fn abi dom post)
    {workLen : Nat}
    (habi : abi = NativeAbi.ofArgs
      #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen])
    {in0Bs in1Bs : List UInt8}
    (hdom : dom #[in0Bs, in1Bs] = true)
    (slabBytes : List UInt8)
    (workPtr in0Ptr in1Ptr a1 a3 a5 retVal : BitVec 64)
    (hslab : slabBytes = (List.replicate workLen 0 ++ in0Bs) ++ in1Bs)
    (hptr0 : workPtr + BitVec.ofNat 64 workLen = in0Ptr)
    (hptr1 : workPtr + BitVec.ofNat 64 (workLen + in0Bs.length) = in1Ptr)
    (hfit : workPtr.toNat + (workLen + in0Bs.length + in1Bs.length) ≤ 0x18000)
    (ha1 : a1 = BitVec.ofNat 64 in0Bs.length)
    (ha3 : a3 = BitVec.ofNat 64 in1Bs.length)
    (ha5 : a5 = BitVec.ofNat 64 workLen)
    (hHostEv : ∀ (h : S.mach.abi.T.mach.Host),
      cert.code.IsInfixAt (S.mach.abi.T.mach.prog h) 0 →
      S.mach.abi.T.LabelsUnique h →
      ∀ (s : S.mach.abi.T.mach.MData) (ra : S.mach.abi.T.mach.Addr) (Plo : Mem 64 → Prop),
        S.mach.abi.argAt 0 s = in0Ptr →
        S.mach.abi.argAt 1 s = a1 →
        S.mach.abi.argAt 2 s = in1Ptr →
        S.mach.abi.argAt 3 s = a3 →
        S.mach.abi.argAt 4 s = workPtr →
        S.mach.abi.argAt 5 s = a5 →
        S.mach.abi.stackPre s ra →
        (S.mach.abi.T.mach.mem s =⋆
          Eq (slabBytes.At workPtr) ⋆ S.mach.abi.entryFrame s ra (cert.bound fn) ⋆ Plo) →
        Eventually (S.mach.abi.T.mach.step h)
          (fun st => S.mach.abi.T.mach.pc st = ra ∧
            S.mach.abi.retGpr (S.mach.abi.T.mach.data st) = retVal)
          (S.mach.abi.T.mach.mkState s (S.mach.abi.T.mach.labelAddr h fn))) :
    img.Returns S.byteSem fn abi #[in0Bs, in1Bs] { rc := retVal } := by
  let inBufs : List (BitVec 64 × List UInt8) := [(in0Ptr, in0Bs), (in1Ptr, in1Bs)]
  let scrBufs : List (BitVec 64 × List UInt8) := [(workPtr, List.replicate workLen 0)]
  let stackMem : Mem 64 := (S.initOps.memBytes []).At S.initOps.loAddr
  let arenaM : Mem 64 := slabBytes.At workPtr
  let s0 := S.initOps.mkInit [] in0Ptr a1 in1Ptr a3 workPtr a5
  let s := S.initOps.setMem s0 (arenaM.union stackMem)
  obtain ⟨_, _, hnw0, hnw1, hnws⟩ := slab3_bounds hptr0 hptr1 hfit
  have hslabLen : slabBytes.length = workLen + in0Bs.length + in1Bs.length := by
    rw [hslab, List.length_append, List.length_append, List.length_replicate]
  have hdisj : arenaM.inter stackMem = ∅ :=
    slab_disj_initStack hS (hslabLen.symm ▸ hfit)
  have hframeMax : S.mach.abi.entryFrame s (S.mach.toAddr 0x1234) maxNativeStack stackMem := by
    rw [hS.hInit.entryFrame_setMem]
    exact initStack_entryFrame hS in0Ptr a1 in1Ptr a3 workPtr a5
  have hmemMax : (S.mach.abi.T.mach.mem s =⋆
      (arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      S.mach.abi.entryFrame s (S.mach.toAddr 0x1234) maxNativeStack ⋆ emp) := by
    rw [hS.hInit.mem_setMem, sep_assoc, sep_iff]
    refine ⟨arenaM, stackMem, rfl, hdisj, slab3_arenaMem hslab hptr0 hptr1 hfit, ?_⟩
    rw [sep_emp]; exact hframeMax
  have hargs0 := hS.hInit.args_eq [] in0Ptr a1 in1Ptr a3 workPtr a5
  have hspPre : S.mach.abi.stackPre s (S.mach.toAddr 0x1234) := by
    rw [hS.hInit.stackPre_setMem]
    exact hS.hInit.stack_pre [] in0Ptr a1 in1Ptr a3 workPtr a5
  have e0 : S.mach.abi.argAt 0 s = in0Ptr := (hS.hInit.argAt_setMem 0 _ _).trans hargs0.1
  have e1 : S.mach.abi.argAt 1 s = a1 := (hS.hInit.argAt_setMem 1 _ _).trans hargs0.2.1
  have e2 : S.mach.abi.argAt 2 s = in1Ptr := (hS.hInit.argAt_setMem 2 _ _).trans hargs0.2.2.1
  have e3 : S.mach.abi.argAt 3 s = a3 := (hS.hInit.argAt_setMem 3 _ _).trans hargs0.2.2.2.1
  have e4 : S.mach.abi.argAt 4 s = workPtr :=
    (hS.hInit.argAt_setMem 4 _ _).trans hargs0.2.2.2.2.1
  have e5 : S.mach.abi.argAt 5 s = a5 :=
    (hS.hInit.argAt_setMem 5 _ _).trans hargs0.2.2.2.2.2
  have hconf : ConformingCall S.mach img 0x400000 abi #[in0Bs, in1Bs]
      inBufs scrBufs s 0x1234 maxNativeStack emp :=
    { matches_inputs := matches_inputs_pair in0Ptr in1Ptr in0Bs in1Bs
      matches_scratch := habi ▸ matches_scratch_rep workPtr workLen
      no_wrap_in := fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb1
        · exact hnw0
        · rcases List.mem_cons.mp hb1 with rfl | hnil
          · exact hnw1
          · exact nomatch hnil
      no_wrap_scr := fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hnil
        · dsimp only; rw [List.length_replicate]; exact hnws
        · exact nomatch hnil
      abi_wf := hcall.abi_wellFormed_of_dom hdom
      ra_outside := Or.inl (by decide)
      args_in := habi ▸ argsIn_2In1Scr S.mach.abi e0 (e1.trans ha1) e2 (e3.trans ha3) e4
        (e5.trans ha5)
      stack_pre := hspPre
      mem_sep := hmemMax }
  have hboundLe : cert.bound fn ≤ maxNativeStack := Nat.le_trans (cert.bound_le_max fn) hmax
  obtain ⟨Plo, hShrink⟩ := S.mach.shrink_entryFrame s (S.mach.toAddr 0x1234)
    (cert.bound fn) maxNativeStack hboundLe (by unfold maxNativeStack; decide) stackMem hframeMax
  have hmemBound : (S.mach.abi.T.mach.mem s =⋆
      Eq arenaM ⋆ S.mach.abi.entryFrame s (S.mach.toAddr 0x1234) (cert.bound fn) ⋆ Plo) := by
    rw [hS.hInit.mem_setMem, sep_assoc, sep_iff]
    refine ⟨arenaM, stackMem, rfl, hdisj, rfl, ?_⟩
    fperm hShrink
  have hfit0 := fit0_of_size_lt himg.size_lt
  obtain ⟨hc, hload⟩ := hhost 0x400000 hfit0
  obtain ⟨off, hent, hoff⟩ := himg.entry_ok fn hfn
  obtain ⟨hlbl, _⟩ := hS.hLoaded.entry_label_eq hload hent
  have houtsEmpty : abi.outs = #[] := by rw [habi]; rfl
  have hev : Eventually (S.mach.abi.T.mach.step (hostOf 0x400000))
      (fun st => S.mach.abi.T.mach.pc st = S.mach.toAddr 0x1234 ∧
        S.mach.abi.retGpr (S.mach.abi.T.mach.data st) = retVal ∧
        ArenaReadsOuts (S.mach.abi.T.mach.mem (S.mach.abi.T.mach.data st))
          scrBufs abi.outs #[])
      (S.mach.abi.T.mach.mkState s (S.mach.toAddr ((0x400000 : Int64) + Int64.ofNat off))) := by
    rw [← hlbl, houtsEmpty]
    exact eventually_weaken _ _ _ _ (fun _ ⟨hpc, hrc⟩ => ⟨hpc, hrc, ArenaReadsOuts.empty⟩)
      (hHostEv (hostOf 0x400000) hc (hS.hLoaded.labels_unique hload) s (S.mach.toAddr 0x1234) Plo
        e0 e1 e2 e3 e4 e5 hspPre hmemBound)
  have hspec := S.mach.spec_of_linkedCert (hLoaded := hS.hLoaded) U cert hmax himg hhost hfn hcall
  exact hS.returns_byteSem hspec himg.size_lt hdom hclean hfit0 hload off hent hoff
    inBufs scrBufs s emp hconf hev

end LeanQbe.T.Native.ExampleKit
