/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.CallBank
import LeanQbe.T.FastInterp.CallBankLemmas
import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.CallBank
meta import LeanQbe.T.FastInterp.CallBankLemmas
meta import LeanQbe.T.FastInterp.RB64

/-!
# FastInterp Pack64 CFG-Safety, Dirty-Frame & Promoted Opcodes (`Pack64.CfgAndOps`)

Sharded from `FastInterpPack64Test` (Sections 3b, 3d, 3e):
- Negative `verifySuperWords` / `checkPacked` CFG-safety tests.
- Dirty-frame gate, limb side-table negative checks & `CallBank` dirty reuse.
- Promoted opcodes (`114..126`) zero-cold encoding & decode round-trip.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Pack64.CfgAndOps

open LeanQbe.T.FastInterp

/-! ## 1. Negative `verifySuperWords` / `checkPacked` CFG-Safety Test -/

#guard
  let P : Prog := {
    code := #[.jmp 1, .movI 0 1, .movI 1 2, .ret 0]
    fns := #[⟨0, 4, 0, 1, 2⟩]
    fnNames := #["f"] }
  let pp := packProg P
  let plan := scanSuperOps P
  -- `pc=1` is jump target of `.jmp 1`, `pc=2` is interior (`movI -> movI` is op `43`).
  -- Fusing `(pc=1, pc=2)` is legal; forging op `43` at `pc=0` (`jmp 1` crossing target `pc=1`)
  -- or forging op `43` at `pc=2` (`movI -> ret`, wrong component + `.ret`) must be rejected!
  let pBadCross := { pp with words := pp.words.set! 0 43 }
  let pBadComp := { pp with words := pp.words.set! (2 * 8) 43 }
  checkPacked P pp && verifySuperScan P plan && (plan[1]! == 16) &&
    !checkPacked P pBadCross && !checkPacked P pBadComp &&
    !verifySuperWords P pBadCross.words && !verifySuperWords P pBadComp.words

/-! ## 2. Dirty-Frame Gate, Limb Side-Table Negative Checks & `CallBank` Dirty Reuse -/

#guard
  -- Uninit-entry read: `arity = 0`, `numSlots = 2`, reads slot `1` before writing it.
  -- `checkMeta` unconditionally requires `checkProgLiveEntry P`, so `checkPacked` rejects `pUninit`
  -- regardless of `limbs`.
  let pUninit : Prog := {
    code := #[.ret 1]
    fns := #[⟨0, 1, 0, 1, 2⟩]
    fnNames := #["bad_uninit"] }
  let ppU := packProg pUninit
  -- Clean caller + callee exercising recycled `CallBank` frames across repeated calls:
  -- fn 0 (`main`, 2 slots): call f(10) -> s0, call f(20) -> s1, add s0 s1 -> s0, ret s0.
  -- fn 1 (`f`, 1 arg, 4 slots): writes non-zero temporaries to slots 1..3, returns a + 7.
  let pClean : Prog := {
    code := #[
      .movI 0 10, .call 1 0 0, .movI 1 20, .call 1 1 1,
      .addM 0 0 1 0xffffffffffffffff, .ret 0,
      .movI 1 0xdeadbeef, .movI 2 0xcafebabe, .movI 3 0x12345678,
      .addI 0 0 7 0xffffffffffffffff, .ret 0]
    fns := #[⟨0, 6, 0, 1, 2⟩, ⟨6, 5, 1, 1, 4⟩]
    fnNames := #["main", "f"] }
  let ppC := packProg pClean
  !checkPacked pUninit ppU && checkPacked pClean ppC

/-! ## 3. Promoted Opcodes (`114..121, 123, 126`) & Retired Ops (`122, 124, 125`) Round-Trip -/

#guard
  let m64 : UInt64 := 0xffffffffffffffff
  let m32 : UInt64 := 0xffffffff
  let pPromo : Prog := {
    code := #[
      .addI 0 0 0x9e3779b97f4a7c15 m64,
      .mulI 0 0 0xbf58476d1ce4e5b9 m64,
      .subI 0 0 0x94d049bb133111eb m64,
      .sext 1 0 32 m64,
      .ashrI 2 1 63 0 m64,
      .negM 2 2 m64,
      .shlM 3 0 1 32 m32,
      .lshr 3 3 1 32,
      .cmpI 6 4 0 5 32,
      .cmpI 6 4 0 5 0,
      .cmpI 9 4 0 0 0,
      .ret 0]
    fns := #[⟨0, 12, 1, 1, 5⟩]
    fnNames := #["promo114_126"] }
  let pp := packProg pPromo
  let pBad127 := { pp with words := pp.words.set! 0 127 }
  let pBad122 := { pp with words := pp.words.set! 0 122 }
  let expectedOps : List UInt8 := [114, 115, 116, 117, 118, 119, 120, 121, 123, 123, 126]
  let opsOk := (List.range expectedOps.length).all fun i => pp.words[i * 8]! == expectedOps[i]!
  -- Retired dead ops (`122`, `124`, `125`) cleanly fall back to cold `255` and pass `checkPacked`.
  let pRetired : Prog := {
    code := #[.notM 3 0 m32, .cmpI 7 4 0 5 32, .cmpI 8 4 0 0 0, .ret 0]
    fns := #[⟨0, 4, 1, 1, 5⟩]
    fnNames := #["retired122_124_125"] }
  let ppRet := packProg pRetired
  checkPacked pPromo pp && pp.cold.isEmpty && opsOk &&
    !checkPacked pPromo pBad127 && !checkPacked pPromo pBad122 &&
    checkPacked pRetired ppRet && ppRet.cold.size == 3 &&
    ppRet.words[0]! == coldOpcode && ppRet.words[8]! == coldOpcode &&
    ppRet.words[16]! == coldOpcode

/-! ## 4. Packed `select` (`selectOpcode = 136`, FI-ROAD-1) Zero-Cold Encoding & Decode -/

#guard
  let pSel : Prog := {
    code := #[
      .select 0 1 2 3,
      .select 1 1 2 3,
      .select 2 1 2 3,
      .select 3 1 2 3,
      .select 255 254 253 252,
      .ret 0]
    fns := #[⟨0, 6, 255, 1, 256⟩]
    fnNames := #["sel136"] }
  let pp := packProg pSel
  let pBad135 := { pp with words := pp.words.set! 0 135 }
  let opsOk := (List.range 5).all fun i => pp.words[i * 8]! == selectOpcode
  -- High-slot select (`>= 256`) cleanly falls back to cold `255` and passes `checkPacked`.
  let pSelCold : Prog := {
    code := #[.select 256 1 2 3, .ret 0]
    fns := #[⟨0, 2, 4, 1, 257⟩]
    fnNames := #["selCold"] }
  let ppCold := packProg pSelCold
  checkPacked pSel pp && pp.cold.isEmpty && opsOk && !checkPacked pSel pBad135 &&
    checkPacked pSelCold ppCold && ppCold.words[0]! == coldOpcode && ppCold.cold.size == 1

/-! ## 5. Fast `call`/`ret` CPS & Inline Arg/Ret Copy Parity (FI-ROAD-3) -/

private def mkTestHi (n : Nat) (base : UInt64) : ByteArray :=
  (List.range n).foldl (fun b i =>
    if h : (i * 8).toUSize.toNat + 7 < b.size then
      b.usetUInt64LE (i * 8).toUSize (base + UInt64.ofNat i) h
    else b) (ByteArray.mk (Array.replicate (n * 8) 0))

private theorem mkTestHi_size (n : Nat) (base : UInt64) : (mkTestHi n base).size = n * 8 := by
  unfold mkTestHi
  suffices ∀ (xs : List Nat) (b : ByteArray),
      (xs.foldl (fun b i =>
        if h : (i * 8).toUSize.toNat + 7 < b.size then
          b.usetUInt64LE (i * 8).toUSize (base + UInt64.ofNat i) h
        else b) b).size = b.size by
    rw [this (List.range n)]
    change (Array.replicate (n * 8) 0).size = n * 8
    exact Array.size_replicate
  intro xs
  induction xs with
  | nil => intro b; rfl
  | cons x xs ih =>
    intro b
    dsimp only [List.foldl]
    rw [ih]
    split
    · exact ByteArray.size_usetUInt64LE _ _ _ _
    · rfl

private theorem testSliceOk {b : ByteArray} (hb : b.size = 128) (base count : UInt16)
    (hle : base.toNat + count.toNat ≤ 16) : Frame.SliceOk b base count :=
  ⟨by omega, fun i hi => by rw [hb]; omega⟩

private theorem testHiLtUSize {b : ByteArray} (hb : b.size = 128) : b.size < USize.size := by
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  omega

private def testCheckCallRet (fns : Array FnInfo) (src mem : ByteArray)
    (hsrcLt : src.size < USize.size) (fi : Fin fns.size)
    (hfi32 : fi.1 < 4294967296)
    (harg : Frame.SliceOk src 1 (fns[fi.1]'fi.2).arity)
    (har : (fns[fi.1]'fi.2).arity.toNat ≤ (fns[fi.1]'fi.2).numSlots.toNat)
    (hret0 : (fns[fi.1]'fi.2).retCount.toNat ≤ (fns[fi.1]'fi.2).numSlots.toNat)
    (hretDst : Frame.SliceOk src 2 (fns[fi.1]'fi.2).retCount) : Bool :=
  let bank0 := CallBank.initEmpty 1
  have hbk0 : CallBankOk bank0 := CallBank.initEmpty_ok 1
  have hfiEq : (UInt32.ofNat fi.1).toNat = fi.1 := by
    change fi.1 % 4294967296 = fi.1; omega
  have hfi : (UInt32.ofNat fi.1).toNat < fns.size := by rw [hfiEq]; exact fi.2
  have hfnEq : fns[(UInt32.ofNat fi.1).toNat]'hfi = fns[fi.1]'fi.2 := by simp only [hfiEq]
  have harg' : Frame.SliceOk src 1 (fns[(UInt32.ofNat fi.1).toNat]'hfi).arity := by
    rw [hfnEq]; exact harg
  have har' : (fns[(UInt32.ofNat fi.1).toNat]'hfi).arity.toNat ≤
      (fns[(UInt32.ofNat fi.1).toNat]'hfi).numSlots.toNat := by
    rw [hfnEq]; exact har
  let refCall := CallBank.execCall fns 7 src bank0 (UInt32.ofNat fi.1) 1 2
    hsrcLt hbk0 hfi harg' har'
  let cpsCall := CallBank.execCallCPS fns 7 src bank0 (UInt32.ofNat fi.1) 1 2
    hsrcLt hbk0 hfi harg' har' fun pc' hi' bank' _ => (pc', hi', bank')
  let callEq := cpsCall.1 == refCall.1 && cpsCall.2.1 == refCall.2.1 &&
    cpsCall.2.2.depth == refCall.2.2.depth && cpsCall.2.2.retCount == refCall.2.2.retCount
  let hi1 := refCall.2.1
  let bank1 := refCall.2.2
  have hsp := CallBank.execCall_spec fns 7 src bank0 (UInt32.ofNat fi.1) 1 2
    hsrcLt hbk0 (by
      have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
      have h32' : 2 ^ 32 ≤ USize.size := USize.le_size
      have h7 : (7 : USize).toNat = 7 := by
        change 7 % USize.size = 7; exact Nat.mod_eq_of_lt (by omega)
      have h1 : (1 : USize).toNat = 1 := by
        change 1 % USize.size = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [USize.toNat_add, h7, h1, Nat.mod_eq_of_lt (by omega)]; omega)
    hfi harg' har'
  have hbk1 : CallBankOk bank1 := hsp.2.1
  have hrc1 : bank1.retCount = (fns[(UInt32.ofNat fi.1).toNat]'hfi).retCount := hsp.2.2.1
  have hhi1Ge : (fns[(UInt32.ofNat fi.1).toNat]'hfi).numSlots.toNat * 8 ≤ hi1.size ∧
      hi1.size < USize.size := by
    rcases hsp.2.2.2.2 with ⟨callee0, hge, hlt, hEq⟩
    have hsz : hi1.size = callee0.size := by
      dsimp only [hi1, refCall]
      rw [hEq]; exact Frame.copySlice_size _ _ _ _ _ _ _ _ _
    exact ⟨hsz ▸ hge, hsz ▸ hlt⟩
  have hhi1Lt : hi1.size < USize.size := hhi1Ge.2
  have hretSrc : Frame.SliceOk hi1 0 bank1.retCount := by
    rw [hrc1]
    refine ⟨by
      have := (fns[(UInt32.ofNat fi.1).toNat]'hfi).retCount.toNat_lt
      change 0 + _ ≤ 65536; omega,
      fun i hi => ?_⟩
    have hrcLe : (fns[(UInt32.ofNat fi.1).toNat]'hfi).retCount.toNat ≤
        (fns[(UInt32.ofNat fi.1).toNat]'hfi).numSlots.toNat := by rw [hfnEq]; exact hret0
    have hge := hhi1Ge.1
    change (0 + i) * 8 + 7 < hi1.size
    omega
  have hstk1 : match bank1.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank1.retCount := by
    have hts : bank1.toStack = ⟨7 + 1, src, 2, bank0.retCount⟩ :: bank0.toStack := hsp.2.2.2.1
    rw [hts, hrc1, hfnEq]
    exact ⟨hsrcLt, hretDst⟩
  let refRet := CallBank.execRet hi1 mem bank1 0 hhi1Lt hbk1 hretSrc hstk1
  let cpsRet := CallBank.execRetCPS hi1 mem bank1 0 hhi1Lt hbk1 hretSrc hstk1
    (fun rs m _ => BankOut.done rs m) (fun pc' h' m' b' _ => BankOut.next pc' h' m' b')
  let retEq := match refRet, cpsRet with
    | .next p1 h1 m1 b1, .next p2 h2 m2 b2 =>
      p1 == p2 && h1 == h2 && m1 == m2 && b1.depth == b2.depth &&
        b1.retCount == b2.retCount
    | _, _ => false
  callEq && retEq

#guard
  let src := mkTestHi 16 0x100
  let dst := mkTestHi 16 0x900
  have hsrcSz : src.size = 128 := mkTestHi_size 16 0x100
  have hdstSz : dst.size = 128 := mkTestHi_size 16 0x900
  have hsrcLt : src.size < USize.size := testHiLtUSize hsrcSz
  have hdstLt : dst.size < USize.size := testHiLtUSize hdstSz
  -- Verify `copyArgsFast` == `copySlice` for 0..8 args and `copyRetFast` for 0..3.
  let argsOk := (List.range 9).all fun k =>
    if hk : k ≤ 8 then
      have hsrcOk : Frame.SliceOk src 2 (UInt16.ofNat k) :=
        testSliceOk hsrcSz 2 (UInt16.ofNat k) (by
          change 2 + k % 65536 ≤ 16; omega)
      have hdstOk : Frame.SliceOk dst 0 (UInt16.ofNat k) :=
        testSliceOk hdstSz 0 (UInt16.ofNat k) (by
          change 0 + k % 65536 ≤ 16; omega)
      Frame.copyArgsFast src 2 dst 0 (UInt16.ofNat k) hsrcOk hdstOk hsrcLt hdstLt ==
        Frame.copySlice src 2 dst 0 (UInt16.ofNat k) hsrcOk hdstOk hsrcLt hdstLt
    else false
  let retsOk := (List.range 4).all fun k =>
    if hk : k ≤ 3 then
      have hsrcOk : Frame.SliceOk src 1 (UInt16.ofNat k) :=
        testSliceOk hsrcSz 1 (UInt16.ofNat k) (by
          change 1 + k % 65536 ≤ 16; omega)
      have hdstOk : Frame.SliceOk dst 3 (UInt16.ofNat k) :=
        testSliceOk hdstSz 3 (UInt16.ofNat k) (by
          change 3 + k % 65536 ≤ 16; omega)
      Frame.copyRetFast src 1 dst 3 (UInt16.ofNat k) hsrcOk hdstOk hsrcLt hdstLt ==
        Frame.copySlice src 1 dst 3 (UInt16.ofNat k) hsrcOk hdstOk hsrcLt hdstLt
    else false
  -- Verify `CallBank.execCallCPS` + `execRetCPS` match `execCall` + `execRet`
  -- across 0..7 args and 0..2 return values.
  let fns : Array FnInfo := #[
    ⟨10, 5, 0, 0, 4⟩, ⟨20, 5, 1, 1, 4⟩, ⟨30, 5, 4, 1, 8⟩, ⟨40, 5, 6, 2, 8⟩, ⟨50, 5, 7, 1, 10⟩
  ]
  let mem := ByteArray.mk (Array.replicate 64 0)
  let cpsOk :=
    testCheckCallRet fns src mem hsrcLt ⟨0, by decide⟩ (by decide)
      (testSliceOk hsrcSz 1 0 (by decide)) (by decide) (by decide)
      (testSliceOk hsrcSz 2 0 (by decide)) &&
    testCheckCallRet fns src mem hsrcLt ⟨1, by decide⟩ (by decide)
      (testSliceOk hsrcSz 1 1 (by decide)) (by decide) (by decide)
      (testSliceOk hsrcSz 2 1 (by decide)) &&
    testCheckCallRet fns src mem hsrcLt ⟨2, by decide⟩ (by decide)
      (testSliceOk hsrcSz 1 4 (by decide)) (by decide) (by decide)
      (testSliceOk hsrcSz 2 1 (by decide)) &&
    testCheckCallRet fns src mem hsrcLt ⟨3, by decide⟩ (by decide)
      (testSliceOk hsrcSz 1 6 (by decide)) (by decide) (by decide)
      (testSliceOk hsrcSz 2 2 (by decide)) &&
    testCheckCallRet fns src mem hsrcLt ⟨4, by decide⟩ (by decide)
      (testSliceOk hsrcSz 1 7 (by decide)) (by decide) (by decide)
      (testSliceOk hsrcSz 2 1 (by decide))
  argsOk && retsOk && cpsOk

/-! ## 6. Packed CISC Address-Mode Opcodes (`137..142`) & `FuseAmode` (FI-ROAD-6a) -/

#guard
  let m64 : UInt64 := 0xffffffffffffffff
  let m32 : UInt64 := 0xffffffff
  let m8 : UInt64 := 0xff
  let pAmode : Prog := {
    code := #[
      .ld8x 0 1 2 16 m64,
      .st8x 0 1 2 24,
      .ld4d 3 1 8 m32,
      .st4d 3 1 12,
      .ld1d 4 1 3 m8,
      .st1d 4 1 5,
      .ret 0]
    fns := #[⟨0, 7, 3, 1, 5⟩]
    fnNames := #["amode137_142"] }
  let pp := packProg pAmode
  let opsOk :=
    pp.words[0]! == ld8xOpcode &&
    pp.words[8]! == st8xOpcode &&
    pp.words[16]! == ld4dOpcode &&
    pp.words[24]! == st4dOpcode &&
    pp.words[32]! == ld1dOpcode &&
    pp.words[40]! == st1dOpcode
  -- Tampering op 137 -> reserved op 135 or swapping 137 -> 138 must be rejected by `checkPacked`.
  let pBad135 := { pp with words := pp.words.set! 0 135 }
  let pBadSwap := { pp with words := pp.words.set! 0 st8xOpcode }
  -- Out-of-range disp (`>= 2^32`) or high slot (`>= 256`) cleanly falls back to `coldOpcode = 255`.
  let pCold : Prog := {
    code := #[.ld8x 0 1 2 0xfffffffffffffff8 m64, .ld8x 256 1 2 0 m64, .st4d 0 256 4, .ret 0]
    fns := #[⟨0, 4, 3, 1, 257⟩]
    fnNames := #["amodeCold"] }
  let ppCold := packProg pCold
  checkPacked pAmode pp && pp.cold.isEmpty && opsOk &&
    !checkPacked pAmode pBad135 && !checkPacked pAmode pBadSwap &&
    checkPacked pCold ppCold && ppCold.words[0]! == coldOpcode &&
    ppCold.words[8]! == coldOpcode && ppCold.words[16]! == coldOpcode && ppCold.cold.size == 3

#guard
  -- Multi-use shared `slli 3` + 2 `add` + `ld` + `sd` collapses via `RB64.optProg` into
  -- `ld8x` + `st8x`, deleting BOTH dead `add`s AND the shared dead `slli 3` (6 -> 3 ops).
  let m64 : UInt64 := 0xffffffffffffffff
  let rShared : RB64.Prog := {
    code := #[
      .slli 3 2 3,
      .add 4 0 3,
      .ld 5 4 0,
      .add 6 1 3,
      .sd 5 6 0,
      .bret 5]
    fns := #[RB64.FnInfo.ofSimple 0 6 3 1 7]
    fnNames := #["copy_elem"] }
  let pShared := rShared.toFI
  let pf := (RB64.optProg rShared true RB64.fiKernelProt).toFI
  let ppf := packProg pf
  -- Profitability guard: when the address slot `4` is live (`bret 4`), do NOT fold `ld`!
  let rLiveAddr : RB64.Prog := {
    code := #[
      .slli 3 2 3,
      .add 4 0 3,
      .ld 5 4 0,
      .bret 4]
    fns := #[RB64.FnInfo.ofSimple 0 4 3 1 6]
    fnNames := #["keep_live_addr"] }
  let pLiveAddr := rLiveAddr.toFI
  let pfLive := (RB64.optProg rLiveAddr true RB64.fiKernelProt).toFI
  -- Semantic parity on concrete 64-byte memory: copy `mem[0 + 2*8]` -> `mem[32 + 2*8]`.
  let baseMem := (List.range 64).foldl
    (fun m i => m.insert (BitVec.ofNat 64 i) (0 : UInt8)) ∅
  let mem0 :=
    match AVM.memStore baseMem 8 16 0x1122334455667788 with
    | some m => m
    | none => baseMem
  let rOrig := AVM.run pShared 32 (AVM.init pShared "copy_elem" [0, 32, 2] mem0)
  let rFused := AVM.run pf 32 (AVM.init pf "copy_elem" [0, 32, 2] mem0)
  let semOk := match rOrig, rFused with
    | .done rs1 m1, .done rs2 m2 =>
      rs1 == [0x1122334455667788] && rs2 == rs1 &&
      AVM.memLoad m1 8 false 48 m64 == some 0x1122334455667788 &&
      AVM.memLoad m2 8 false 48 m64 == some 0x1122334455667788 &&
      AVM.memLoad m2 8 false 16 m64 == some 0x1122334455667788
    | _, _ => false
  pf.wf && progClosed pf && pf.code.size == 3 &&
    pf.code[0]! == .ld8x 5 0 2 0 m64 && pf.code[1]! == .st8x 5 1 2 0 &&
    checkPacked pf ppf && ppf.cold.isEmpty &&
    pfLive.code == pLiveAddr.code && semOk

/-! ## 6. Chain-Validated Superinstructions & `verifySuperDead` Tamper Rejection (FI-ROAD-6b) -/

#guard
  let m64 : UInt64 := 0xffffffffffffffff
  let m32 : UInt64 := 0xffffffff
  -- (a) Valid `op=2` (`shlI64+addM64+ld8` with dead `d1=3`), `op=23` (`cmpIult32+jnz` dead `d1=6`),
  --     `op=15` (`addI64+jult` `d1!=s1,s2`), and `op=79` (`addI32+jult` `d1==s1,!=s2`).
  let pChain : Prog := {
    code := #[
      .shlI 3 1 3 m64,
      .addM 4 0 3 m64,
      .ld8 5 4 m64,
      .cmpI 2 6 5 10 0,
      .jnz 6 9,
      .addI 7 4 8 m64,
      .jult 5 2 9,
      .addI 1 1 1 m32,
      .jult 1 2 9,
      .ret 5]
    fns := #[⟨0, 10, 3, 1, 8⟩]
    fnNames := #["chain_pos"] }
  let ppChain := packProg pChain
  -- (b) Live `d1=3` on `shlI64+addM64+ld8`: must fall back from `op=2` to `op=5`, and forging
  --     `op=2` must be rejected by `verifySuperDead` / `checkPacked`!
  let pLiveD1 : Prog := {
    code := #[
      .shlI 3 1 3 m64,
      .addM 4 0 3 m64,
      .ld8 5 4 m64,
      .ret 3]
    fns := #[⟨0, 4, 2, 1, 6⟩]
    fnNames := #["live_d1"] }
  let ppLiveD1 := packProg pLiveD1
  let ppForge2 := { ppLiveD1 with words := ppLiveD1.words.set! 0 2 }
  -- (c) Live `d1=2` on branch target of `cmpIult32+jnz`: must NOT emit `op=23`, and forging
  --     `op=23` must be rejected by `verifySuperDead` / `checkPacked`!
  let pLiveBr : Prog := {
    code := #[
      .cmpI 2 2 0 10 0,
      .jnz 2 3,
      .ret 0,
      .ret 2]
    fns := #[⟨0, 4, 1, 1, 3⟩]
    fnNames := #["live_br"] }
  let ppLiveBr := packProg pLiveBr
  let ppForge23 := { ppLiveBr with words := ppLiveBr.words.set! 0 23 }
  -- (d) Broken register chain (`d1=3 != s3=1` in `shlI64+addM64+ld4`): forging `op=7` must be
  --     rejected by `verifySuperWords` AND `checkPacked`!
  let pBadChain : Prog := {
    code := #[
      .shlI 3 1 2 m64,
      .addM 4 0 1 m64,
      .ld4 5 4 m32,
      .ret 5]
    fns := #[⟨0, 4, 2, 1, 6⟩]
    fnNames := #["bad_chain"] }
  let ppBad := packProg pBadChain
  let ppForge7 := { ppBad with words := ppBad.words.set! 0 7 }
  checkPacked pChain ppChain &&
    ppChain.words[0]! == 2 && ppChain.words[3 * 8]! == 23 &&
    ppChain.words[5 * 8]! == 15 && ppChain.words[7 * 8]! == 79 &&
    checkPacked pLiveD1 ppLiveD1 && ppLiveD1.words[0]! == 5 &&
    !verifySuperDead pLiveD1 ppForge2 && !checkPacked pLiveD1 ppForge2 &&
    checkPacked pLiveBr ppLiveBr && ppLiveBr.words[0]! != 23 &&
    !verifySuperDead pLiveBr ppForge23 && !checkPacked pLiveBr ppForge23 &&
    checkPacked pBadChain ppBad && ppBad.words[0]! != 7 &&
    !verifySuperWords pBadChain ppForge7.words && !checkPacked pBadChain ppForge7

-- (e) PR-R67-6: `op 7` & `op 149..155` `skipDead = 1` + `EBB-SUPER-1` (`op 166..173`) checks.
#guard
  let m64 : UInt64 := 0xffffffffffffffff
  let m32 : UInt64 := 0xffffffff
  -- Live `d1=3` on `shlI64+addM64+ld4`: must fall back from `op=7` to `op=5`, forging `7` fails!
  let pLive7 : Prog := {
    code := #[.shlI 3 1 2 m64, .addM 4 0 3 m64, .ld4 5 4 m32, .ret 3]
    fns := #[⟨0, 4, 2, 1, 6⟩]
    fnNames := #["live_d1_op7"] }
  let ppLive7 := packProg pLive7
  let ppForge7 := { ppLive7 with words := ppLive7.words.set! 0 7 }
  -- `cmpUlt+select` (`op=150`): dead `d1=3` fuses to `150`; live `d1=3` stays base `110` and
  -- forging `150` fails `verifySuperDead`!
  let pDeadSel : Prog := {
    code := #[.cmp 2 3 0 1 32, .select 2 3 0 1, .ret 2]
    fns := #[⟨0, 3, 2, 1, 4⟩]
    fnNames := #["dead_sel150"] }
  let ppDeadSel := packProg pDeadSel
  let pLiveSel : Prog := {
    code := #[.cmp 2 3 0 1 32, .select 2 3 0 1, .ret 3]
    fns := #[⟨0, 3, 2, 1, 4⟩]
    fnNames := #["live_sel150"] }
  let ppLiveSel := packProg pLiveSel
  let ppForge150 := { ppLiveSel with words := ppLiveSel.words.set! 0 150 }
  -- EBB `jeqI8 + movI32` (`op=167`): fuses when `pc+1` is non-target; forging unaligned target
  -- byte (`imm32 &&& 7 ≠ 0`) fails `verifySuperWords`!
  let pEbb : Prog := {
    code := #[.jeqI 0 5 2, .movI 1 42, .ret 1]
    fns := #[⟨0, 3, 2, 1, 3⟩]
    fnNames := #["ebb167"] }
  let ppEbb := packProg pEbb
  let ppEbbBadAlign := { ppEbb with words := ppEbb.words.set! 4 1 }
  checkPacked pLive7 ppLive7 && ppLive7.words[0]! == 5 &&
    !verifySuperDead pLive7 ppForge7 && !checkPacked pLive7 ppForge7 &&
    checkPacked pDeadSel ppDeadSel && ppDeadSel.words[0]! == 150 &&
    checkPacked pLiveSel ppLiveSel && ppLiveSel.words[0]! == 110 &&
    !verifySuperDead pLiveSel ppForge150 && !checkPacked pLiveSel ppForge150 &&
    checkPacked pEbb ppEbb && ppEbb.words[0]! == 167 &&
    !verifySuperWords pEbb ppEbbBadAlign.words && !checkPacked pEbb ppEbbBadAlign

end LeanQbeTest.T.FastInterp.Pack64.CfgAndOps
