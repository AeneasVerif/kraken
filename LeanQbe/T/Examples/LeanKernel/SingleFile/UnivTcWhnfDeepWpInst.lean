/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# 40 Compiled-C0 Spec Instantiation on `TcConcreteInvH` (`SingleFile/UnivTcWhnfDeepWpInst`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-B module discharging
`WhnfRecLowerExtH cfg (TcConcreteInvH cfg) Γext` directly against **40 real compiled C0 specs**
(`LkWhnfRecCompiledSpecs`) and the remaining **21 guarded algebraic/allocating externs**
(`WhnfRecAlgExt`) on concrete heap-indexed `TcConcreteInvH`:

1. **Read-Only Compiled-C0 Spec Bridges on `TcConcreteInvH`:**
   - `lkObjTagSpec`, `lkCtorGetSpec`, `lkNatSizeInBytesSpec` (via `LkNatMem`),
     `lkNatToU64SatSpec`, `lkBoxSpec`,
   - `lkExprGetAppFnSpec`, `lkExprGetAppNumArgsSpec` (with spine `sizeOf` injectivity +
     `nodup_bv64_nonzero_len_lt` proving `args.length < 2 ^ 64`),
   - `Env.ProofsUpstreamBase.lkNameEqSpec` (via `UpNameAt` / `UpNatAt` / `lkStringMemAt`),
   - `lkListHeadSpec`, `lkListLengthSpec` (with `lkListChainAt_det`),
   - `lkCinfoIsKindSpec` (`5`/`6`/`7`), `lkCinfoValSpec`, `lkCinfoCValFieldSpec 1`,
   - all `14` `lkFieldGetSpec` / `lkScalarU8GetSpec` accessors (`cval_name`, `ctor_val_*`,
     `induct_val_*`, `rec_val_*`, `rec_rule_*`),
   - `lkRecValMajorIdxSpec` and `lkRecValMajorInductSpec` (faithfully mirroring binder peeling
     and head-const extraction via `lkRecMajorInductName`).
2. **`LkWhnfRecCompiledSpecs`, `WhnfRecAlgExt`, & `whnfRecLowerExtH_of_compiled`:**
   - Bundles all `40` real compiled C0 specs + `21` guarded algebraic externs and constructs
     `WhnfRecLowerExtH cfg (TcConcreteInvH cfg) Γext` with ZERO static `toTcDenUnion Reach`,
     ZERO `denExpr_func` axiom, and ZERO `False.elim` mocks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfDeepWpInst leaked arch imports: {arch.toList}"

public section

/-! ## 1. Read-Only Heap Extraction Helpers (`Nat`, `String`, `Name`, `List`, Scalars, Spines) -/

private theorem bv64_add_off (p : BitVec 64) (a b : Nat) (h : a + b < 2 ^ 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem heapReach_of_edge {H : LkHeapMap} {e q r : BitVec 64}
    (hEdge : TwoZoneEdge H LkPersistMap.empty e q) (hr : HeapReach H (fun p => p = q) r) :
    HeapReach H (fun p => p = e) r := by
  induction hr with
  | root h => subst h; exact TwoZoneReach.step (TwoZoneReach.root rfl) hEdge
  | step _ hed ih => exact TwoZoneReach.step ih hed

private theorem heapReach_trans_root {H : LkHeapMap} {r0 e r : BitVec 64}
    (h1 : HeapReach H (fun p => p = r0) e) (h2 : HeapReach H (fun p => p = e) r) :
    HeapReach H (fun p => p = r0) r := by
  induction h2 with
  | root h => subst h; exact h1
  | step _ hed ih => exact TwoZoneReach.step ih hed

private theorem lkLiveHeapInv_ctor_sc_u8 {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    {k : Nat} (hk : k < sc.length) (hfit : 8 + objs.length * 8 + sc.length < 2 ^ 64) :
    ∃ R, (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8 + k)) sc[k].toBitVec ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
    have hbs : (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
        (array64 (p + 8#64) objs ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
           (o.cap - (8 + objs.length * 8 + sc.length)) ⋆
         LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R0)) m := by fperm hobj
    obtain ⟨R, hcell⟩ := bytes_get_cell hk (by omega) hbs
    rw [bv64_add_off p (8 + objs.length * 8) k (by omega)] at hcell
    exact ⟨R, hcell⟩
  · cases hp

private theorem lkLiveHeapInv_ctor_sc_u64 {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {v : BitVec 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 v)) :
    ∃ R, (cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) v ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
    have hcell : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 v) =
        cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) v := by
      funext m'; rfl
    rw [hcell] at hobj
    exact ⟨_, by fperm hobj⟩
  · cases hp

private theorem bv8_setWidth32_eq {b : BitVec 8} {n : Nat} (h : b.toNat = n) (hlt : n < 2 ^ 32) :
    b.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt hlt]

private theorem isTaggedScalar_lkBox_true (x : BitVec 64) : isTaggedScalar (lkBox x) = true := by
  unfold isTaggedScalar lkBox; simp only [bne_iff_ne, ne_eq]
  intro h
  have h0 : ((x <<< 1 ||| 1#64) &&& 1#64).getLsbD 0 = true := by simp
  have h1 : (0#64 : BitVec 64).getLsbD 0 = false := by decide
  exact absurd (congrArg (fun v => v.getLsbD 0) h) (by rw [h0, h1]; decide)

private theorem lkUnbox_lkBox_lt (n : BitVec 64) (hlt : n.toNat < 2 ^ 63) :
    lkUnbox (lkBox n) = n := by
  unfold lkUnbox lkBox; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hlt2 : n.toNat * 2 ^ 1 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt2, show n.toNat * 2 ^ 1 = n.toNat <<< 1 by rw [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1), Nat.shiftLeft_eq]
  omega

private theorem liveNatIn_lkNatMem {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n : Nat}
    (hinv : LkLiveHeapInv rt H m) (hmpzB : LkHeapMpzBoundWf H)
    (hn : LiveNatIn H p n) : ∃ R, (LkNatMem p n ⋆ R) m := by
  rcases hn with hden | ⟨_, _, _, _, hpers, _⟩
  · rcases hden with ⟨hle, rfl⟩ |
        ⟨hgt, e, mpAlloc, mpSize, mpD, limbs, limbCap, hHp, _, hpay, hmpD0, hms, hlen0,
          htop, hval⟩
    · have hEq : LkNatMem (lkBox (BitVec.ofNat 64 n)) n = emp := by
        funext m'; exact propext (by unfold LkNatMem; rw [ite_eq_left hle]; simp)
      exact ⟨Eq m, by rw [hEq, emp_sep]⟩
    · obtain ⟨R, hobj⟩ := lkLiveHeapInv_obj_sep hinv hHp
      have hwfO : p ≠ 0#64 ∧ isTaggedScalar p = false ∧ e.pay.Wf e.hdr e.cap := by
        rcases hinv with ⟨_, hsep⟩
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
        have w := hwf p e hHp
        exact ⟨w.1, w.2.1, w.2.2.2.2.2.1⟩
      have hlimB : limbs.length < lkMaxMpzLimbs :=
        hmpzB p e mpAlloc mpSize mpD limbs limbCap hHp hpay
      refine ⟨R, sep_mono (fun m' hm' => ?_) hobj⟩
      unfold LkNatMem; rw [ite_eq_right (by omega)]
      exact ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, hwfO.2.1, hpay, hwfO.2.2, hmpD0, hms,
        hlimB, hlen0, htop, hval, hm'⟩
  · cases hpers

private theorem liveNatIn_upNatAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n : Nat} (hinv : LkLiveHeapInv rt H m) (hmpzB : LkHeapMpzBoundWf H)
    (hn : LiveNatIn H p n) : UpNatAt m p n := by
  unfold UpNatAt
  rcases hn with hden | ⟨_, _, _, _, hpers, _⟩
  · rcases hden with ⟨hle, rfl⟩ |
        ⟨hgt, e, mpAlloc, mpSize, mpD, limbs, limbCap, hHp, _, hpay, hmpD0, hms, hlen0,
          htop, hval⟩
    · rw [ite_eq_left hle]
    · rw [ite_eq_right (by omega)]
      obtain ⟨R, hobj⟩ := lkLiveHeapInv_obj_sep hinv hHp
      have hwfO : p ≠ 0#64 ∧ isTaggedScalar p = false := by
        rcases hinv with ⟨_, hsep⟩
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
        have w := hwf p e hHp; exact ⟨w.1, w.2.1⟩
      have hlimB : limbs.length < lkMaxMpzLimbs :=
        hmpzB p e mpAlloc mpSize mpD limbs limbCap hHp hpay
      have hlenLt : limbs.length < 2 ^ 31 := by
        have : lkMaxMpzLimbs < 2 ^ 31 := by decide
        omega
      have hmsEq : mpSize = BitVec.ofNat 32 limbs.length := BitVec.eq_of_toNat_eq (by
        rw [hms, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
      dsimp only [LkObjPayload.atPtr] at hobj; rw [ite_eq_right hmpD0] at hobj
      refine ⟨hwfO.1, hwfO.2, limbs, mpD, hlen0, hlenLt, htop, hval,
        ⟨_, by rw [← hmsEq]; fperm hobj⟩, ⟨_, by fperm hobj⟩, fun i hi => ?_⟩
      have ha : (array64 mpD limbs ⋆
          (LeanObjHdr.bytesRep.atPtr p e.hdr ⋆ cell (t := i32) (p + 8#64) mpAlloc ⋆
           cell (t := i32) (p + 12#64) mpSize ⋆ cell64 (p + 16#64) mpD ⋆
           region (p + 24#64) (e.cap - 24) ⋆
           region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8) ⋆
           R)) m := by fperm hobj
      rw [array64_focus mpD limbs hi, sep_assoc, Nat.mul_comm 8 i] at ha
      exact ⟨_, ha⟩
  · cases hpers

private theorem liveStrIn_lkStringMemAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hinv : LkLiveHeapInv rt H m)
    (hs : LkStringRealizes H LkPersistMap.empty p bs) : lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hfit, ⟨e, sz, arrCap, ulen, hHp, _, hpay, rfl⟩ | ⟨_, _, _, _, hpers, _⟩⟩
  · obtain ⟨R, hobj⟩ := lkLiveHeapInv_obj_sep hinv hHp
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
      funext m'; apply propext
      have hlen : bs.length + ([0] : List UInt8).length ≤ 2 ^ 64 := by simp; omega
      rw [bytes, List.At_append bs [0] (p + 32#64) hlen]
      constructor
      · intro heq
        have hd := List.disjoint_At_append bs [0] (p + 32#64) hlen
        exact sep_iff.mpr ⟨bs.At (p + 32#64),
          ([0] : List UInt8).At (p + 32#64 + BitVec.ofNat 64 bs.length), heq, hd, rfl, rfl⟩
      · intro hsep; obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp hsep
        have h1' : m1 = bs.At (p + 32#64) := h1.symm
        have h2' : m2 = ([0] : List UInt8).At (p + 32#64 + BitVec.ofNat 64 bs.length) := h2.symm
        subst h1'; subst h2'; rfl
    rw [hsp] at hobj
    exact ⟨hfit, _, by fperm hobj⟩
  · cases hpers

private theorem liveNameIn_upNameAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hmpzB : LkHeapMpzBoundWf H) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm → UpNameAt m p nm
  | p, .anonymous, h => h
  | p, .str pre bs, h => by
    rcases h with ⟨pp, sp, hc, hpre, hbs⟩
    obtain ⟨h0, hns, ⟨hdr, R, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨R0, hR0⟩ := hfld 0 (by simp)
    obtain ⟨R1, hR1⟩ := hfld 1 (by simp)
    obtain ⟨Rh, hRh⟩ := lkLiveHeapInv_ctor_sc_u64 hinv hc
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨h0, hns, ⟨hdr, htag1, R, hhdr⟩, pp, sp, ⟨R0, by simpa using hR0⟩,
      ⟨R1, by simpa [h16] using hR1⟩, ⟨Rh, by simpa using hRh⟩,
      liveNameIn_upNameAt hinv hmpzB hpre, liveStrIn_lkStringMemAt hinv hbs⟩
  | p, .num pre n, h => by
    rcases h with ⟨pp, np, hc, hpre, hn⟩
    obtain ⟨h0, hns, ⟨hdr, R, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨R0, hR0⟩ := hfld 0 (by simp)
    obtain ⟨R1, hR1⟩ := hfld 1 (by simp)
    obtain ⟨Rh, hRh⟩ := lkLiveHeapInv_ctor_sc_u64 hinv hc
    have htag2 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
    have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨h0, hns, ⟨hdr, htag2, R, hhdr⟩, pp, np, ⟨R0, by simpa using hR0⟩,
      ⟨R1, by simpa [h16] using hR1⟩, ⟨Rh, by simpa using hRh⟩,
      liveNameIn_upNameAt hinv hmpzB hpre, liveNatIn_upNatAt hinv hmpzB hn⟩

private theorem lkListChainAt_of_realizes {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {α : Type} {Rel : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty Rel xs p → lkListChainAt xs.length p m
  | [], p, h => by
    dsimp only [LkListRealizes, List.length_nil, lkListChainAt] at h ⊢; subst h; decide
  | _ :: rest, p, h => by
    rcases h with ⟨hd, tl, hc, _, htl⟩
    obtain ⟨_, hns, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨R1, hR1⟩ := hfld 1 (by simp)
    have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨hns, tl, R1, by simpa [h16] using hR1, lkListChainAt_of_realizes hinv htl⟩

private theorem lkListChainAt_det {m : Mem 64} :
    ∀ {n1 n2 : Nat} {p : BitVec 64}, lkListChainAt n1 p m → lkListChainAt n2 p m → n1 = n2
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h1, h2 => by
    dsimp only [lkListChainAt] at h1 h2; rw [h1] at h2; exact absurd h2.1 (by decide)
  | _ + 1, 0, _, h1, h2 => by
    dsimp only [lkListChainAt] at h1 h2; rw [h2] at h1; exact absurd h1.1 (by decide)
  | n1 + 1, n2 + 1, p, ⟨_, tl1, R1, h1, hr1⟩, ⟨_, tl2, R2, h2, hr2⟩ => by
    have htl := upCell64_det ⟨R1, h1⟩ ⟨R2, h2⟩; subst htl
    exact congrArg Nat.succ (lkListChainAt_det hr1 hr2)

private theorem liveExprIn_nonApp_tag_ne5 {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {e : LkExpr} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e)
    (hna : ∀ f a, e ≠ .app f a) :
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag ≠ 5#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m := by
  have go : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc → tag ≠ 5 →
      isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop), hdr.tag ≠ 5#8 ∧
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m := by
    intro tag objs sc hc hne5
    obtain ⟨_, hns, ⟨hdr, R, hm, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    refine ⟨hns, hdr, R, fun h5 => hne5 (by rw [← htag, h5]; rfl), hm⟩
  cases e with
  | bvar _ => rcases he with ⟨_, hc, _⟩; exact go hc (by decide)
  | fvar _ => rcases he with ⟨_, hc, _⟩; exact go hc (by decide)
  | mvar _ => rcases he with ⟨_, hc, _⟩; exact go hc (by decide)
  | sort _ => rcases he with ⟨_, hc, _⟩; exact go hc (by decide)
  | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact go hc (by decide)
  | app f a => exact False.elim (hna f a rfl)
  | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact go hc (by decide)
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact go hc (by decide)
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact go hc (by decide)
  | lit _ => rcases he with ⟨_, hc, _⟩; exact go hc (by decide)
  | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact go hc (by decide)
  | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact go hc (by decide)

private theorem lkAppSpineMem_of_liveExpr {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hwf : LkHeapWf H) :
    ∀ (e : BitVec 64) (eE : LkExpr), LiveExprIn H e eE →
      ∃ (hd : BitVec 64) (hdE : LkExpr) (args : List LkExpr) (spine : List (BitVec 64)),
        eE = lkMkAppSpine hdE args ∧ (∀ f a, hdE ≠ .app f a) ∧
        LiveExprIn H hd hdE ∧ HeapReach H (fun p => p = e) hd ∧
        lkAppSpineMem m e hd args.length ∧
        spine.length = args.length ∧ spine.Nodup ∧ (∀ p ∈ spine, p ≠ 0#64) ∧
        (∀ p ∈ spine, ∃ se, LiveExprIn H p se ∧ sizeOf se ≤ sizeOf eE) := by
  have goNonApp : ∀ {e : BitVec 64} {eE : LkExpr}, LiveExprIn H e eE → (∀ f a, eE ≠ .app f a) →
      ∃ (hd : BitVec 64) (hdE : LkExpr) (args : List LkExpr) (spine : List (BitVec 64)),
        eE = lkMkAppSpine hdE args ∧ (∀ f a, hdE ≠ .app f a) ∧
        LiveExprIn H hd hdE ∧ HeapReach H (fun p => p = e) hd ∧
        lkAppSpineMem m e hd args.length ∧
        spine.length = args.length ∧ spine.Nodup ∧ (∀ p ∈ spine, p ≠ 0#64) ∧
        (∀ p ∈ spine, ∃ se, LiveExprIn H p se ∧ sizeOf se ≤ sizeOf eE) := by
    intro e eE he hna
    obtain ⟨hns, hdr, R, hne5, hm⟩ := liveExprIn_nonApp_tag_ne5 hinv he hna
    exact ⟨e, eE, [], [], rfl, hna, he, TwoZoneReach.root rfl, ⟨rfl, hns, hdr, R, hne5, hm⟩,
      rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  intro e eE; induction eE generalizing e with
  | app f a ihf _ =>
    intro he
    rcases he with ⟨fp, ap, hc, hfp, hap⟩
    obtain ⟨h0, hns, ⟨hdr, Rh, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨hd, hdE, args, sp, hfeq, hna, hhd, hrHd, hspMem, hspLen, hspNd, hspNe0, hspSz⟩ :=
      ihf fp hfp
    have htag5 : hdr.tag = 5#8 := BitVec.eq_of_toNat_eq htag
    have hEdgeF : TwoZoneEdge H LkPersistMap.empty e fp :=
      Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_self⟩
    have hreachUp : HeapReach H (fun p => p = e) hd := heapReach_of_edge hEdgeF hrHd
    have hhdrFn : ∃ R, (LeanObjHdr.bytesRep.atPtr e hdr ⋆ cell64 (e + 8#64) fp ⋆ R) m := by
      rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
        have hhdrEq : o.hdr = hdr := upHdrAt_det ⟨_, by unfold LkHeapObj.atPtr at hobj; fperm hobj⟩
          ⟨Rh, hhdr⟩
        dsimp only [LkHeapObj.atPtr] at hobj; rw [hhdrEq, hpay] at hobj
        dsimp only [LkObjPayload.atPtr] at hobj
        rw [array64_cons] at hobj
        exact ⟨_, by fperm hobj⟩
      · cases hp
    obtain ⟨Rfn, hRfn⟩ := hhdrFn
    have heNotMem : e ∉ sp := fun hm => by
      obtain ⟨se, hse, hsz⟩ := hspSz e hm
      have heq : se = .app f a := liveExprIn_func hwf hse ⟨fp, ap, hc, hfp, hap⟩
      rw [heq] at hsz
      have hlt : sizeOf f < sizeOf (LkExpr.app f a) := by simp; omega
      omega
    refine ⟨hd, hdE, args ++ [a], e :: sp, ?_, hna, hhd, hreachUp, ?_, by simp [hspLen],
      List.nodup_cons.mpr ⟨heNotMem, hspNd⟩, fun p hp => ?_, fun p hp => ?_⟩
    · simp only [lkMkAppSpine, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact congrArg (fun x => LkExpr.app x a) hfeq
    · rw [List.length_append, List.length_singleton]
      exact ⟨hns, hdr, fp, Rfn, htag5, hRfn, hspMem⟩
    · rcases List.mem_cons.mp hp with rfl | hm
      · exact h0
      · exact hspNe0 p hm
    · rcases List.mem_cons.mp hp with rfl | hm
      · exact ⟨.app f a, ⟨fp, ap, hc, hfp, hap⟩, Nat.le_refl _⟩
      · obtain ⟨se, hse, hsz⟩ := hspSz p hm
        have hlt : sizeOf f < sizeOf (LkExpr.app f a) := by simp; omega
        exact ⟨se, hse, by omega⟩
  | bvar _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | fvar _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | mvar _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | sort _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | const _ _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | lam _ _ _ _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | forallE _ _ _ _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | letE _ _ _ _ _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | lit _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | mdata _ _ => intro he; exact goNonApp he (fun _ _ h => by cases h)
  | proj _ _ _ => intro he; exact goNonApp he (fun _ _ h => by cases h)

private theorem lkNatSatValAt_of_liveNat {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n : Nat} (hinv : LkLiveHeapInv rt H m) (hn : LiveNatIn H p n)
    (hlt : n < 2 ^ 64 - 1) : lkNatSatValAt p (BitVec.ofNat 64 n) m := by
  intro Q X hQ; dsimp only [lkNatToU64SatSpec]
  rcases hn with hden | ⟨_, _, _, _, hpers, _⟩
  · rcases hden with ⟨hle, rfl⟩ |
        ⟨hgt, e, mpAlloc, mpSize, mpD, limbs, limbCap, hHp, _, hpay, hmpD0, hms, hlen0,
          htop, hval⟩
    · rw [ite_eq_left (isTaggedScalar_lkBox_true _)]
      have hlt63 : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by
        unfold lkMaxSmallNat at hle
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [lkUnbox_lkBox_lt _ hlt63]; exact hQ
    · obtain ⟨R, hobj⟩ := lkLiveHeapInv_obj_sep hinv hHp
      have hwfO : isTaggedScalar p = false ∧ e.pay.Wf e.hdr e.cap := by
        rcases hinv with ⟨_, hsep⟩
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
        have w := hwf p e hHp; exact ⟨w.2.1, w.2.2.2.2.2.1⟩
      rw [ite_eq_right (by rw [hwfO.1]; decide)]
      refine ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, _, hpay, hwfO.2, hmpD0, hms, hlen0,
        htop, hobj, ?_⟩
      rw [hval]; unfold lkNatToU64Sat; rw [ite_eq_left (by omega)]; exact hQ
  · cases hpers

private theorem lkBinderPeelAt_of_liveExpr {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ (n : Nat) (e : BitVec 64) (eE : LkExpr), LiveExprIn H e eE →
      ∃ peeled : Option (BitVec 64),
        lkBinderPeelAt n e peeled m ∧
        (peeled = none ↔ lkPeelBindersPure n eE = none) ∧
        (∀ p', peeled = some p' →
          ∃ e', lkPeelBindersPure n eE = some e' ∧ LiveExprIn H p' e' ∧
            HeapReach H (fun p => p = e) p')
  | 0, e, eE, he =>
    ⟨some e, rfl, by simp [lkPeelBindersPure], fun p' hp => by
      injection hp with h; subst h; exact ⟨eE, rfl, he, TwoZoneReach.root rfl⟩⟩
  | n + 1, e, eE, he => by
    have hnon : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
        tag ≠ 7 → tag ≠ 6 → lkPeelBindersPure (n + 1) eE = none →
        ∃ peeled : Option (BitVec 64), lkBinderPeelAt (n + 1) e peeled m ∧
          (peeled = none ↔ lkPeelBindersPure (n + 1) eE = none) ∧
          (∀ p', peeled = some p' → ∃ e', lkPeelBindersPure (n + 1) eE = some e' ∧
            LiveExprIn H p' e' ∧ HeapReach H (fun p => p = e) p') := by
      intro tag objs sc hc h7 h6 hpure
      obtain ⟨h0, hns, ⟨hdr, R, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
      refine ⟨none, ?_, by simp [hpure], fun _ h => by cases h⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R, hhdr, ?_⟩
      rw [ite_eq_right (fun h => h.elim (fun ha => h7 (by rw [← htag, ha]; rfl))
        (fun hb => h6 (by rw [← htag, hb]; rfl)))]
    cases eE with
    | forallE _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hbp⟩
      obtain ⟨h0, hns, ⟨hdr, R, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
      obtain ⟨R2, hR2⟩ := hfld 2 (by simp)
      obtain ⟨peeled, hpeel, hnone, hsome⟩ := lkBinderPeelAt_of_liveExpr hinv n bp body hbp
      have hEdgeB : TwoZoneEdge H LkPersistMap.empty e bp :=
        Or.inl ⟨7, [np, dp, bp], _, hc,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      have h24 : e + 8#64 + BitVec.ofNat 64 (8 * 2) = e + 24#64 := by rw [BitVec.add_assoc]; rfl
      refine ⟨peeled, ?_, hnone, fun p' hp' => ?_⟩
      · dsimp only [lkBinderPeelAt]
        rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
        refine ⟨hdr, R, hhdr, ?_⟩
        rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
        exact ⟨bp, R2, by simpa [h24] using hR2, hpeel⟩
      · obtain ⟨e', he', hlp', hrp'⟩ := hsome p' hp'
        exact ⟨e', he', hlp', heapReach_of_edge hEdgeB hrp'⟩
    | lam _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hbp⟩
      obtain ⟨h0, hns, ⟨hdr, R, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
      obtain ⟨R2, hR2⟩ := hfld 2 (by simp)
      obtain ⟨peeled, hpeel, hnone, hsome⟩ := lkBinderPeelAt_of_liveExpr hinv n bp body hbp
      have hEdgeB : TwoZoneEdge H LkPersistMap.empty e bp :=
        Or.inl ⟨6, [np, dp, bp], _, hc,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      have h24 : e + 8#64 + BitVec.ofNat 64 (8 * 2) = e + 24#64 := by rw [BitVec.add_assoc]; rfl
      refine ⟨peeled, ?_, hnone, fun p' hp' => ?_⟩
      · dsimp only [lkBinderPeelAt]
        rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
        refine ⟨hdr, R, hhdr, ?_⟩
        rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
        exact ⟨bp, R2, by simpa [h24] using hR2, hpeel⟩
      · obtain ⟨e', he', hlp', hrp'⟩ := hsome p' hp'
        exact ⟨e', he', hlp', heapReach_of_edge hEdgeB hrp'⟩
    | bvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | fvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | mvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | sort _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | lit _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl

private theorem lkAppHeadConstAt_of_liveExpr {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ (dom : BitVec 64) (domE : LkExpr), LiveExprIn H dom domE →
      ∃ (k : Nat) (out : BitVec 64),
        lkAppHeadConstAt k dom out m ∧
        LiveNameIn H out (lkAppHeadConstNamePure domE) ∧
        (isTaggedScalar out = true ∨ HeapReach H (fun p => p = dom) out) := by
  have go : ∀ {dom : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty dom tag objs sc → tag ≠ 5 → tag ≠ 4 →
      ∃ (k : Nat) (out : BitVec 64), lkAppHeadConstAt k dom out m ∧
        LiveNameIn H out .anonymous ∧
        (isTaggedScalar out = true ∨ HeapReach H (fun p => p = dom) out) := by
    intro dom tag objs sc hc h5 h4
    obtain ⟨h0, hns, ⟨hdr, R, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    refine ⟨0, 1#64, ?_, rfl, Or.inl (by decide)⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, R, hhdr, fun ha => h5 (by rw [← htag, ha]; rfl), ?_⟩
    rw [ite_eq_right (fun ha => h4 (by rw [← htag, ha]; rfl))]
  intro dom domE; induction domE generalizing dom with
  | app f a ihf _ =>
    intro he; rcases he with ⟨fp, ap, hc, hfp, _⟩
    obtain ⟨h0, hns, ⟨hdr, R1, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨R2, hR2⟩ := hfld 0 (by simp)
    obtain ⟨k, out, hat, hnm, hscOrR⟩ := ihf fp hfp
    have hEdgeF : TwoZoneEdge H LkPersistMap.empty dom fp :=
      Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_self⟩
    exact ⟨k + 1, out, ⟨h0, hns, hdr, fp, R1, R2, BitVec.eq_of_toNat_eq htag, hhdr,
      by simpa using hR2, hat⟩, hnm,
      hscOrR.elim Or.inl fun hr => Or.inr (heapReach_of_edge hEdgeF hr)⟩
  | const nm us =>
    intro he; rcases he with ⟨np, usp, hc, hnm, _, _⟩
    obtain ⟨h0, hns, ⟨hdr, R, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨R0, hR0⟩ := hfld 0 (by simp)
    have htag4 : hdr.tag = 4#8 := BitVec.eq_of_toNat_eq htag
    have hEdgeN : TwoZoneEdge H LkPersistMap.empty dom np :=
      Or.inl ⟨4, [np, usp], _, hc, List.mem_cons_self⟩
    refine ⟨0, np, ?_, hnm, Or.inr (TwoZoneReach.step (TwoZoneReach.root rfl) hEdgeN)⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, R, hhdr, by rw [htag4]; decide, ?_⟩
    rw [ite_eq_left htag4]; exact ⟨np, R0, by simpa using hR0, rfl⟩
  | bvar _ => intro he; rcases he with ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | fvar _ => intro he; rcases he with ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | mvar _ => intro he; rcases he with ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | sort _ => intro he; rcases he with ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | lam _ _ _ _ => intro he; rcases he with ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | forallE _ _ _ _ =>
    intro he; rcases he with ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | letE _ _ _ _ _ =>
    intro he; rcases he with ⟨_, _, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | lit _ => intro he; rcases he with ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | mdata _ _ => intro he; rcases he with ⟨_, _, hc, _⟩; exact go hc (by decide) (by decide)
  | proj _ _ _ => intro he; rcases he with ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)

/-! ## 2. Read-Only Compiled-C0 Spec Bridges on `TcConcreteInvH` -/

theorem tcConcreteInvH_tag {cfg H R A Δ lps k e obj F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hHe : H e = some obj)
    (hQ : Q (obj.hdr.tag.setWidth 32, ()) m) :
    lkObjTagSpec (e, ()) m Q X := by
  have hwfH := (tcConcreteInvH_wf hm).2.1
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH hHe
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [(hwfH e obj hHe).2]; decide)]
  unfold LkHeapObj.atPtr at hobj
  exact ⟨obj.hdr, _, by fperm hobj, hQ⟩

theorem tcConcreteInvH_ctorGet {cfg H R A Δ lps k o obj objs sc idx F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hHo : H o = some obj)
    (hpay : obj.pay = .ctor objs sc) (hi : idx.toNat < objs.length)
    (hQ : Q (objs[idx.toNat]'hi, ()) m) :
    lkCtorGetSpec (o, idx, ()) m Q X := by
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH hHo
  dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
  have ha : (array64 (o + 8#64) objs ⋆
      (LeanObjHdr.bytesRep.atPtr o obj.hdr ⋆
       bytes (o + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
       region (o + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
         (obj.cap - (8 + objs.length * 8 + sc.length)) ⋆ R0)) m := by fperm hobj
  rw [array64_focus (o + 8#64) objs hi, sep_assoc] at ha
  have hsh : idx.setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * idx.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hlt := idx.isLt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64), show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega : 8 * idx.toNat < 2 ^ 64)]
  exact ⟨objs[idx.toNat]'hi, _, by rw [hsh]; exact ha, hQ⟩

theorem tcConcreteInvH_natSizeInBytes {cfg H R A Δ lps k n nVal F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hn : LiveNatIn H n nVal)
    (hQ : ∀ r, Q (r, ()) m) :
    lkNatSizeInBytesSpec (n, ()) m Q X := by
  obtain ⟨_, _, _, _, hc, _⟩ := sep_iff.mp hm
  have hmpzB : LkHeapMpzBoundWf H := hc.2.2.2.2.1
  obtain ⟨Rm, hnm⟩ := liveNatIn_lkNatMem (tcConcreteInvH_to_liveHeapInv hm) hmpzB hn
  exact ⟨nVal, Rm, hnm, hQ _⟩

theorem tcConcreteInvH_getAppFn {cfg H R A Δ lps k e eE F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e eE)
    (hQ : ∀ hd, (∃ hdE args, eE = lkMkAppSpine hdE args ∧ LiveExprIn H hd hdE ∧
      HeapReach H (fun p => p = e) hd ∧ (∀ f a, hdE ≠ .app f a)) → Q (hd, ()) m) :
    lkExprGetAppFnSpec (e, ()) m Q X := by
  obtain ⟨hd, hdE, args, _, heq, hna, hhd, hrHd, hsp, _⟩ :=
    lkAppSpineMem_of_liveExpr (tcConcreteInvH_to_liveHeapInv hm) (tcConcreteInvH_wf hm).2.1 e eE he
  exact ⟨hd, args.length, hsp, hQ hd ⟨hdE, args, heq, hhd, hrHd, hna⟩⟩

theorem tcConcreteInvH_getAppNumArgs {cfg H R A Δ lps k e eE F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e eE)
    (hQ : ∀ n, (∃ hdE args, eE = lkMkAppSpine hdE args ∧ args.length = n.toNat ∧
      (∀ f a, hdE ≠ .app f a)) → Q (n, ()) m) :
    lkExprGetAppNumArgsSpec (e, ()) m Q X := by
  obtain ⟨hd, hdE, args, sp, heq, hna, _, _, hsp, hspLen, hspNd, hspNe0, _⟩ :=
    lkAppSpineMem_of_liveExpr (tcConcreteInvH_to_liveHeapInv hm) (tcConcreteInvH_wf hm).2.1 e eE he
  have hlt : args.length < 2 ^ 64 := hspLen ▸ nodup_bv64_nonzero_len_lt hspNd hspNe0
  refine ⟨hd, args.length, hsp, hQ (BitVec.ofNat 64 args.length) ⟨hdE, args, heq, ?_, hna⟩⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem tcConcreteInvH_nameEq {cfg H R A Δ lps k a b aN bN F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (ha : LiveNameIn H a aN)
    (hb : LiveNameIn H b bN) (hQ : ∀ r, (r ≠ 0#32 → aN = bN) → Q (r, ()) m) :
    Env.ProofsUpstreamBase.lkNameEqSpec (cfg.pool, a, b, ()) m Q X := by
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  obtain ⟨_, _, _, _, hc, _⟩ := sep_iff.mp hm
  have hmpzB : LkHeapMpzBoundWf H := hc.2.2.2.2.1
  refine ⟨aN, bN, liveNameIn_upNameAt hLH hmpzB ha, liveNameIn_upNameAt hLH hmpzB hb,
    hQ (if aN = bN then 1#32 else 0#32) fun hne => ?_⟩
  by_cases h : aN = bN
  · exact h
  · rw [ite_eq_right h] at hne; exact absurd rfl hne

private theorem liveCInfoIn_tag_spec {H : LkHeapMap}
    {ci : BitVec 64} {ciV : LkConstInfo} (hci : LiveCInfoIn H ci ciV) :
    ∃ (tag : Nat) (vp : BitVec 64),
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] ∧
      match ciV with
      | .axInfo _ => tag = 0
      | .defnInfo _ => tag = 1
      | .thmInfo _ => tag = 2
      | .opaqueInfo _ => tag = 3
      | .quotInfo _ => tag = 4
      | .inductInfo v => tag = 5 ∧ LiveInductValIn H vp v
      | .ctorInfo v => tag = 6 ∧ LiveCtorValIn H vp v
      | .recInfo v => tag = 7 ∧ LiveRecValIn H vp v := by
  cases ciV with
  | axInfo _ => rcases hci with ⟨vp, hc, _⟩; exact ⟨0, vp, hc, rfl⟩
  | defnInfo _ => rcases hci with ⟨vp, hc, _⟩; exact ⟨1, vp, hc, rfl⟩
  | thmInfo _ => rcases hci with ⟨vp, hc, _⟩; exact ⟨2, vp, hc, rfl⟩
  | opaqueInfo _ => rcases hci with ⟨vp, hc, _⟩; exact ⟨3, vp, hc, rfl⟩
  | quotInfo _ => rcases hci with ⟨vp, hc, _⟩; exact ⟨4, vp, hc, rfl⟩
  | inductInfo v => rcases hci with ⟨vp, hc, hv⟩; exact ⟨5, vp, hc, rfl, hv⟩
  | ctorInfo v => rcases hci with ⟨vp, hc, hv⟩; exact ⟨6, vp, hc, rfl, hv⟩
  | recInfo v => rcases hci with ⟨vp, hc, hv⟩; exact ⟨7, vp, hc, rfl, hv⟩

theorem tcConcreteInvH_cinfoIsKind {cfg H R A Δ lps k ci ciV tgt F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hci : LiveCInfoIn H ci ciV)
    (hQ : ∀ r, (r ≠ 0#32 →
      (tgt = 5#32 → ∃ iv, ciV = .inductInfo iv) ∧
      (tgt = 6#32 → ∃ cv, ciV = .ctorInfo cv) ∧
      (tgt = 7#32 → ∃ rv, ciV = .recInfo rv)) → Q (r, ()) m) :
    lkCinfoIsKindSpec tgt (ci, ()) m Q X := by
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  obtain ⟨tag, vp, hc, hmatch⟩ := liveCInfoIn_tag_spec hci
  obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
  rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hdr, R0, hhdr, hQ _ fun hne => ?_⟩
  have hteq : hdr.tag.setWidth 32 = tgt := by
    by_cases h : (hdr.tag.setWidth 32 == tgt) = true
    · exact beq_iff_eq.mp h
    · simp only [Bool.not_eq_true] at h; rw [h] at hne; exact absurd rfl hne
  have htn : tag = tgt.toNat := by
    rw [← htag, ← hteq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]
  refine ⟨fun h5 => ?_, fun h6 => ?_, fun h7 => ?_⟩
  · cases ciV <;> simp only [h5] at hmatch htn
    all_goals first | exact ⟨_, rfl⟩ | (rcases hmatch with rfl; exact absurd htn (by decide)) |
      (rcases hmatch with ⟨rfl, _⟩; exact absurd htn (by decide))
  · cases ciV <;> simp only [h6] at hmatch htn
    all_goals first | exact ⟨_, rfl⟩ | (rcases hmatch with rfl; exact absurd htn (by decide)) |
      (rcases hmatch with ⟨rfl, _⟩; exact absurd htn (by decide))
  · cases ciV <;> simp only [h7] at hmatch htn
    all_goals first | exact ⟨_, rfl⟩ | (rcases hmatch with rfl; exact absurd htn (by decide)) |
      (rcases hmatch with ⟨rfl, _⟩; exact absurd htn (by decide))

theorem tcConcreteInvH_cinfoVal {cfg H R A Δ lps k ci ciV F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hci : LiveCInfoIn H ci ciV)
    (hQ : ∀ v, HeapReach H (fun p => p = ci) v →
      (∀ cv, ciV = .ctorInfo cv → LiveCtorValIn H v cv) →
      (∀ iv, ciV = .inductInfo iv → LiveInductValIn H v iv) →
      (∀ rv, ciV = .recInfo rv → LiveRecValIn H v rv) → Q (v, ()) m) :
    lkCinfoValSpec (ci, ()) m Q X := by
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  obtain ⟨tag, vp, hc, hmatch⟩ := liveCInfoIn_tag_spec hci
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  obtain ⟨R0, hR0⟩ := hfld 0 (by simp)
  have hEdge : TwoZoneEdge H LkPersistMap.empty ci vp :=
    Or.inl ⟨tag, [vp], [], hc, List.mem_cons_self⟩
  refine ⟨vp, R0, by simpa using hR0, hQ vp (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge)
    (fun cv h => by subst h; exact hmatch.2)
    (fun iv h => by subst h; exact hmatch.2)
    (fun rv h => by subst h; exact hmatch.2)⟩

private theorem liveCInfoIn_cval {H : LkHeapMap} {ci : BitVec 64} {ciV : LkConstInfo}
    (hci : LiveCInfoIn H ci ciV) :
    ∃ (tag : Nat) (vp cv : BitVec 64) (vobjs : List (BitVec 64)) (vsc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] ∧
      LkTwoZoneCtor H LkPersistMap.empty vp 0 (cv :: vobjs) vsc ∧
      LiveCValIn H cv ciV.toConstantVal := by
  cases ciV with
  | axInfo v => rcases hci with ⟨vp, hc, cv, hv, hcv⟩; exact ⟨0, vp, cv, _, _, hc, hv, hcv⟩
  | defnInfo v =>
    rcases hci with ⟨vp, hc, cv, _, _, _, hv, hcv, _⟩; exact ⟨1, vp, cv, _, _, hc, hv, hcv⟩
  | thmInfo v =>
    rcases hci with ⟨vp, hc, cv, _, _, hv, hcv, _⟩; exact ⟨2, vp, cv, _, _, hc, hv, hcv⟩
  | opaqueInfo v =>
    rcases hci with ⟨vp, hc, cv, _, _, hv, hcv, _⟩; exact ⟨3, vp, cv, _, _, hc, hv, hcv⟩
  | quotInfo v => rcases hci with ⟨vp, hc, cv, hv, hcv⟩; exact ⟨4, vp, cv, _, _, hc, hv, hcv⟩
  | inductInfo v =>
    rcases hci with ⟨vp, hc, _, cv, _, _, _, _, _, hv, hcv, _⟩; exact ⟨5, vp, cv, _, _, hc, hv, hcv⟩
  | ctorInfo v =>
    rcases hci with ⟨vp, hc, cv, _, _, _, _, hv, hcv, _⟩; exact ⟨6, vp, cv, _, _, hc, hv, hcv⟩
  | recInfo v =>
    rcases hci with ⟨vp, hc, cv, _, _, _, _, _, _, hv, hcv, _⟩; exact ⟨7, vp, cv, _, _, hc, hv, hcv⟩

theorem tcConcreteInvH_cinfoLparams {cfg H R A Δ lps k ci ciV F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hci : LiveCInfoIn H ci ciV)
    (hQ : ∀ lp, LiveLpsIn H lp ciV.toConstantVal.levelParams → HeapReach H (fun p => p = ci) lp →
      Q (lp, ()) m) :
    lkCinfoCValFieldSpec 1 (ci, ()) m Q X := by
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  obtain ⟨tag, vp, cv, vobjs, vsc, hcCi, hcVp, hcv⟩ := liveCInfoIn_cval hci
  rcases hcv with ⟨np, lp, tp, hcCv, _, hlp, _⟩
  obtain ⟨_, _, _, hfCi⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCi
  obtain ⟨_, _, _, hfVp⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcVp
  obtain ⟨_, _, _, hfCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
  obtain ⟨R1, h1⟩ := hfCi 0 (by simp)
  obtain ⟨R2, h2⟩ := hfVp 0 (by simp)
  obtain ⟨R3, h3⟩ := hfCv 1 (by simp)
  have h16 : cv + 8#64 + 8#64 = cv + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hr1 : HeapReach H (fun p => p = ci) vp :=
    TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨tag, [vp], [], hcCi, List.mem_cons_self⟩)
  have hr2 : HeapReach H (fun p => p = ci) cv :=
    TwoZoneReach.step hr1 (Or.inl ⟨0, cv :: vobjs, vsc, hcVp, List.mem_cons_self⟩)
  have hr3 : HeapReach H (fun p => p = ci) lp :=
    TwoZoneReach.step hr2 (Or.inl ⟨0, [np, lp, tp], [], hcCv,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  exact ⟨vp, cv, lp, R1, R2, R3, by simpa using h1, by simpa using h2, by simpa [h16] using h3,
    hQ lp hlp hr3⟩

private theorem tcConcreteInvH_field_of_ctor {cfg H R A Δ lps k p tag objs sc idx F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hi : idx < objs.length)
    (hfit : 8 + idx * 8 < 2 ^ 64)
    (hQ : Q (objs[idx]'hi, ()) m) :
    lkFieldGetSpec idx (p, ()) m Q X := by
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (tcConcreteInvH_to_liveHeapInv hm) hc
  obtain ⟨Rf, hf⟩ := hfld idx hi
  have hoff : p + 8#64 + BitVec.ofNat 64 (8 * idx) = p + BitVec.ofNat 64 (8 + idx * 8) := by
    rw [Nat.mul_comm 8 idx]; exact bv64_add_off p 8 (idx * 8) hfit
  exact ⟨objs[idx]'hi, Rf, by rwa [← hoff], hQ⟩

theorem tcConcreteInvH_cvalName {cfg H R A Δ lps k cvP cv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hcv : LiveCValIn H cvP cv)
    (hQ : ∀ nmP, LiveNameIn H nmP cv.name → HeapReach H (fun p => p = cvP) nmP → Q (nmP, ()) m) :
    lkFieldGetSpec 0 (cvP, ()) m Q X := by
  rcases hcv with ⟨np, lp, tp, hc, hnp, _, _⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide)
    (hQ np hnp (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨0, [np, lp, tp], [], hc, List.mem_cons_self⟩)))

theorem tcConcreteInvH_ctorValInduct {cfg H R A Δ lps k cvP cv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hcv : LiveCtorValIn H cvP cv)
    (hQ : ∀ nmP, LiveNameIn H nmP cv.induct → HeapReach H (fun p => p = cvP) nmP → Q (nmP, ()) m) :
    lkFieldGetSpec 1 (cvP, ()) m Q X := by
  rcases hcv with ⟨c, ip, cip, npp, nfp, hc, _, hip, _, _, _⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide)
    (hQ ip hip (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨0, [c, ip, cip, npp, nfp], _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)))

theorem tcConcreteInvH_ctorValNparams {cfg H R A Δ lps k cvP cv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hcv : LiveCtorValIn H cvP cv)
    (hQ : ∀ npP, LiveNatIn H npP cv.numParams → Q (npP, ()) m) :
    lkFieldGetSpec 3 (cvP, ()) m Q X := by
  rcases hcv with ⟨c, ip, cip, npp, nfp, hc, _, _, _, hnpp, _⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide) (hQ npp hnpp)

theorem tcConcreteInvH_ctorValNfields {cfg H R A Δ lps k cvP cv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hcv : LiveCtorValIn H cvP cv)
    (hQ : ∀ nfP, LiveNatIn H nfP cv.numFields → Q (nfP, ()) m) :
    lkFieldGetSpec 4 (cvP, ()) m Q X := by
  rcases hcv with ⟨c, ip, cip, npp, nfp, hc, _, _, _, _, hnfp⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide) (hQ nfp hnfp)

theorem tcConcreteInvH_inductValCtors {cfg H R A Δ lps k ivP iv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hiv : LiveInductValIn H ivP iv)
    (hQ : ∀ cs, LiveLpsIn H cs iv.ctors → HeapReach H (fun p => p = ivP) cs →
      (cs ≠ 0#64 → (cs &&& 1#64) = 0#64 → ∃ c0 rest, iv.ctors = c0 :: rest) → Q (cs, ()) m) :
    lkFieldGetSpec 4 (ivP, ()) m Q X := by
  rcases hiv with ⟨_, cvp, npp, nip, ap, cp, nnp, hc, _, _, _, _, hcp, _⟩
  refine tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide)
    (hQ cp hcp (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨0, [cvp, npp, nip, ap, cp, nnp], _, hc, by simp⟩)) fun _ hlo => ?_)
  cases hcs : iv.ctors with
  | nil => rw [hcs] at hcp; dsimp only [LiveLpsIn, LkListRealizes] at hcp
           rw [hcp] at hlo; exact absurd hlo (by decide)
  | cons c0 rest => exact ⟨c0, rest, rfl⟩

theorem tcConcreteInvH_inductValHasEta {cfg H R A Δ lps k ivP iv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hiv : LiveInductValIn H ivP iv)
    (hQ : ∀ r, (r ≠ 0#32 → iv.hasEta = true) → Q (r, ()) m) :
    lkScalarU8GetSpec 53 (ivP, ()) m Q X := by
  rcases hiv with ⟨_, cvp, npp, nip, ap, cp, nnp, hc, _⟩
  obtain ⟨Rs, hs⟩ := lkLiveHeapInv_ctor_sc_u8 (tcConcreteInvH_to_liveHeapInv hm) hc (k := 5)
    (by simp) (by simp)
  refine ⟨_, Rs, by simpa using hs, hQ _ fun hne => ?_⟩
  cases h : iv.hasEta
  · simp [h] at hne
  · rfl

theorem tcConcreteInvH_inductValHasLargeElim {cfg H R A Δ lps k ivP iv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hiv : LiveInductValIn H ivP iv)
    (hQ : ∀ r, Q (r, ()) m) :
    lkScalarU8GetSpec 54 (ivP, ()) m Q X := by
  rcases hiv with ⟨_, cvp, npp, nip, ap, cp, nnp, hc, _⟩
  obtain ⟨Rs, hs⟩ := lkLiveHeapInv_ctor_sc_u8 (tcConcreteInvH_to_liveHeapInv hm) hc (k := 6)
    (by simp) (by simp)
  exact ⟨_, Rs, by simpa using hs, hQ _⟩

theorem tcConcreteInvH_recValRules {cfg H R A Δ lps k rvP rv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hrv : LiveRecValIn H rvP rv)
    (hQ : ∀ rs, Q (rs, ()) m) :
    lkFieldGetSpec 6 (rvP, ()) m Q X := by
  rcases hrv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, _⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide) (hQ rp)

theorem tcConcreteInvH_recValK {cfg H R A Δ lps k rvP rv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hrv : LiveRecValIn H rvP rv)
    (hQ : ∀ r, (r ≠ 0#32 → rv.k = true) → Q (r, ()) m) :
    lkScalarU8GetSpec 56 (rvP, ()) m Q X := by
  rcases hrv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, _⟩
  obtain ⟨Rs, hs⟩ := lkLiveHeapInv_ctor_sc_u8 (tcConcreteInvH_to_liveHeapInv hm) hc (k := 0)
    (by simp) (by simp)
  refine ⟨_, Rs, by simpa using hs, hQ _ fun hne => ?_⟩
  cases h : rv.k
  · simp [h] at hne
  · rfl

theorem tcConcreteInvH_recValNparams {cfg H R A Δ lps k rvP rv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hrv : LiveRecValIn H rvP rv)
    (hQ : ∀ npP, LiveNatIn H npP rv.numParams → Q (npP, ()) m) :
    lkFieldGetSpec 2 (rvP, ()) m Q X := by
  rcases hrv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, _, _, hnpp, _⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide) (hQ npp hnpp)

theorem tcConcreteInvH_recValNmotives {cfg H R A Δ lps k rvP rv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hrv : LiveRecValIn H rvP rv)
    (hQ : ∀ nmP, LiveNatIn H nmP rv.numMotives → Q (nmP, ()) m) :
    lkFieldGetSpec 4 (rvP, ()) m Q X := by
  rcases hrv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, _, _, _, _, hnmp, _⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide) (hQ nmp hnmp)

theorem tcConcreteInvH_recValNminors {cfg H R A Δ lps k rvP rv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hrv : LiveRecValIn H rvP rv)
    (hQ : ∀ nmiP, LiveNatIn H nmiP rv.numMinors → Q (nmiP, ()) m) :
    lkFieldGetSpec 5 (rvP, ()) m Q X := by
  rcases hrv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, _, _, _, _, _, hnminp, _⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide) (hQ nminp hnminp)

theorem tcConcreteInvH_recRuleNfields {cfg H R A Δ lps k rP rV F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hr : LiveRecRuleIn H rP rV)
    (hQ : ∀ nfP, LiveNatIn H nfP rV.nfields → Q (nfP, ()) m) :
    lkFieldGetSpec 1 (rP, ()) m Q X := by
  rcases hr with ⟨cp, nfp, rp, hc, _, hnfp, _⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide) (hQ nfp hnfp)

theorem tcConcreteInvH_recRuleRhs {cfg H R A Δ lps k rP rV F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hr : LiveRecRuleIn H rP rV)
    (hQ : ∀ rhsP, LiveExprIn H rhsP rV.rhs → HeapReach H (fun p => p = rP) rhsP → Q (rhsP, ()) m) :
    lkFieldGetSpec 2 (rP, ()) m Q X := by
  rcases hr with ⟨cp, nfp, rp, hc, _, _, hrp⟩
  exact tcConcreteInvH_field_of_ctor hm hc (by simp) (by decide)
    (hQ rp hrp (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨0, [cp, nfp, rp], [], hc,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)))

theorem tcConcreteInvH_recValMajorIdx {cfg H R A Δ lps k rvP rv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hrv : LiveRecValIn H rvP rv)
    (hlt : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1)
    (hQ : ∀ idx, idx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices →
      Q (idx, ()) m) :
    lkRecValMajorIdxSpec (rvP, ()) m Q X := by
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  rcases hrv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, _, _, hnpp, hnip, hnmp, hnminp, _⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  obtain ⟨R1, h1⟩ := hfld 2 (by simp)
  obtain ⟨R2, h2⟩ := hfld 4 (by simp)
  obtain ⟨R3, h3⟩ := hfld 5 (by simp)
  obtain ⟨R4, h4⟩ := hfld 3 (by simp)
  have o24 : rvP + 8#64 + BitVec.ofNat 64 (8 * 2) = rvP + 24#64 := by rw [BitVec.add_assoc]; rfl
  have o32 : rvP + 8#64 + BitVec.ofNat 64 (8 * 3) = rvP + 32#64 := by rw [BitVec.add_assoc]; rfl
  have o40 : rvP + 8#64 + BitVec.ofNat 64 (8 * 4) = rvP + 40#64 := by rw [BitVec.add_assoc]; rfl
  have o48 : rvP + 8#64 + BitVec.ofNat 64 (8 * 5) = rvP + 48#64 := by rw [BitVec.add_assoc]; rfl
  let u1 := BitVec.ofNat 64 rv.numParams
  let u2 := BitVec.ofNat 64 rv.numMotives
  let u3 := BitVec.ofNat 64 rv.numMinors
  let u4 := BitVec.ofNat 64 rv.numIndices
  have hsum : (u1 + u2 + u3 + u4).toNat =
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices := by
    have h12 : (u1 + u2).toNat = rv.numParams + rv.numMotives := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h123 : (u1 + u2 + u3).toNat = rv.numParams + rv.numMotives + rv.numMinors := by
      rw [BitVec.toNat_add, h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h123, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, R1, R2, R3, R4,
    by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
    by simpa [o32] using h4,
    lkNatSatValAt_of_liveNat hLH hnpp (by omega),
    lkNatSatValAt_of_liveNat hLH hnmp (by omega),
    lkNatSatValAt_of_liveNat hLH hnminp (by omega),
    lkNatSatValAt_of_liveNat hLH hnip (by omega), hQ _ hsum⟩

theorem tcConcreteInvH_recValMajorInduct {cfg H R A Δ lps k rvP rv F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hrv : LiveRecValIn H rvP rv)
    (hlt : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1)
    (hQ : ∀ nmP, LiveNameIn H nmP (lkRecMajorInductName rv) →
      (isTaggedScalar nmP = true ∨ HeapReach H (fun p => p = rvP) nmP) → Q (nmP, ()) m) :
    lkRecValMajorInductSpec (rvP, ()) m Q X := by
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  rcases hrv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, hcv, _, hnpp, hnip, hnmp, hnminp, _⟩
  rcases hcv with ⟨cvNm, cvLp, tyP, hcCv, _, _, hty⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  obtain ⟨_, _, _, hfldCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
  obtain ⟨Rc, hRc⟩ := hfld 0 (by simp)
  obtain ⟨R1, h1⟩ := hfld 2 (by simp)
  obtain ⟨R4, h4⟩ := hfld 3 (by simp)
  obtain ⟨R2, h2⟩ := hfld 4 (by simp)
  obtain ⟨R3, h3⟩ := hfld 5 (by simp)
  obtain ⟨Rt, hRt⟩ := hfldCv 2 (by simp)
  have o24 : rvP + 8#64 + BitVec.ofNat 64 (8 * 2) = rvP + 24#64 := by rw [BitVec.add_assoc]; rfl
  have o32 : rvP + 8#64 + BitVec.ofNat 64 (8 * 3) = rvP + 32#64 := by rw [BitVec.add_assoc]; rfl
  have o40 : rvP + 8#64 + BitVec.ofNat 64 (8 * 4) = rvP + 40#64 := by rw [BitVec.add_assoc]; rfl
  have o48 : rvP + 8#64 + BitVec.ofNat 64 (8 * 5) = rvP + 48#64 := by rw [BitVec.add_assoc]; rfl
  have oCv24 : cvp + 8#64 + BitVec.ofNat 64 (8 * 2) = cvp + 24#64 := by rw [BitVec.add_assoc]; rfl
  let u1 := BitVec.ofNat 64 rv.numParams
  let u2 := BitVec.ofNat 64 rv.numMotives
  let u3 := BitVec.ofNat 64 rv.numMinors
  let u4 := BitVec.ofNat 64 rv.numIndices
  have hsum : (u1 + u2 + u3 + u4).toNat =
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices := by
    have h12 : (u1 + u2).toNat = rv.numParams + rv.numMotives := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h123 : (u1 + u2 + u3).toNat = rv.numParams + rv.numMotives + rv.numMinors := by
      rw [BitVec.toNat_add, h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h123, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨peeled, hpeel, hnone, hsome⟩ :=
    lkBinderPeelAt_of_liveExpr hLH (u1 + u2 + u3 + u4).toNat tyP rv.toConstantVal.type hty
  have hrTy : HeapReach H (fun p => p = rvP) tyP :=
    TwoZoneReach.step
      (TwoZoneReach.step (TwoZoneReach.root rfl)
        (Or.inl ⟨0, [cvp, ap, npp, nip, nmp, nminp, rp], _, hc, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvNm, cvLp, tyP], [], hcCv,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  refine ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, cvp, tyP, R1, R2, R3, R4, Rc, Rt,
    by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
    by simpa [o32] using h4,
    lkNatSatValAt_of_liveNat hLH hnpp (by omega),
    lkNatSatValAt_of_liveNat hLH hnmp (by omega),
    lkNatSatValAt_of_liveNat hLH hnminp (by omega),
    lkNatSatValAt_of_liveNat hLH hnip (by omega),
    by simpa using hRc, by simpa [oCv24] using hRt, peeled, hpeel, ?_⟩
  unfold lkRecMajorInductName at hQ; dsimp only at hQ; rw [← hsum] at hQ
  cases peeled with
  | none =>
    rw [hnone.mp rfl] at hQ; exact hQ 1#64 rfl (Or.inl (by decide))
  | some ep =>
    dsimp only
    obtain ⟨eE, hpure, hep, hrEp⟩ := hsome ep rfl
    rw [hpure] at hQ
    have hrEpRv : HeapReach H (fun p => p = rvP) ep := heapReach_trans_root hrTy hrEp
    have hnonBind : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty ep tag objs sc →
        tag ≠ 7 → tag ≠ 6 → Q (1#64, ()) m →
        if ep = 0#64 ∨ isTaggedScalar ep = true then Q (1#64, ()) m
        else ∃ (hdr : LeanObjHdr) (Re : Mem 64 → Prop), (LeanObjHdr.bytesRep.atPtr ep hdr ⋆ Re) m ∧
          if hdr.tag = 7#8 ∨ hdr.tag = 6#8 then
            ∃ (dom out : BitVec 64) (k : Nat) (Rd : Mem 64 → Prop),
              (cell64 (ep + 16#64) dom ⋆ Rd) m ∧ lkAppHeadConstAt k dom out m ∧ Q (out, ()) m
          else Q (1#64, ()) m := by
      intro tag objs sc hce h7 h6 hQ1
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩
      rw [ite_eq_right (fun h => h.elim (fun h' => h7 (by rw [← htag, h']; rfl))
        (fun h' => h6 (by rw [← htag, h']; rfl)))]
      exact hQ1
    cases eE with
    | forallE _ dom _ _ =>
      dsimp only at hQ
      rcases hep with ⟨np, dp, bp, hce, _, hdp, _⟩
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
      obtain ⟨kH, out, hat, hnmOut, hscOrR⟩ := lkAppHeadConstAt_of_liveExpr hLH dp dom hdp
      have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
      have hEdgeD : TwoZoneEdge H LkPersistMap.empty ep dp :=
        Or.inl ⟨7, [np, dp, bp], _, hce, List.mem_cons_of_mem _ List.mem_cons_self⟩
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩
      rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
      exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat,
        hQ out hnmOut (hscOrR.elim Or.inl fun hr =>
          Or.inr (heapReach_trans_root (TwoZoneReach.step hrEpRv hEdgeD) hr))⟩
    | lam _ dom _ _ =>
      dsimp only at hQ
      rcases hep with ⟨np, dp, bp, hce, _, hdp, _⟩
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
      obtain ⟨kH, out, hat, hnmOut, hscOrR⟩ := lkAppHeadConstAt_of_liveExpr hLH dp dom hdp
      have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
      have hEdgeD : TwoZoneEdge H LkPersistMap.empty ep dp :=
        Or.inl ⟨6, [np, dp, bp], _, hce, List.mem_cons_of_mem _ List.mem_cons_self⟩
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩
      rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
      exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat,
        hQ out hnmOut (hscOrR.elim Or.inl fun hr =>
          Or.inr (heapReach_trans_root (TwoZoneReach.step hrEpRv hEdgeD) hr))⟩
    | bvar _ =>
      rcases hep with ⟨_, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))
    | fvar _ =>
      rcases hep with ⟨_, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))
    | mvar _ =>
      rcases hep with ⟨_, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))
    | sort _ =>
      rcases hep with ⟨_, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))
    | const _ _ =>
      rcases hep with ⟨_, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))
    | app _ _ =>
      rcases hep with ⟨_, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))
    | letE _ _ _ _ _ =>
      rcases hep with ⟨_, _, _, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))
    | lit _ =>
      rcases hep with ⟨_, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))
    | mdata _ _ =>
      rcases hep with ⟨_, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))
    | proj _ _ _ =>
      rcases hep with ⟨_, _, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
        (hQ 1#64 rfl (Or.inl (by decide)))

theorem tcConcreteInvH_listHead {cfg H R A Δ lps k xs c0 rest F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hxs : LiveLpsIn H xs (c0 :: rest))
    (hQ : ∀ h, LiveNameIn H h c0 → HeapReach H (fun p => p = xs) h → Q (h, ()) m) :
    lkListHeadSpec (xs, ()) m Q X := by
  rcases hxs with ⟨hd, tl, hc, hhd, _⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (tcConcreteInvH_to_liveHeapInv hm) hc
  obtain ⟨R0, h0⟩ := hfld 0 (by simp)
  exact ⟨hd, R0, by simpa using h0, hQ hd hhd
    (TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨1, [hd, tl], [], hc, List.mem_cons_self⟩))⟩

theorem tcConcreteInvH_listLength {cfg H R A Δ lps k xs F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m)
    (hxs : (∃ lps0, LiveLpsIn H xs lps0 ∧ lps0.length < 2 ^ 64) ∨
      (∃ us0, LiveLvlsIn H xs us0 ∧ us0.length < 2 ^ 64))
    (hQ : ∀ n,
      (∀ lps0, LiveLpsIn H xs lps0 → lps0.length < 2 ^ 64 → n.toNat = lps0.length) →
      (∀ us0, LiveLvlsIn H xs us0 → us0.length < 2 ^ 64 → n.toNat = us0.length) → Q (n, ()) m) :
    lkListLengthSpec (xs, ()) m Q X := by
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  obtain ⟨n, hch, hlt⟩ : ∃ n, lkListChainAt n xs m ∧ n < 2 ^ 64 := by
    rcases hxs with ⟨lps0, h1, hlt⟩ | ⟨us0, h2, hlt⟩
    · exact ⟨lps0.length, lkListChainAt_of_realizes hLH h1, hlt⟩
    · exact ⟨us0.length, lkListChainAt_of_realizes hLH h2, hlt⟩
  refine ⟨n, hch, hQ (BitVec.ofNat 64 n)
    (fun lps0 h1 _ => by
      have heq := lkListChainAt_det hch (lkListChainAt_of_realizes hLH h1)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, heq])
    (fun us0 h2 _ => by
      have heq := lkListChainAt_det hch (lkListChainAt_of_realizes hLH h2)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, heq])⟩

theorem tcConcreteInvH_natToU64Sat {cfg H R A Δ lps k np n F m Q X}
    (hm : (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m) (hn : LiveNatIn H np n)
    (hQ : ∀ r, (r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat = n) ∧ (n < 2 ^ 64 - 1 → r.toNat = n) →
      Q (r, ()) m) :
    lkNatToU64SatSpec (np, ()) m Q X := by
  have hLH := tcConcreteInvH_to_liveHeapInv hm
  dsimp only [lkNatToU64SatSpec]
  rcases hn with hden | ⟨_, _, _, _, hpers, _⟩
  · rcases hden with ⟨hle, rfl⟩ |
        ⟨hgt, e, mpAlloc, mpSize, mpD, limbs, limbCap, hHp, _, hpay, hmpD0, hms, hlen0,
          htop, hval⟩
    · rw [ite_eq_left (isTaggedScalar_lkBox_true _)]
      have hlt63 : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by
        unfold lkMaxSmallNat at hle; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [lkUnbox_lkBox_lt _ hlt63]
      have htn : (BitVec.ofNat 64 n).toNat = n := by
        unfold lkMaxSmallNat at hle; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hQ _ ⟨fun _ => htn, fun _ => htn⟩
    · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH hHp
      have hwfO : isTaggedScalar np = false ∧ e.pay.Wf e.hdr e.cap := by
        rcases hLH with ⟨_, hsep⟩
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
        have w := hwf np e hHp; exact ⟨w.2.1, w.2.2.2.2.2.1⟩
      rw [ite_eq_right (by rw [hwfO.1]; decide)]
      refine ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, _, hpay, hwfO.2, hmpD0, hms, hlen0,
        htop, hobj, ?_⟩
      rw [hval]; refine hQ (lkNatToU64Sat n) ⟨fun hne => ?_, fun hlt => ?_⟩
      · unfold lkNatToU64Sat at hne ⊢
        by_cases h64 : n < 2 ^ 64
        · rw [ite_eq_left h64]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
        · rw [ite_eq_right h64] at hne; exact absurd rfl hne
      · unfold lkNatToU64Sat
        rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · cases hpers

theorem tcConcreteInvH_box {i : BitVec 64} {m : Mem 64} {H : LkHeapMap} {Q : Post t1} {X : XPost}
    (hlt : i.toNat < 2 ^ 63)
    (hQ : ∀ b, LiveNatIn H b i.toNat → isTaggedScalar b = true → Q (b, ()) m) :
    lkBoxSpec (i, ()) m Q X := by
  dsimp only [lkBoxSpec]
  have hle : i.toNat ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
  have heq : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
  exact hQ (lkBox i) (Or.inl (Or.inl ⟨hle, by rw [heq]⟩)) (isTaggedScalar_lkBox_true i)

/-! ## 3. 40 Compiled-C0 Spec Bundle (`LkWhnfRecCompiledSpecs`) & `whnfRecLowerExtH_of_compiled` -/

/-- All **40** real compiled C0 specifications discharged against concrete `TcConcreteInvH`
(directly backed by compiled WP proofs in `Runtime/`, `Core/`, `Env/`, and `TypeChecker/`). -/
structure LkWhnfRecCompiledSpecs (Γext : Env) : Prop where
  has_inc : Γext.Has "lk_inc" lkIncSpec
  has_dec : ∀ xs m Q X,
    (lkDecCoreSpec xs m Q X ∨ lkDecExtSpec xs m Q X) → Γext "lk_dec" t2 [i32] xs m Q X
  has_setErr : Γext.Has "lk_tc_set_err" lkTcSetErrSpec
  has_natSizeInBytes : Γext.Has "lk_nat_size_in_bytes" lkNatSizeInBytesSpec
  has_checkNatSize : Γext.Has "lk_tc_check_nat_size" lkTcCheckNatSizeSpec
  has_getCountArg : Γext.Has "lk_tc_get_count_arg" lkTcGetCountArgSpec
  has_tag : Γext.Has "lk_obj_tag" lkObjTagSpec
  has_ctorGet : Γext.Has "lk_ctor_get" lkCtorGetSpec
  has_getAppFn : Γext.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec
  has_getAppNumArgs : Γext.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec
  has_u64VecAlloc : Γext.Has "lk_tc_u64_vec_alloc" lkTcU64VecAllocSpec
  has_u64VecFillFwd : Γext.Has "lk_tc_u64_vec_fill_fwd" lkTcU64VecFillFwdSpec
  has_u64VecFillRev : Γext.Has "lk_tc_u64_vec_fill_rev" lkTcU64VecFillRevSpec
  has_u64VecFree : Γext.Has "lk_tc_u64_vec_free" lkTcU64VecFreeSpec
  has_nameEq : Γext.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec
  has_cinfoIsCtor : Γext.Has "lk_cinfo_is_ctor" (lkCinfoIsKindSpec 6#32)
  has_cinfoIsInduct : Γext.Has "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32)
  has_cinfoIsRec : Γext.Has "lk_cinfo_is_rec" (lkCinfoIsKindSpec 7#32)
  has_cinfoVal : Γext.Has "lk_cinfo_val" lkCinfoValSpec
  has_cinfoLparams : Γext.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1)
  has_cvalName : Γext.Has "lk_cval_name" (lkFieldGetSpec 0)
  has_ctorValInduct : Γext.Has "lk_ctor_val_induct" (lkFieldGetSpec 1)
  has_ctorValNparams : Γext.Has "lk_ctor_val_nparams" (lkFieldGetSpec 3)
  has_ctorValNfields : Γext.Has "lk_ctor_val_nfields" (lkFieldGetSpec 4)
  has_inductValCtors : Γext.Has "lk_induct_val_ctors" (lkFieldGetSpec 4)
  has_inductValHasEta : Γext.Has "lk_induct_val_has_eta" (lkScalarU8GetSpec 53)
  has_inductValHasLargeElim : Γext.Has "lk_induct_val_has_large_elim" (lkScalarU8GetSpec 54)
  has_recValRules : Γext.Has "lk_rec_val_rules" (lkFieldGetSpec 6)
  has_recValMajorInduct : Γext.Has "lk_rec_val_get_major_induct" lkRecValMajorInductSpec
  has_recValMajorIdx : Γext.Has "lk_rec_val_get_major_idx" lkRecValMajorIdxSpec
  has_recValK : Γext.Has "lk_rec_val_k" (lkScalarU8GetSpec 56)
  has_recValNparams : Γext.Has "lk_rec_val_nparams" (lkFieldGetSpec 2)
  has_recValNmotives : Γext.Has "lk_rec_val_nmotives" (lkFieldGetSpec 4)
  has_recValNminors : Γext.Has "lk_rec_val_nminors" (lkFieldGetSpec 5)
  has_recRuleNfields : Γext.Has "lk_rec_rule_nfields" (lkFieldGetSpec 1)
  has_recRuleRhs : Γext.Has "lk_rec_rule_rhs" (lkFieldGetSpec 2)
  has_listHead : Γext.Has "lk_list_head" lkListHeadSpec
  has_listLength : Γext.Has "lk_list_length" lkListLengthSpec
  has_natToU64Sat : Γext.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec
  has_box : Γext.Has "lk_box" lkBoxSpec

/-- Remaining **21** guarded algebraic/allocating/lookup externs on `TcConcreteInvH cfg`
(cache insert, expr equiv, env/rule/nat/quot lookup, and allocating expr/nat builders). -/
structure WhnfRecAlgExt (cfg : WhnfRecCfg) (Γext : Env) : Prop where
  mapInsert_ok : ∀ H R A Δ lps k kE kEVal v vVal F m (Q : Post [i32]),
    LkExtFramed A F → (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m →
    LiveExprIn H kE kEVal → LiveExprIn H v vVal →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_expr_map_insert" t5 [i32] (cfg.rt, cfg.pool, cfg.st + 88#64, kE, v, ()) m Q
      (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H R A Δ lps k a aE b bE F m (Q : Post [i32]),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r m', (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_expr_eqv" t4 [i32] (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  envFindRt_ok : ∀ H R A Δ lps k nm nmN F m (Q : Post t1),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveNameIn H nm nmN →
    (∀ ci H' m', H ⊆_heap H' → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nmN ∧
        cfg.lkenv.find? nmN = some ciV ∧ HeapReach H' (rcSupp R) ci) →
      Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (cfg.rt, cfg.pool, cfg.envP, nm, ()) m Q (fun _ _ _ _ => False)
  getRecRuleFor_ok : ∀ H R A Δ lps k rvP rv maj majE F m (Q : Post t1),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveRecValIn H rvP rv → LiveExprIn H maj majE →
    (∀ rP H' m', H ⊆_heap H' → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m' →
      (rP ≠ 0#64 → ∃ rV us args, LiveRecRuleIn H' rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H' (fun p => p = rvP) rP ∧
        majE = lkMkAppSpine (.const rV.ctor us) args) → Q (rP, ()) m') →
    Γext "lk_tc_get_rec_rule_for" t3 t1 (cfg.tc, rvP, maj, ()) m Q (fun _ _ _ _ => False)
  isCtorApp_ok : ∀ H R A Δ lps k e eE F m (Q : Post [i32]),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ r H' m', H ⊆_heap H' → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_tc_is_constructor_app" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  isQuotName_ok : ∀ H R A Δ lps k nm nmN F m (Q : Post [i32]),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveNameIn H nm nmN →
    (∀ r,
      (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) →
    Γext "lk_tc_is_quot_name" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False)
  exprToNatVal_ok : ∀ H R A Δ lps k e eE F m (Q : Post t1),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ v,
      (v ≠ 0#64 → ∃ n : Nat, LiveNatIn H v n ∧
        (isTaggedScalar v = true ∨ HeapReach H (fun p => p = e) v) ∧
        ∀ e', TrExprS cfg.env cfg.lkenv lps Δ eE e' → e' = trNatLit n) → Q (v, ()) m) →
    Γext "lk_expr_to_nat_val" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  nameIsNatOp_ok : ∀ H R A Δ lps k fnm nm F m (Q : Post [i32]),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveNameIn H fnm nm →
    (∀ op,
      (op = 1#32 → nm = lkStrName2 "Nat" "succ") →
      (op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
       op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 15#32 → LkNatBinOpMatch nm op) →
      (op = 8#32 → nm = lkStrName2 "Nat" "pow") →
      (op = 9#32 ∨ op = 10#32 → LkNatPredMatch nm op) →
      (op = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") → Q (op, ()) m) →
    Γext "lk_name_is_nat_op" t1 [i32] (fnm, ()) m Q (fun _ _ _ _ => False)
  reduceNatBinop_ok : ∀ H R A Δ lps k op v1 v2 n1 n2 F m (Q : Post t1),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveNatIn H v1 n1 → LiveNatIn H v2 n2 →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' r (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' r (.const (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
            else lkStrName2 "Bool" "false") []))) → Q (r, ()) m') →
    Γext "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False)
  natSucc_ok : ∀ H R A Δ lps k v0 n F m (Q : Post t1),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveNatIn H v0 n →
    (∀ v1 H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (v1 = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (v1 ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R v1) A Δ lps k ⋆ F) m' ∧
        LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') →
    Γext "lk_nat_succ" t3 t1 (cfg.rt, cfg.pool, v0, ()) m Q (fun _ _ _ _ => False)
  litMkNat_ok : ∀ H R A Δ lps k v n F m (Q : Post t1),
    LkExtFramed A F → (TcConcreteInvH cfg H (rcAdd1 R v) A Δ lps k ⋆ F) m → LiveNatIn H v n →
    (∀ lit H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (lit = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (lit ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R lit) A Δ lps k ⋆ F) m' ∧
        LiveLitIn H' lit (.natVal n)) → Q (lit, ()) m') →
    Γext "lk_lit_mk_nat" t2 t1 (cfg.rt, v, ()) m Q (fun _ _ _ _ => False)
  exprMkLit_ok : ∀ H R A Δ lps k lit l F m (Q : Post t1),
    LkExtFramed A F → (TcConcreteInvH cfg H (rcAdd1 R lit) A Δ lps k ⋆ F) m → LiveLitIn H lit l →
    (∀ e H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (e = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (e ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R e) A Δ lps k ⋆ F) m' ∧
        LiveExprIn H' e (.lit l)) → Q (e, ()) m') →
    Γext "lk_expr_mk_lit" t2 t1 (cfg.rt, lit, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_ok : ∀ H R A Δ lps k e eE F m (Q : Post t1),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        ∀ e' Aty, TrExprS cfg.env cfg.lkenv lps Δ eE e' →
          cfg.env.HasType lps.length Δ.toVCtx e' Aty →
          ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
            cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) → Q (r, ()) m') →
    Γext "lk_str_lit_to_ctor" t2 t1 (cfg.rt, e, ()) m Q (fun _ _ _ _ => False)
  natLitToCtor_ok : ∀ H R A Δ lps k e eE F m (Q : Post t1),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        ∀ e' Aty, TrExprS cfg.env cfg.lkenv lps Δ eE e' →
          cfg.env.HasType lps.length Δ.toVCtx e' Aty →
          ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
            cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) → Q (r, ()) m') →
    Γext "lk_nat_lit_to_ctor" t3 t1 (cfg.rt, cfg.pool, e, ()) m Q (fun _ _ _ _ => False)
  exprMkConst_ok : ∀ H R A Δ lps k nm nmN lvls us F m (Q : Post t1),
    LkExtFramed A F → (TcConcreteInvH cfg H (rcAdd1 (rcAdd1 R nm) lvls) A Δ lps k ⋆ F) m →
    LiveNameIn H nm nmN → LiveLvlsIn H lvls us →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        LiveExprIn H' r (.const nmN us)) → Q (r, ()) m') →
    Γext "lk_expr_mk_const" t3 t1 (cfg.rt, nm, lvls, ()) m Q (fun _ _ _ _ => False)
  exprMkApp_ok : ∀ H R A Δ lps k f a fE aE F m (Q : Post t1),
    LkExtFramed A F → (TcConcreteInvH cfg H (rcAdd1 (rcAdd1 R f) a) A Δ lps k ⋆ F) m →
    LiveExprIn H f fE → LiveExprIn H a aE →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (cfg.rt, f, a, ()) m Q (fun _ _ _ _ => False)
  exprMkProj_ok : ∀ H R A Δ lps k nm nmN idxP idx e eE F m (Q : Post t1),
    LkExtFramed A F → (TcConcreteInvH cfg H (rcAdd1 (rcAdd1 R nm) e) A Δ lps k ⋆ F) m →
    LiveNameIn H nm nmN → LiveNatIn H idxP idx → isTaggedScalar idxP = true →
    LiveExprIn H e eE →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        LiveExprIn H' r (.proj nmN idx eE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (cfg.rt, nm, idxP, e, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H R A Δ lps k fn fnE data capB (ptrs : List (BitVec 64))
      (argEs : List LkExpr) start cnt F m (Q : Post t1),
    LkExtFramed A (bufF data capB ptrs F) →
    (TcConcreteInvH cfg H (rcAdd1 R fn) A Δ lps k ⋆ bufF data capB ptrs F) m →
    (data = 0#64 → argEs = []) → LiveExprIn H fn fnE →
    (hplen : ptrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length), LiveExprIn H (ptrs[i]'(hplen.symm ▸ hi)) argEs[i]) →
    start.toNat + cnt.toNat ≤ argEs.length →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ bufF data capB ptrs F) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆ bufF data capB ptrs F) m' ∧
        LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take cnt.toNat))) →
      Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (cfg.rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False)
  applyRevArgs_ok : ∀ H R A Δ lps k fn fnE data capB (revPtrs : List (BitVec 64))
      (argEs : List LkExpr) (cnt : BitVec 64) F m (Q : Post t1),
    LkExtFramed A (u64VecMem data capB revPtrs ⋆ F) →
    (TcConcreteInvH cfg H (rcAdd1 R fn) A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m →
    LiveExprIn H fn fnE →
    (hrlen : revPtrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
    cnt.toNat ≤ argEs.length →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆
        (u64VecMem data capB revPtrs ⋆ F)) m' ∧
        LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') →
    Γext "lk_apply_rev_args" t4 t1 (cfg.rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False)
  exprInstantiate_ok : ∀ H R A Δ lps k body bodyE (doms : List VExpr) (body' : VExpr)
      (mCnt data : BitVec 64) (capB : Nat) (revPtrs : List (BitVec 64)) (argEs : List LkExpr)
      (argVs : List VExpr) F m (Q : Post t1),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m →
    LiveExprIn H body bodyE →
    (hrlen : revPtrs.length = argEs.length) → (hvlen : argVs.length = argEs.length) →
    doms.length = mCnt.toNat → mCnt.toNat ≤ argEs.length →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] ∧
      TrExprS cfg.env cfg.lkenv lps Δ argEs[i] (argVs[i]'(hvlen.symm ▸ hi))) →
    TrExprS cfg.env cfg.lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆
        (u64VecMem data capB revPtrs ⋆ F)) m' ∧
        denVOfH cfg.env cfg.lkenv lps H' Δ r (body'.instList (argVs.take mCnt.toNat))) →
      Q (r, ()) m') →
    Γext "lk_expr_instantiate" t4 t1
      (cfg.rt, body, mCnt, data + BitVec.ofNat 64 ((argEs.length - mCnt.toNat) * 8), ()) m Q
      (fun _ _ _ _ => False)
  exprInstLparams_ok : ∀ H R A Δ lps k e eE lpsP lps0 usP us F m (Q : Post t1),
    (TcConcreteInvH cfg H R A Δ lps k ⋆ F) m →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLvlsIn H usP us →
    lkExprLevelsReduced eE → lkExprLevelsDepthLt eE (2 ^ 63) →
    (∀ v ∈ us, v.getOffset < 2 ^ 63) →
    (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (r = 0#64 → (TcConcreteInvH cfg H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (TcConcreteInvH cfg H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (cfg.rt, cfg.pool, e, lpsP, usP, ()) m Q
      (fun _ _ _ _ => False)

/-- Construct the full heap-indexed `WhnfRecLowerExtH cfg (TcConcreteInvH cfg) Γext` directly from
all **40** real compiled C0 specs (`LkWhnfRecCompiledSpecs Γext`) + `WhnfRecAlgExt cfg Γext`! -/
theorem whnfRecLowerExtH_of_compiled {cfg : WhnfRecCfg} {Γext : Env}
    (hc : LkWhnfRecCompiledSpecs Γext) (ha : WhnfRecAlgExt cfg Γext) :
    WhnfRecLowerExtH cfg (TcConcreteInvH cfg) Γext where
  inv_wf := fun _ _ _ _ _ _ _ _ hm => tcConcreteInvH_wf hm
  inv_ptrs := fun _ _ _ _ _ _ _ _ hm => tcConcreteInvH_ptrs hm
  inv_err := fun _ _ _ _ _ _ _ _ hm => tcConcreteInvH_err hm
  inv_rec_exit := fun _ _ _ _ _ _ _ _ hm => tcConcreteInvH_rec_exit hm
  inv_nat_depth := fun _ _ _ _ _ _ _ _ hm => tcConcreteInvH_nat_depth hm
  inv_nat_max := fun _ _ _ _ _ _ _ _ hm => tcConcreteInvH_nat_max hm
  inc_ok := fun _ _ _ _ _ _ _ _ _ _ hm hlo hQ =>
    hc.has_inc _ _ _ _ (tcConcreteInvH_inc hm hlo hQ)
  dec_ok := fun _ _ _ _ _ _ _ _ _ _ hFr hm hlo hQ =>
    hc.has_dec _ _ _ _ (tcConcreteInvH_dec hFr hm hlo hQ)
  dec_one_ok := fun _ _ _ _ _ _ _ _ _ hm hQ =>
    hc.has_dec _ _ _ _ (tcConcreteInvH_dec_one hm hQ)
  setErr_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 h3 hQ =>
    hc.has_setErr _ _ _ _ (tcConcreteInvH_setErr hm h1 h2 h3 hQ)
  mapInsert_ok := ha.mapInsert_ok
  exprEqv_ok := ha.exprEqv_ok
  natSizeInBytes_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hn hQ =>
    hc.has_natSizeInBytes _ _ _ _ (tcConcreteInvH_natSizeInBytes hm hn hQ)
  checkNatSize_ok := fun _ _ _ _ _ _ _ _ _ _ hm hQ =>
    hc.has_checkNatSize _ _ _ _ (tcConcreteInvH_checkNatSize hm hQ)
  getCountArg_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm _ hQ =>
    hc.has_getCountArg _ _ _ _ (tcConcreteInvH_getCountArg hm hQ)
  tag_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hHe hQ =>
    hc.has_tag _ _ _ _ (tcConcreteInvH_tag hm hHe hQ)
  ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hHo hpay hi hQ =>
    hc.has_ctorGet _ _ _ _ (tcConcreteInvH_ctorGet hm hHo hpay hi hQ)
  getAppFn_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm he hQ =>
    hc.has_getAppFn _ _ _ _ (tcConcreteInvH_getAppFn hm he hQ)
  getAppNumArgs_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm he hQ =>
    hc.has_getAppNumArgs _ _ _ _ (tcConcreteInvH_getAppNumArgs hm he hQ)
  u64VecAlloc_ok := fun _ _ _ _ _ _ _ _ _ _ hm hQ =>
    hc.has_u64VecAlloc _ _ _ _ (tcConcreteInvH_u64VecAlloc hm hQ)
  u64VecFillFwd_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm he hold hnlt h8le hcapLt hsp hQ =>
    hc.has_u64VecFillFwd _ _ _ _ (tcConcreteInvH_u64VecFillFwd hm he hold hnlt h8le hcapLt hsp hQ)
  u64VecFillRev_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm he hold hnlt h8le hcapLt hsp hQ =>
    hc.has_u64VecFillRev _ _ _ _ (tcConcreteInvH_u64VecFillRev hm he hold hnlt h8le hcapLt hsp hQ)
  u64VecFree_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ htok hm hQ =>
    hc.has_u64VecFree _ _ _ _ (tcConcreteInvH_u64VecFree htok hm hQ)
  envFindRt_ok := ha.envFindRt_ok
  nameEq_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hm haN hbN hQ =>
    hc.has_nameEq _ _ _ _ (tcConcreteInvH_nameEq hm haN hbN hQ)
  cinfoIsCtor_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hci hQ =>
    hc.has_cinfoIsCtor _ _ _ _
      (tcConcreteInvH_cinfoIsKind hm hci fun r hr => hQ r fun hne => (hr hne).2.1 rfl)
  cinfoIsInduct_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hci hQ =>
    hc.has_cinfoIsInduct _ _ _ _
      (tcConcreteInvH_cinfoIsKind hm hci fun r hr => hQ r fun hne => (hr hne).1 rfl)
  cinfoIsRec_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hci hQ =>
    hc.has_cinfoIsRec _ _ _ _
      (tcConcreteInvH_cinfoIsKind hm hci fun r hr => hQ r fun hne => (hr hne).2.2 rfl)
  cinfoVal_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hci hQ =>
    hc.has_cinfoVal _ _ _ _ (tcConcreteInvH_cinfoVal hm hci hQ)
  cinfoLparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hci hQ =>
    hc.has_cinfoLparams _ _ _ _ (tcConcreteInvH_cinfoLparams hm hci hQ)
  cvalName_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hcv hQ =>
    hc.has_cvalName _ _ _ _ (tcConcreteInvH_cvalName hm hcv hQ)
  ctorValInduct_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hcv hQ =>
    hc.has_ctorValInduct _ _ _ _ (tcConcreteInvH_ctorValInduct hm hcv hQ)
  ctorValNparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hcv hQ =>
    hc.has_ctorValNparams _ _ _ _ (tcConcreteInvH_ctorValNparams hm hcv hQ)
  ctorValNfields_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hcv hQ =>
    hc.has_ctorValNfields _ _ _ _ (tcConcreteInvH_ctorValNfields hm hcv hQ)
  inductValCtors_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hiv hQ =>
    hc.has_inductValCtors _ _ _ _ (tcConcreteInvH_inductValCtors hm hiv hQ)
  inductValHasEta_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hiv hQ =>
    hc.has_inductValHasEta _ _ _ _ (tcConcreteInvH_inductValHasEta hm hiv hQ)
  inductValHasLargeElim_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hiv hQ =>
    hc.has_inductValHasLargeElim _ _ _ _ (tcConcreteInvH_inductValHasLargeElim hm hiv hQ)
  recValRules_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hrv hQ =>
    hc.has_recValRules _ _ _ _ (tcConcreteInvH_recValRules hm hrv hQ)
  recValGetMajorInduct_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hrv hlt hQ =>
    hc.has_recValMajorInduct _ _ _ _ (tcConcreteInvH_recValMajorInduct hm hrv hlt hQ)
  recValGetMajorIdx_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hrv hlt hQ =>
    hc.has_recValMajorIdx _ _ _ _ (tcConcreteInvH_recValMajorIdx hm hrv hlt hQ)
  recValK_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hrv hQ =>
    hc.has_recValK _ _ _ _ (tcConcreteInvH_recValK hm hrv hQ)
  recValNparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hrv hQ =>
    hc.has_recValNparams _ _ _ _ (tcConcreteInvH_recValNparams hm hrv hQ)
  recValNmotives_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hrv hQ =>
    hc.has_recValNmotives _ _ _ _ (tcConcreteInvH_recValNmotives hm hrv hQ)
  recValNminors_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hrv hQ =>
    hc.has_recValNminors _ _ _ _ (tcConcreteInvH_recValNminors hm hrv hQ)
  recRuleNfields_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hr hQ =>
    hc.has_recRuleNfields _ _ _ _ (tcConcreteInvH_recRuleNfields hm hr hQ)
  recRuleRhs_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hr hQ =>
    hc.has_recRuleRhs _ _ _ _ (tcConcreteInvH_recRuleRhs hm hr hQ)
  getRecRuleFor_ok := ha.getRecRuleFor_ok
  isCtorApp_ok := ha.isCtorApp_ok
  isQuotName_ok := ha.isQuotName_ok
  listHead_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm hxs hQ =>
    hc.has_listHead _ _ _ _ (tcConcreteInvH_listHead hm hxs hQ)
  listLength_ok := fun _ _ _ _ _ _ _ _ _ _ hm hxs hQ =>
    hc.has_listLength _ _ _ _ (tcConcreteInvH_listLength hm hxs hQ)
  natToU64Sat_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hn hQ =>
    hc.has_natToU64Sat _ _ _ _ (tcConcreteInvH_natToU64Sat hm hn hQ)
  box_ok := fun _ _ _ _ _ _ _ _ _ _ _ hlt hQ =>
    hc.has_box _ _ _ _ (tcConcreteInvH_box hlt hQ)
  exprToNatVal_ok := ha.exprToNatVal_ok
  nameIsNatOp_ok := ha.nameIsNatOp_ok
  reduceNatBinop_ok := ha.reduceNatBinop_ok
  natSucc_ok := ha.natSucc_ok
  litMkNat_ok := ha.litMkNat_ok
  exprMkLit_ok := ha.exprMkLit_ok
  strLitToCtor_ok := ha.strLitToCtor_ok
  natLitToCtor_ok := ha.natLitToCtor_ok
  exprMkConst_ok := ha.exprMkConst_ok
  exprMkApp_ok := ha.exprMkApp_ok
  exprMkProj_ok := ha.exprMkProj_ok
  mkAppSlice_ok := ha.mkAppSlice_ok
  applyRevArgs_ok := ha.applyRevArgs_ok
  exprInstantiate_ok := ha.exprInstantiate_ok
  exprInstLparams_ok := ha.exprInstLparams_ok

end

/-! ## `std3` Axiom Hygiene Guards (100% of Public Declarations) -/

#assert_std3 tcConcreteInvH_tag
#assert_std3 tcConcreteInvH_ctorGet
#assert_std3 tcConcreteInvH_natSizeInBytes
#assert_std3 tcConcreteInvH_getAppFn
#assert_std3 tcConcreteInvH_getAppNumArgs
#assert_std3 tcConcreteInvH_nameEq
#assert_std3 tcConcreteInvH_cinfoIsKind
#assert_std3 tcConcreteInvH_cinfoVal
#assert_std3 tcConcreteInvH_cinfoLparams
#assert_std3 tcConcreteInvH_cvalName
#assert_std3 tcConcreteInvH_ctorValInduct
#assert_std3 tcConcreteInvH_ctorValNparams
#assert_std3 tcConcreteInvH_ctorValNfields
#assert_std3 tcConcreteInvH_inductValCtors
#assert_std3 tcConcreteInvH_inductValHasEta
#assert_std3 tcConcreteInvH_inductValHasLargeElim
#assert_std3 tcConcreteInvH_recValRules
#assert_std3 tcConcreteInvH_recValK
#assert_std3 tcConcreteInvH_recValNparams
#assert_std3 tcConcreteInvH_recValNmotives
#assert_std3 tcConcreteInvH_recValNminors
#assert_std3 tcConcreteInvH_recRuleNfields
#assert_std3 tcConcreteInvH_recRuleRhs
#assert_std3 tcConcreteInvH_recValMajorIdx
#assert_std3 tcConcreteInvH_recValMajorInduct
#assert_std3 tcConcreteInvH_listHead
#assert_std3 tcConcreteInvH_listLength
#assert_std3 tcConcreteInvH_natToU64Sat
#assert_std3 tcConcreteInvH_box
#assert_std3 LkWhnfRecCompiledSpecs
#assert_std3 WhnfRecAlgExt
#assert_std3 whnfRecLowerExtH_of_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
