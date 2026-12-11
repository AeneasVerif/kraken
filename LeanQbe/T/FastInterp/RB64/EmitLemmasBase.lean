/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Shared Combinators for `QbeToRB64` Emission Soundness (`EmitLemmasBase`)

Provides foundational `<= std3` helpers shared across
  `EmitLemmas{Arith,Shift,CmpCast,WideDiv,MemRet}`:
* Tuple evaluation extraction (`evalArgs_one`, `evalArgs_two`, `evalArgs_three`, `evalOp_unfold`)
* `UInt8` / `UInt64` bit-width, mask, and canonical-operand identities
* `EnvRel` frame-finalization lemmas (`envRel_push1`, `envRel_push2`)
* `RB64.ReachIn` combinators for `materializeArg`, `emitMoveArg`, `emitMovi`, `emitUnary`,
  `emitMaskTo`, `emitBinComm`, `emitSubW`, `emitShiftFixed`, `emitBinNoImm`, `emitBin2`,
  `emitTern`, `emitTern2`, `emitSextFixed`, and `emitArgsTo`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. Tuple, Width, and Bit-Mask Helpers -/

theorem evalArgs_one {vs : List ((t : Ty) × Val t)} {t0 : Ty}
    {a0 : Arg K t0} {v0 : Val t0}
    (hev : evalArgs vs (ts := [t0]) (a0, ()) = some (v0, ())) :
    evalArg vs a0 = some v0 := by
  dsimp only [evalArgs, Option.bind_eq_bind] at hev
  cases h0 : evalArg vs a0 with
  | none => rw [h0] at hev; cases hev
  | some x0 =>
    rw [h0] at hev
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
    rw [hev.1]

theorem evalArgs_two {vs : List ((t : Ty) × Val t)} {t0 t1 : Ty}
    {a0 : Arg K t0} {a1 : Arg K t1} {v0 : Val t0} {v1 : Val t1}
    (hev : evalArgs vs (ts := [t0, t1]) (a0, a1, ()) = some (v0, v1, ())) :
    evalArg vs a0 = some v0 ∧ evalArg vs a1 = some v1 := by
  dsimp only [evalArgs, Option.bind_eq_bind] at hev
  cases h0 : evalArg vs a0 with
  | none => rw [h0] at hev; cases hev
  | some x0 =>
    cases h1 : evalArg vs a1 with
    | none => rw [h0, h1] at hev; cases hev
    | some x1 =>
      rw [h0, h1] at hev
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
      exact ⟨hev.1 ▸ rfl, hev.2.1 ▸ rfl⟩

theorem evalArgs_three {vs : List ((t : Ty) × Val t)} {t0 t1 t2 : Ty}
    {a0 : Arg K t0} {a1 : Arg K t1} {a2 : Arg K t2}
    {v0 : Val t0} {v1 : Val t1} {v2 : Val t2}
    (hev : evalArgs vs (ts := [t0, t1, t2]) (a0, a1, a2, ()) = some (v0, v1, v2, ())) :
    evalArg vs a0 = some v0 ∧ evalArg vs a1 = some v1 ∧ evalArg vs a2 = some v2 := by
  dsimp only [evalArgs, Option.bind_eq_bind] at hev
  cases h0 : evalArg vs a0 with
  | none => rw [h0] at hev; cases hev
  | some x0 =>
    cases h1 : evalArg vs a1 with
    | none => rw [h0, h1] at hev; cases hev
    | some x1 =>
      cases h2 : evalArg vs a2 with
      | none => rw [h0, h1, h2] at hev; cases hev
      | some x2 =>
        rw [h0, h1, h2] at hev
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
        exact ⟨hev.1 ▸ rfl, hev.2.1 ▸ rfl, hev.2.2.1 ▸ rfl⟩

theorem evalOp_unfold {vs : List ((t : Ty) × Val t)} {as rs : List Ty}
    (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (heval : evalOp vs ⟨c, args⟩ = some r) :
    ∃ xs : Tup Val as, evalArgs vs args = some xs ∧ c.eval? xs = some r := by
  dsimp only [evalOp, Option.bind_eq_bind] at heval
  cases ha : evalArgs vs args with
  | none => rw [ha] at heval; cases heval
  | some xs => rw [ha] at heval; exact ⟨xs, rfl, heval⟩

theorem bv0_encVal_eq_zero (x : Val (.bits 0)) : encVal (t := .bits 0) x = 0 := by
  have hx : x = 0#0 := Subsingleton.elim x 0#0
  subst hx
  decide

theorem opRB64Supported_eq {as rs : List Ty} (c : OpCode as rs) :
    opRB64Supported c = c.wordSupported :=
  opCodeFiSupported_eq c

theorem u8_ofNat_toUInt64 {k : Nat} (hk : k < 256) :
    (UInt8.ofNat k).toUInt64 = UInt64.ofNat k := by
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

theorem u8_and63_ofNat_toUInt64 {k : Nat} (hk : k < 64) :
    (UInt8.ofNat k &&& 63).toUInt64 = UInt64.ofNat k := by
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 8),
    show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : k < 2 ^ 6),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

theorem u8_and31_ofNat_toUInt64 {k : Nat} (hk : k < 32) :
    (UInt8.ofNat k &&& 31).toUInt64 = UInt64.ofNat k := by
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 8),
    show (31 : UInt8).toNat = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

theorem u64_and63_eq_mod64 (x : UInt64) : x &&& 63 = x % 64 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt64.toNat_mod,
    show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
    show (64 : UInt64).toNat = 2 ^ 6 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem u64_and31_eq_mod32 (x : UInt64) : x &&& 31 = x % 32 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt64.toNat_mod,
    show (31 : UInt64).toNat = 2 ^ 5 - 1 by decide,
    show (32 : UInt64).toNat = 2 ^ 5 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem u64_and63_of_lt {x : UInt64} (hx : x.toNat < 64) : x &&& 63 = x := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 6)]

theorem u64_and_mask64 (x : UInt64) : x &&& RB64.mask64 = x := by
  have hm : RB64.mask64 = FastInterp.mask64 64 := by decide
  rw [hm]
  exact and_mask64_eq_of_lt (Nat.le_refl 64) x.toNat_lt_size

theorem widthMask_64 : widthMask 64 = RB64.mask64 := by decide

theorem widthMask_32 : widthMask 32 = RB64.mask32 := by decide

theorem widthMask_16 : widthMask 16 = 0xffff := by decide

theorem nat_toUInt64_eq_ofNat (n : Nat) : n.toUInt64 = UInt64.ofNat n := rfl

theorem u8_mod_toUInt64 {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (vb : BitVec n) :
    (UInt8.ofNat (vb.toNat % n)).toUInt64 = encVal (t := .bits n) vb % UInt64.ofNat n := by
  have hbm : vb.toNat % n < n := Nat.mod_lt _ hn0
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_mod, encVal_bits_toNat hn, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem encVal_bits32_le_mask32 (v : BitVec 32) : encVal (t := .bits 32) v ≤ RB64.mask32 := by
  rw [UInt64.le_iff_toNat_le, encVal_bits_toNat (by decide),
    show RB64.mask32.toNat = 2 ^ 32 - 1 by decide]
  have hv := v.isLt
  omega

theorem u64_add_neg_eq_sub (x y : UInt64) : x + (0 - y) = x - y := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_sub]
  simp only [UInt64.toBitVec_zero, BitVec.zero_sub]
  exact BitVec.sub_eq_add_neg _ _ |>.symm

theorem u64_add_neg_mask32 (x y : UInt64) :
    (x + ((0 - y) &&& RB64.mask32)) &&& RB64.mask32 = (x - y) &&& RB64.mask32 := by
  have h32 : RB64.mask32 = FastInterp.mask64 32 := by decide
  rw [h32]
  apply UInt64.toNat.inj
  rw [and_mask64_toNat (by decide), and_mask64_toNat (by decide),
    UInt64.toNat_add, and_mask64_toNat (by decide),
    Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩,
    Nat.add_mod_mod]
  rw [UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_zero]
  have hd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hd]
  have hy := y.toNat_lt_size
  have hx := x.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at hx hy
  rw [show (2 ^ 64 - y.toNat + 0) % 2 ^ 64 = (2 ^ 64 - y.toNat) % 2 ^ 64 by omega]
  rw [← Nat.add_mod_mod, Nat.mod_mod_of_dvd _ hd, Nat.add_mod_mod]
  rw [Nat.add_comm x.toNat (2 ^ 64 - y.toNat)]

/-! ## 2. Frame & `EnvRel` Finalization Helpers -/

private theorem list_set_eq_self {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : l.set i x = l := by
  apply List.ext_getElem?
  intro k
  by_cases hik : i = k
  · subst hik
    have hi : i < l.length :=
      Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at h; cases h)
    rw [List.getElem?_set_self hi, h]
  · rw [List.getElem?_set_ne hik]

theorem envRel_push1 {vs : List ((t : Ty) × Val t)} {f0 f1 : List UInt64}
    (hrel : EnvRel vs f0) (hlen : f1.length = f0.length)
    (hbd : vs.length < f0.length) (h65 : vs.length < 65536)
    (hpres : ∀ k, k < vs.length → f1[k]? = f0[k]?)
    {tr : Ty} (vr : Val tr) (hval : f1[vs.length]? = some (encVal vr)) :
    EnvRel (pushTup (as := [tr]) (vr, ()) vs) f1 := by
  have hrel1 : EnvRel vs f1 := envRel_of_agree hrel (by omega) hpres
  have hc := envRel_cons hrel1 (by omega) h65 tr vr
  have hset : AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal vr) = f1 := by
    dsimp only [AVM.frameSet]
    rw [u16_toNat_ofNat_lt h65]
    exact list_set_eq_self hval
  rwa [hset] at hc

theorem envRel_push2 {vs : List ((t : Ty) × Val t)} {f0 f1 : List UInt64}
    (hrel : EnvRel vs f0) (hlen : f1.length = f0.length)
    (hbd : vs.length + 2 ≤ f0.length) (h65 : vs.length + 1 < 65536)
    (hpres : ∀ k, k < vs.length → f1[k]? = f0[k]?)
    {t0 t1 : Ty} (r0 : Val t0) (r1 : Val t1)
    (hv0 : f1[vs.length]? = some (encVal r0))
    (hv1 : f1[vs.length + 1]? = some (encVal r1)) :
    EnvRel (pushTup (as := [t0, t1]) (r0, r1, ()) vs) f1 := by
  have h1 : EnvRel (⟨t0, r0⟩ :: vs) f1 :=
    envRel_push1 hrel hlen (by omega) (by omega) hpres r0 hv0
  have hc := envRel_cons h1 (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons]; omega) t1 r1
  have hset : AVM.frameSet f1 (UInt16.ofNat (⟨t0, r0⟩ :: vs).length) (encVal r1) = f1 := by
    dsimp only [AVM.frameSet]
    simp only [List.length_cons]
    rw [u16_toNat_ofNat_lt h65]
    exact list_set_eq_self hv1
  rwa [hset] at hc

theorem frameGet_eq_of_getElem? {f : List UInt64} {s : Slot} {v : UInt64}
    (h : f[s.toNat]? = some v) : AVM.frameGet f s = v :=
  frameGet_of_getElem? h

theorem frameSet_getElem?_self {f : List UInt64} {s : Slot} (v : UInt64)
    (hs : s.toNat < f.length) : (AVM.frameSet f s v)[s.toNat]? = some v := by
  dsimp only [AVM.frameSet]
  exact List.getElem?_set_self hs

theorem frameSet_getElem?_ne {f : List UInt64} {s : Slot} {k : Nat} (v : UInt64)
    (hne : s.toNat ≠ k) : (AVM.frameSet f s v)[k]? = f[k]? := by
  dsimp only [AVM.frameSet]
  exact List.getElem?_set_ne hne

theorem frameGet_frameSet_ne {f : List UInt64} {d r : Slot} (v : UInt64)
    (hne : d.toNat ≠ r.toNat) : AVM.frameGet (AVM.frameSet f d v) r = AVM.frameGet f r := by
  simp only [AVM.frameGet, List.getD_eq_getElem?_getD, frameSet_getElem?_ne v hne]

/-! ## 3. `CodeSliceAt` & `RB64.ReachIn` Primitives -/

theorem codeSliceAt_singleton_get {code : Array RB64.Instr} {base : Nat} {ins : RB64.Instr}
    (h : RB64.CodeSliceAt code base [ins]) : code[base]? = some ins :=
  codeSliceAt_head h

theorem codeSliceAt_append_left {code : Array RB64.Instr} {base : Nat}
    {xs ys : List RB64.Instr} (h : RB64.CodeSliceAt code base (xs ++ ys)) :
    RB64.CodeSliceAt code base xs :=
  (codeSliceAt_append.mp h).1

theorem codeSliceAt_append_right {code : Array RB64.Instr} {base : Nat}
    {xs ys : List RB64.Instr} (h : RB64.CodeSliceAt code base (xs ++ ys)) :
    RB64.CodeSliceAt code (base + xs.length) ys :=
  (codeSliceAt_append.mp h).2

theorem argImmCost_le_one {t : Ty} (a : Arg K t) : argImmCost a ≤ 1 := by
  cases a <;> simp [argImmCost]

theorem materializeArg_length (depth scratch : Nat) {t : Ty} (a : Arg K t) :
    (QbeToRB64.materializeArg depth scratch a).1.length = argImmCost a := by
  cases a <;> rfl

theorem materializeArg_nextScratch (depth scratch : Nat) {t : Ty} (a : Arg K t) :
    (QbeToRB64.materializeArg depth scratch a).2.2 = scratch + argImmCost a := by
  cases a <;> rfl

theorem reachIn_materializeArg {R : RB64.Prog} {s : AVM.State} {vs : List ((t : Ty) × Val t)}
    {scratch numSlots : Nat} {t : Ty} {a : Arg K t} {v : Val t}
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.materializeArg vs.length scratch a).1)
    (hrel : EnvRel vs s.frame)
    (ha : evalArg vs a = some v)
    (hsc_ge : vs.length ≤ scratch)
    (hsc_lt : scratch + argImmCost a ≤ numSlots)
    (h65 : numSlots < 65536)
    (hlen : s.frame.length = numSlots) :
    let res := QbeToRB64.materializeArg vs.length scratch a
    ∃ frame',
      RB64.ReachIn R res.1.length s { s with pc := s.pc + res.1.length, frame := frame' } ∧
      frame'.length = numSlots ∧
      EnvRel vs frame' ∧
      (∀ k, k < scratch → frame'[k]? = s.frame[k]?) ∧
      AVM.frameGet frame' res.2.1 = encVal v ∧
      res.2.1.toNat < scratch + argImmCost a ∧
      res.2.2 = scratch + argImmCost a := by
  cases a with
  | var i =>
    dsimp only [QbeToRB64.materializeArg, argImmCost]
    have hhi : i < vs.length := by
      dsimp only [evalArg, lookupV] at ha
      rw [listGet?_eq_getElem?] at ha
      cases hg : vs[i]? with
      | none => rw [hg] at ha; cases ha
      | some _ => exact Nat.lt_of_not_ge (fun hge => by
          rw [List.getElem?_eq_none hge] at hg; cases hg)
    have hslot := slotOf_toNat hhi (by omega)
    exact ⟨s.frame, reachIn_zero R s, hlen, hrel, fun _ _ => rfl,
      envRel_lookupV hrel (by omega) ha, by omega, rfl⟩
  | imm c =>
    dsimp only [QbeToRB64.materializeArg, argImmCost, evalArg] at ha hsc_lt hcode ⊢
    injection ha with ha; subst ha
    have hget := codeSliceAt_singleton_get hcode
    let f' := AVM.frameSet s.frame (UInt16.ofNat scratch) (encVal c)
    have hstep := step_of_codeAt_movi hget
    refine ⟨f', reachIn_step hstep, by rw [frameSet_length, hlen],
      envRel_frameSet_ge hrel (by rw [u16_toNat_ofNat_lt (by omega)]; exact hsc_ge) (encVal c),
      fun k hk => frameSet_getElem?_ne (encVal c) (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
      frameGet_frameSet_self (encVal c) (by rw [u16_toNat_ofNat_lt (by omega), hlen]; omega),
      by rw [u16_toNat_ofNat_lt (by omega)]; omega, rfl⟩

theorem reachIn_mat2 {R : RB64.Prog} {s : AVM.State} {vs : List ((t : Ty) × Val t)}
    {base numSlots : Nat} {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2) (va : Val t1) (vb : Val t2)
    (hcode : RB64.CodeSliceAt R.code s.pc
      ((QbeToRB64.materializeArg vs.length base a).1 ++
       (QbeToRB64.materializeArg vs.length (QbeToRB64.materializeArg vs.length base a).2.2 b).1))
    (hrel : EnvRel vs s.frame)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb)
    (hge : vs.length ≤ base)
    (hlt : base + argImmCost a + argImmCost b ≤ numSlots)
    (h65 : numSlots < 65536) (hlen : s.frame.length = numSlots) :
    let m1 := QbeToRB64.materializeArg vs.length base a
    let m2 := QbeToRB64.materializeArg vs.length m1.2.2 b
    ∃ frame',
      RB64.ReachIn R (m1.1.length + m2.1.length) s
        { s with pc := s.pc + (m1.1.length + m2.1.length), frame := frame' } ∧
      frame'.length = numSlots ∧
      EnvRel vs frame' ∧
      (∀ k, k < base → frame'[k]? = s.frame[k]?) ∧
      AVM.frameGet frame' m1.2.1 = encVal va ∧
      AVM.frameGet frame' m2.2.1 = encVal vb ∧
      m1.2.1.toNat < m1.2.2 ∧
      m2.2.1.toNat < m2.2.2 ∧
      m2.2.2 = base + argImmCost a + argImmCost b := by
  dsimp only
  have hc1 := codeSliceAt_append_left hcode
  have hc2 := codeSliceAt_append_right hcode
  rcases reachIn_materializeArg hc1 hrel ha hge (by omega) h65 hlen with
    ⟨f1, hr1, hlen1, hrel1, hpres1, hget1, hlt1, hsc1⟩
  let s1 : AVM.State :=
    { s with pc := s.pc + (QbeToRB64.materializeArg vs.length base a).1.length, frame := f1 }
  rcases reachIn_materializeArg (s := s1) hc2 hrel1 hb (by omega) (by omega) h65 hlen1 with
    ⟨f2, hr2, hlen2, hrel2, hpres2, hget2, hlt2, hsc2⟩
  have hr12 : RB64.ReachIn R
      ((QbeToRB64.materializeArg vs.length base a).1.length +
        (QbeToRB64.materializeArg vs.length
          (QbeToRB64.materializeArg vs.length base a).2.2 b).1.length)
      s { s with
        pc := s.pc + ((QbeToRB64.materializeArg vs.length base a).1.length +
          (QbeToRB64.materializeArg vs.length
            (QbeToRB64.materializeArg vs.length base a).2.2 b).1.length)
        frame := f2 } := by
    have h := reachIn_trans hr1 hr2
    simpa only [s1, Nat.add_assoc] using h
  refine ⟨f2, hr12, hlen2, hrel2,
    fun k hk => (hpres2 k (by omega)).trans (hpres1 k hk), ?_, hget2,
    by rw [hsc1]; exact hlt1, by rw [hsc2]; exact hlt2, by rw [hsc2, hsc1]⟩
  have hlt1' : (QbeToRB64.materializeArg vs.length base a).2.1.toNat <
      (QbeToRB64.materializeArg vs.length base a).2.2 := by rw [hsc1]; exact hlt1
  simp only [AVM.frameGet, List.getD_eq_getElem?_getD, hpres2 _ hlt1']
  simpa only [AVM.frameGet, List.getD_eq_getElem?_getD] using hget1

theorem reachIn_mat3 {R : RB64.Prog} {s : AVM.State} {vs : List ((t : Ty) × Val t)}
    {base numSlots : Nat} {t0 t1 t2 : Ty}
    (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (v0 : Val t0) (v1 : Val t1) (v2 : Val t2)
    (hcode : RB64.CodeSliceAt R.code s.pc
      ((QbeToRB64.materializeArg vs.length base a0).1 ++
       (QbeToRB64.materializeArg vs.length (QbeToRB64.materializeArg vs.length base a0).2.2 a1).1 ++
       (QbeToRB64.materializeArg vs.length
         (QbeToRB64.materializeArg vs.length
           (QbeToRB64.materializeArg vs.length base a0).2.2 a1).2.2 a2).1))
    (hrel : EnvRel vs s.frame)
    (h0 : evalArg vs a0 = some v0) (h1 : evalArg vs a1 = some v1) (h2 : evalArg vs a2 = some v2)
    (hge : vs.length ≤ base)
    (hlt : base + argImmCost a0 + argImmCost a1 + argImmCost a2 ≤ numSlots)
    (h65 : numSlots < 65536) (hlen : s.frame.length = numSlots) :
    let m0 := QbeToRB64.materializeArg vs.length base a0
    let m1 := QbeToRB64.materializeArg vs.length m0.2.2 a1
    let m2 := QbeToRB64.materializeArg vs.length m1.2.2 a2
    ∃ frame',
      RB64.ReachIn R (m0.1.length + m1.1.length + m2.1.length) s
        { s with pc := s.pc + (m0.1.length + m1.1.length + m2.1.length), frame := frame' } ∧
      frame'.length = numSlots ∧
      EnvRel vs frame' ∧
      (∀ k, k < base → frame'[k]? = s.frame[k]?) ∧
      AVM.frameGet frame' m0.2.1 = encVal v0 ∧
      AVM.frameGet frame' m1.2.1 = encVal v1 ∧
      AVM.frameGet frame' m2.2.1 = encVal v2 ∧
      m0.2.1.toNat < m2.2.2 ∧
      m1.2.1.toNat < m2.2.2 ∧
      m2.2.1.toNat < m2.2.2 ∧
      m2.2.2 = base + argImmCost a0 + argImmCost a1 + argImmCost a2 := by
  dsimp only
  have hc12 := codeSliceAt_append_left hcode
  have hc3 := codeSliceAt_append_right hcode
  rw [List.length_append] at hc3
  rcases reachIn_mat2 a0 a1 v0 v1 hc12 hrel h0 h1 hge (by omega) h65 hlen with
    ⟨f2, hr2, hlen2, hrel2, hpres2, hget0, hget1, hlt0, hlt1, hsc2⟩
  let m0 := QbeToRB64.materializeArg vs.length base a0
  let m1 := QbeToRB64.materializeArg vs.length m0.2.2 a1
  let s2 : AVM.State := { s with pc := s.pc + (m0.1.length + m1.1.length), frame := f2 }
  rcases reachIn_materializeArg (s := s2) hc3 hrel2 h2 (by omega) (by omega) h65 hlen2 with
    ⟨f3, hr3, hlen3, hrel3, hpres3, hget2, hlt2, hsc3⟩
  have hr123 : RB64.ReachIn R (m0.1.length + m1.1.length +
        (QbeToRB64.materializeArg vs.length m1.2.2 a2).1.length) s
      { s with
        pc := s.pc + (m0.1.length + m1.1.length +
          (QbeToRB64.materializeArg vs.length m1.2.2 a2).1.length)
        frame := f3 } := by
    have h := reachIn_trans hr2 hr3
    simpa only [s2, Nat.add_assoc] using h
  have hle02 : m0.2.2 ≤ m1.2.2 := by
    have : m1.2.2 = m0.2.2 + argImmCost a1 := materializeArg_nextScratch vs.length m0.2.2 a1
    omega
  have hlt0_1 : m0.2.1.toNat < m1.2.2 := Nat.lt_of_lt_of_le hlt0 hle02
  have hle13 : m1.2.2 ≤ (QbeToRB64.materializeArg vs.length m1.2.2 a2).2.2 := by
    rw [hsc3]; exact Nat.le_add_right _ _
  refine ⟨f3, hr123, hlen3, hrel3,
    fun k hk => (hpres3 k (by omega)).trans (hpres2 k hk), ?_, ?_, hget2,
    Nat.lt_of_lt_of_le hlt0_1 hle13, Nat.lt_of_lt_of_le hlt1 hle13,
    by rw [hsc3]; exact hlt2, by rw [hsc3, hsc2]⟩
  · have hlt0' : (QbeToRB64.materializeArg vs.length base a0).2.1.toNat < m1.2.2 := hlt0_1
    simp only [AVM.frameGet, List.getD_eq_getElem?_getD, hpres3 _ hlt0']
    simpa only [AVM.frameGet, List.getD_eq_getElem?_getD] using hget0
  · simp only [AVM.frameGet, List.getD_eq_getElem?_getD, hpres3 _ hlt1]
    simpa only [AVM.frameGet, List.getD_eq_getElem?_getD] using hget1

/-! ## 4. Emission Combinators (`MoveArg`, `Movi`, `Unary`, `MaskTo`, `Bin*`, `Tern*`, `Sext`) -/

theorem reachIn_emitMoveArg {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t tr : Ty} (a : Arg K t) (va : Val t) (vr : Val tr)
    (hval : encVal vr = encVal va)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitMoveArg vs.length a))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitMoveArg vs.length a).length s
        { s with pc := s.pc + (QbeToRB64.emitMoveArg vs.length a).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only [QbeToRB64.emitMoveArg] at hcode ⊢
  have hget := codeSliceAt_singleton_get hcode
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  cases a with
  | var i =>
    dsimp only [jumpSrcOfArg, emitSrcMove] at hget ⊢
    have hl := envRel_lookupV hrel (by omega) ha
    have hstep := step_of_codeAt_mov hget
    rw [hl, ← hval] at hstep
    refine ⟨AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr), reachIn_step hstep,
      by rw [frameSet_length, hlen], hreq,
      envRel_cons hrel (by omega) (by omega) tr vr,
      fun k hk => frameSet_getElem?_ne (encVal vr) (by omega)⟩
  | imm c =>
    dsimp only [jumpSrcOfArg, emitSrcMove] at hget ⊢
    dsimp only [evalArg] at ha; injection ha with ha; subst ha
    have hstep := step_of_codeAt_movi hget
    rw [← hval] at hstep
    refine ⟨AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr), reachIn_step hstep,
      by rw [frameSet_length, hlen], hreq,
      envRel_cons hrel (by omega) (by omega) tr vr,
      fun k hk => frameSet_getElem?_ne (encVal vr) (by omega)⟩

theorem reachIn_emitMovi {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {tr : Ty} (vr : Val tr) (imm : UInt64) (hval : imm = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc [.movi (UInt16.ofNat vs.length) imm])
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    ∃ frame',
      RB64.ReachIn R ([.movi (UInt16.ofNat vs.length) imm] : List RB64.Instr).length s
        { s with
          pc := s.pc + ([.movi (UInt16.ofNat vs.length) imm] : List RB64.Instr).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hget := codeSliceAt_singleton_get hcode
  have hstep := step_of_codeAt_movi hget
  rw [hval] at hstep
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  refine ⟨AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr), reachIn_step hstep,
    by rw [frameSet_length, hlen], hreq,
    envRel_cons hrel (by omega) (by omega) tr vr,
    fun k hk => frameSet_getElem?_ne (encVal vr) (by omega)⟩

theorem reachIn_emitMovi2 {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t0 t1 : Ty} (r0 : Val t0) (r1 : Val t1) (i0 i1 : UInt64)
    (hv0 : i0 = encVal r0) (hv1 : i1 = encVal r1)
    (hcode : RB64.CodeSliceAt R.code s.pc
      [.movi (UInt16.ofNat vs.length) i0, .movi (UInt16.ofNat (vs.length + 1)) i1])
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    ∃ frame',
      RB64.ReachIn R 2 s { s with pc := s.pc + 2, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 2 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [t0, t1]) (r0, r1, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
  have hg1 := codeSliceAt_singleton_get hrest
  have hs0 := step_of_codeAt_movi hg0
  rw [hv0] at hs0
  let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal r0)
  let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
  have hs1 := step_of_codeAt_movi (s := s1) hg1
  rw [hv1] at hs1
  let f2 := AVM.frameSet f1 (UInt16.ofNat (vs.length + 1)) (encVal r1)
  have hr : RB64.ReachIn R 2 s { s with pc := s.pc + 2, frame := f2 } := by
    have h := reachIn_trans (reachIn_step hs0) (reachIn_step hs1)
    simpa only [s1, Nat.add_assoc] using h
  have hd0 : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  have hd1 : (UInt16.ofNat (vs.length + 1)).toNat = vs.length + 1 := u16_toNat_ofNat_lt (by omega)
  refine ⟨f2, hr, by rw [frameSet_length, frameSet_length, hlen], hreq,
    envRel_push2 hrel (by rw [frameSet_length, frameSet_length]) (by omega) (by omega)
      (fun k hk => by rw [frameSet_getElem?_ne _ (by omega), frameSet_getElem?_ne _ (by omega)])
      r0 r1
      (by rw [frameSet_getElem?_ne _ (by omega), ← hd0]; exact frameSet_getElem?_self _ (by omega))
      (by rw [← hd1]; exact frameSet_getElem?_self _ (by rw [frameSet_length, hlen]; omega)),
    fun k hk => by rw [frameSet_getElem?_ne _ (by omega), frameSet_getElem?_ne _ (by omega)]⟩

theorem reachIn_emitUnary_val {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a : Arg K t) (va : Val t)
    (mk : Slot → Slot → RB64.Instr) (fn : UInt64 → UInt64)
    (hstep : ∀ (st : AVM.State) (d sa : Slot),
      R.code[st.pc]? = some (mk d sa) →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d (fn (AVM.frameGet st.frame sa)) })
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitUnary vs.length a mk))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitUnary vs.length a mk).length s
        { s with pc := s.pc + (QbeToRB64.emitUnary vs.length a mk).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (fn (encVal va)) := by
  dsimp only [QbeToRB64.emitUnary] at hcode ⊢
  have hc1 := codeSliceAt_append_left hcode
  have hc2 := codeSliceAt_append_right hcode
  have hcost : argImmCost a ≤ 1 := argImmCost_le_one a
  rcases reachIn_materializeArg hc1 hrel ha (Nat.le_refl _) (by omega) h65 hlen with
    ⟨f1, hr1, hlen1, _, hpres1, hget1, _, _⟩
  let m1 := QbeToRB64.materializeArg vs.length vs.length a
  let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
  have hg2 := codeSliceAt_singleton_get hc2
  have hs2 := hstep s1 (UInt16.ofNat vs.length) m1.2.1 hg2
  rw [show s1.frame = f1 from rfl, hget1] at hs2
  let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (fn (encVal va))
  have hr : RB64.ReachIn R (m1.1.length + 1) s
      { s with pc := s.pc + (m1.1.length + 1), frame := f2 } := by
    have h := reachIn_trans hr1 (reachIn_step hs2)
    simpa only [s1, Nat.add_assoc] using h
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  rw [List.length_append, List.length_singleton]
  refine ⟨f2, hr, by rw [frameSet_length, hlen1],
    fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk),
    by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩

theorem reachIn_emitUnary {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t tr : Ty} (a : Arg K t) (va : Val t) (vr : Val tr)
    (mk : Slot → Slot → RB64.Instr) (fn : UInt64 → UInt64)
    (hstep : ∀ (st : AVM.State) (d sa : Slot),
      R.code[st.pc]? = some (mk d sa) →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d (fn (AVM.frameGet st.frame sa)) })
    (hf : fn (encVal va) = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitUnary vs.length a mk))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitUnary vs.length a mk).length s
        { s with pc := s.pc + (QbeToRB64.emitUnary vs.length a mk).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases reachIn_emitUnary_val h65 s vs a va mk fn hstep hcode hrel hreq hlen ha with
    ⟨f, hr, hflen, hpres, hval⟩
  rw [hf] at hval
  exact ⟨f, hr, hflen, hreq, envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hval,
    hpres⟩

theorem reachIn_append_unary_d {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {xs : List RB64.Instr} {ins : RB64.Instr} {v0 : UInt64} {f1 : List UInt64}
    (fn : UInt64 → UInt64)
    (hr1 : RB64.ReachIn R xs.length s { s with pc := s.pc + xs.length, frame := f1 })
    (hflen1 : f1.length = info.numSlots.toNat)
    (hpres1 : ∀ k, k < vs.length → f1[k]? = s.frame[k]?)
    (hv0 : f1[vs.length]? = some v0)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hc2 : RB64.CodeSliceAt R.code (s.pc + xs.length) [ins])
    (hstep : ∀ (st : AVM.State),
      R.code[st.pc]? = some ins →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame (UInt16.ofNat vs.length)
            (fn (AVM.frameGet st.frame (UInt16.ofNat vs.length))) }) :
    ∃ frame',
      RB64.ReachIn R (xs ++ [ins]).length s
        { s with pc := s.pc + (xs ++ [ins]).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (fn v0) := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  let s1 : AVM.State := { s with pc := s.pc + xs.length, frame := f1 }
  have hs2 := hstep s1 (codeSliceAt_singleton_get hc2)
  have hfg : AVM.frameGet f1 (UInt16.ofNat vs.length) = v0 :=
    frameGet_of_getElem? (by rw [hdu]; exact hv0)
  rw [show s1.frame = f1 from rfl, hfg] at hs2
  let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (fn v0)
  rw [List.length_append, List.length_singleton]
  refine ⟨f2, by simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hs2),
    by rw [frameSet_length, hflen1],
    fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk),
    by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩

theorem step_of_codeAt_mkAddI64 {P : Prog} {s : AVM.State} {d a : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (QbeToRB64.mkAddI64 d a imm)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a + imm) } := by
  dsimp only [QbeToRB64.mkAddI64] at h
  split at h
  · exact step_of_codeAt_addi h
  · split at h
    · have hs := step_of_codeAt_subi h
      have heq : AVM.frameGet s.frame a - (0 - imm) = AVM.frameGet s.frame a + imm := by
        apply UInt64.eq_of_toBitVec_eq; simp
      rwa [heq] at hs
    · exact step_of_codeAt_addi h

theorem step_of_codeAt_mkXorI {P : Prog} {s : AVM.State} {d a : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (QbeToRB64.mkXorI d a imm)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a ^^^ imm) } := by
  dsimp only [QbeToRB64.mkXorI] at h
  split at h
  · next heq =>
    have hm : imm = mask64 := beq_iff_eq.mp heq
    subst hm
    have hs := step_of_codeAt_not h
    have hx : ~~~AVM.frameGet s.frame a = AVM.frameGet s.frame a ^^^ mask64 := by
      apply UInt64.eq_of_toBitVec_eq
      rw [UInt64.toBitVec_not, UInt64.toBitVec_xor,
        show mask64.toBitVec = BitVec.allOnes 64 from rfl]
      exact BitVec.xor_allOnes.symm
    rwa [hx] at hs
  · exact step_of_codeAt_xori h

theorem reachIn_emitMaskTo {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {xs : List RB64.Instr} {n : Nat} (hn : n ≤ 64) {v0 : UInt64} {f1 : List UInt64}
    (hr1 : RB64.ReachIn R xs.length s { s with pc := s.pc + xs.length, frame := f1 })
    (hflen1 : f1.length = info.numSlots.toNat)
    (hpres1 : ∀ k, k < vs.length → f1[k]? = s.frame[k]?)
    (hv0 : f1[vs.length]? = some v0)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hc2 : RB64.CodeSliceAt R.code (s.pc + xs.length)
      (QbeToRB64.emitMaskTo (UInt16.ofNat vs.length) n)) :
    ∃ frame',
      RB64.ReachIn R (xs ++ QbeToRB64.emitMaskTo (UInt16.ofNat vs.length) n).length s
        { s with
          pc := s.pc + (xs ++ QbeToRB64.emitMaskTo (UInt16.ofNat vs.length) n).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (v0 &&& widthMask n) := by
  dsimp only [QbeToRB64.emitMaskTo] at hc2 ⊢
  by_cases h64 : n = 64
  · subst h64
    simp only [beq_self_eq_true, ↓reduceIte, List.append_nil]
    rw [widthMask_64, u64_and_mask64]
    exact ⟨f1, hr1, hflen1, hpres1, hv0⟩
  · have h64f : (n == 64) = false := beq_false_of_ne h64
    simp only [h64f, Bool.false_eq_true, ↓reduceIte] at hc2 ⊢
    by_cases h32 : n = 32
    · subst h32
      simp only [beq_self_eq_true, ↓reduceIte] at hc2 ⊢
      rw [widthMask_32]
      exact reachIn_append_unary_d h65 s vs zext32 hr1 hflen1 hpres1 hv0 hreq hc2
        (fun _ hg => step_of_codeAt_zextw hg)
    · have h32f : (n == 32) = false := beq_false_of_ne h32
      simp only [h32f, Bool.false_eq_true, ↓reduceIte] at hc2 ⊢
      exact reachIn_append_unary_d h65 s vs (· &&& widthMask n) hr1 hflen1 hpres1 hv0
        hreq hc2 (fun _ hg => step_of_codeAt_andi hg)

theorem reachIn_emitBinComm_val {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (va vb : Val t)
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt64 → RB64.Instr)
    (fn : UInt64 → UInt64 → UInt64)
    (hstepRR : ∀ (st : AVM.State) (d sa sb : Slot),
      R.code[st.pc]? = some (mkRR d sa sb) →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d
            (fn (AVM.frameGet st.frame sa) (AVM.frameGet st.frame sb)) })
    (hstepRI : ∀ (st : AVM.State) (d sa : Slot) (imm : UInt64),
      R.code[st.pc]? = some (mkRI d sa imm) →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d (fn (AVM.frameGet st.frame sa) imm) })
    (hcomm : fn (encVal vb) (encVal va) = fn (encVal va) (encVal vb))
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitBinComm vs.length a b mkRR mkRI))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitBinComm vs.length a b mkRR mkRI).length s
        { s with
          pc := s.pc + (QbeToRB64.emitBinComm vs.length a b mkRR mkRI).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (fn (encVal va) (encVal vb)) := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  cases a with
  | var i =>
    have hla := envRel_lookupV hrel (by omega) ha
    cases b with
    | var j =>
      have hlb := envRel_lookupV hrel (by omega) hb
      dsimp only [QbeToRB64.emitBinComm] at hcode ⊢
      have hs := hstepRR s _ _ _ (codeSliceAt_singleton_get hcode)
      rw [hla, hlb] at hs
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (fn (encVal va) (encVal vb))
      refine ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩
    | imm c =>
      dsimp only [evalArg] at hb; injection hb with hb; subst hb
      dsimp only [QbeToRB64.emitBinComm] at hcode ⊢
      have hs := hstepRI s _ _ _ (codeSliceAt_singleton_get hcode)
      rw [hla] at hs
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (fn (encVal va) (encVal c))
      refine ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩
  | imm c1 =>
    dsimp only [evalArg] at ha; injection ha with ha; subst ha
    cases b with
    | var j =>
      have hlb := envRel_lookupV hrel (by omega) hb
      dsimp only [QbeToRB64.emitBinComm] at hcode ⊢
      have hs := hstepRI s _ _ _ (codeSliceAt_singleton_get hcode)
      rw [hlb, hcomm] at hs
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (fn (encVal c1) (encVal vb))
      refine ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩
    | imm c2 =>
      dsimp only [evalArg] at hb; injection hb with hb; subst hb
      dsimp only [QbeToRB64.emitBinComm] at hcode ⊢
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_movi hg0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hs1 := hstepRI s1 _ _ _ (codeSliceAt_singleton_get hrest)
      have hfg : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
        frameGet_frameSet_self _ (by omega)
      rw [show s1.frame = f1 from rfl, hfg] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (fn (encVal c1) (encVal c2))
      refine ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
        by rw [← hdu]; exact frameSet_getElem?_self _ (by rw [frameSet_length, hlen]; omega)⟩

theorem reachIn_emitBinComm {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t tr : Ty} (a b : Arg K t) (va vb : Val t) (vr : Val tr)
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt64 → RB64.Instr)
    (fn : UInt64 → UInt64 → UInt64)
    (hstepRR : ∀ (st : AVM.State) (d sa sb : Slot),
      R.code[st.pc]? = some (mkRR d sa sb) →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d
            (fn (AVM.frameGet st.frame sa) (AVM.frameGet st.frame sb)) })
    (hstepRI : ∀ (st : AVM.State) (d sa : Slot) (imm : UInt64),
      R.code[st.pc]? = some (mkRI d sa imm) →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d (fn (AVM.frameGet st.frame sa) imm) })
    (hf1 : fn (encVal va) (encVal vb) = encVal vr)
    (hf2 : fn (encVal vb) (encVal va) = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitBinComm vs.length a b mkRR mkRI))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitBinComm vs.length a b mkRR mkRI).length s
        { s with
          pc := s.pc + (QbeToRB64.emitBinComm vs.length a b mkRR mkRI).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases reachIn_emitBinComm_val h65 s vs a b va vb mkRR mkRI fn hstepRR hstepRI
      (hf2.trans hf1.symm) hcode hrel hreq hlen ha hb with
    ⟨f, hr, hflen, hpres, hval⟩
  rw [hf1] at hval
  exact ⟨f, hr, hflen, hreq, envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hval,
    hpres⟩

theorem reachIn_emitSubW_val {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (va vb : Val t) (is32 : Bool)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitSubW vs.length a b is32))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    let res := if is32 then (encVal va - encVal vb) &&& RB64.mask32 else encVal va - encVal vb
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitSubW vs.length a b is32).length s
        { s with
          pc := s.pc + (QbeToRB64.emitSubW vs.length a b is32).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some res := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  cases is32
  · cases a with
    | var i =>
      have hla := envRel_lookupV hrel (by omega) ha
      cases b with
      | var j =>
        have hlb := envRel_lookupV hrel (by omega) hb
        dsimp only [QbeToRB64.emitSubW] at hcode ⊢
        have hs := step_of_codeAt_sub (codeSliceAt_singleton_get hcode)
        rw [hla, hlb] at hs
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal va - encVal vb)
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩
      | imm c =>
        dsimp only [evalArg] at hb; injection hb with hb; subst hb
        dsimp only [QbeToRB64.emitSubW] at hcode ⊢
        have hs := step_of_codeAt_mkAddI64 (codeSliceAt_singleton_get hcode)
        rw [hla, u64_add_neg_eq_sub] at hs
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal va - encVal c)
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩
    | imm c1 =>
      dsimp only [evalArg] at ha; injection ha with ha; subst ha
      cases b with
      | imm c2 =>
        dsimp only [evalArg] at hb; injection hb with hb; subst hb
        dsimp only [QbeToRB64.emitSubW] at hcode ⊢
        rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
        have hs0 := step_of_codeAt_movi hg0
        let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
        let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
        have hfg : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
          frameGet_frameSet_self _ (by omega)
        have hs1 := step_of_codeAt_mkAddI64 (s := s1) (codeSliceAt_singleton_get hrest)
        rw [show s1.frame = f1 from rfl, hfg, u64_add_neg_eq_sub] at hs1
        let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal c1 - encVal c2)
        have hr := reachIn_trans (reachIn_step hs0) (reachIn_step hs1)
        exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using hr,
          by rw [frameSet_length, frameSet_length, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
          by rw [← hdu]; exact frameSet_getElem?_self _ (by rw [frameSet_length, hlen]; omega)⟩
      | var j =>
        have hlb := envRel_lookupV hrel (by omega) hb
        dsimp only [QbeToRB64.emitSubW] at hcode ⊢
        by_cases hz : encVal c1 = 0
        · have hzb : (encVal c1 == 0) = true := beq_iff_eq.mpr hz
          simp only [Bool.not_false, hzb, Bool.and_self, ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_neg (codeSliceAt_singleton_get hcode)
          rw [hlb, ← hz] at hs
          let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1 - encVal vb)
          exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
            fun k hk => frameSet_getElem?_ne _ (by omega),
            by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩
        · have hzb : (encVal c1 == 0) = false := beq_false_of_ne hz
          simp only [Bool.not_false, hzb, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            at hcode ⊢
          rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
          have hs0 := step_of_codeAt_movi hg0
          let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
          let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
          have hs1 := step_of_codeAt_sub (s := s1) (codeSliceAt_singleton_get hrest)
          have hfg : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
            frameGet_frameSet_self _ (by omega)
          have hjb : AVM.frameGet f1 (slotOf vs.length j) = encVal vb := by
            have hjlt := (envRel_evalArg hrel (by omega) hb).2
            rw [frameGet_frameSet_ne _ (by omega), hlb]
          rw [show s1.frame = f1 from rfl, hfg, hjb] at hs1
          let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal c1 - encVal vb)
          have hr := reachIn_trans (reachIn_step hs0) (reachIn_step hs1)
          exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using hr,
            by rw [frameSet_length, frameSet_length, hlen],
            fun k hk => (frameSet_getElem?_ne _ (by omega)).trans
              (frameSet_getElem?_ne _ (by omega)),
            by rw [← hdu]; exact frameSet_getElem?_self _ (by rw [frameSet_length, hlen]; omega)⟩
  · cases a with
    | var i =>
      have hla := envRel_lookupV hrel (by omega) ha
      cases b with
      | var j =>
        have hlb := envRel_lookupV hrel (by omega) hb
        dsimp only [QbeToRB64.emitSubW] at hcode ⊢
        have hs := step_of_codeAt_subzw (codeSliceAt_singleton_get hcode)
        rw [hla, hlb] at hs
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length)
          ((encVal va - encVal vb) &&& RB64.mask32)
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩
      | imm c =>
        dsimp only [evalArg] at hb; injection hb with hb; subst hb
        dsimp only [QbeToRB64.emitSubW] at hcode ⊢
        have hs := step_of_codeAt_addizw (codeSliceAt_singleton_get hcode)
        rw [hla, u64_add_neg_mask32] at hs
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length)
          ((encVal va - encVal c) &&& RB64.mask32)
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩
    | imm c1 =>
      dsimp only [evalArg] at ha; injection ha with ha; subst ha
      cases b with
      | imm c2 =>
        dsimp only [evalArg] at hb; injection hb with hb; subst hb
        dsimp only [QbeToRB64.emitSubW] at hcode ⊢
        rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
        have hs0 := step_of_codeAt_movi hg0
        let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
        let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
        have hfg : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
          frameGet_frameSet_self _ (by omega)
        have hs1 := step_of_codeAt_addizw (s := s1) (codeSliceAt_singleton_get hrest)
        rw [show s1.frame = f1 from rfl, hfg, u64_add_neg_mask32] at hs1
        let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length)
          ((encVal c1 - encVal c2) &&& RB64.mask32)
        have hr := reachIn_trans (reachIn_step hs0) (reachIn_step hs1)
        exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using hr,
          by rw [frameSet_length, frameSet_length, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
          by rw [← hdu]; exact frameSet_getElem?_self _ (by rw [frameSet_length, hlen]; omega)⟩
      | var j =>
        have hlb := envRel_lookupV hrel (by omega) hb
        dsimp only [QbeToRB64.emitSubW] at hcode ⊢
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
        have hs0 := step_of_codeAt_movi hg0
        let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
        let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
        have hs1 := step_of_codeAt_subzw (s := s1) (codeSliceAt_singleton_get hrest)
        have hfg : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
          frameGet_frameSet_self _ (by omega)
        have hjb : AVM.frameGet f1 (slotOf vs.length j) = encVal vb := by
          have hjlt := (envRel_evalArg hrel (by omega) hb).2
          rw [frameGet_frameSet_ne _ (by omega), hlb]
        rw [show s1.frame = f1 from rfl, hfg, hjb] at hs1
        let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length)
          ((encVal c1 - encVal vb) &&& RB64.mask32)
        have hr := reachIn_trans (reachIn_step hs0) (reachIn_step hs1)
        exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using hr,
          by rw [frameSet_length, frameSet_length, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans
            (frameSet_getElem?_ne _ (by omega)),
          by rw [← hdu]; exact frameSet_getElem?_self _ (by rw [frameSet_length, hlen]; omega)⟩

theorem reachIn_emitShiftFixed {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (va vb vr : Val (.bits n))
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt8 → RB64.Instr)
    (fnRR : UInt64 → UInt64 → UInt64) (fnRI : UInt8 → UInt64 → UInt64)
    (hstepRR : ∀ (st : AVM.State) (d sa sb : Slot),
      R.code[st.pc]? = some (mkRR d sa sb) →
      AVM.frameGet st.frame sa = encVal va →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d (fnRR (encVal va) (AVM.frameGet st.frame sb)) })
    (hstepRI : ∀ (st : AVM.State) (d sa : Slot) (amt : UInt8),
      R.code[st.pc]? = some (mkRI d sa amt) →
      AVM.frameGet st.frame sa = encVal va →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d (fnRI amt (encVal va)) })
    (hfRR : fnRR (encVal va) (encVal vb) = encVal vr)
    (hfRI : fnRI (UInt8.ofNat (vb.toNat % n)) (encVal va) = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitShiftFixed vs.length n a b mkRR mkRI))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitShiftFixed vs.length n a b mkRR mkRI).length s
        { s with
          pc := s.pc + (QbeToRB64.emitShiftFixed vs.length n a b mkRR mkRI).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  cases a with
  | var i =>
    have hla := envRel_lookupV hrel (by omega) ha
    cases b with
    | var j =>
      have hlb := envRel_lookupV hrel (by omega) hb
      dsimp only [QbeToRB64.emitShiftFixed] at hcode ⊢
      have hs := hstepRR s _ _ _ (codeSliceAt_singleton_get hcode) hla
      rw [hlb, hfRR] at hs
      exact ⟨_, reachIn_step hs, by rw [frameSet_length, hlen], hreq,
        envRel_cons hrel (by omega) (by omega) (.bits n) vr,
        fun k hk => frameSet_getElem?_ne _ (by omega)⟩
    | imm c =>
      dsimp only [evalArg] at hb; injection hb with hb; subst hb
      dsimp only [QbeToRB64.emitShiftFixed] at hcode ⊢
      have hs := hstepRI s _ _ _ (codeSliceAt_singleton_get hcode) hla
      rw [hfRI] at hs
      exact ⟨_, reachIn_step hs, by rw [frameSet_length, hlen], hreq,
        envRel_cons hrel (by omega) (by omega) (.bits n) vr,
        fun k hk => frameSet_getElem?_ne _ (by omega)⟩
  | imm c1 =>
    dsimp only [evalArg] at ha; injection ha with ha; subst ha
    cases b with
    | imm c2 =>
      dsimp only [evalArg] at hb; injection hb with hb; subst hb
      dsimp only [QbeToRB64.emitShiftFixed] at hcode ⊢
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_movi hg0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hfg : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
        frameGet_frameSet_self _ (by omega)
      have hs1 := hstepRI s1 _ _ _ (codeSliceAt_singleton_get hrest) hfg
      rw [hfRI] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal vr)
      refine ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen], hreq,
        envRel_push1 hrel (by rw [frameSet_length, frameSet_length]) (by omega) (by omega)
          (fun k hk => (frameSet_getElem?_ne _ (by omega)).trans
            (frameSet_getElem?_ne _ (by omega)))
          vr (by
            simpa only [hdu] using frameSet_getElem?_self (f := f1) (s := UInt16.ofNat vs.length)
              (encVal vr) (by rw [frameSet_length, hlen]; omega)),
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega))⟩
    | var j =>
      have hlb := envRel_lookupV hrel (by omega) hb
      dsimp only [QbeToRB64.emitShiftFixed] at hcode ⊢
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_movi hg0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hfg : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
        frameGet_frameSet_self _ (by omega)
      have hjb : AVM.frameGet f1 (slotOf vs.length j) = encVal vb := by
        have hjlt := (envRel_evalArg hrel (by omega) hb).2
        rw [frameGet_frameSet_ne _ (by omega), hlb]
      have hs1 := hstepRR s1 _ _ _ (codeSliceAt_singleton_get hrest) hfg
      rw [show s1.frame = f1 from rfl, hjb, hfRR] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal vr)
      refine ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen], hreq,
        envRel_push1 hrel (by rw [frameSet_length, frameSet_length]) (by omega) (by omega)
          (fun k hk => (frameSet_getElem?_ne _ (by omega)).trans
            (frameSet_getElem?_ne _ (by omega)))
          vr (by
            simpa only [hdu] using frameSet_getElem?_self (f := f1) (s := UInt16.ofNat vs.length)
              (encVal vr) (by rw [frameSet_length, hlen]; omega)),
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega))⟩

theorem reachIn_emitBinNoImm_val {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2) (va : Val t1) (vb : Val t2)
    (mkRR : Slot → Slot → Slot → RB64.Instr) (res : UInt64)
    (hstep : ∀ (st : AVM.State) (d sa sb : Slot),
      R.code[st.pc]? = some (mkRR d sa sb) →
      AVM.frameGet st.frame sa = encVal va →
      AVM.frameGet st.frame sb = encVal vb →
      RB64.step R st = .next
        { st with pc := st.pc + 1, frame := AVM.frameSet st.frame d res })
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitBinNoImm vs.length a b mkRR))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitBinNoImm vs.length a b mkRR).length s
        { s with
          pc := s.pc + (QbeToRB64.emitBinNoImm vs.length a b mkRR).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some res := by
  dsimp only [QbeToRB64.emitBinNoImm] at hcode ⊢
  have hcode' : RB64.CodeSliceAt R.code s.pc
      (((QbeToRB64.materializeArg vs.length vs.length a).1 ++
        (QbeToRB64.materializeArg vs.length
          (QbeToRB64.materializeArg vs.length vs.length a).2.2 b).1) ++
       [mkRR (UInt16.ofNat vs.length)
         (QbeToRB64.materializeArg vs.length vs.length a).2.1
         (QbeToRB64.materializeArg vs.length
           (QbeToRB64.materializeArg vs.length vs.length a).2.2 b).2.1]) := by
    simpa only [List.append_assoc] using hcode
  have hc12 := codeSliceAt_append_left hcode'
  have hc3 := codeSliceAt_append_right hcode'
  rw [List.length_append] at hc3
  have hca : argImmCost a ≤ 1 := argImmCost_le_one a
  have hcb : argImmCost b ≤ 1 := argImmCost_le_one b
  rcases reachIn_mat2 a b va vb hc12 hrel ha hb (Nat.le_refl _) (by omega) h65 hlen with
    ⟨f2, hr2, hlen2, _, hpres2, hga, hgb, _, _, _⟩
  let m1 := QbeToRB64.materializeArg vs.length vs.length a
  let m2 := QbeToRB64.materializeArg vs.length m1.2.2 b
  let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
  have hs3 := hstep s2 (UInt16.ofNat vs.length) m1.2.1 m2.2.1
    (codeSliceAt_singleton_get hc3) hga hgb
  let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) res
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
  refine ⟨f3, by simpa only [s2, Nat.add_assoc] using reachIn_trans hr2 (reachIn_step hs3),
    by rw [frameSet_length, hlen2],
    fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres2 k hk),
    by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)⟩

theorem reachIn_emitBinNoImm {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t1 t2 tr : Ty} (a : Arg K t1) (b : Arg K t2) (va : Val t1) (vb : Val t2) (vr : Val tr)
    (mkRR : Slot → Slot → Slot → RB64.Instr)
    (hstep : ∀ (st : AVM.State) (d sa sb : Slot),
      R.code[st.pc]? = some (mkRR d sa sb) →
      AVM.frameGet st.frame sa = encVal va →
      AVM.frameGet st.frame sb = encVal vb →
      RB64.step R st = .next
        { st with pc := st.pc + 1, frame := AVM.frameSet st.frame d (encVal vr) })
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitBinNoImm vs.length a b mkRR))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitBinNoImm vs.length a b mkRR).length s
        { s with
          pc := s.pc + (QbeToRB64.emitBinNoImm vs.length a b mkRR).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases reachIn_emitBinNoImm_val h65 s vs a b va vb mkRR (encVal vr) hstep hcode hrel hreq
      hlen ha hb with ⟨f, hr, hflen, hpres, hval⟩
  exact ⟨f, hr, hflen, by omega, envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hval,
    hpres⟩

theorem reachIn_emitBin2 {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t t0 t1 : Ty} (a b : Arg K t) (va vb : Val t) (r0 : Val t0) (r1 : Val t1)
    (mk : Slot → Slot → Slot → Slot → RB64.Instr)
    (hstep : ∀ (st : AVM.State) (d0 d1 sa sb : Slot),
      R.code[st.pc]? = some (mk d0 d1 sa sb) →
      AVM.frameGet st.frame sa = encVal va →
      AVM.frameGet st.frame sb = encVal vb →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet (AVM.frameSet st.frame d0 (encVal r0)) d1 (encVal r1) })
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitBin2 vs.length a b mk))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitBin2 vs.length a b mk).length s
        { s with
          pc := s.pc + (QbeToRB64.emitBin2 vs.length a b mk).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 2 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [t0, t1]) (r0, r1, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only [QbeToRB64.emitBin2] at hcode ⊢
  have hcode' : RB64.CodeSliceAt R.code s.pc
      (((QbeToRB64.materializeArg vs.length vs.length a).1 ++
        (QbeToRB64.materializeArg vs.length
          (QbeToRB64.materializeArg vs.length vs.length a).2.2 b).1) ++
       [mk (UInt16.ofNat vs.length) (UInt16.ofNat (vs.length + 1))
         (QbeToRB64.materializeArg vs.length vs.length a).2.1
         (QbeToRB64.materializeArg vs.length
           (QbeToRB64.materializeArg vs.length vs.length a).2.2 b).2.1]) := by
    simpa only [List.append_assoc] using hcode
  have hc12 := codeSliceAt_append_left hcode'
  have hc3 := codeSliceAt_append_right hcode'
  rw [List.length_append] at hc3
  have hca : argImmCost a ≤ 1 := argImmCost_le_one a
  have hcb : argImmCost b ≤ 1 := argImmCost_le_one b
  rcases reachIn_mat2 a b va vb hc12 hrel ha hb (Nat.le_refl _) (by omega) h65 hlen with
    ⟨f2, hr2, hlen2, _, hpres2, hga, hgb, _, _, _⟩
  let m1 := QbeToRB64.materializeArg vs.length vs.length a
  let m2 := QbeToRB64.materializeArg vs.length m1.2.2 b
  let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
  have hs3 := hstep s2 (UInt16.ofNat vs.length) (UInt16.ofNat (vs.length + 1))
    m1.2.1 m2.2.1 (codeSliceAt_singleton_get hc3) hga hgb
  let f3a := AVM.frameSet f2 (UInt16.ofNat vs.length) (encVal r0)
  let f3 := AVM.frameSet f3a (UInt16.ofNat (vs.length + 1)) (encVal r1)
  have hd0 : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  have hd1 : (UInt16.ofNat (vs.length + 1)).toNat = vs.length + 1 := u16_toNat_ofNat_lt (by omega)
  have hpres : ∀ k, k < vs.length → f3[k]? = s.frame[k]? := fun k hk =>
    (frameSet_getElem?_ne _ (by omega)).trans
      ((frameSet_getElem?_ne _ (by omega)).trans (hpres2 k hk))
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
  refine ⟨f3, by simpa only [s2, Nat.add_assoc] using reachIn_trans hr2 (reachIn_step hs3),
    by rw [frameSet_length, frameSet_length, hlen2], hreq,
    envRel_push2 hrel (by rw [frameSet_length, frameSet_length, hlen2, hlen]) (by omega) (by omega)
      hpres r0 r1
      (by rw [frameSet_getElem?_ne _ (by omega), ← hd0]; exact frameSet_getElem?_self _ (by omega))
      (by rw [← hd1]; exact frameSet_getElem?_self _ (by rw [frameSet_length, hlen2]; omega)),
    hpres⟩

theorem reachIn_emitTern {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t0 t1 t2 tr : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (v0 : Val t0) (v1 : Val t1) (v2 : Val t2) (vr : Val tr)
    (mk : Slot → Slot → Slot → Slot → RB64.Instr)
    (hstep : ∀ (st : AVM.State) (d s0 s1 s2 : Slot),
      R.code[st.pc]? = some (mk d s0 s1 s2) →
      AVM.frameGet st.frame s0 = encVal v0 →
      AVM.frameGet st.frame s1 = encVal v1 →
      AVM.frameGet st.frame s2 = encVal v2 →
      RB64.step R st = .next
        { st with pc := st.pc + 1, frame := AVM.frameSet st.frame d (encVal vr) })
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitTern vs.length a0 a1 a2 mk))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 3 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (h0 : evalArg vs a0 = some v0) (h1 : evalArg vs a1 = some v1)
    (h2 : evalArg vs a2 = some v2) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitTern vs.length a0 a1 a2 mk).length s
        { s with
          pc := s.pc + (QbeToRB64.emitTern vs.length a0 a1 a2 mk).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only [QbeToRB64.emitTern] at hcode ⊢
  have hcode' : RB64.CodeSliceAt R.code s.pc
      (((QbeToRB64.materializeArg vs.length vs.length a0).1 ++
        (QbeToRB64.materializeArg vs.length
          (QbeToRB64.materializeArg vs.length vs.length a0).2.2 a1).1 ++
        (QbeToRB64.materializeArg vs.length
          (QbeToRB64.materializeArg vs.length
            (QbeToRB64.materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).1) ++
       [mk (UInt16.ofNat vs.length)
         (QbeToRB64.materializeArg vs.length vs.length a0).2.1
         (QbeToRB64.materializeArg vs.length
           (QbeToRB64.materializeArg vs.length vs.length a0).2.2 a1).2.1
         (QbeToRB64.materializeArg vs.length
           (QbeToRB64.materializeArg vs.length
             (QbeToRB64.materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).2.1]) := by
    simpa only [List.append_assoc] using hcode
  have hc123 := codeSliceAt_append_left hcode'
  have hc4 := codeSliceAt_append_right hcode'
  rw [List.length_append, List.length_append] at hc4
  have hc0 : argImmCost a0 ≤ 1 := argImmCost_le_one a0
  have hc1 : argImmCost a1 ≤ 1 := argImmCost_le_one a1
  have hc2 : argImmCost a2 ≤ 1 := argImmCost_le_one a2
  rcases reachIn_mat3 a0 a1 a2 v0 v1 v2 hc123 hrel h0 h1 h2 (Nat.le_refl _) (by omega) h65 hlen
    with ⟨f3, hr3, hlen3, _, hpres3, hg0, hg1, hg2, _, _, _, _⟩
  let m0 := QbeToRB64.materializeArg vs.length vs.length a0
  let m1 := QbeToRB64.materializeArg vs.length m0.2.2 a1
  let m2 := QbeToRB64.materializeArg vs.length m1.2.2 a2
  let s3 : AVM.State :=
    { s with pc := s.pc + (m0.1.length + m1.1.length + m2.1.length), frame := f3 }
  have hs4 := hstep s3 (UInt16.ofNat vs.length) m0.2.1 m1.2.1 m2.2.1
    (codeSliceAt_singleton_get hc4) hg0 hg1 hg2
  let f4 := AVM.frameSet f3 (UInt16.ofNat vs.length) (encVal vr)
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  have hpres : ∀ k, k < vs.length → f4[k]? = s.frame[k]? := fun k hk =>
    (frameSet_getElem?_ne _ (by omega)).trans (hpres3 k hk)
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
  refine ⟨f4, by simpa only [s3, Nat.add_assoc] using reachIn_trans hr3 (reachIn_step hs4),
    by rw [frameSet_length, hlen3], by omega,
    envRel_push1 hrel (by rw [frameSet_length, hlen3, hlen]) (by omega) (by omega) hpres vr
      (by rw [← hdu]; exact frameSet_getElem?_self _ (by omega)),
    hpres⟩

theorem reachIn_emitTern2_val {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (v0 : Val t0) (v1 : Val t1) (v2 : Val t2) (res0 res1 : UInt64)
    (mk : Slot → Slot → Slot → Slot → Slot → RB64.Instr)
    (hstep : ∀ (st : AVM.State) (d0 d1 s0 s1 s2 : Slot),
      R.code[st.pc]? = some (mk d0 d1 s0 s1 s2) →
      AVM.frameGet st.frame s0 = encVal v0 →
      AVM.frameGet st.frame s1 = encVal v1 →
      AVM.frameGet st.frame s2 = encVal v2 →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet (AVM.frameSet st.frame d0 res0) d1 res1 })
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitTern2 vs.length a0 a1 a2 mk))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 3 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (h0 : evalArg vs a0 = some v0) (h1 : evalArg vs a1 = some v1)
    (h2 : evalArg vs a2 = some v2) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitTern2 vs.length a0 a1 a2 mk).length s
        { s with
          pc := s.pc + (QbeToRB64.emitTern2 vs.length a0 a1 a2 mk).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some res0 ∧
      frame'[vs.length + 1]? = some res1 := by
  dsimp only [QbeToRB64.emitTern2] at hcode ⊢
  have hcode' : RB64.CodeSliceAt R.code s.pc
      (((QbeToRB64.materializeArg vs.length vs.length a0).1 ++
        (QbeToRB64.materializeArg vs.length
          (QbeToRB64.materializeArg vs.length vs.length a0).2.2 a1).1 ++
        (QbeToRB64.materializeArg vs.length
          (QbeToRB64.materializeArg vs.length
            (QbeToRB64.materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).1) ++
       [mk (UInt16.ofNat vs.length) (UInt16.ofNat (vs.length + 1))
         (QbeToRB64.materializeArg vs.length vs.length a0).2.1
         (QbeToRB64.materializeArg vs.length
           (QbeToRB64.materializeArg vs.length vs.length a0).2.2 a1).2.1
         (QbeToRB64.materializeArg vs.length
           (QbeToRB64.materializeArg vs.length
             (QbeToRB64.materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).2.1]) := by
    simpa only [List.append_assoc] using hcode
  have hc123 := codeSliceAt_append_left hcode'
  have hc4 := codeSliceAt_append_right hcode'
  rw [List.length_append, List.length_append] at hc4
  have hc0 : argImmCost a0 ≤ 1 := argImmCost_le_one a0
  have hc1 : argImmCost a1 ≤ 1 := argImmCost_le_one a1
  have hc2 : argImmCost a2 ≤ 1 := argImmCost_le_one a2
  rcases reachIn_mat3 a0 a1 a2 v0 v1 v2 hc123 hrel h0 h1 h2 (Nat.le_refl _) (by omega) h65 hlen
    with ⟨f3, hr3, hlen3, _, hpres3, hg0, hg1, hg2, _, _, _, _⟩
  let m0 := QbeToRB64.materializeArg vs.length vs.length a0
  let m1 := QbeToRB64.materializeArg vs.length m0.2.2 a1
  let m2 := QbeToRB64.materializeArg vs.length m1.2.2 a2
  let s3 : AVM.State :=
    { s with pc := s.pc + (m0.1.length + m1.1.length + m2.1.length), frame := f3 }
  have hs4 := hstep s3 (UInt16.ofNat vs.length) (UInt16.ofNat (vs.length + 1))
    m0.2.1 m1.2.1 m2.2.1 (codeSliceAt_singleton_get hc4) hg0 hg1 hg2
  let f4a := AVM.frameSet f3 (UInt16.ofNat vs.length) res0
  let f4 := AVM.frameSet f4a (UInt16.ofNat (vs.length + 1)) res1
  have hd0 : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  have hd1 : (UInt16.ofNat (vs.length + 1)).toNat = vs.length + 1 := u16_toNat_ofNat_lt (by omega)
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
  refine ⟨f4, by simpa only [s3, Nat.add_assoc] using reachIn_trans hr3 (reachIn_step hs4),
    by rw [frameSet_length, frameSet_length, hlen3],
    fun k hk => (frameSet_getElem?_ne _ (by omega)).trans
      ((frameSet_getElem?_ne _ (by omega)).trans (hpres3 k hk)),
    by rw [frameSet_getElem?_ne _ (by omega), ← hd0]; exact frameSet_getElem?_self _ (by omega),
    by rw [← hd1]; exact frameSet_getElem?_self _ (by rw [frameSet_length, hlen3]; omega)⟩

theorem reachIn_emitSextFixed {R : RB64.Prog} {s : AVM.State}
    (tmp src : Slot) (w : Nat) (hw0 : 0 < w) (hw : w ≤ 64)
    (htmp : tmp.toNat < s.frame.length)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitSextFixed tmp src w).1) :
    let res := QbeToRB64.emitSextFixed tmp src w
    let extVal := (sext64 (UInt8.ofNat (64 - w)) (AVM.frameGet s.frame src)).toUInt64
    ∃ frame',
      RB64.ReachIn R res.1.length s { s with pc := s.pc + res.1.length, frame := frame' } ∧
      frame'.length = s.frame.length ∧
      (∀ k, k ≠ tmp.toNat → frame'[k]? = s.frame[k]?) ∧
      AVM.frameGet frame' res.2 = extVal ∧
      (w ≠ 64 → res.2 = tmp ∧ frame'[tmp.toNat]? = some extVal) := by
  dsimp only [QbeToRB64.emitSextFixed] at hcode ⊢
  by_cases h64 : w = 64
  · subst h64
    simp only [beq_self_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
    have hsext : (sext64 (UInt8.ofNat 0) (AVM.frameGet s.frame src)).toUInt64 =
        AVM.frameGet s.frame src := by
      dsimp only [sext64]
      rw [show (UInt8.ofNat 0).toUInt64 = 0 by decide, UInt64.shiftLeft_zero]
      apply UInt64.eq_of_toBitVec_eq
      rw [Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight]
      simp
    rw [hsext]
    exact ⟨s.frame, reachIn_zero R s, rfl, fun _ _ => rfl, rfl, fun h => absurd rfl h⟩
  · have h64f : (w == 64) = false := beq_false_of_ne h64
    simp only [h64f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    by_cases h32 : w = 32
    · subst h32
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_sextw (codeSliceAt_singleton_get hcode)
      have heq : sext32U (AVM.frameGet s.frame src) =
          (sext64 (UInt8.ofNat 32) (AVM.frameGet s.frame src)).toUInt64 := rfl
      rw [heq] at hs
      refine ⟨_, reachIn_step hs, frameSet_length _ _ _,
        fun k hk => frameSet_getElem?_ne _ (Ne.symm hk),
        frameGet_frameSet_self _ htmp, fun _ => ⟨trivial, frameSet_getElem?_self _ htmp⟩⟩
    · have h32f : (w == 32) = false := beq_false_of_ne h32
      simp only [h32f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases h16 : w = 16
      · subst h16
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        have hs := step_of_codeAt_sexth (codeSliceAt_singleton_get hcode)
        have heq : sext16U (AVM.frameGet s.frame src) =
            (sext64 (UInt8.ofNat 48) (AVM.frameGet s.frame src)).toUInt64 := rfl
        rw [heq] at hs
        refine ⟨_, reachIn_step hs, frameSet_length _ _ _,
          fun k hk => frameSet_getElem?_ne _ (Ne.symm hk),
          frameGet_frameSet_self _ htmp, fun _ => ⟨trivial, frameSet_getElem?_self _ htmp⟩⟩
      · have h16f : (w == 16) = false := beq_false_of_ne h16
        simp only [h16f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases h8 : w = 8
        · subst h8
          simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_sextb (codeSliceAt_singleton_get hcode)
          have heq : sext8U (AVM.frameGet s.frame src) =
              (sext64 (UInt8.ofNat 56) (AVM.frameGet s.frame src)).toUInt64 := rfl
          rw [heq] at hs
          refine ⟨_, reachIn_step hs, frameSet_length _ _ _,
            fun k hk => frameSet_getElem?_ne _ (Ne.symm hk),
            frameGet_frameSet_self _ htmp, fun _ => ⟨trivial, frameSet_getElem?_self _ htmp⟩⟩
        · have h8f : (w == 8) = false := beq_false_of_ne h8
          simp only [h8f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
          have hs0 := step_of_codeAt_slli hg0
          let sh := UInt8.ofNat (64 - w)
          have hsh : (sh &&& 63).toUInt64 = sh.toUInt64 := by
            rw [u8_and63_ofNat_toUInt64 (by omega), u8_ofNat_toUInt64 (by omega)]
          rw [hsh] at hs0
          let v1 := AVM.frameGet s.frame src <<< sh.toUInt64
          let f1 := AVM.frameSet s.frame tmp v1
          let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
          have hs1 := step_of_codeAt_srai (s := s1) (codeSliceAt_singleton_get hrest)
          have hfg : AVM.frameGet f1 tmp = v1 := frameGet_frameSet_self _ htmp
          rw [show s1.frame = f1 from rfl, hfg] at hs1
          have heval : evalSrai64 sh v1 =
              (sext64 sh (AVM.frameGet s.frame src)).toUInt64 := by
            dsimp only [evalSrai64, sext64, v1]
            rw [hsh]
          rw [heval] at hs1
          let f2 := AVM.frameSet f1 tmp (sext64 sh (AVM.frameGet s.frame src)).toUInt64
          have hlen1 : f1.length = s.frame.length := frameSet_length _ _ _
          refine ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
              reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
            by rw [frameSet_length, hlen1],
            fun k hk => (frameSet_getElem?_ne _ (Ne.symm hk)).trans
              (frameSet_getElem?_ne _ (Ne.symm hk)),
            frameGet_frameSet_self _ (by omega),
            fun _ => ⟨trivial, frameSet_getElem?_self _ (by omega)⟩⟩

theorem emitArgsTo_length (depth dstBase : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    (QbeToRB64.emitArgsTo depth dstBase args).length = ts.length
  | [], () => rfl
  | _ :: _, (_, as) => by
    simp only [QbeToRB64.emitArgsTo, List.length_cons, emitArgsTo_length depth (dstBase + 1) as]

theorem reachIn_emitArgsTo {R : RB64.Prog} {vs : List ((t : Ty) × Val t)} {numSlots : Nat}
    (h65 : numSlots < 65536) :
    {ts : List Ty} → (dstBase : Nat) → (args : Tup (Arg K) ts) → (vargs : Tup Val ts) →
    (s : AVM.State) →
    RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitArgsTo vs.length dstBase args) →
    EnvRel vs s.frame →
    evalArgs vs args = some vargs →
    vs.length ≤ dstBase →
    dstBase + ts.length ≤ numSlots →
    s.frame.length = numSlots →
    RB64.ReachIn R ts.length s
      { s with pc := s.pc + ts.length, frame := AVM.writeSlice s.frame dstBase (encTup vargs) }
  | [], dstBase, (), (), s, _, _, _, _, _, _ => by
    simpa [encTup, AVM.writeSlice] using reachIn_zero R s
  | _ :: ts, dstBase, (a, as), (v, vs'), s, hcode, hrel, hev, hle, hbd, hlen => by
    dsimp only [evalArgs, Option.bind_eq_bind] at hev
    cases ha : evalArg vs a with
    | none => rw [ha] at hev; cases hev
    | some va =>
      cases has : evalArgs vs as with
      | none => rw [ha, has] at hev; cases hev
      | some vas =>
        rw [ha, has] at hev
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        dsimp only [QbeToRB64.emitArgsTo] at hcode
        rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
        have hdu : (UInt16.ofNat dstBase).toNat = dstBase := u16_toNat_ofNat_lt (by omega)
        have hstep : RB64.step R s = .next
            { s with pc := s.pc + 1, frame := s.frame.set dstBase (encVal va) } := by
          cases a with
          | var i =>
            dsimp only [jumpSrcOfArg, emitSrcMove] at hg0
            have hs := step_of_codeAt_mov hg0
            rw [envRel_lookupV hrel (by omega) ha] at hs
            simpa only [AVM.frameSet, hdu] using hs
          | imm c =>
            dsimp only [jumpSrcOfArg, emitSrcMove] at hg0
            dsimp only [evalArg] at ha; injection ha with ha; subst ha
            have hs := step_of_codeAt_movi hg0
            simpa only [AVM.frameSet, hdu] using hs
        let s1 : AVM.State := { s with pc := s.pc + 1, frame := s.frame.set dstBase (encVal va) }
        have hrel1 : EnvRel vs s1.frame := by
          have h := envRel_frameSet_ge hrel (s := UInt16.ofNat dstBase)
            (by rw [hdu]; exact hle) (encVal va)
          simpa only [AVM.frameSet, hdu] using h
        have hih := reachIn_emitArgsTo h65 (dstBase + 1) as vas s1 hrest hrel1 has
          (by omega) (by simp only [List.length_cons] at hbd; omega)
          (by simp only [s1, List.length_set, hlen])
        have hr := reachIn_trans (reachIn_step hstep) hih
        simpa only [s1, encTup, AVM.writeSlice, List.length_cons, Nat.add_comm 1 ts.length,
          Nat.add_assoc] using hr

/-! ## 5. `opReqSlots` Evaluation Lemmas -/

local macro "prove_opReq_bits" n:ident : tactic =>
  `(tactic| (
    by_cases h64 : $n = 64
    · subst h64; rfl
    · unfold QbeToRB64.opReqSlots QbeToRB64.opReqSlots.match_1
      dsimp only [QbeToRB64.emitOp._sparseCasesOn_6, QbeToRB64.opReqSlots._sparseCasesOn_1]
      rw [dite_eq_right (fun h => absurd h h64)]
      try rfl))

theorem opReqSlots_copy (depth : Nat) {t : Ty} (a : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.copy t, (a, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_declassify (depth : Nat) {t : Ty} (a : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.declassify t, (a, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_add (depth : Nat) {t : Ty} (a b : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.add t, (a, b, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_sub (depth : Nat) {t : Ty} (a b : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.sub t, (a, b, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_mul (depth : Nat) {t : Ty} (a b : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.mul t, (a, b, ())⟩ = depth + 2 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_neg (depth : Nat) {t : Ty} (a : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.neg t, (a, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_and (depth : Nat) {t : Ty} (a b : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.and t, (a, b, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_or (depth : Nat) {t : Ty} (a b : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.or t, (a, b, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_xor (depth : Nat) {t : Ty} (a b : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.xor t, (a, b, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_not (depth : Nat) {t : Ty} (a : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.not t, (a, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_shl_bool (depth : Nat) (a b : Arg K .bool) :
    QbeToRB64.opReqSlots depth ⟨.shl .bool, (a, b, ())⟩ = depth + 1 := rfl

theorem opReqSlots_shl_bits (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.shl (.bits n), (a, b, ())⟩ =
      if n == 0 || n == 32 || n == 64 then depth + 1 else depth + 3 := by prove_opReq_bits n

theorem opReqSlots_lshr_bool (depth : Nat) (a b : Arg K .bool) :
    QbeToRB64.opReqSlots depth ⟨.lshr .bool, (a, b, ())⟩ = depth + 1 := rfl

theorem opReqSlots_lshr_bits (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.lshr (.bits n), (a, b, ())⟩ =
      if n == 0 || n == 32 || n == 64 then depth + 1 else depth + 3 := by prove_opReq_bits n

theorem opReqSlots_ashr_bool (depth : Nat) (a b : Arg K .bool) :
    QbeToRB64.opReqSlots depth ⟨.ashr .bool, (a, b, ())⟩ = depth + 1 := rfl

theorem opReqSlots_ashr_bits (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.ashr (.bits n), (a, b, ())⟩ =
      if n == 0 || n == 32 || n == 64 then depth + 1 else depth + 3 := by prove_opReq_bits n

theorem opReqSlots_rotl_bool (depth : Nat) (a b : Arg K .bool) :
    QbeToRB64.opReqSlots depth ⟨.rotl .bool, (a, b, ())⟩ = depth + 1 := rfl

theorem opReqSlots_rotl_bits (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.rotl (.bits n), (a, b, ())⟩ =
      if n == 0 then depth + 1 else if n == 64 then depth + 2 else depth + 6 := by
  prove_opReq_bits n

theorem opReqSlots_rotr_bool (depth : Nat) (a b : Arg K .bool) :
    QbeToRB64.opReqSlots depth ⟨.rotr .bool, (a, b, ())⟩ = depth + 1 := rfl

theorem opReqSlots_rotr_bits (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.rotr (.bits n), (a, b, ())⟩ =
      if n == 0 then depth + 1 else if n == 64 then depth + 2 else depth + 6 := by
  prove_opReq_bits n

theorem opReqSlots_bswap (depth n : Nat) (a : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.bswap (.bits n), (a, ())⟩ = depth + 1 := by prove_opReq_bits n

theorem opReqSlots_clz (depth n : Nat) (a : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.clz n, (a, ())⟩ = depth + 1 := by prove_opReq_bits n

theorem opReqSlots_ctz (depth n : Nat) (a : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.ctz n, (a, ())⟩ = depth + 1 := by prove_opReq_bits n

theorem opReqSlots_popcnt (depth n : Nat) (a : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.popcnt n, (a, ())⟩ = depth + 1 := by prove_opReq_bits n

theorem opReqSlots_cmp (depth : Nat) (o : CmpOp) {t dst : Ty}
    (hdst : dst = t.mask) (a b : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.cmp o t dst hdst, (a, b, ())⟩ = depth + 2 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_select (depth : Nat) {t : Ty} (c : Arg K .bool) (a b : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.select t, (c, a, b, ())⟩ = depth + 3 := rfl

theorem opReqSlots_zext (depth m n : Nat) (a : Arg K (.bits m)) :
    QbeToRB64.opReqSlots depth ⟨.zext m n, (a, ())⟩ = depth + 1 := by prove_opReq_bits m

theorem opReqSlots_sext (depth m n : Nat) (a : Arg K (.bits m)) :
    QbeToRB64.opReqSlots depth ⟨.sext m n, (a, ())⟩ = depth + 1 := by prove_opReq_bits m

theorem opReqSlots_trunc (depth m n : Nat) (a : Arg K (.bits m)) :
    QbeToRB64.opReqSlots depth ⟨.trunc m n, (a, ())⟩ = depth + 1 := by prove_opReq_bits m

theorem opReqSlots_ofBool (depth n : Nat) (c : Arg K .bool) :
    QbeToRB64.opReqSlots depth ⟨.ofBool n, (c, ())⟩ = depth + 1 := rfl

theorem opReqSlots_bitcast (depth : Nat) {t u : Ty} (hsz : t.size = u.size) (a : Arg K t) :
    QbeToRB64.opReqSlots depth ⟨.bitcast t u hsz, (a, ())⟩ = depth + 1 := by
  cases t with | bits n => prove_opReq_bits n | bool | float _ | pair _ _ => rfl

theorem opReqSlots_addc (depth n : Nat) (a b : Arg K (.bits n)) (c : Arg K .bool) :
    QbeToRB64.opReqSlots depth ⟨.addc n, (a, b, c, ())⟩ =
      if n == 64 then depth + 3 else depth + 5 := by prove_opReq_bits n

theorem opReqSlots_subb (depth n : Nat) (a b : Arg K (.bits n)) (c : Arg K .bool) :
    QbeToRB64.opReqSlots depth ⟨.subb n, (a, b, c, ())⟩ = depth + 3 := by prove_opReq_bits n

theorem opReqSlots_umulw (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.umulw n, (a, b, ())⟩ =
      if n == 0 || n == 64 then depth + 2 else depth + 5 := by prove_opReq_bits n

theorem opReqSlots_smulw (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.smulw n, (a, b, ())⟩ =
      if n == 0 then depth + 2 else depth + 7 := by prove_opReq_bits n

theorem opReqSlots_udiv (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.udiv n, (a, b, ())⟩ = depth + 2 := by prove_opReq_bits n

theorem opReqSlots_urem (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.urem n, (a, b, ())⟩ = depth + 2 := by prove_opReq_bits n

theorem opReqSlots_sdiv (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.sdiv n, (a, b, ())⟩ =
      if n == 0 || (QbeToRB64.widthOfNat? n).isSome then depth + 2 else depth + 5 := by
  prove_opReq_bits n

theorem opReqSlots_srem (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.srem n, (a, b, ())⟩ =
      if n == 0 || (QbeToRB64.widthOfNat? n).isSome then depth + 2 else depth + 5 := by
  prove_opReq_bits n

theorem opReqSlots_udiv0 (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.udiv0 n, (a, b, ())⟩ = depth + 2 := by prove_opReq_bits n

theorem opReqSlots_sdiv0 (depth n : Nat) (a b : Arg K (.bits n)) :
    QbeToRB64.opReqSlots depth ⟨.sdiv0 n, (a, b, ())⟩ =
      if n == 0 || (QbeToRB64.widthOfNat? n).isSome then depth + 2 else depth + 5 := by
  prove_opReq_bits n

theorem opReqSlots_prefetch (depth : Nat) (hint : PrefetchHint) (a : Arg K (.bits 64)) :
    QbeToRB64.opReqSlots depth ⟨.prefetch hint, (a, ())⟩ = depth := rfl

end LeanQbe.T.FastInterp.RB64
