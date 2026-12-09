/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.EmitLemmasBase
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Memory & Return Emission Soundness (`EmitLemmasMemRet`)

Proves `emitLoad_sound : EmitLoadSound`, `emitStore_sound : EmitStoreSound`, and
`emitRet_sound : EmitRetSound` matching the frozen contracts in `RB64/Statements.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## Memory Helpers -/

private theorem memLoad_lbu_of_loadVal_bool {m : Mem 64} {addr : BitVec 64} {v : Bool}
    (hld : loadVal m .bool addr = some v) :
    AVM.memLoad m 1 false (encVal (t := .bits 64) addr) 0xff = some (encVal (t := .bool) v) := by
  dsimp only [AVM.memLoad, loadVal] at hld ⊢
  rw [encVal_toBitVec_bits64]
  change (m.loadInt addr 1).bind _ = some v at hld
  cases hl : m.loadInt addr 1 with
  | none => rw [hl] at hld; cases hld
  | some i =>
    rw [hl] at hld
    simp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte] at hld ⊢
    by_cases h0 : i = 0
    · subst h0
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, Option.some.injEq] at hld
      rw [← hld]; decide
    · by_cases h1 : i = 1
      · subst h1
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, Option.some.injEq] at hld
        rw [← hld]; decide
      · have hb0 : (i == 0) = false := beq_false_of_ne h0
        have hb1 : (i == 1) = false := beq_false_of_ne h1
        simp [hb0, hb1] at hld

private theorem and_widthMask_sub {n m : Nat} (hnm : n ≤ m) (hm : m ≤ 64) (x : UInt64) :
    (x &&& widthMask m) &&& widthMask n = x &&& widthMask n := by
  rw [widthMask_eq_mask64 hm, widthMask_eq_mask64 (Nat.le_trans hnm hm)]
  apply UInt64.toNat.inj
  rw [and_mask64_toNat (Nat.le_trans hnm hm), and_mask64_toNat hm,
    and_mask64_toNat (Nat.le_trans hnm hm)]
  exact Nat.mod_mod_of_dvd x.toNat ⟨2 ^ (m - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hnm]⟩

private theorem memLoad_widened {m : Mem 64} {bytes n k : Nat} {a r : UInt64}
    (hnk : n ≤ k) (hk : k ≤ 64)
    (hld : AVM.memLoad m bytes false a (widthMask n) = some r) :
    ∃ raw, AVM.memLoad m bytes false a (widthMask k) = some raw ∧ raw &&& widthMask n = r := by
  dsimp only [AVM.memLoad] at hld ⊢
  cases hl : m.loadInt a.toBitVec bytes with
  | none => rw [hl] at hld; cases hld
  | some i =>
    rw [hl] at hld
    simp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hld ⊢
    exact ⟨UInt64.ofNat i.toNat &&& widthMask k, rfl, by rw [and_widthMask_sub hnk hk, hld]⟩

private theorem bytes_cases_of_tyFiMemSupported {n : Nat}
    (h : tyFiMemSupported (.bits n) = true) :
    0 < n ∧ n ≤ 64 ∧
      ((n + 7) / 8 = 1 ∨ (n + 7) / 8 = 2 ∨ (n + 7) / 8 = 4 ∨ (n + 7) / 8 = 8) := by
  simp only [tyFiMemSupported, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨h0, h64⟩, ((h1 | h2) | h4) | h8⟩
  · exact ⟨h0, h64, Or.inl h1⟩
  · exact ⟨h0, h64, Or.inr (Or.inl h2)⟩
  · exact ⟨h0, h64, Or.inr (Or.inr (Or.inl h4))⟩
  · exact ⟨h0, h64, Or.inr (Or.inr (Or.inr h8))⟩

private theorem reachIn_load_body {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {n bytes : Nat} {sa : Slot} {addr : BitVec 64} {v : Val (.bits n)}
    (hbytes : (n + 7) / 8 = bytes) (hnb : n ≤ 8 * bytes) (hb8 : 8 * bytes ≤ 64)
    (ldIns : RB64.Instr) (ldMask : UInt64) (hmask : ldMask = widthMask (8 * bytes))
    (hstep : ∀ (st : AVM.State), R.code[st.pc]? = some ldIns →
      ∀ raw, AVM.memLoad st.mem bytes false (AVM.frameGet st.frame sa + 0) ldMask = some raw →
      RB64.step R st = .next
        { st with pc := st.pc + 1, frame := AVM.frameSet st.frame (UInt16.ofNat vs.length) raw })
    {pre : List RB64.Instr} {f1 : List UInt64}
    (hr1 : RB64.ReachIn R pre.length s { s with pc := s.pc + pre.length, frame := f1 })
    (hflen1 : f1.length = info.numSlots.toNat)
    (hpres1 : ∀ k, k < vs.length → f1[k]? = s.frame[k]?)
    (hget1 : AVM.frameGet f1 sa = encVal (t := .bits 64) addr)
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 1 ≤ info.privBase.toNat)
    (hpriv : info.privBase.toNat ≤ info.numSlots.toNat) (hlen : s.frame.length =
      info.numSlots.toNat)
    (hld : loadVal s.mem (.bits n) addr = some v)
    (hc2 : RB64.CodeSliceAt R.code (s.pc + pre.length)
      (ldIns :: (if n == 8 || n == 16 || n == 32 || n == 64 then []
                 else [RB64.Instr.andi (UInt16.ofNat vs.length)
                   (UInt16.ofNat vs.length) (widthMask n)]))) :
    let body := ldIns :: (if n == 8 || n == 16 || n == 32 || n == 64 then []
      else [RB64.Instr.andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)])
    ∃ frame',
      RB64.ReachIn R (pre ++ body).length s
        { s with pc := s.pc + (pre ++ body).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      EnvRel (⟨.bits n, v⟩ :: vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hn64 : n ≤ 64 := Nat.le_trans hnb hb8
  have hml : AVM.memLoad s.mem bytes false (encVal (t := .bits 64) addr) (widthMask n) =
      some (encVal (t := .bits n) v) := by
    have hm := memLoad_bits_eq s.mem hn64 addr
    change AVM.memLoad s.mem ((n + 7) / 8) false _ _ = _ at hm
    rw [hbytes, hld] at hm
    exact hm
  rcases memLoad_widened hnb hb8 hml with ⟨raw, hraw, hrawMask⟩
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  rcases codeSliceAt_cons.mp hc2 with ⟨hgLd, htail⟩
  let s1 : AVM.State := { s with pc := s.pc + pre.length, frame := f1 }
  have hsLd := hstep s1 hgLd raw (by
    rw [show s1.mem = s.mem from rfl, show s1.frame = f1 from rfl, hget1, UInt64.add_zero, hmask]
    exact hraw)
  let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) raw
  have hr12 : RB64.ReachIn R (pre.length + 1) s
      { s with pc := s.pc + (pre.length + 1), frame := f2 } := by
    simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hsLd)
  have hflen2 : f2.length = info.numSlots.toNat := by rw [frameSet_length, hflen1]
  have hpres2 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
    (frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk)
  have hv2 : f2[vs.length]? = some raw := by
    simpa only [hdu] using frameSet_getElem?_self (f := f1) (s := UInt16.ofNat vs.length) raw
      (by omega)
  by_cases hpow : (n == 8 || n == 16 || n == 32 || n == 64) = true
  · simp only [hpow, ↓reduceIte] at htail ⊢
    have hneq : n = 8 * bytes := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hpow
      rcases hpow with ((rfl | rfl) | rfl) | rfl <;> omega
    have hrawEq : raw = encVal (t := .bits n) v := by
      rw [← hneq] at hraw
      rw [hraw] at hml
      injection hml
    rw [hrawEq] at hv2
    rw [List.length_append, List.length_singleton]
    exact ⟨f2, hr12, hflen2,
      envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 v hv2, hpres2⟩
  · have hpowf : (n == 8 || n == 16 || n == 32 || n == 64) = false :=
      Bool.eq_false_iff.mpr hpow
    simp only [hpowf, Bool.false_eq_true, ↓reduceIte] at htail ⊢
    let s2 : AVM.State := { s with pc := s.pc + (pre.length + 1), frame := f2 }
    have hgAnd : R.code[s2.pc]? = some (.andi (UInt16.ofNat vs.length)
        (UInt16.ofNat vs.length) (widthMask n)) := by
      simpa only [s2, Nat.add_assoc] using codeSliceAt_singleton_get htail
    have hsAnd := step_of_codeAt_andi hgAnd
    have hfg : AVM.frameGet f2 (UInt16.ofNat vs.length) = raw :=
      frameGet_of_getElem? (by rw [hdu]; exact hv2)
    rw [show s2.frame = f2 from rfl, hfg, hrawMask] at hsAnd
    let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) (encVal (t := .bits n) v)
    have hr123 : RB64.ReachIn R (pre.length + 2) s
        { s with pc := s.pc + (pre.length + 2), frame := f3 } := by
      simpa only [s2, Nat.add_assoc] using reachIn_trans hr12 (reachIn_step hsAnd)
    have hpres3 : ∀ k, k < vs.length → f3[k]? = s.frame[k]? := fun k hk =>
      (frameSet_getElem?_ne _ (by omega)).trans (hpres2 k hk)
    have hv3 : f3[vs.length]? = some (encVal (t := .bits n) v) := by
      simpa only [hdu] using frameSet_getElem?_self (f := f2) (s := UInt16.ofNat vs.length)
        (encVal (t := .bits n) v) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨f3, hr123, by rw [frameSet_length, hflen2],
      envRel_push1 hrel (by rw [frameSet_length, hflen2, hlen]) (by omega) (by omega) hpres3 v hv3,
      hpres3⟩

/-! ## `emitLoad_sound`, `emitStore_sound`, `emitRet_sound` -/

theorem emitLoad_sound : EmitLoadSound := by
  intro R info _hwf h65 s vs t a addr v hsup hcode _hlo _hhi hrel hreq hpriv hlen ha hld
  dsimp only [QbeToRB64.emitLoad] at hcode ⊢
  have hca : argImmCost a ≤ 1 := argImmCost_le_one a
  rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha (Nat.le_refl _)
      (by omega) h65 hlen with ⟨f1, hr1, hflen1, _, hpres1, hget1, _, _⟩
  have hc2 := codeSliceAt_append_right hcode
  let m1 := QbeToRB64.materializeArg vs.length vs.length a
  cases t with
  | bool =>
    dsimp only at hc2 ⊢
    let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
    have hs := step_of_codeAt_lbu (s := s1) (codeSliceAt_singleton_get hc2)
    rw [show s1.mem = s.mem from rfl, show s1.frame = f1 from rfl, hget1, UInt64.add_zero,
      memLoad_lbu_of_loadVal_bool hld] at hs
    let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal (t := .bool) v)
    have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
    have hpres2 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
      (frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk)
    have hv2 : f2[vs.length]? = some (encVal (t := .bool) v) := by
      simpa only [hdu] using frameSet_getElem?_self (f := f1) (s := UInt16.ofNat vs.length)
        (encVal (t := .bool) v) (by omega)
    rw [List.length_append, List.length_singleton]
    exact ⟨f2, by simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hs),
      by rw [frameSet_length, hflen1],
      envRel_push1 hrel (by rw [frameSet_length, hflen1, hlen]) (by omega) (by omega) hpres2 v hv2,
      hpres2⟩
  | bits n =>
    rcases bytes_cases_of_tyFiMemSupported hsup with ⟨hn0, hn64, hb1 | hb2 | hb4 | hb8⟩
    · dsimp only at hc2 ⊢; rw [hb1] at hc2 ⊢
      exact reachIn_load_body h65 s vs hb1 (by omega) (by decide)
        (.lbu (UInt16.ofNat vs.length) m1.2.1 0) 0xff (by decide)
        (fun st hg raw hraw => by have hs := step_of_codeAt_lbu hg; rw [hraw] at hs; exact hs)
        hr1 hflen1 hpres1 hget1 hrel hreq hpriv hlen hld hc2
    · dsimp only at hc2 ⊢; rw [hb2] at hc2 ⊢
      exact reachIn_load_body h65 s vs hb2 (by omega) (by decide)
        (.lhu (UInt16.ofNat vs.length) m1.2.1 0) 0xffff (by decide)
        (fun st hg raw hraw => by have hs := step_of_codeAt_lhu hg; rw [hraw] at hs; exact hs)
        hr1 hflen1 hpres1 hget1 hrel hreq hpriv hlen hld hc2
    · dsimp only at hc2 ⊢; rw [hb4] at hc2 ⊢
      exact reachIn_load_body h65 s vs hb4 (by omega) (by decide)
        (.lwu (UInt16.ofNat vs.length) m1.2.1 0) RB64.mask32 (by decide)
        (fun st hg raw hraw => by have hs := step_of_codeAt_lwu hg; rw [hraw] at hs; exact hs)
        hr1 hflen1 hpres1 hget1 hrel hreq hpriv hlen hld hc2
    · dsimp only at hc2 ⊢; rw [hb8] at hc2 ⊢
      exact reachIn_load_body h65 s vs hb8 (by omega) (by decide)
        (.ld (UInt16.ofNat vs.length) m1.2.1 0) RB64.mask64 (by decide)
        (fun st hg raw hraw => by have hs := step_of_codeAt_ld hg; rw [hraw] at hs; exact hs)
        hr1 hflen1 hpres1 hget1 hrel hreq hpriv hlen hld hc2
  | float _ | pair _ _ => simp [tyFiMemSupported] at hsup

theorem emitStore_sound : EmitStoreSound := by
  intro R info _hwf h65 s vs t v a vv addr hsup hcode _hlo _hhi hrel hreq hpriv hlen hv ha hok
  have ⟨li, hli⟩ : storeOk s.mem t addr := of_eq_true (by simpa using hok)
  have hms := memStore_eq_storeMem s.mem hsup vv addr
  rw [hli, Option.map_some] at hms
  have hcv : argImmCost v ≤ 1 := argImmCost_le_one v
  have hca : argImmCost a ≤ 1 := argImmCost_le_one a
  cases t with
  | bool =>
    dsimp only [QbeToRB64.emitStore] at hcode ⊢
    let m1 := QbeToRB64.materializeArg vs.length vs.length v
    let m2 := QbeToRB64.materializeArg vs.length m1.2.2 a
    have hcode' : RB64.CodeSliceAt R.code s.pc ((m1.1 ++ m2.1) ++ [.sb m1.2.1 m2.2.1 0]) := by
      simpa only [List.append_assoc] using hcode
    have hc12 := codeSliceAt_append_left hcode'
    have hc3 := codeSliceAt_append_right hcode'
    rw [List.length_append] at hc3
    rcases reachIn_mat2 v a vv addr hc12 hrel hv ha (Nat.le_refl _) (by omega) h65 hlen with
      ⟨f2, hr2, hflen2, hrel2, hpres2, hgv, hga, _, _, _⟩
    let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
    have hs := step_of_codeAt_sb (s := s2) (codeSliceAt_singleton_get hc3)
    change AVM.memStore s.mem 1 _ _ = _ at hms
    rw [show s2.mem = s.mem from rfl, show s2.frame = f2 from rfl, hga, hgv, UInt64.add_zero,
      hms] at hs
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
    exact ⟨f2, by simpa only [s2, Nat.add_assoc] using reachIn_trans hr2 (reachIn_step hs),
      hflen2, hrel2, hpres2⟩
  | bits n =>
    dsimp only [QbeToRB64.emitStore] at hcode ⊢
    dsimp only [Ty.bytes] at hms
    let m1 := QbeToRB64.materializeArg vs.length vs.length v
    let m2 := QbeToRB64.materializeArg vs.length m1.2.2 a
    have hstepCase : ∀ (ins : RB64.Instr),
        RB64.CodeSliceAt R.code s.pc (m1.1 ++ m2.1 ++ [ins]) →
        (∀ (f2 : List UInt64), f2.length = info.numSlots.toNat →
          AVM.frameGet f2 m1.2.1 = encVal vv →
          AVM.frameGet f2 m2.2.1 = encVal (t := .bits 64) addr →
          R.code[s.pc + (m1.1.length + m2.1.length)]? = some ins →
          RB64.step R { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 } =
            .next { s with
              pc := s.pc + (m1.1.length + m2.1.length) + 1
              frame := f2
              mem := storeMem s.mem (.bits n) addr vv }) →
        ∃ frame',
          RB64.ReachIn R (m1.1 ++ m2.1 ++ [ins]).length s
            { s with
              pc := s.pc + (m1.1 ++ m2.1 ++ [ins]).length
              frame := frame'
              mem := storeMem s.mem (.bits n) addr vv } ∧
          frame'.length = info.numSlots.toNat ∧
          EnvRel vs frame' ∧
          (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
      intro ins hc hst
      have hc12 := codeSliceAt_append_left hc
      have hc3 := codeSliceAt_append_right hc
      rw [List.length_append] at hc3
      rcases reachIn_mat2 v a vv addr hc12 hrel hv ha (Nat.le_refl _) (by omega) h65 hlen with
        ⟨f2, hr2, hflen2, hrel2, hpres2, hgv, hga, _, _, _⟩
      have hs := hst f2 hflen2 hgv hga (codeSliceAt_singleton_get hc3)
      simp only [List.length_append, List.length_singleton]
      exact ⟨f2, by simpa only [Nat.add_assoc] using reachIn_trans hr2 (reachIn_step hs),
        hflen2, hrel2, hpres2⟩
    rcases bytes_cases_of_tyFiMemSupported hsup with ⟨_, _, hb1 | hb2 | hb4 | hb8⟩
    · rw [hb1] at hcode hms ⊢
      exact hstepCase (.sb m1.2.1 m2.2.1 0) (by simpa only [List.append_assoc] using hcode)
        (fun f2 _ hgv hga hg => by
          let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
          have hs := step_of_codeAt_sb (s := s2) hg
          rw [show s2.mem = s.mem from rfl, show s2.frame = f2 from rfl, hga, hgv, UInt64.add_zero,
            hms] at hs
          exact hs)
    · rw [hb2] at hcode hms ⊢
      exact hstepCase (.sh m1.2.1 m2.2.1 0) (by simpa only [List.append_assoc] using hcode)
        (fun f2 _ hgv hga hg => by
          let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
          have hs := step_of_codeAt_sh (s := s2) hg
          rw [show s2.mem = s.mem from rfl, show s2.frame = f2 from rfl, hga, hgv, UInt64.add_zero,
            hms] at hs
          exact hs)
    · rw [hb4] at hcode hms ⊢
      exact hstepCase (.sw m1.2.1 m2.2.1 0) (by simpa only [List.append_assoc] using hcode)
        (fun f2 _ hgv hga hg => by
          let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
          have hs := step_of_codeAt_sw (s := s2) hg
          rw [show s2.mem = s.mem from rfl, show s2.frame = f2 from rfl, hga, hgv, UInt64.add_zero,
            hms] at hs
          exact hs)
    · rw [hb8] at hcode hms ⊢
      exact hstepCase (.sd m1.2.1 m2.2.1 0) (by simpa only [List.append_assoc] using hcode)
        (fun f2 _ hgv hga hg => by
          let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
          have hs := step_of_codeAt_sd (s := s2) hg
          rw [show s2.mem = s.mem from rfl, show s2.frame = f2 from rfl, hga, hgv, UInt64.add_zero,
            hms] at hs
          exact hs)
  | float _ | pair _ _ => simp [tyFiMemSupported] at hsup

private theorem ret_step_done_or_reach {R : RB64.Prog} {s : AVM.State} {rs : List Ty}
    (r : Tup Val rs) (resBase : Slot)
    (hget : R.code[s.pc]? = some (.bret resBase))
    (hread : AVM.readSlice s.frame resBase.toNat s.retCount = encTup r) :
    (s.stk = [] → RB64.run R 1 s = .done (encTup r) s.mem) ∧
    (∀ saved rest, s.stk = saved :: rest →
      RB64.ReachIn R 1 s
        { pc := saved.pc
          frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup r)
          retCount := saved.retCount
          mem := s.mem
          stk := rest }) := by
  refine ⟨fun hstk => ?_, fun saved rest hstk => ?_⟩
  · have hs := step_of_codeAt_bret_nil hget hstk
    rw [hread] at hs
    exact run_step_done hs
  · have hs := step_of_codeAt_bret_cons hget hstk
    rw [hread] at hs
    exact reachIn_step hs

theorem emitRet_sound : EmitRetSound := by
  intro R info _hwf h65 s vs rs args r hcode _hlo _hhi hrel hreq hpriv hlen hrc heval
  cases rs with
  | nil =>
    rcases args with ⟨⟩; rcases r with ⟨⟩
    dsimp only [QbeToRB64.emitRet] at hcode ⊢
    exact ret_step_done_or_reach (rs := []) () 0 (codeSliceAt_singleton_get hcode)
      (by rw [hrc, List.length_nil]; rfl)
  | cons r0 rs0 =>
    rcases args with ⟨a0, as0⟩; rcases r with ⟨v0, vs0⟩
    cases rs0 with
    | nil =>
      rcases as0 with ⟨⟩; rcases vs0 with ⟨⟩
      cases a0 with
      | var i =>
        dsimp only [QbeToRB64.emitRet] at hcode ⊢
        have ha := evalArgs_one heval
        have hl := envRel_lookupV hrel (by omega) ha
        have hread : AVM.readSlice s.frame (slotOf vs.length i).toNat s.retCount =
            encTup (ts := [r0]) (v0, ()) := by
          rw [hrc]; simp only [List.length_singleton, AVM.readSlice, encTup]
          dsimp only [AVM.frameGet] at hl; rw [hl]
        exact ret_step_done_or_reach (rs := [r0]) (v0, ()) (slotOf vs.length i)
          (codeSliceAt_singleton_get hcode) hread
      | imm c =>
        dsimp only [QbeToRB64.emitRet] at hcode ⊢
        have hc1 := codeSliceAt_append_left hcode
        have hc2 := codeSliceAt_append_right hcode
        rw [emitArgsTo_length (ts := [r0])] at hc2
        have hlenTot : (QbeToRB64.emitArgsTo vs.length vs.length (ts := [r0]) (.imm c, ()) ++
            [RB64.Instr.bret (UInt16.ofNat vs.length)]).length = 1 + 1 := by
          rw [List.length_append, emitArgsTo_length (ts := [r0])]; rfl
        rw [hlenTot]
        have hr1 := reachIn_emitArgsTo (R := R) h65 (ts := [r0]) vs.length (.imm c, ())
          (v0, ()) s hc1 hrel heval (Nat.le_refl _)
          (by simp only [List.length_singleton] at hreq ⊢; omega) hlen
        simp only [List.length_singleton] at hr1
        let s1 : AVM.State :=
          { s with
            pc := s.pc + 1
            frame := AVM.writeSlice s.frame vs.length (encTup (ts := [r0]) (v0, ())) }
        have hread : AVM.readSlice s1.frame (UInt16.ofNat vs.length).toNat s1.retCount =
            encTup (ts := [r0]) (v0, ()) := by
          dsimp only [s1]
          rw [u16_toNat_ofNat_lt (by omega), hrc]
          simpa only [encTup_length] using
            readSlice_writeSlice s.frame vs.length (encTup (ts := [r0]) (v0, ()))
              (by rw [encTup_length, hlen]; simp only [List.length_singleton] at hreq ⊢; omega)
        have hret := ret_step_done_or_reach (s := s1) (rs := [r0]) (v0, ())
          (UInt16.ofNat vs.length) (codeSliceAt_singleton_get hc2) hread
        refine ⟨fun hstk => reachIn_run hr1 (hret.1 hstk),
          fun saved rest hstk => reachIn_trans hr1 (hret.2 saved rest hstk)⟩
    | cons r1 rs1 =>
      dsimp only [QbeToRB64.emitRet] at hcode ⊢
      have hc1 := codeSliceAt_append_left hcode
      have hc2 := codeSliceAt_append_right hcode
      rw [emitArgsTo_length (ts := r0 :: r1 :: rs1)] at hc2
      have hlenTot : (QbeToRB64.emitArgsTo vs.length vs.length (ts := r0 :: r1 :: rs1) (a0, as0) ++
          [RB64.Instr.bret (UInt16.ofNat vs.length)]).length = (r0 :: r1 :: rs1).length + 1 := by
        rw [List.length_append, emitArgsTo_length (ts := r0 :: r1 :: rs1)]; rfl
      rw [hlenTot]
      have hr1 := reachIn_emitArgsTo (R := R) h65 (ts := r0 :: r1 :: rs1) vs.length (a0, as0)
        (v0, vs0) s hc1 hrel heval (Nat.le_refl _) (by omega) hlen
      let s1 : AVM.State :=
        { s with
          pc := s.pc + (r0 :: r1 :: rs1).length
          frame := AVM.writeSlice s.frame vs.length (encTup (ts := r0 :: r1 :: rs1) (v0, vs0)) }
      have hread : AVM.readSlice s1.frame (UInt16.ofNat vs.length).toNat s1.retCount =
          encTup (ts := r0 :: r1 :: rs1) (v0, vs0) := by
        dsimp only [s1]
        rw [u16_toNat_ofNat_lt (by omega), hrc]
        simpa only [encTup_length] using
          readSlice_writeSlice s.frame vs.length (encTup (ts := r0 :: r1 :: rs1) (v0, vs0))
            (by rw [encTup_length, hlen]; omega)
      have hret := ret_step_done_or_reach (s := s1) (rs := r0 :: r1 :: rs1) (v0, vs0)
        (UInt16.ofNat vs.length) (codeSliceAt_singleton_get hc2) hread
      refine ⟨fun hstk => reachIn_run hr1 (hret.1 hstk),
        fun saved rest hstk => reachIn_trans hr1 (hret.2 saved rest hstk)⟩

end LeanQbe.T.FastInterp.RB64
