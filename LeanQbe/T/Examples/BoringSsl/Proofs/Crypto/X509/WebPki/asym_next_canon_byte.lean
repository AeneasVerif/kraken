/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `asym_next_canon_byte`

Proves `asym_next_canon_byte_wp` against `asymNextCanonByteSpec ro`:
zero-heap streaming RFC 5280 §7.1 DN canonicalization cursor matching `Ref.WebPki.nextCanonByte`
(linked by `Proofs.Ref.WebPki.canonStream_eq_normalizeDirBytes` to full `normalizeDirBytesAux`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem load_cell8_ro {ro : RoState} {p : BitVec 64} {v : BitVec 8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell8 p v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i8 p = some v := by
  unfold cell8 at hm
  exact loadVal_roLoadMem_of_mem (loadVal_cell (t := i8) (by decide) hm)

/-- Canonical FrameCalc V2.9 WP proof for `asym_next_canon_byte`. -/
public theorem asym_next_canon_byte_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymNextCanonByteSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_next_canon_byte_body a m Q X := by
  rintro ⟨sPtr, posPtr, startedPtr, outBPtr, ⟨⟩⟩ m Q X
    ⟨cbs, pos, started, bs, R, hbsLen, hposLe, hmAll, hFr, hPost⟩
  unfold Func.wpRoInd asym_next_canon_byte_body
  have hLenFit : bs.length < 2 ^ 64 := hbsLen ▸ cbs.len.isLt
  have hLdPos0 : loadVal (roLoadMem ro.mem m) i64 posPtr = some pos :=
    load_cell64_ro (by fperm hmAll)
  have hLdSt0 : loadVal (roLoadMem ro.mem m) i8 startedPtr = some started :=
    load_cell8_ro (by fperm hmAll)
  refine ⟨pos, hLdPos0, ?_⟩
  let st' : BitVec 8 := if started = 0#8 then 1#8 else started
  let p0N : Nat :=
    if !(started != 0#8) then skipSpacesFrom (bs.length - pos.toNat) bs pos.toNat else pos.toNat
  have hp0Le : p0N ≤ bs.length := by
    have hbd : ∀ fuel k, k ≤ bs.length → skipSpacesFrom fuel bs k ≤ bs.length := by
      intro fuel; induction fuel with
      | zero => intro k hk; exact hk
      | succ f ih =>
        intro k hk; dsimp only [skipSpacesFrom]; split
        · rename_i hget
          have hlt : k < bs.length := Nat.lt_of_not_ge fun hge => by
            rw [List.getElem?_eq_none hge] at hget; cases hget
          exact ih (k + 1) (by omega)
        · exact hk
    dsimp only [p0N]; split
    · exact hbd _ _ hposLe
    · exact hposLe
  -- Outer join `Js` after optional leading-space skip: enters with `p = p0N`, `started = st'`.
  refine wpRoInd_join_group
    (fun r mj => r.1 = BitVec.ofNat 64 p0N ∧
      (Eq (cbs.At sPtr) ⋆ cell64 posPtr pos ⋆ cell8 startedPtr st' ⋆ region outBPtr 1 ⋆ R) mj ∧
      WebPkiFrameBytesReadable ro mj R cbs.data bs)
    ?_ ?_
  · rintro _ ⟨p0Bv, ⟨⟩⟩ m1 ⟨hp0Eq, hm1, hFr1⟩; subst hp0Eq
    simp only [Blocks.get]
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32, i64]
    have hLdData1 : loadVal (roLoadMem ro.mem m1) i64 sPtr = some cbs.data :=
      load_cbs_data_ro (by fperm hm1)
    have hLdLen1 : loadVal (roLoadMem ro.mem m1) i64 (sPtr + 8#64) = some cbs.len :=
      load_cbs_len_ro (by fperm hm1)
    have hbsMem1 : BytesReadable ro m1 cbs.data bs :=
      webPkiFrameBytesReadable_to_bytesReadable (by fperm hm1 :
        ((Eq (cbs.At sPtr) ⋆ cell64 posPtr pos ⋆ cell8 startedPtr st' ⋆ region outBPtr 1) ⋆ R) m1)
        hFr1
    have hLdByte1 : ∀ (i : Nat) (hi : i < bs.length),
        loadVal (roLoadMem ro.mem m1) i8 (cbs.data + BitVec.ofNat 64 i) =
          some (bs[i]'hi).toBitVec :=
      fun i hi => load_byte_of_bytesReadable hbsMem1 hi hLenFit
    refine ⟨cbs.len, hLdLen1, ?_⟩
    have hUge : cbs.len.ule (BitVec.ofNat 64 p0N) = decide (bs.length ≤ p0N) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p0N < 2 ^ 64), hbsLen]
    rw [hUge]
    by_cases hEnd : bs.length ≤ p0N
    · have hgetNone : bs[p0N]? = none := List.getElem?_eq_none hEnd
      have hStepNone : nextCanonByte bs pos.toNat (started != 0#8) = (none, p0N, true) := by
        unfold nextCanonByte; change (match bs[p0N]? with | none => _ | some _ => _) = _
        rw [hgetNone]
      refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true hEnd).symm.trans hf) (by decide)⟩
      obtain ⟨hsPos, hm2⟩ := store_cell64 (BitVec.ofNat 64 p0N) (by fperm hm1 :
        (cell64 posPtr pos ⋆ (Eq (cbs.At sPtr) ⋆ cell8 startedPtr st' ⋆ region outBPtr 1 ⋆ R)) m1)
      refine ⟨hsPos, ?_⟩
      rw [hStepNone] at hPost; dsimp only at hPost
      exact hPost _ (by fperm hm2)
    · have hp0Lt : p0N < bs.length := by omega
      have hgetSome : bs[p0N]? = some (bs[p0N]'hp0Lt) := List.getElem?_eq_getElem hp0Lt
      let c := bs[p0N]'hp0Lt
      refine ⟨fun ht => absurd ((decide_eq_false hEnd).symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cbs.data, hLdData1, c.toBitVec, hLdByte1 p0N hp0Lt, ?_⟩
      by_cases hsp : c = 0x20
      · have hEq32 : decide (BitVec.setWidth 32 c.toBitVec = 32) = true := by rw [hsp]; decide
        refine ⟨fun _ => ?_, fun hf => absurd (hEq32.symm.trans hf) (by decide)⟩
        -- Inner loop skipping interior/trailing spaces starting at `p0N`
        rintro ⟨JSp, ⟨⟩⟩ hJSp
        have hSkipLoop : ∀ fuel k, k ≤ bs.length → bs.length - k ≤ fuel →
            skipSpacesFrom (bs.length - k) bs k = skipSpacesFrom (bs.length - p0N) bs p0N →
            JSp (BitVec.ofNat 64 k, ()) m1 := by
          intro fuel
          induction fuel with
          | zero =>
            intro k hk hfl hSkEq
            have hkeq : k = bs.length := by omega
            subst hkeq
            apply hJSp.1 (BitVec.ofNat 64 bs.length, ()) m1
            dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
              CmpOp.evalBits, i8, i32, i64]
            rintro ⟨JEx, ⟨⟩⟩ hJEx
            have hExGo : JEx () m1 := by
              apply hJEx.1 () m1
              dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                liftCmp, CmpOp.evalBits, i8, i32, i64]
              obtain ⟨hsPos, hm2⟩ := store_cell64 (BitVec.ofNat 64 bs.length) (by fperm hm1 :
                (cell64 posPtr pos ⋆ (Eq (cbs.At sPtr) ⋆ cell8 startedPtr st' ⋆
                  region outBPtr 1 ⋆ R)) m1)
              have hLdLen2 : loadVal (roLoadMem ro.mem _) i64 (sPtr + 8#64) = some cbs.len :=
                load_cbs_len_ro (by fperm hm2)
              have hUge2 : cbs.len.ule (BitVec.ofNat 64 bs.length) = true := by
                simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenFit,
                  decide_eq_true_eq]
                omega
              have hP1 : skipSpacesFrom (bs.length - p0N) bs p0N = bs.length := by
                rw [← hSkEq, Nat.sub_self]; rfl
              have hStep : nextCanonByte bs pos.toNat (started != 0#8) =
                  (none, bs.length, true) := by
                unfold nextCanonByte
                change (match bs[p0N]? with | none => _ | some _ => _) = _
                rw [hgetSome]
                change (if c == 0x20 then
                  (if decide (skipSpacesFrom (bs.length - p0N) bs p0N ≥ bs.length) then
                    (none, skipSpacesFrom (bs.length - p0N) bs p0N, true)
                  else (some 0x20, skipSpacesFrom (bs.length - p0N) bs p0N, true)) else _) = _
                rw [hsp, hP1]; simp
              rw [hStep] at hPost; dsimp only at hPost
              refine ⟨hsPos, cbs.len, hLdLen2, fun _ => hPost _ (by fperm hm2),
                fun hf => absurd (hUge2.symm.trans hf) (by decide)⟩
            have hUltF : (BitVec.ofNat 64 bs.length).ult cbs.len = false := by
              simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenFit,
                decide_eq_false_iff_not]
              omega
            exact ⟨cbs.len, hLdLen1, fun ht => absurd (hUltF.symm.trans ht) (by decide),
              fun _ => hExGo⟩
          | succ f ih =>
            intro k hk hfl hSkEq
            apply hJSp.1 (BitVec.ofNat 64 k, ()) m1
            dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
              CmpOp.evalBits, i8, i32, i64]
            rintro ⟨JEx, ⟨⟩⟩ hJEx
            have hExGo : bs[k]? ≠ some 0x20 → JEx () m1 := by
              intro hne20
              have hP1 : skipSpacesFrom (bs.length - p0N) bs p0N = k := by
                rw [← hSkEq]
                cases hsub : bs.length - k with
                | zero => rfl
                | succ m' =>
                  dsimp only [skipSpacesFrom]; split
                  · rename_i heq; exact absurd heq hne20
                  · rfl
              apply hJEx.1 () m1
              dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                liftCmp, CmpOp.evalBits, i8, i32, i64]
              obtain ⟨hsPos, hm2⟩ := store_cell64 (BitVec.ofNat 64 k) (by fperm hm1 :
                (cell64 posPtr pos ⋆ (Eq (cbs.At sPtr) ⋆ cell8 startedPtr st' ⋆
                  region outBPtr 1 ⋆ R)) m1)
              have hLdLen2 : loadVal (roLoadMem ro.mem _) i64 (sPtr + 8#64) = some cbs.len :=
                load_cbs_len_ro (by fperm hm2)
              refine ⟨hsPos, cbs.len, hLdLen2, ?_⟩
              have hUge2 : cbs.len.ule (BitVec.ofNat 64 k) = decide (bs.length ≤ k) := by
                simp only [BitVec.ule, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), hbsLen]
              rw [hUge2]
              by_cases hkEnd : bs.length ≤ k
              · have hStep : nextCanonByte bs pos.toNat (started != 0#8) = (none, k, true) := by
                  unfold nextCanonByte
                  change (match bs[p0N]? with | none => _ | some _ => _) = _
                  rw [hgetSome]
                  change (if c == 0x20 then
                    (if decide (skipSpacesFrom (bs.length - p0N) bs p0N ≥ bs.length) then
                      (none, skipSpacesFrom (bs.length - p0N) bs p0N, true)
                    else (some 0x20, skipSpacesFrom (bs.length - p0N) bs p0N, true)) else _) = _
                  rw [hsp, hP1]; simp [hkEnd]
                rw [hStep] at hPost; dsimp only at hPost
                exact ⟨fun _ => hPost _ (by fperm hm2),
                  fun hf => absurd ((decide_eq_true hkEnd).symm.trans hf) (by decide)⟩
              · have hStep : nextCanonByte bs pos.toNat (started != 0#8) =
                    (some 0x20, k, true) := by
                  unfold nextCanonByte
                  change (match bs[p0N]? with | none => _ | some _ => _) = _
                  rw [hgetSome]
                  change (if c == 0x20 then
                    (if decide (skipSpacesFrom (bs.length - p0N) bs p0N ≥ bs.length) then
                      (none, skipSpacesFrom (bs.length - p0N) bs p0N, true)
                    else (some 0x20, skipSpacesFrom (bs.length - p0N) bs p0N, true)) else _) = _
                  rw [hsp, hP1]; simp [hkEnd]
                rw [hStep] at hPost; dsimp only at hPost
                refine ⟨fun ht => absurd ((decide_eq_false hkEnd).symm.trans ht) (by decide),
                  fun _ => ?_⟩
                obtain ⟨ob0, hm2o⟩ := region_to_cell8 (by fperm hm2 :
                  (region outBPtr 1 ⋆ (cell64 posPtr (BitVec.ofNat 64 k) ⋆ Eq (cbs.At sPtr) ⋆
                    cell8 startedPtr st' ⋆ R)) _)
                obtain ⟨hsOb, hm3⟩ := store_cell (t := i8) (0x20#8) (by decide) hm2o
                rw [show BitVec.setWidth 8 (32 : BitVec 32) = 0x20#8 from rfl]
                exact ⟨hsOb, hPost _ (by fperm hm3)⟩
            refine ⟨cbs.len, hLdLen1, ?_⟩
            by_cases hkLt : k < bs.length
            · have hUltT : (BitVec.ofNat 64 k).ult cbs.len = true := by
                simp only [BitVec.ult, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), decide_eq_true_eq]
                omega
              refine ⟨fun _ => ?_, fun hf => absurd (hUltT.symm.trans hf) (by decide)⟩
              let ck := bs[k]'hkLt
              refine ⟨cbs.data, hLdData1, ck.toBitVec, hLdByte1 k hkLt, ?_⟩
              by_cases hck : ck = 0x20
              · have hEqT : decide (BitVec.setWidth 32 ck.toBitVec = 32) = true := by
                  rw [hck]; decide
                refine ⟨fun _ => ?_, fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
                have hStepSk : skipSpacesFrom (bs.length - (k + 1)) bs (k + 1) =
                    skipSpacesFrom (bs.length - p0N) bs p0N := by
                  rw [← hSkEq, show bs.length - k = (bs.length - (k + 1)) + 1 by omega]
                  dsimp only [skipSpacesFrom]
                  rw [List.getElem?_eq_getElem hkLt]
                  change _ = (match some ck with | some 0x20 => _ | _ => _)
                  rw [hck]; rfl
                rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq k (by omega)]
                exact ih (k + 1) (by omega) (by omega) hStepSk
              · have hEqF : decide (BitVec.setWidth 32 ck.toBitVec = 32) = false := by
                  rw [decide_eq_false_iff_not]; intro h
                  exact hck ((bv8_zext32_eq_iff ck 0x20).mp h)
                refine ⟨fun ht => absurd (hEqF.symm.trans ht) (by decide), fun _ => ?_⟩
                exact hExGo (by
                  rw [List.getElem?_eq_getElem hkLt]
                  intro heq; exact hck (Option.some.inj heq))
            · have hUltF : (BitVec.ofNat 64 k).ult cbs.len = false := by
                simp only [BitVec.ult, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), decide_eq_false_iff_not]
                omega
              exact ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide),
                fun _ => hExGo (by rw [List.getElem?_eq_none (by omega)]; intro h; cases h)⟩
        exact hSkipLoop (bs.length - p0N) p0N hp0Le (Nat.le_refl _) rfl
      · have hNe32 : decide (BitVec.setWidth 32 c.toBitVec = 32) = false := by
          rw [decide_eq_false_iff_not]; intro h; exact hsp ((bv8_zext32_eq_iff c 0x20).mp h)
        refine ⟨fun ht => absurd (hNe32.symm.trans ht) (by decide), fun _ => ?_⟩
        have hStep : nextCanonByte bs pos.toNat (started != 0#8) =
            (some (asciiLower c), p0N + 1, true) := by
          unfold nextCanonByte
          change (match bs[p0N]? with | none => _ | some _ => _) = _
          rw [hgetSome]
          change (if c == 0x20 then _ else (some (asciiLower c), p0N + 1, true)) = _
          simp only [show (c == 0x20) = false from beq_eq_false_iff_ne.mpr hsp,
            Bool.false_eq_true, ↓reduceIte]
        rw [hStep] at hPost; dsimp only at hPost
        rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq p0N (by omega)]
        obtain ⟨hsPos, hm2⟩ := store_cell64 (BitVec.ofNat 64 (p0N + 1)) (by fperm hm1 :
          (cell64 posPtr pos ⋆ (Eq (cbs.At sPtr) ⋆ cell8 startedPtr st' ⋆
            region outBPtr 1 ⋆ R)) m1)
        refine ⟨hsPos, ?_⟩
        rintro ⟨JLow, ⟨⟩⟩ hJLow
        have hLowGo : ∀ v : BitVec 8, v = (asciiLower c).toBitVec →
            JLow (v, ()) (storeMem m1 i64 posPtr (BitVec.ofNat 64 (p0N + 1))) := by
          intro v hv; subst hv
          apply hJLow.1 ((asciiLower c).toBitVec, ()) _
          dsimp only [wpRoInd, vals, Arg.val]
          obtain ⟨ob0, hm2o⟩ := region_to_cell8 (by fperm hm2 :
            (region outBPtr 1 ⋆ (cell64 posPtr (BitVec.ofNat 64 (p0N + 1)) ⋆ Eq (cbs.At sPtr) ⋆
              cell8 startedPtr st' ⋆ R)) _)
          obtain ⟨hsOb, hm3⟩ := store_cell (t := i8) (asciiLower c).toBitVec (by decide) hm2o
          exact ⟨hsOb, hPost _ (by fperm hm3)⟩
        have hge : (65 : BitVec 32).ule (BitVec.setWidth 32 c.toBitVec) = decide (0x41 ≤ c.toNat) :=
          by simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
            show (65 : BitVec 32).toNat = 0x41 from rfl, UInt8.toNat_toBitVec]
        have hle : (BitVec.setWidth 32 c.toBitVec).ule (90 : BitVec 32) = decide (c.toNat ≤ 0x5a) :=
          by simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
            show (90 : BitVec 32).toNat = 0x5a from rfl, UInt8.toNat_toBitVec]
        rw [hge]
        by_cases h1 : 0x41 ≤ c.toNat
        · refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true h1).symm.trans hf) (by decide)⟩
          rw [hle]
          by_cases h2 : c.toNat ≤ 0x5a
          · refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true h2).symm.trans hf) (by decide)⟩
            have hbv : BitVec.setWidth 8 (BitVec.setWidth 32 c.toBitVec + 32) =
                (asciiLower c).toBitVec := by
              rw [show asciiLower c = c + 0x20 by simp [asciiLower, h1, h2]]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_setWidth, BitVec.toNat_add,
                Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec,
                show (32 : BitVec 32).toNat = 32 from rfl, UInt8.toNat_add,
                show (0x20 : UInt8).toNat = 32 from rfl]
              omega
            exact hLowGo _ hbv
          · refine ⟨fun ht => absurd ((decide_eq_false h2).symm.trans ht) (by decide), fun _ => ?_⟩
            have hlow : asciiLower c = c := by
              unfold asciiLower
              simp [show (decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x5a)) = false by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega]
            exact hLowGo _ (by rw [hlow])
        · refine ⟨fun ht => absurd ((decide_eq_false h1).symm.trans ht) (by decide), fun _ => ?_⟩
          have hlow : asciiLower c = c := by
            unfold asciiLower
            simp [show (decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x5a)) = false by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega]
          exact hLowGo _ (by rw [hlow])
  · intro J hJ
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32, i64]
    refine ⟨started, hLdSt0, ?_⟩
    have hLdData0 : loadVal (roLoadMem ro.mem m) i64 sPtr = some cbs.data :=
      load_cbs_data_ro (by fperm hmAll)
    have hLdLen0 : loadVal (roLoadMem ro.mem m) i64 (sPtr + 8#64) = some cbs.len :=
      load_cbs_len_ro (by fperm hmAll)
    have hbsMem0 : BytesReadable ro m cbs.data bs :=
      webPkiFrameBytesReadable_to_bytesReadable (by fperm hmAll :
        ((Eq (cbs.At sPtr) ⋆ cell64 posPtr pos ⋆ cell8 startedPtr started ⋆
          region outBPtr 1) ⋆ R) m) hFr
    have hLdByte0 : ∀ (i : Nat) (hi : i < bs.length),
        loadVal (roLoadMem ro.mem m) i8 (cbs.data + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec :=
      fun i hi => load_byte_of_bytesReadable hbsMem0 hi hLenFit
    by_cases hst0 : started = 0#8
    · subst hst0
      have hp0Eq : p0N = skipSpacesFrom (bs.length - pos.toNat) bs pos.toNat := by
        simp [p0N]
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      rintro ⟨J0, ⟨⟩⟩ hJ0
      have hLeadLoop : ∀ fuel k, k ≤ bs.length → bs.length - k ≤ fuel →
          skipSpacesFrom (bs.length - k) bs k = p0N →
          J0 (BitVec.ofNat 64 k, ()) m := by
        intro fuel
        induction fuel with
        | zero =>
          intro k hk hfl hSkEq
          have hkeq : k = bs.length := by omega
          subst hkeq
          have hp0Is : p0N = bs.length := by rw [← hSkEq, Nat.sub_self]; rfl
          apply hJ0.1 (BitVec.ofNat 64 bs.length, ()) m
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
            CmpOp.evalBits, i8, i32, i64]
          rintro ⟨JEx, ⟨⟩⟩ hJEx
          have hExGo : JEx () m := by
            apply hJEx.1 () m
            dsimp only [wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i8, i32]
            obtain ⟨hsSt, hm1⟩ := store_cell (t := i8) (1#8) (by decide) (by fperm hmAll :
              (cell8 startedPtr 0#8 ⋆ (Eq (cbs.At sPtr) ⋆ cell64 posPtr pos ⋆
                region outBPtr 1 ⋆ R)) m)
            have hFr1 : WebPkiFrameBytesReadable ro
                (storeMem m i8 startedPtr 1#8) R cbs.data bs := by
              rcases hFr with hRam | ⟨hDisj, R_ro, hRo⟩
              · exact Or.inl hRam
              · exact Or.inr ⟨storeMem_inter_eq_empty_of_disjoint hDisj hsSt, R_ro, hRo⟩
            rw [show BitVec.setWidth 8 (1 : BitVec 32) = 1#8 from rfl]
            refine ⟨hsSt, hJ (BitVec.ofNat 64 bs.length, ()) _
              ⟨by rw [hp0Is], by dsimp only [st']; simp only [↓reduceIte]; fperm hm1, hFr1⟩⟩
          have hUltF : (BitVec.ofNat 64 bs.length).ult cbs.len = false := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenFit,
              decide_eq_false_iff_not]
            omega
          exact ⟨cbs.len, hLdLen0, fun ht => absurd (hUltF.symm.trans ht) (by decide),
            fun _ => hExGo⟩
        | succ f ih =>
          intro k hk hfl hSkEq
          apply hJ0.1 (BitVec.ofNat 64 k, ()) m
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
            CmpOp.evalBits, i8, i32, i64]
          rintro ⟨JEx, ⟨⟩⟩ hJEx
          have hExGo : bs[k]? ≠ some 0x20 → JEx () m := by
            intro hne20
            have hp0Is : p0N = k := by
              rw [← hSkEq]
              cases hsub : bs.length - k with
              | zero => rfl
              | succ m' =>
                dsimp only [skipSpacesFrom]; split
                · rename_i heq; exact absurd heq hne20
                · rfl
            apply hJEx.1 () m
            dsimp only [wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i8, i32]
            obtain ⟨hsSt, hm1⟩ := store_cell (t := i8) (1#8) (by decide) (by fperm hmAll :
              (cell8 startedPtr 0#8 ⋆ (Eq (cbs.At sPtr) ⋆ cell64 posPtr pos ⋆
                region outBPtr 1 ⋆ R)) m)
            have hFr1 : WebPkiFrameBytesReadable ro
                (storeMem m i8 startedPtr 1#8) R cbs.data bs := by
              rcases hFr with hRam | ⟨hDisj, R_ro, hRo⟩
              · exact Or.inl hRam
              · exact Or.inr ⟨storeMem_inter_eq_empty_of_disjoint hDisj hsSt, R_ro, hRo⟩
            rw [show BitVec.setWidth 8 (1 : BitVec 32) = 1#8 from rfl]
            exact ⟨hsSt, hJ (BitVec.ofNat 64 k, ()) _
              ⟨by rw [hp0Is], by dsimp only [st']; simp only [↓reduceIte]; fperm hm1, hFr1⟩⟩
          refine ⟨cbs.len, hLdLen0, ?_⟩
          by_cases hkLt : k < bs.length
          · have hUltT : (BitVec.ofNat 64 k).ult cbs.len = true := by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), decide_eq_true_eq]
              omega
            refine ⟨fun _ => ?_, fun hf => absurd (hUltT.symm.trans hf) (by decide)⟩
            let ck := bs[k]'hkLt
            refine ⟨cbs.data, hLdData0, ck.toBitVec, hLdByte0 k hkLt, ?_⟩
            by_cases hck : ck = 0x20
            · have hEqT : decide (BitVec.setWidth 32 ck.toBitVec = 32) = true := by
                rw [hck]; decide
              refine ⟨fun _ => ?_, fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
              have hStepSk : skipSpacesFrom (bs.length - (k + 1)) bs (k + 1) = p0N := by
                rw [← hSkEq, show bs.length - k = (bs.length - (k + 1)) + 1 by omega]
                dsimp only [skipSpacesFrom]
                rw [List.getElem?_eq_getElem hkLt]
                change _ = (match some ck with | some 0x20 => _ | _ => _)
                rw [hck]; rfl
              rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq k (by omega)]
              exact ih (k + 1) (by omega) (by omega) hStepSk
            · have hEqF : decide (BitVec.setWidth 32 ck.toBitVec = 32) = false := by
                rw [decide_eq_false_iff_not]; intro h
                exact hck ((bv8_zext32_eq_iff ck 0x20).mp h)
              exact ⟨fun ht => absurd (hEqF.symm.trans ht) (by decide),
                fun _ => hExGo (by
                  rw [List.getElem?_eq_getElem hkLt]
                  intro heq; exact hck (Option.some.inj heq))⟩
          · have hUltF : (BitVec.ofNat 64 k).ult cbs.len = false := by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), decide_eq_false_iff_not]
              omega
            exact ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide),
              fun _ => hExGo (by rw [List.getElem?_eq_none (by omega)]; intro h; cases h)⟩
      have hPosBv : pos = BitVec.ofNat 64 pos.toNat := by simp
      rw [hPosBv]
      exact hLeadLoop (bs.length - pos.toNat) pos.toNat hposLe (Nat.le_refl _) hp0Eq.symm
    · have hstNe : decide (BitVec.setWidth 32 started = 0) = false := by
        rw [decide_eq_false_iff_not]; intro h
        exact hst0 ((bv8_zext32_eq_iff (UInt8.ofBitVec started) 0).mp h |> congrArg UInt8.toBitVec)
      have hp0Eq : p0N = pos.toNat := by
        dsimp only [p0N]
        have hne : (started != 0#8) = true := bne_iff_ne.mpr hst0
        simp [hne]
      have hst'Eq : st' = started := by simp [st', hst0]
      refine ⟨fun ht => absurd (hstNe.symm.trans ht) (by decide), fun _ => ?_⟩
      exact hJ (pos, ()) m ⟨by rw [hp0Eq]; simp, by rw [hst'Eq]; exact hmAll, hFr⟩

#assert_std3 asym_next_canon_byte_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
