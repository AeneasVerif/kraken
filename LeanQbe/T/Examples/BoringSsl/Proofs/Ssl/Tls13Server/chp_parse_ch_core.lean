/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `chp_parse_ch_core`
(`Proofs.Ssl.Tls13Server.chp_parse_ch_core`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open scoped LeanQbe.T.FC

private theorem chpScanCiphersFrom_fuel_mono (bs : List UInt8) (off len : Nat) :
    ∀ f1 f2 i mask, len - i ≤ f1 → len - i ≤ f2 →
      chpScanCiphersFrom bs off len f1 i mask = chpScanCiphersFrom bs off len f2 i mask := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 i mask h1 _
    have hge : ¬ i < len := by omega
    cases f2 <;> simp [chpScanCiphersFrom, hge]
  | succ k1 ih =>
    intro f2 i mask h1 h2
    by_cases hlt : i < len
    · cases f2 with
      | zero => omega
      | succ k2 =>
        simp only [chpScanCiphersFrom, hlt, ↓reduceIte]
        exact ih k2 (i + 2) _ (by omega) (by omega)
    · cases f2 <;> simp [chpScanCiphersFrom, hlt]

private def chpParseChCoreTail (body sid : List UInt8) (chosen : BitVec 16)
    (badComp : Bool) (pos3 : Nat) : ChCoreRes :=
  if pos3 == body.length then .err (-70#32)
  else if pos3 + 2 > body.length then .err (-50#32)
  else
    let extsLen := (beU16 body pos3).toNat
    let pos4 := pos3 + 2
    if pos4 + extsLen != body.length then .err (-50#32)
    else match chpParseExtsPure ((body.drop pos4).take extsLen) with
      | .err e => .err e
      | .ok f0 f1 f2 f3 ox op =>
        if (f0 &&& 2#8) == 0#8 then .err (-70#32)
        else if badComp then .err (-47#32)
        else if chosen == 0#16 then .err (-40#32)
        else if f2 == 0#8 then .err (-109#32)
        else if (f2 &&& 2#8) == 0#8 then .err (-40#32)
        else if (f1 &&& 1#8) == 0#8 then .err (-109#32)
        else if (f1 &&& 6#8) == 0#8 then .err (-40#32)
        else if f3 == 0#8 then .err (-109#32)
        else .ok chosen sid f1 ox op

private theorem chpParseChCorePure_eq_tail (body : List UInt8) (h42 : ¬ body.length < 42)
    (hver : ¬ beU16 body 0 < 0x0300#16)
    (hSidLe : (body.getD 34 0).toNat ≤ 32)
    (hPos0Fit : 35 + (body.getD 34 0).toNat + 2 ≤ body.length)
    (hCsGe2 : 2 ≤ (beU16 body (35 + (body.getD 34 0).toNat)).toNat)
    (hCsEv : (beU16 body (35 + (body.getD 34 0).toNat)).toNat % 2 = 0)
    (hCsFit : 35 + (body.getD 34 0).toNat + 2 +
      (beU16 body (35 + (body.getD 34 0).toNat)).toNat + 1 ≤ body.length)
    (hCompPos : 0 < (body.getD (35 + (body.getD 34 0).toNat + 2 +
      (beU16 body (35 + (body.getD 34 0).toNat)).toNat) 0).toNat)
    (hCompFit : 35 + (body.getD 34 0).toNat + 2 +
      (beU16 body (35 + (body.getD 34 0).toNat)).toNat + 1 +
      (body.getD (35 + (body.getD 34 0).toNat + 2 +
        (beU16 body (35 + (body.getD 34 0).toNat)).toNat) 0).toNat ≤ body.length) :
    let sidLen := (body.getD 34 0).toNat
    let pos0 := 35 + sidLen
    let sid := (body.drop 35).take sidLen
    let csLen := (beU16 body pos0).toNat
    let pos1 := pos0 + 2
    let chosen := chpSelectCipher (chpScanCiphersFrom body pos1 csLen csLen 0 0#8)
    let pos2 := pos1 + csLen
    let compLen := (body.getD pos2 0).toNat
    let badComp := compLen != 1 || body.getD (pos2 + 1) 0 != 0
    let pos3 := pos2 + 1 + compLen
    chpParseChCorePure body = chpParseChCoreTail body sid chosen badComp pos3 := by
  dsimp only
  unfold chpParseChCorePure chpParseChCoreTail
  have h1 : (decide ((body.getD 34 0).toNat > 32) ||
      decide (35 + (body.getD 34 0).toNat + 2 > body.length)) = false := by
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  have h2 : (decide ((beU16 body (35 + (body.getD 34 0).toNat)).toNat < 2) ||
      ((beU16 body (35 + (body.getD 34 0).toNat)).toNat % 2 != 0) ||
      decide (35 + (body.getD 34 0).toNat + 2 +
        (beU16 body (35 + (body.getD 34 0).toNat)).toNat + 1 > body.length)) = false := by
    rw [decide_eq_false (by omega), hCsEv, decide_eq_false (by omega)]; rfl
  have h3 : (((body.getD (35 + (body.getD 34 0).toNat + 2 +
        (beU16 body (35 + (body.getD 34 0).toNat)).toNat) 0).toNat == 0) ||
      decide (35 + (body.getD 34 0).toNat + 2 +
        (beU16 body (35 + (body.getD 34 0).toNat)).toNat + 1 +
        (body.getD (35 + (body.getD 34 0).toNat + 2 +
          (beU16 body (35 + (body.getD 34 0).toNat)).toNat) 0).toNat > body.length)) = false := by
    rw [beq_false_of_ne (by omega), decide_eq_false (by omega)]; rfl
  rw [ite_eq_right h42, ite_eq_right hver]
  change (if (decide ((body.getD 34 0).toNat > 32) ||
      decide (35 + (body.getD 34 0).toNat + 2 > body.length)) = true then _ else _) = _
  rw [h1, ite_eq_right (by decide)]
  change (if (decide ((beU16 body (35 + (body.getD 34 0).toNat)).toNat < 2) ||
      ((beU16 body (35 + (body.getD 34 0).toNat)).toNat % 2 != 0) ||
      decide (35 + (body.getD 34 0).toNat + 2 +
        (beU16 body (35 + (body.getD 34 0).toNat)).toNat + 1 > body.length)) = true
      then _ else _) = _
  rw [h2, ite_eq_right (by decide)]
  change (if (((body.getD (35 + (body.getD 34 0).toNat + 2 +
        (beU16 body (35 + (body.getD 34 0).toNat)).toNat) 0).toNat == 0) ||
      decide (35 + (body.getD 34 0).toNat + 2 +
        (beU16 body (35 + (body.getD 34 0).toNat)).toNat + 1 +
        (body.getD (35 + (body.getD 34 0).toNat + 2 +
          (beU16 body (35 + (body.getD 34 0).toNat)).toNat) 0).toNat > body.length)) = true
      then _ else _) = _
  rw [h3, ite_eq_right (by decide)]; rfl

private theorem region71_split65 (p : BitVec 64) :
    region p 71 = (region p 65 ⋆ region (p + 65#64) 6) :=
  region_split (n1 := 65) (n2 := 6) (by decide)

private theorem region6_of_zeros (p : BitVec 64) :
    Eq ((List.replicate 6 (0 : UInt8)).At p) =
      (cell (t := i8) p 0#8 ⋆ cell (t := i8) (p + 1#64) 0#8 ⋆ cell (t := i8) (p + 2#64) 0#8 ⋆
       cell (t := i8) (p + 3#64) 0#8 ⋆ cell (t := i8) (p + 4#64) 0#8 ⋆
       cell (t := i8) (p + 5#64) 0#8) := by
  have hfl : ([[0], [0], [0], [0], [0], [0]] : List (List UInt8)).flatten =
      List.replicate 6 (0 : UInt8) := rfl
  change bytes p (List.replicate 6 0) = _
  rw [← hfl, ← bytesList_eq p _ (by decide)]
  dsimp only [bytesList]
  simp only [List.length_singleton, cell_i8_eq_bytes, BitVec.add_assoc, sep_emp, sep_assoc,
    show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
    show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
    show (3#64 : BitVec 64) + 1#64 = 4#64 from rfl,
    show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl]
  rfl

private theorem sidPost_to_sidReg (outSidPtr : BitVec 64) (sid : List UInt8)
    (hsidLe : sid.length ≤ 32) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((if outSidPtr = 0#64 then emp
            else Eq (sid.At outSidPtr) ⋆
              region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆ F) m) :
    ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ F) m := by
  by_cases h0 : outSidPtr = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    have hsp : region outSidPtr 32 =
        (region outSidPtr sid.length ⋆
          region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) := by
      conv => lhs; rw [show (32 : Nat) = sid.length + (32 - sid.length) by omega]
      exact region_split (n1 := sid.length) (n2 := 32 - sid.length) (by omega)
    rw [hsp]; framecalc using hm

private theorem flags_to_region6 (p : BitVec 64) (f0 f1 f2 f3 f4 f5 : BitVec 8)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i8) p f0 ⋆ cell (t := i8) (p + 1#64) f1 ⋆ cell (t := i8) (p + 2#64) f2 ⋆
      cell (t := i8) (p + 3#64) f3 ⋆ cell (t := i8) (p + 4#64) f4 ⋆
      cell (t := i8) (p + 5#64) f5 ⋆ F) m) :
    (region p 6 ⋆ F) m := by
  have hsum : ([1, 1, 1, 1, 1, 1] : List Nat).sum = 6 := by decide
  rw [← hsum, ← regionList_eq p _ (by decide)]
  dsimp only [regionList]
  simp only [sep_emp, BitVec.add_assoc,
    show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
    show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
    show (3#64 : BitVec 64) + 1#64 = 4#64 from rfl,
    show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl]
  framecalc using hm

private theorem region1_elim_core {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 1 ⋆ F) m) : ∃ b : BitVec 8, (cell (t := i8) p b ⋆ F) m := by
  obtain ⟨bs, hbs, hm⟩ := region_sep_elim h
  match bs, hbs with
  | [b], _ =>
    change (bytes p [b] ⋆ F) m at hm
    rw [← cell_i8_eq_bytes] at hm; exact ⟨b.toBitVec, hm⟩

private theorem bv_zext_toNat {w : Nat} (hw : w ≤ 64) (x : BitVec w) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hw))]

private theorem bv8_and_zext32_eq_zero_iff (x k : BitVec 8) :
    (BitVec.setWidth 32 x &&& BitVec.setWidth 32 k) = 0#32 ↔ (x &&& k) = 0#8 := by
  constructor <;> intro h <;> apply BitVec.eq_of_toNat_eq <;> (
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth,
      show (0#32 : BitVec 32).toNat = 0 from rfl, show (0#8 : BitVec 8).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 8 < 2 ^ 32)),
      Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by decide : 2 ^ 8 < 2 ^ 32))] at h1 ⊢
    exact h1)

private theorem bv8_zext32_eq_zero_iff (x : BitVec 8) :
    BitVec.setWidth 32 x = 0#32 ↔ x = 0#8 := by
  have h := bv8_and_zext32_eq_zero_iff x 0xff#8
  have hx : x &&& 0xff#8 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0xff#8 : BitVec 8).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  have hx32 : BitVec.setWidth 32 x &&& BitVec.setWidth 32 0xff#8 = BitVec.setWidth 32 x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth,
      show (BitVec.setWidth 32 0xff#8).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 8 < 2 ^ 32)),
      Nat.mod_eq_of_lt x.isLt]
  rw [hx, hx32] at h; exact h

private theorem bv16_zext32_eq_iff (a b : BitVec 16) :
    BitVec.setWidth 32 a = BitVec.setWidth 32 b ↔ a = b := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 16 < 2 ^ 32)),
      Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 16 < 2 ^ 32))] at h1
    exact h1
  · intro h; rw [h]

private theorem load_byte_getD {ro : RoState} {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {off : Nat} (hfit : off < bs.length) (hmax : bs.length < 2 ^ 64)
    (hbr : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) = some (bs.getD off 0).toBitVec := by
  simp only [List.getD, List.getElem?_eq_getElem hfit, Option.getD_some]
  exact load_byte_readable hfit hmax hbr

private theorem join_group_core {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {as : List Ty} {Q : Post rs} {X : XPost}
    {body : Tup Cont [as] → Tup Val as → Expr Val Cont rs}
    {entry : Tup Cont [as] → Expr Val Cont rs} {m : Mem 64}
    (P : Tup Val as → Mem 64 → Prop)
    (hbody : ∀ (Js : Tup Cont [as]) xs m', P xs m' → wpRoInd ro Γ Ψ Q X (body Js xs) m')
    (hentry : ∀ (Js : Tup Cont [as]), (∀ xs m', P xs m' → Js.fst xs m') →
      wpRoInd ro Γ Ψ Q X (entry Js) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil) entry) m := by
  dsimp only [wpRoInd]; intro Js hc
  exact hentry Js fun xs m' hP => hc.1 xs m' (hbody Js xs m' hP)

private theorem sep_eq_frame_core {P F : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ F) m) :
    ∃ mF, F mF ∧ (P ⋆ Eq mF) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨m2, h2, sep_iff.mpr ⟨m1, m2, hu, hd, h1, rfl⟩⟩

private theorem sep_of_eq_frame_core {P F : Mem 64 → Prop} {m mF : Mem 64}
    (hF : F mF) (h : (P ⋆ Eq mF) m) : (P ⋆ F) m := by
  obtain ⟨m1, _, hu, hd, h1, rfl⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, mF, hu, hd, h1, hF⟩

private theorem inter_ro_empty_of_reg_upd_core {a : BitVec 64} {n : Nat} {m0 m1 mF r : Mem 64}
    (h0 : (region a n ⋆ Eq mF) m0) (h1 : (region a n ⋆ Eq mF) m1)
    (hd : m0.inter r = ∅) : m1.inter r = ∅ := by
  obtain ⟨m0a, _, hu0, _, ⟨b0, hb0, rfl⟩, rfl⟩ := sep_iff.mp h0
  obtain ⟨m1a, _, hu1, _, ⟨b1, hb1, rfl⟩, rfl⟩ := sep_iff.mp h1
  rw [← hu1]
  exact inter_union_empty
    (at_inter_empty_of_len_eq (hb0.trans hb1.symm) (inter_of_union_left (hu0 ▸ hd)))
    (inter_of_union_right (hu0 ▸ hd))

private theorem step_jnz_false_core {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {b : Bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64}
    (hb : b = false) (hk : wpRoInd ro Γ Ψ Q X e2 m) :
    wpRoInd ro Γ Ψ Q X (.jnz (Arg.var b) e1 e2) m := by
  rw [hb]; dsimp only [wpRoInd, Arg.val]; exact ⟨fun h => Bool.noConfusion h, fun _ => hk⟩

private theorem step_jnz_true_core {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {b : Bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64}
    (hb : b = true) (hk : wpRoInd ro Γ Ψ Q X e1 m) :
    wpRoInd ro Γ Ψ Q X (.jnz (Arg.var b) e1 e2) m := by
  rw [hb]; dsimp only [wpRoInd, Arg.val]; exact ⟨fun _ => hk, fun h => Bool.noConfusion h⟩

private theorem step_u16_core {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pArg : Arg Val i64} {bodyPtr : BitVec 64}
    {body : List UInt8} {off : Nat} {k : Tup Val [i16] → Expr Val Cont rs} {m : Mem 64}
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro))
    (hp : pArg.val = bodyPtr + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ body.length) (hMax : body.length < 2 ^ 64)
    (hBr : BytesReadable ro m bodyPtr body)
    (hk : wpRoInd ro Γ Ψ Q X (k (beU16 body off, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64]) (bs := [i16]) "chp_u16" (pArg, ()) k) m :=
  ⟨fun r m' => r = (beU16 body off, ()) ∧ m' = m, X,
   hU16 _ m _ X ⟨_, _, by rw [hp]; exact bytesReadable_of_two hfit hMax hBr,
     ⟨by simp [beU16], rfl⟩⟩,
   fun r m' ⟨hr, hm'⟩ => by subst hm'; rw [hr]; exact hk, fun _ _ _ _ h => h⟩

private theorem step_store_byte_ro_core {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {aArg : Arg Val i64} {vArg : Arg Val i8}
    {a0 : BitVec 64} {v0 : BitVec 8} {k : Expr Val Cont rs}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (ha : aArg.val = a0) (hv : vArg.val = v0) (hm : (region a0 1 ⋆ Rest) m)
    (hk : ∀ m', (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      (cell (t := i8) a0 v0 ⋆ Rest) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i8) vArg aArg k) m := by
  obtain ⟨mF, hRest, hmF⟩ := sep_eq_frame_core hm
  obtain ⟨b, hcell⟩ := region1_elim_core hmF
  have hst := store_cell (t := i8) (a := aArg.val) (v := vArg.val) (by decide)
    (by rw [ha]; exact hcell)
  have hcell' : (cell (t := i8) a0 v0 ⋆ Eq mF) (storeMem m i8 aArg.val vArg.val) := by
    rw [← ha, ← hv]; exact hst.2
  refine ⟨hst.1, hk _ (fun hd => inter_ro_empty_of_reg_upd_core (a := a0) (n := 1) (mF := mF)
    hmF (by framecalc using hcell') hd) (sep_of_eq_frame_core hRest hcell')⟩

private theorem step_store_i64_reg_ro_core {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {a v a0 v0 : BitVec 64}
    {k : Expr Val Cont rs} {Rest : Mem 64 → Prop} {m : Mem 64}
    (ha : a = a0) (hv : v = v0) (hm : (region a0 8 ⋆ Rest) m)
    (hk : ∀ m', (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      (cell64 a0 v0 ⋆ Rest) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  subst ha; subst hv
  obtain ⟨mF, hRest, hmF⟩ := sep_eq_frame_core hm
  clear hm
  sym =>
    fstep
    ftactic =>
      rename_i m' hm'
      exact hk m' (fun hd => inter_ro_empty_of_reg_upd_core (a := a) (n := 8) (mF := mF)
        hmF (by framecalc using hm') hd) (sep_of_eq_frame_core hRest hm')

private theorem core_pre_unpack (ro : RoState) (bodyPtr outSidPtr outSidLenPtr outXPtr
    outP256FlagsPtr : BitVec 64) (body : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i32])
    (hBody : match chpParseChCorePure body with
      | .err code =>
        ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ region outSidLenPtr 8 ⋆
         (if outXPtr = 0#64 then emp else region outXPtr 32) ⋆ region outP256FlagsPtr 71 ⋆ R) m ∧
        BytesReadableDisj ro R m bodyPtr body ∧
        ∀ m', ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ region outSidLenPtr 8 ⋆
          (if outXPtr = 0#64 then emp else region outXPtr 32) ⋆
          region outP256FlagsPtr 71 ⋆ R) m' → Q (code, ()) m'
      | .ok cipher sid grpBits ox op =>
        ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ region outSidLenPtr 8 ⋆
         (if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32) ⋆
         region outP256FlagsPtr 71 ⋆ R) m ∧
        BytesReadableDisj ro R m bodyPtr body ∧
        ∀ f0 f2 f3 m',
          ((if outSidPtr = 0#64 then emp
            else Eq (sid.At outSidPtr) ⋆
              region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
           cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
           (if outXPtr = 0#64 then emp
            else match ox with | some x => Eq (x.At outXPtr) | none => emp) ⋆
           (if outP256FlagsPtr = 0#64 then region outP256FlagsPtr 65
            else match op with
              | some p => Eq (p.At outP256FlagsPtr)
              | none => region outP256FlagsPtr 65) ⋆
           cell (t := i8) (outP256FlagsPtr + 65#64) f0 ⋆
           cell (t := i8) (outP256FlagsPtr + 66#64) grpBits ⋆
           cell (t := i8) (outP256FlagsPtr + 67#64) f2 ⋆
           cell (t := i8) (outP256FlagsPtr + 68#64) f3 ⋆
           cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
           cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆ R) m' →
          Q (BitVec.setWidth 32 cipher, ()) m') :
    let sidReg := if outSidPtr = 0#64 then emp else region outSidPtr 32
    let xPre : Mem 64 → Prop :=
      match chpParseChCorePure body with
      | .err _ => if outXPtr = 0#64 then emp else region outXPtr 32
      | .ok _ _ _ ox _ => if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32
    (sidReg ⋆ region outSidLenPtr 8 ⋆ xPre ⋆ region outP256FlagsPtr 71 ⋆ R) m ∧
    BytesReadableDisj ro R m bodyPtr body ∧
    (∀ code mc, chpParseChCorePure body = .err code →
      (sidReg ⋆ region outSidLenPtr 8 ⋆ xPre ⋆ region outP256FlagsPtr 71 ⋆ R) mc →
      Q (code, ()) mc) := by
  dsimp only
  cases hres : chpParseChCorePure body with
  | err code =>
    rw [hres] at hBody
    refine ⟨hBody.1, hBody.2.1, fun c mc hc hmc => ?_⟩
    cases hc; exact hBody.2.2 mc hmc
  | ok cipher sid grpBits ox op =>
    rw [hres] at hBody
    exact ⟨hBody.1, hBody.2.1, fun _ _ hc => nomatch hc⟩

private theorem core_zero_step_app (p k : BitVec 64) (hkLt : k.toNat < 6)
    (hk1 : (k + 1#64).toNat = k.toNat + 1) :
    Eq ((List.replicate (k + 1#64).toNat (0 : UInt8)).At p) =
      (Eq ((List.replicate k.toNat (0 : UInt8)).At p) ⋆ cell (t := i8) (p + k) 0#8) := by
  rw [hk1, List.replicate_succ']
  change bytes _ _ = _
  rw [← bytes_append_eq _ _ _ (by simp; omega), List.length_replicate,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, cell_i8_eq_bytes]
  rfl

private theorem core_step_exts_err {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {bodyPtr outXPtr outP256FlagsPtr : BitVec 64}
    {extBs : List UInt8} {pos4 : Nat} {ecode : BitVec 32}
    {eArg lArg fArg : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {xPre Rest : Mem 64 → Prop} {mz : Mem 64}
    (hExts : Γ.Has "chp_parse_exts" (chpParseExtsSpec ro))
    (he : eArg.val = bodyPtr + BitVec.ofNat 64 pos4)
    (hl : lArg.val.toNat = extBs.length) (hMax : extBs.length + 65540 < 2 ^ 64)
    (hf : fArg.val = outP256FlagsPtr + 65#64)
    (hExRes : chpParseExtsPure extBs 0#8 0#8 0#8 0#8 = .err ecode)
    (hxEq : xPre = (if outXPtr = 0#64 then emp else region outXPtr 32))
    (hmz : (xPre ⋆ region outP256FlagsPtr 65 ⋆
      Eq ((List.replicate 6 (0 : UInt8)).At (outP256FlagsPtr + 65#64)) ⋆ Rest) mz)
    (hBr : ∀ F, BytesReadableDisj ro (F ⋆ Rest) mz (bodyPtr + BitVec.ofNat 64 pos4) extBs)
    (hk : ∀ m4, (xPre ⋆ region outP256FlagsPtr 65 ⋆
      region (outP256FlagsPtr + 65#64) 6 ⋆ Rest) m4 →
      wpRoInd ro Γ Ψ Q X (k (ecode, ())) m4) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i32]) "chp_parse_exts"
      (eArg, lArg, Arg.var outXPtr, Arg.var outP256FlagsPtr, fArg, ()) k) mz := by
  let pPreE := if outP256FlagsPtr = 0#64 then emp else region outP256FlagsPtr 65
  let pHoldE := if outP256FlagsPtr = 0#64 then region outP256FlagsPtr 65 else emp
  have hpSpE : region outP256FlagsPtr 65 = (pPreE ⋆ pHoldE) := by
    dsimp only [pPreE, pHoldE]; by_cases h0 : outP256FlagsPtr = 0#64
    · simp [h0, emp_sep]
    · simp [h0, sep_emp]
  rw [region6_of_zeros] at hmz
  refine ⟨fun r m4 => r = (ecode, ()) ∧
    (xPre ⋆ region outP256FlagsPtr 65 ⋆ region (outP256FlagsPtr + 65#64) 6 ⋆ Rest) m4, X,
    hExts _ mz _ X ?_, fun r m4 ⟨hr, hm4⟩ => by rw [hr]; exact hk m4 hm4, fun _ _ _ _ h => h⟩
  dsimp only [vals, chpParseExtsSpec]
  refine ⟨extBs, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, pHoldE ⋆ Rest, hl.symm, by omega, ?_⟩
  change match chpParseExtsPure extBs 0#8 0#8 0#8 0#8 with | _ => _
  rw [hExRes]; dsimp only
  refine ⟨?_, fun _ => by rw [he]; exact hBr pHoldE, fun m' hm' => ⟨rfl, ?_⟩⟩
  · rw [hxEq, hpSpE] at hmz; dsimp only [pPreE] at hmz
    dsimp only [Arg.val] at hf ⊢; rw [hf]; framecalc using hmz
  · rw [hxEq, hpSpE]; dsimp only [pPreE]
    dsimp only [Arg.val] at hf hm'; rw [hf] at hm'; fperm hm'

private def optAt (p : BitVec 64) : Option (List UInt8) → Mem 64 → Prop
  | some bs => Eq (bs.At p)
  | none => emp

private theorem core_step_exts_ok {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {bodyPtr outXPtr outP256FlagsPtr : BitVec 64}
    {extBs : List UInt8} {pos4 : Nat} {f0 f1 f2 f3 : BitVec 8}
    {ox op : Option (List UInt8)} {eArg lArg fArg : Arg Val i64}
    {k : Tup Val [i32] → Expr Val Cont rs} {xPre xHold Rest : Mem 64 → Prop} {mz : Mem 64}
    (hExts : Γ.Has "chp_parse_exts" (chpParseExtsSpec ro))
    (he : eArg.val = bodyPtr + BitVec.ofNat 64 pos4)
    (hl : lArg.val.toNat = extBs.length) (hMax : extBs.length + 65540 < 2 ^ 64)
    (hf : fArg.val = outP256FlagsPtr + 65#64)
    (hExRes : chpParseExtsPure extBs 0#8 0#8 0#8 0#8 = .ok f0 f1 f2 f3 ox op)
    (hxSp : xPre = ((if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32) ⋆ xHold))
    (hmz : (xPre ⋆ region outP256FlagsPtr 65 ⋆
      Eq ((List.replicate 6 (0 : UInt8)).At (outP256FlagsPtr + 65#64)) ⋆ Rest) mz)
    (hBr : ∀ F, BytesReadableDisj ro (F ⋆ Rest) mz (bodyPtr + BitVec.ofNat 64 pos4) extBs)
    (hk : ∀ m4,
      ((if outXPtr = 0#64 then emp else optAt outXPtr ox) ⋆
       (if outP256FlagsPtr = 0#64 then emp else optAt outP256FlagsPtr op) ⋆
       cell (t := i8) (outP256FlagsPtr + 65#64) f0 ⋆
       cell (t := i8) (outP256FlagsPtr + 66#64) f1 ⋆
       cell (t := i8) (outP256FlagsPtr + 67#64) f2 ⋆
       cell (t := i8) (outP256FlagsPtr + 68#64) f3 ⋆
       cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
       cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
       xHold ⋆
       (if outP256FlagsPtr = 0#64 ∨ !op.isSome then region outP256FlagsPtr 65 else emp) ⋆
       Rest) m4 →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m4) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i32]) "chp_parse_exts"
      (eArg, lArg, Arg.var outXPtr, Arg.var outP256FlagsPtr, fArg, ()) k) mz := by
  let pPre := if outP256FlagsPtr = 0#64 ∨ !op.isSome then emp else region outP256FlagsPtr 65
  let pHold := if outP256FlagsPtr = 0#64 ∨ !op.isSome then region outP256FlagsPtr 65 else emp
  have hpSp : region outP256FlagsPtr 65 = (pPre ⋆ pHold) := by
    dsimp only [pPre, pHold]
    cases op <;> by_cases h0 : outP256FlagsPtr = 0#64 <;> simp [h0, emp_sep, sep_emp]
  rw [region6_of_zeros] at hmz
  refine ⟨fun r m4 => r = (1#32, ()) ∧
    ((if outXPtr = 0#64 then emp else optAt outXPtr ox) ⋆
     (if outP256FlagsPtr = 0#64 then emp else optAt outP256FlagsPtr op) ⋆
     cell (t := i8) (outP256FlagsPtr + 65#64) f0 ⋆
     cell (t := i8) (outP256FlagsPtr + 66#64) f1 ⋆
     cell (t := i8) (outP256FlagsPtr + 67#64) f2 ⋆
     cell (t := i8) (outP256FlagsPtr + 68#64) f3 ⋆
     cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
     cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
     xHold ⋆ pHold ⋆ Rest) m4, X,
    hExts _ mz _ X ?_, fun r m4 ⟨hr, hm4⟩ => by rw [hr]; exact hk m4 hm4, fun _ _ _ _ h => h⟩
  dsimp only [vals, chpParseExtsSpec]
  refine ⟨extBs, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, xHold ⋆ pHold ⋆ Rest, hl.symm, by omega, ?_⟩
  simp only [hExRes]
  refine ⟨?_, fun _ => by rw [he]; exact hBr (xHold ⋆ pHold), fun m' hm' => ⟨trivial, ?_⟩⟩
  · rw [hxSp, hpSp] at hmz; dsimp only [pPre] at hmz
    dsimp only [Arg.val] at hf ⊢; rw [hf]; framecalc using hmz
  · dsimp only [Arg.val] at hf hm'; rw [hf] at hm'
    simp only [BitVec.add_assoc,
      show (65#64 : BitVec 64) + 1#64 = 66#64 from rfl,
      show (65#64 : BitVec 64) + 2#64 = 67#64 from rfl,
      show (65#64 : BitVec 64) + 3#64 = 68#64 from rfl,
      show (65#64 : BitVec 64) + 4#64 = 69#64 from rfl,
      show (65#64 : BitVec 64) + 5#64 = 70#64 from rfl] at hm'
    cases ox <;> cases op <;> simp only [optAt] at hm' ⊢ <;> fperm hm'

private theorem core_xHold_split (body : List UInt8) (outXPtr : BitVec 64)
    (ox : Option (List UInt8))
    (hSameOx : ∀ c s g oxF opF, chpParseChCorePure body = .ok c s g oxF opF → oxF = ox) :
    let xPre : Mem 64 → Prop :=
      match chpParseChCorePure body with
      | .err _ => if outXPtr = 0#64 then emp else region outXPtr 32
      | .ok _ _ _ ox' _ => if outXPtr = 0#64 ∨ !ox'.isSome then emp else region outXPtr 32
    let xHold : Mem 64 → Prop :=
      match chpParseChCorePure body with
      | .err _ => if outXPtr = 0#64 ∨ ox.isSome then emp else region outXPtr 32
      | .ok _ _ _ _ _ => emp
    xPre = ((if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32) ⋆ xHold) := by
  dsimp only
  cases hres : chpParseChCorePure body with
  | err _ =>
    by_cases h0 : outXPtr = 0#64 <;> cases ox <;> simp [h0, emp_sep, sep_emp]
  | ok c s g oxF opF =>
    have hEq := hSameOx c s g oxF opF hres; subst hEq; simp [sep_emp]

private theorem core_collapse_err_after (outSidPtr outSidLenPtr outXPtr outP256FlagsPtr : BitVec 64)
    (sid : List UInt8) (f0 f1 f2 f3 : BitVec 8) (ox op : Option (List UInt8))
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hm4 : ((if outXPtr = 0#64 then emp else optAt outXPtr ox) ⋆
      (if outP256FlagsPtr = 0#64 then emp else optAt outP256FlagsPtr op) ⋆
      cell (t := i8) (outP256FlagsPtr + 65#64) f0 ⋆
      cell (t := i8) (outP256FlagsPtr + 66#64) f1 ⋆
      cell (t := i8) (outP256FlagsPtr + 67#64) f2 ⋆
      cell (t := i8) (outP256FlagsPtr + 68#64) f3 ⋆
      cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
      cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
      (if outXPtr = 0#64 ∨ ox.isSome then emp else region outXPtr 32) ⋆
      (if outP256FlagsPtr = 0#64 ∨ !op.isSome then region outP256FlagsPtr 65 else emp) ⋆
      (if outSidPtr = 0#64 then emp
       else Eq (sid.At outSidPtr) ⋆
         region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
      cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m4)
    (hSidLe : sid.length ≤ 32)
    (hOxLen : ∀ x, ox = some x → x.length = 32)
    (hOpLen : ∀ p, op = some p → p.length = 65) :
    ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ region outSidLenPtr 8 ⋆
     (if outXPtr = 0#64 then emp else region outXPtr 32) ⋆ region outP256FlagsPtr 71 ⋆ R) m4 := by
  have h1 := flags_to_region6 (outP256FlagsPtr + 65#64) f0 f1 f2 f3
    (if ox.isSome then 1#8 else 0#8) (if op.isSome then 1#8 else 0#8) (by
      simp only [BitVec.add_assoc,
        show (65#64 : BitVec 64) + 1#64 = 66#64 from rfl,
        show (65#64 : BitVec 64) + 2#64 = 67#64 from rfl,
        show (65#64 : BitVec 64) + 3#64 = 68#64 from rfl,
        show (65#64 : BitVec 64) + 4#64 = 69#64 from rfl,
        show (65#64 : BitVec 64) + 5#64 = 70#64 from rfl]
      fperm hm4)
  have h2 := sidPost_to_sidReg outSidPtr sid hSidLe (by fperm h1)
  rw [region71_split65]
  cases ox with
  | none =>
    cases op with
    | none =>
      by_cases h0x : outXPtr = 0#64 <;> by_cases h0p : outP256FlagsPtr = 0#64 <;>
        simp [optAt, h0x, h0p] at h2 ⊢ <;> framecalc using h2
    | some p2 =>
      have hpL := hOpLen p2 rfl
      by_cases h0x : outXPtr = 0#64 <;> by_cases h0p : outP256FlagsPtr = 0#64 <;>
        simp [optAt, h0x, h0p] at h2 ⊢ <;> framecalc using h2
  | some x =>
    have hxL := hOxLen x rfl
    cases op with
    | none =>
      by_cases h0x : outXPtr = 0#64 <;> by_cases h0p : outP256FlagsPtr = 0#64 <;>
        simp [optAt, h0x, h0p] at h2 ⊢ <;> framecalc using h2
    | some p2 =>
      have hpL := hOpLen p2 rfl
      by_cases h0x : outXPtr = 0#64 <;> by_cases h0p : outP256FlagsPtr = 0#64 <;>
        simp [optAt, h0x, h0p] at h2 ⊢ <;> framecalc using h2

private def optAtOrReg65 (p : BitVec 64) : Option (List UInt8) → Mem 64 → Prop
  | some bs => Eq (bs.At p)
  | none => region p 65

private theorem core_ok_pack (outSidPtr outSidLenPtr outXPtr outP256FlagsPtr : BitVec 64)
    (sid : List UInt8) (f0 f1 f2 f3 : BitVec 8) (ox op : Option (List UInt8))
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hm4 : ((if outXPtr = 0#64 then emp else optAt outXPtr ox) ⋆
      (if outP256FlagsPtr = 0#64 then emp else optAt outP256FlagsPtr op) ⋆
      cell (t := i8) (outP256FlagsPtr + 65#64) f0 ⋆
      cell (t := i8) (outP256FlagsPtr + 66#64) f1 ⋆
      cell (t := i8) (outP256FlagsPtr + 67#64) f2 ⋆
      cell (t := i8) (outP256FlagsPtr + 68#64) f3 ⋆
      cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
      cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
      emp ⋆
      (if outP256FlagsPtr = 0#64 ∨ !op.isSome then region outP256FlagsPtr 65 else emp) ⋆
      (if outSidPtr = 0#64 then emp
       else Eq (sid.At outSidPtr) ⋆
         region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
      cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m4) :
    ((if outSidPtr = 0#64 then emp
      else Eq (sid.At outSidPtr) ⋆
        region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
     cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
     (if outXPtr = 0#64 then emp else optAt outXPtr ox) ⋆
     (if outP256FlagsPtr = 0#64 then region outP256FlagsPtr 65
      else optAtOrReg65 outP256FlagsPtr op) ⋆
     cell (t := i8) (outP256FlagsPtr + 65#64) f0 ⋆
     cell (t := i8) (outP256FlagsPtr + 66#64) f1 ⋆
     cell (t := i8) (outP256FlagsPtr + 67#64) f2 ⋆
     cell (t := i8) (outP256FlagsPtr + 68#64) f3 ⋆
     cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
     cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆ R) m4 := by
  by_cases h0p : outP256FlagsPtr = 0#64 <;> cases op <;>
    simp only [optAt, optAtOrReg65, h0p, Option.isSome, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, or_true, or_false, or_self, ↓reduceIte] at hm4 ⊢ <;>
    framecalc using hm4

private theorem core_sid_memcpy_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {bodyPtr outSidPtr : BitVec 64}
    {body : List UInt8} {sidLen : Nat} {Rest R : Mem 64 → Prop} {m : Mem 64}
    {JsSid : Tup Cont [[]]}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hSidLe : sidLen ≤ 32) (hFit : 35 + sidLen ≤ body.length) (hMax : body.length < 2 ^ 64)
    (hSid64 : (BitVec.setWidth 64 (body.getD 34 0).toBitVec).toNat = sidLen)
    (hm0 : ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ Rest ⋆ R) m)
    (hBr0 : BytesReadableDisj ro R m bodyPtr body)
    (hJSid : ∀ m1, (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      ((if outSidPtr = 0#64 then emp
        else Eq (((body.drop 35).take sidLen).At outSidPtr) ⋆
          region (outSidPtr + BitVec.ofNat 64 sidLen) (32 - sidLen)) ⋆ Rest ⋆ R) m1 →
      JsSid.fst () m1) :
    let sidBv := BitVec.setWidth 64 (body.getD 34 0).toBitVec
    wpRoInd ro Γ Ψ Q X
      (.jnz (Arg.var (BitVec.ult 0#64 sidBv))
        (.jnz (Arg.var (outSidPtr != 0#64))
          (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
            (Arg.var outSidPtr, Arg.var (bodyPtr + BitVec.signExtend 64 (35 : BitVec 32)),
              Arg.var sidBv, ())
            (fun _ => .jump JsSid.fst ()))
          (.jump JsSid.fst ()))
        (.jump JsSid.fst ())) m := by
  let sid := (body.drop 35).take sidLen
  have hSidL : sid.length = sidLen := by rw [List.length_take, List.length_drop]; omega
  by_cases hsz : sidLen = 0
  · refine step_jnz_false_core (by rw [BitVec.ult, hSid64, hsz]; rfl) ?_
    refine hJSid m id ?_
    by_cases h0 : outSidPtr = 0#64
    · simp only [h0, ↓reduceIte] at hm0 ⊢; exact hm0
    · simp only [h0, hsz, ↓reduceIte, BitVec.add_zero, Nat.sub_zero, List.take_zero] at hm0 ⊢
      change ((bytes outSidPtr [] ⋆ region outSidPtr 32) ⋆ Rest ⋆ R) m
      rw [bytes_nil_eq_emp, emp_sep]; exact hm0
  · have hPos : 0 < sidLen := Nat.pos_of_ne_zero hsz
    refine step_jnz_true_core (by
      rw [BitVec.ult, hSid64, show (0#64 : BitVec 64).toNat = 0 from rfl]
      exact decide_eq_true hPos) ?_
    by_cases h0 : outSidPtr = 0#64
    · refine step_jnz_false_core (by simp [h0]) ?_
      refine hJSid m id ?_; simp only [h0, ↓reduceIte] at hm0 ⊢; exact hm0
    · refine step_jnz_true_core (by simp [h0]) ?_
      have hSidSp : region outSidPtr 32 =
          (region outSidPtr sidLen ⋆
            region (outSidPtr + BitVec.ofNat 64 sidLen) (32 - sidLen)) := by
        conv => lhs; rw [show (32 : Nat) = sidLen + (32 - sidLen) by omega]
        exact region_split (n1 := sidLen) (n2 := 32 - sidLen) (by omega)
      rw [ite_eq_right h0, hSidSp] at hm0
      obtain ⟨mRestS, hRestS, hmRegS, hStepS⟩ := sep_preserve_ro_disj
        (roMem := ro.mem) (q := outSidPtr) (n := sidLen) (by fperm hm0)
      have hBrSid : BytesReadableDisj ro (Eq mRestS) m (bodyPtr + 35#64) sid := by
        have hSl := bytesReadableDisj_slice (off := 35) (n := sidLen) (by omega) hMax hBr0
        rcases hSl with hL | ⟨hd0, R_ro, hro⟩
        · left; intro mr hmr; subst hmr
          obtain ⟨mP, mR, hu, hd, _, hR⟩ := sep_iff.mp
            (show ((region (outSidPtr + BitVec.ofNat 64 sidLen) (32 - sidLen) ⋆ Rest) ⋆ R) mRestS by
              fperm hRestS)
          obtain ⟨R', hR'⟩ := hL mR hR
          exact ⟨Eq mP ⋆ R', by
            have h1 := sep_iff.mpr ⟨mP, mR, hu, hd, rfl, hR'⟩; fperm h1⟩
        · exact Or.inr ⟨hd0, R_ro, hro⟩
      refine ⟨fun _ m1 => (Eq (sid.At outSidPtr) ⋆ Eq mRestS) m1, X,
        hMemcpy _ m _ X (Or.inr (Or.inr ⟨sid, Eq mRestS, by dsimp only [Arg.val]; omega,
          by dsimp only [Arg.val]; rw [hSid64]; exact hmRegS,
          by simp only [show BitVec.signExtend 64 (35 : BitVec 32) = 35#64 from rfl]; exact hBrSid,
          fun _ hm' => hm'⟩)),
        fun ⟨⟩ m1 hm1 => ?_, fun _ _ _ _ h => h⟩
      dsimp only at hm1
      obtain ⟨hm1Full, hD1⟩ := hStepS sid m1 hSidL hm1
      exact hJSid m1 hD1 (by rw [ite_eq_right h0]; fperm hm1Full)

private c0_subexpr! coreTailSub from chp_parse_ch_core_body at
  [to_jnz, jnzF, after_call "chp_u16", to_jnz, jnzF, to_load, loadSkip,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_store, storeSkip,
   after_call "chp_u16", to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_load, loadSkip,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]

set_option maxHeartbeats 400000 in
private theorem core_tail_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro))
    (hExts : Γ.Has "chp_parse_exts" (chpParseExtsSpec ro))
    (bodyPtr bodyLen outSidPtr outSidLenPtr outXPtr outP256FlagsPtr pos2Bv compLen64 : BitVec 64)
    (chosen : BitVec 16) (bc32 : BitVec 32)
    (body sid : List UInt8) (sidLen pos2 pos3 : Nat) (badComp : Bool)
    (R : Mem 64 → Prop) (m m2 : Mem 64) (Q : Post [i32]) (X : XPost)
    (hbl : body.length = bodyLen.toNat) (hMax : body.length < 2 ^ 64)
    (hSidLe : sidLen ≤ 32) (hSidL : sid.length = sidLen)
    (hCompFit : pos3 ≤ body.length) (hPos3Small : pos3 < 100000)
    (hPos2Bv : pos2Bv = BitVec.ofNat 64 pos2)
    (hPos3Bv : (BitVec.ofNat 64 pos2 + (1 : BitVec 64)) + compLen64 = BitVec.ofNat 64 pos3)
    (hbc32 : bc32 = if badComp then 1#32 else 0#32)
    (hTail0 : chpParseChCorePure body = chpParseChCoreTail body sid chosen badComp pos3)
    (hDm2 : m.inter ro.mem = ∅ → m2.inter ro.mem = ∅)
    (hBr0 : BytesReadableDisj ro R m bodyPtr body)
    (hBr2 : BytesReadable ro m2 bodyPtr body)
    (hm2 : ((if outSidPtr = 0#64 then emp
             else Eq (sid.At outSidPtr) ⋆
               region (outSidPtr + BitVec.ofNat 64 sidLen) (32 - sidLen)) ⋆
            cell64 outSidLenPtr (BitVec.ofNat 64 sidLen) ⋆
            (match chpParseChCorePure body with
             | .err _ => if outXPtr = 0#64 then emp else region outXPtr 32
             | .ok _ _ _ ox _ =>
               if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32) ⋆
            region outP256FlagsPtr 71 ⋆ R) m2)
    (hErr2 : ∀ code, chpParseChCorePure body = .err code → Q (code, ()) m2)
    (hErrExit : ∀ code mc, chpParseChCorePure body = .err code →
      ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ region outSidLenPtr 8 ⋆
       (match chpParseChCorePure body with
        | .err _ => if outXPtr = 0#64 then emp else region outXPtr 32
        | .ok _ _ _ ox _ =>
          if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32) ⋆
       region outP256FlagsPtr 71 ⋆ R) mc → Q (code, ()) mc)
    (hBody : match chpParseChCorePure body with
      | .err code =>
        ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ region outSidLenPtr 8 ⋆
         (if outXPtr = 0#64 then emp else region outXPtr 32) ⋆ region outP256FlagsPtr 71 ⋆ R) m ∧
        BytesReadableDisj ro R m bodyPtr body ∧
        ∀ m', ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ region outSidLenPtr 8 ⋆
          (if outXPtr = 0#64 then emp else region outXPtr 32) ⋆
          region outP256FlagsPtr 71 ⋆ R) m' → Q (code, ()) m'
      | .ok cipher sid grpBits ox op =>
        ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆ region outSidLenPtr 8 ⋆
         (if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32) ⋆
         region outP256FlagsPtr 71 ⋆ R) m ∧
        BytesReadableDisj ro R m bodyPtr body ∧
        ∀ f0 f2 f3 m',
          ((if outSidPtr = 0#64 then emp
            else Eq (sid.At outSidPtr) ⋆
              region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
           cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
           (if outXPtr = 0#64 then emp
            else match ox with | some x => Eq (x.At outXPtr) | none => emp) ⋆
           (if outP256FlagsPtr = 0#64 then region outP256FlagsPtr 65
            else match op with
              | some p => Eq (p.At outP256FlagsPtr)
              | none => region outP256FlagsPtr 65) ⋆
           cell (t := i8) (outP256FlagsPtr + 65#64) f0 ⋆
           cell (t := i8) (outP256FlagsPtr + 66#64) grpBits ⋆
           cell (t := i8) (outP256FlagsPtr + 67#64) f2 ⋆
           cell (t := i8) (outP256FlagsPtr + 68#64) f3 ⋆
           cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
           cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆ R) m' →
          Q (BitVec.setWidth 32 cipher, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (coreTailSub bodyPtr bodyLen outXPtr outP256FlagsPtr chosen pos2Bv compLen64 bc32) m2 := by
  dsimp only [coreTailSub]
  let sidPost : Mem 64 → Prop :=
    if outSidPtr = 0#64 then emp
    else Eq (sid.At outSidPtr) ⋆ region (outSidPtr + BitVec.ofNat 64 sidLen) (32 - sidLen)
  let xPre : Mem 64 → Prop :=
    match chpParseChCorePure body with
    | .err _ => if outXPtr = 0#64 then emp else region outXPtr 32
    | .ok _ _ _ ox _ => if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32
  unfold chpParseChCoreTail at hTail0
  by_cases hNoExts : pos3 = body.length
  · rw [show (pos3 == body.length) = true by simp [hNoExts], ite_eq_left rfl] at hTail0
    fsteps_straight
    refine step_jnz_true_core (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
      rw [hPos2Bv, hPos3Bv, show bodyLen = BitVec.ofNat 64 body.length from
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMax, hbl]),
        hNoExts]; exact decide_eq_true rfl) ?_
    fsteps_straight; exact hErr2 (-70#32) hTail0
  · rw [show (pos3 == body.length) = false by simp [beq_eq_false_iff_ne, hNoExts],
      ite_eq_right (by decide)] at hTail0
    fsteps_straight
    refine step_jnz_false_core (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
      rw [hPos2Bv, hPos3Bv]
      exact decide_eq_false (fun h => hNoExts (by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← hbl] at this
        exact this))) ?_
    by_cases hExTrunc : pos3 + 2 > body.length
    · rw [ite_eq_left hExTrunc] at hTail0
      fsteps_straight
      refine step_jnz_true_core (by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
        rw [hPos2Bv, hPos3Bv, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega : pos3 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : pos3 + 2 < 2 ^ 64)]
        exact decide_eq_true (by omega)) ?_
      fsteps_straight; exact hErr2 (-50#32) hTail0
    · rw [ite_eq_right hExTrunc] at hTail0
      fsteps_straight
      refine step_jnz_false_core (by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
        rw [hPos2Bv, hPos3Bv, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega : pos3 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : pos3 + 2 < 2 ^ 64)]
        exact decide_eq_false (by omega)) ?_
      fsteps_straight
      refine step_u16_core hU16 (off := pos3)
        (by dsimp only [lift2, Arg.val]; rw [hPos2Bv, hPos3Bv]) (by omega) hMax hBr2 ?_
      let extsLen := (beU16 body pos3).toNat
      have hExLt : extsLen < 65536 := (beU16 body pos3).isLt
      have hEx64 : (BitVec.setWidth 64 (beU16 body pos3)).toNat = extsLen :=
        bv_zext_toNat (by decide) _
      let pos4 := pos3 + 2
      have hPos4Bv : BitVec.ofNat 64 pos3 + (2 : BitVec 64) = BitVec.ofNat 64 pos4 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, pos4,
          show (2 : BitVec 64).toNat = 2 from rfl]; omega
      dsimp only at hTail0
      by_cases hExNe : pos4 + extsLen ≠ body.length
      · rw [show (pos4 + extsLen != body.length) = true from bne_iff_ne.mpr hExNe,
          ite_eq_left rfl] at hTail0
        fsteps_straight
        refine step_jnz_true_core (by
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
          rw [hPos2Bv, hPos3Bv, hPos4Bv]
          exact decide_eq_true (fun h => hExNe (by
            have := congrArg BitVec.toNat h
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, hEx64,
              Nat.mod_eq_of_lt (by omega : pos4 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : pos4 + extsLen < 2 ^ 64), ← hbl] at this
            exact this))) ?_
        fsteps_straight; exact hErr2 (-50#32) hTail0
      · have hExEqL : pos4 + extsLen = body.length := Classical.not_not.mp hExNe
        rw [show (pos4 + extsLen != body.length) = false by simp [hExEqL],
          ite_eq_right (by decide)] at hTail0
        fsteps_straight
        refine step_jnz_false_core (by
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
          rw [hPos2Bv, hPos3Bv, hPos4Bv]
          have hEq : BitVec.ofNat 64 pos4 + BitVec.setWidth 64 (beU16 body pos3) =
              bodyLen := BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, hEx64,
              Nat.mod_eq_of_lt (by omega : pos4 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : pos4 + extsLen < 2 ^ 64), ← hbl]; omega)
          rw [hEq]; exact decide_eq_false (by simp)) ?_
        have hm2Sp : (sidPost ⋆ cell64 outSidLenPtr (BitVec.ofNat 64 sidLen) ⋆
            xPre ⋆ region outP256FlagsPtr 65 ⋆ region (outP256FlagsPtr + 65#64) 6 ⋆ R) m2 := by
          dsimp only [sidPost, xPre]
          rw [region71_split65 outP256FlagsPtr] at hm2; framecalc using hm2
        let ZInv : Nat → Tup Val [i64] → Mem 64 → Prop := fun nz (k, ()) mz =>
          k.toNat ≤ 6 ∧ nz = 6 - k.toNat ∧ (m.inter ro.mem = ∅ → mz.inter ro.mem = ∅) ∧
          (sidPost ⋆ cell64 outSidLenPtr (BitVec.ofNat 64 sidLen) ⋆ xPre ⋆
           region outP256FlagsPtr 65 ⋆
           Eq ((List.replicate k.toNat (0 : UInt8)).At (outP256FlagsPtr + 65#64)) ⋆
           region (outP256FlagsPtr + 65#64 + k) (6 - k.toNat) ⋆ R) mz
        fsteps_straight
        refine wpRoInd_loop_group _ _ ZInv ?_ (fun JsZ hJZ => by
          fsteps_straight
          exact hJZ 6 (0#64, ()) m2 ⟨by decide, rfl, hDm2, by
            rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.replicate_zero,
              BitVec.add_zero]
            change (_ ⋆ _ ⋆ _ ⋆ _ ⋆ bytes _ [] ⋆ _ ⋆ _) m2
            rw [bytes_nil_eq_emp]; framecalc using hm2Sp⟩)
        rintro JsZ nz ⟨k, ⟨⟩⟩ mz hRecZ ⟨hkLe, rfl, hDmZ, hmz⟩
        by_cases hkLt : k.toNat < 6
        · have hsp1 : region (outP256FlagsPtr + 65#64 + k) (6 - k.toNat) =
              (region (outP256FlagsPtr + 65#64 + k) 1 ⋆
               region (outP256FlagsPtr + 65#64 + k + 1#64) (6 - (k.toNat + 1))) := by
            conv => lhs; rw [show 6 - k.toNat = 1 + (6 - (k.toNat + 1)) by omega]
            exact region_split (n1 := 1) (n2 := 6 - (k.toNat + 1)) (by omega)
          rw [hsp1] at hmz
          have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          fsteps_straight
          refine step_jnz_true_core (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, show (6 : BitVec 64).toNat = 6 from rfl]
            exact decide_eq_true hkLt) ?_
          fsteps_straight
          refine step_store_byte_ro_core (a0 := outP256FlagsPtr + 65#64 + k) (v0 := 0#8)
            (by dsimp only [lift2, Arg.val]; rfl) rfl (by fperm hmz)
            fun mz' hDmZStep hmz' => ?_
          fsteps_straight
          refine hRecZ (6 - (k + 1#64).toNat) (k + 1#64, ()) mz' (by omega)
            ⟨by omega, rfl, fun hd => hDmZStep (hDmZ hd), ?_⟩
          rw [core_zero_step_app (outP256FlagsPtr + 65#64) k hkLt hk1, hk1,
            show outP256FlagsPtr + 65#64 + (k + 1#64) =
              outP256FlagsPtr + 65#64 + k + 1#64 by simp only [BitVec.add_assoc]]
          fperm hmz'
        · have hk6 : k.toNat = 6 := by omega
          rw [hk6, Nat.sub_self, region_zero] at hmz
          let extBs := (body.drop pos4).take extsLen
          have hExtL : extBs.length = extsLen := by
            rw [List.length_take, List.length_drop]; omega
          have hBrExt : ∀ F, BytesReadableDisj ro (F ⋆ (sidPost ⋆
              cell64 outSidLenPtr (BitVec.ofNat 64 sidLen) ⋆ R)) mz
              (bodyPtr + BitVec.ofNat 64 pos4) extBs := fun F => by
            have hSl := bytesReadableDisj_slice (off := pos4) (n := extsLen)
              (by omega) hMax (by rcases hBr0 with hL | ⟨hd0, R_ro, hro⟩
                                  · exact Or.inl hL
                                  · exact Or.inr ⟨hDmZ hd0, R_ro, hro⟩)
            have hW := bytesReadableDisj_weaken_frame
              (P := F ⋆ sidPost ⋆ cell64 outSidLenPtr (BitVec.ofNat 64 sidLen)) hSl
            rcases hW with hL | hR
            · left; intro mr hmr
              obtain ⟨R', hR'⟩ := hL mr (by fperm hmr)
              exact ⟨R', hR'⟩
            · exact Or.inr hR
          fsteps_straight
          refine step_jnz_false_core (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, show (6 : BitVec 64).toNat = 6 from rfl]
            exact decide_eq_false hkLt) ?_
          fsteps_straight
          cases hExRes : chpParseExtsPure extBs 0#8 0#8 0#8 0#8 with
          | err ecode =>
            rw [hExRes] at hTail0
            have hEpr := chpParseExtsGo_props extBs extBs.length 0 [] 0#8 0#8 0#8 0#8
              none none (fun _ h => nomatch h) (fun _ h => nomatch h)
            unfold chpParseExtsPure at hExRes; rw [hExRes] at hEpr
            have hene1 : ecode ≠ 1#32 := fun h => by
              subst h; exact absurd hEpr (by decide)
            refine core_step_exts_err (pos4 := pos4) (xPre := xPre) (Rest := sidPost ⋆
                cell64 outSidLenPtr (BitVec.ofNat 64 sidLen) ⋆ R) hExts
              (by dsimp only [lift2, Arg.val]; rw [hPos2Bv, hPos3Bv, hPos4Bv])
              (by dsimp only [Arg.val]; rw [hEx64, hExtL]) (by omega)
              (by dsimp only [lift2, Arg.val]; rfl) hExRes
              (by dsimp only [xPre]; rw [hTail0]) (by fperm hmz) hBrExt fun m4 hm4 => ?_
            fsteps_straight
            refine step_jnz_true_core (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
              exact decide_eq_true hene1) ?_
            fsteps_straight
            have h1 := sidPost_to_sidReg outSidPtr sid (by omega)
              (by rw [hSidL]; fperm hm4)
            exact hErrExit ecode m4 hTail0 (by
              rw [region71_split65]
              change ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆
                region outSidLenPtr 8 ⋆ xPre ⋆
                (region outP256FlagsPtr 65 ⋆ region (outP256FlagsPtr + 65#64) 6) ⋆ R) m4
              framecalc using h1)
          | ok f0 f1 f2 f3 ox op =>
            rw [hExRes] at hTail0; dsimp only at hTail0
            have hSameOx : ∀ c s g oxF opF,
                chpParseChCorePure body = .ok c s g oxF opF → oxF = ox := by
              intro c s g oxF opF hcc; rw [hTail0] at hcc
              repeat (split at hcc; cases hcc)
              cases hcc; rfl
            have hxSp := core_xHold_split body outXPtr ox hSameOx
            refine core_step_exts_ok (pos4 := pos4) (Rest := sidPost ⋆
                cell64 outSidLenPtr (BitVec.ofNat 64 sidLen) ⋆ R) hExts
              (by dsimp only [lift2, Arg.val]; rw [hPos2Bv, hPos3Bv, hPos4Bv])
              (by dsimp only [Arg.val]; rw [hEx64, hExtL]) (by omega)
              (by dsimp only [lift2, Arg.val]; rfl) hExRes hxSp
              (by fperm hmz) hBrExt fun m4 hm4 => ?_
            have hExPr := chpParseExtsGo_props extBs extBs.length 0 [] 0#8 0#8 0#8 0#8
              none none (fun _ h => nomatch h) (fun _ h => nomatch h)
            unfold chpParseExtsPure at hExRes; rw [hExRes] at hExPr
            dsimp only at hExPr
            fsteps_straight
            refine step_jnz_false_core (by decide) ?_
            fsteps_straight
            have hL0 := loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
              (a := outP256FlagsPtr + 65#64) (v := f0) (by decide) (by fperm hm4))
            have hL1 := loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
              (a := outP256FlagsPtr + 65#64 + 1#64) (v := f1) (by decide)
              (by rw [BitVec.add_assoc]; fperm hm4))
            have hL2 := loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
              (a := outP256FlagsPtr + 65#64 + 2#64) (v := f2) (by decide)
              (by rw [BitVec.add_assoc]; fperm hm4))
            have hL3 := loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
              (a := outP256FlagsPtr + 65#64 + 3#64) (v := f3) (by decide)
              (by rw [BitVec.add_assoc]; fperm hm4))
            have hErrAfter : ∀ c, chpParseChCorePure body = .err c → Q (c, ()) m4 :=
              fun c hc => by
                have hm4' := hm4; simp only [hc] at hm4'
                have hCol := core_collapse_err_after outSidPtr outSidLenPtr outXPtr
                  outP256FlagsPtr sid f0 f1 f2 f3 ox op
                  (by rw [show sidPost = (if outSidPtr = 0#64 then emp else
                        Eq (sid.At outSidPtr) ⋆
                          region (outSidPtr + BitVec.ofNat 64 sidLen) (32 - sidLen))
                        from rfl, ← hSidL] at hm4'; fperm hm4')
                  (by omega) hExPr.1 hExPr.2.1
                exact hErrExit c m4 hc (by
                  change ((if outSidPtr = 0#64 then emp else region outSidPtr 32) ⋆
                    region outSidLenPtr 8 ⋆
                    (match chpParseChCorePure body with
                     | .err _ => if outXPtr = 0#64 then emp else region outXPtr 32
                     | .ok _ _ _ ox _ =>
                       if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32) ⋆
                    region outP256FlagsPtr 71 ⋆ R) m4
                  rw [hc]; exact hCol)
            have hS65 : BitVec.signExtend 64 (65 : BitVec 32) = 65#64 := rfl
            have hS1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := rfl
            have hS2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := rfl
            have hS3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := rfl
            refine ⟨f0, by
              dsimp only [lift2, Arg.val]
              rw [hS65, show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl,
                BitVec.add_zero]
              exact hL0, ?_⟩
            by_cases hf0 : (f0 &&& 2#8) = 0#8
            · rw [show (f0 &&& 2#8 == 0#8) = true by simp [hf0], ite_eq_left rfl] at hTail0
              fsteps_straight
              refine step_jnz_true_core (by
                dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                rw [show (2 : BitVec 32) = BitVec.setWidth 32 2#8 from rfl,
                  (bv8_and_zext32_eq_zero_iff f0 2#8).mpr hf0]; rfl) ?_
              fsteps_straight; exact hErrAfter (-70#32) hTail0
            · rw [show (f0 &&& 2#8 == 0#8) = false by simp [beq_eq_false_iff_ne, hf0],
                ite_eq_right (by decide)] at hTail0
              fsteps_straight
              refine step_jnz_false_core (by
                dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                rw [show (2 : BitVec 32) = BitVec.setWidth 32 2#8 from rfl]
                exact decide_eq_false fun h => hf0 ((bv8_and_zext32_eq_zero_iff f0 2#8).mp h)) ?_
              by_cases hbcT : badComp = true
              · rw [ite_eq_left hbcT] at hTail0
                fsteps_straight
                refine step_jnz_true_core (by
                  dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hbc32, hbcT]; rfl) ?_
                fsteps_straight; exact hErrAfter (-47#32) hTail0
              · have hbcF : badComp = false := Bool.eq_false_iff.mpr hbcT
                rw [ite_eq_right hbcT] at hTail0
                fsteps_straight
                refine step_jnz_false_core (by
                  dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hbc32, hbcF]; rfl) ?_
                by_cases hch0 : chosen = 0#16
                · rw [show (chosen == 0#16) = true by simp [hch0], ite_eq_left rfl] at hTail0
                  fsteps_straight
                  refine step_jnz_true_core (by
                    dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hch0]; rfl) ?_
                  fsteps_straight; exact hErrAfter (-40#32) hTail0
                · rw [show (chosen == 0#16) = false by simp [beq_eq_false_iff_ne, hch0],
                    ite_eq_right (by decide)] at hTail0
                  fsteps_straight
                  refine step_jnz_false_core (by
                    dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                    rw [show (0 : BitVec 32) = BitVec.setWidth 32 0#16 from rfl]
                    exact decide_eq_false fun h => hch0 ((bv16_zext32_eq_iff chosen 0#16).mp h)) ?_
                  fsteps_straight
                  refine ⟨f2, by dsimp only [lift2, Arg.val]; rw [hS65, hS2]; exact hL2, ?_⟩
                  by_cases hf20 : f2 = 0#8
                  · rw [show (f2 == 0#8) = true by simp [hf20], ite_eq_left rfl] at hTail0
                    fsteps_straight
                    refine step_jnz_true_core (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hf20]; rfl) ?_
                    fsteps_straight; exact hErrAfter (-109#32) hTail0
                  · rw [show (f2 == 0#8) = false by simp [beq_eq_false_iff_ne, hf20],
                      ite_eq_right (by decide)] at hTail0
                    fsteps_straight
                    refine step_jnz_false_core (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                      exact decide_eq_false fun h => hf20 ((bv8_zext32_eq_zero_iff f2).mp h)) ?_
                    fsteps_straight
                    refine ⟨f2, by dsimp only [lift2, Arg.val]; rw [hS65, hS2]; exact hL2, ?_⟩
                    by_cases hf22 : (f2 &&& 2#8) = 0#8
                    · rw [show (f2 &&& 2#8 == 0#8) = true by simp [hf22], ite_eq_left rfl] at hTail0
                      fsteps_straight
                      refine step_jnz_true_core (by
                        dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                        rw [show (2 : BitVec 32) = BitVec.setWidth 32 2#8 from rfl,
                          (bv8_and_zext32_eq_zero_iff f2 2#8).mpr hf22]; rfl) ?_
                      fsteps_straight; exact hErrAfter (-40#32) hTail0
                    · rw [show (f2 &&& 2#8 == 0#8) = false by simp [beq_eq_false_iff_ne, hf22],
                        ite_eq_right (by decide)] at hTail0
                      fsteps_straight
                      refine step_jnz_false_core (by
                        dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                        rw [show (2 : BitVec 32) = BitVec.setWidth 32 2#8 from rfl]
                        exact decide_eq_false fun h =>
                          hf22 ((bv8_and_zext32_eq_zero_iff f2 2#8).mp h)) ?_
                      fsteps_straight
                      refine ⟨f1, by dsimp only [lift2, Arg.val]; rw [hS65, hS1]; exact hL1, ?_⟩
                      by_cases hf11 : (f1 &&& 1#8) = 0#8
                      · rw [show (f1 &&& 1#8 == 0#8) = true by simp [hf11],
                          ite_eq_left rfl] at hTail0
                        fsteps_straight
                        refine step_jnz_true_core (by
                          dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                          rw [show (1 : BitVec 32) = BitVec.setWidth 32 1#8 from rfl,
                            (bv8_and_zext32_eq_zero_iff f1 1#8).mpr hf11]; rfl) ?_
                        fsteps_straight; exact hErrAfter (-109#32) hTail0
                      · rw [show (f1 &&& 1#8 == 0#8) = false by simp [beq_eq_false_iff_ne, hf11],
                          ite_eq_right (by decide)] at hTail0
                        fsteps_straight
                        refine step_jnz_false_core (by
                          dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                          rw [show (1 : BitVec 32) = BitVec.setWidth 32 1#8 from rfl]
                          exact decide_eq_false fun h =>
                            hf11 ((bv8_and_zext32_eq_zero_iff f1 1#8).mp h)) ?_
                        fsteps_straight
                        refine ⟨f1, by dsimp only [lift2, Arg.val]; rw [hS65, hS1]; exact hL1, ?_⟩
                        by_cases hf16 : (f1 &&& 6#8) = 0#8
                        · rw [show (f1 &&& 6#8 == 0#8) = true by simp [hf16],
                            ite_eq_left rfl] at hTail0
                          fsteps_straight
                          refine step_jnz_true_core (by
                            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                            rw [show (6 : BitVec 32) = BitVec.setWidth 32 6#8 from rfl,
                              (bv8_and_zext32_eq_zero_iff f1 6#8).mpr hf16]; rfl) ?_
                          fsteps_straight; exact hErrAfter (-40#32) hTail0
                        · rw [show (f1 &&& 6#8 == 0#8) = false by simp [beq_eq_false_iff_ne, hf16],
                            ite_eq_right (by decide)] at hTail0
                          fsteps_straight
                          refine step_jnz_false_core (by
                            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                            rw [show (6 : BitVec 32) = BitVec.setWidth 32 6#8 from rfl]
                            exact decide_eq_false fun h =>
                              hf16 ((bv8_and_zext32_eq_zero_iff f1 6#8).mp h)) ?_
                          fsteps_straight
                          refine ⟨f3, by dsimp only [lift2, Arg.val]; rw [hS65, hS3]; exact hL3, ?_⟩
                          by_cases hf30 : f3 = 0#8
                          · rw [show (f3 == 0#8) = true by simp [hf30], ite_eq_left rfl] at hTail0
                            fsteps_straight
                            refine step_jnz_true_core (by
                              dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hf30]; rfl) ?_
                            fsteps_straight; exact hErrAfter (-109#32) hTail0
                          · rw [show (f3 == 0#8) = false by simp [beq_eq_false_iff_ne, hf30],
                              ite_eq_right (by decide)] at hTail0
                            fsteps_straight
                            refine step_jnz_false_core (by
                              dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                              exact decide_eq_false fun h =>
                                hf30 ((bv8_zext32_eq_zero_iff f3).mp h)) ?_
                            fsteps_straight
                            rw [hTail0] at hBody
                            have hm4' := hm4; simp only [hTail0] at hm4'
                            have hPk := core_ok_pack outSidPtr outSidLenPtr
                              outXPtr outP256FlagsPtr sid f0 f1 f2 f3 ox op
                              (by rw [show sidPost = (if outSidPtr = 0#64 then emp else
                                    Eq (sid.At outSidPtr) ⋆
                                      region (outSidPtr + BitVec.ofNat 64 sidLen)
                                        (32 - sidLen)) from rfl, ← hSidL] at hm4'
                                  fperm hm4')
                            refine hBody.2.2 f0 f2 f3 m4 ?_
                            by_cases h0p : outP256FlagsPtr = 0#64 <;> cases ox <;> cases op <;>
                              simp only [optAt, optAtOrReg65, h0p, ↓reduceIte] at hPk ⊢ <;>
                              exact hPk

set_option maxHeartbeats 400000 in
public theorem chp_parse_ch_core_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hExts : Γ.Has "chp_parse_exts" (chpParseExtsSpec ro)) :
    ∀ xs m Q X, chpParseChCoreSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ chp_parse_ch_core_body xs m Q X := by
  rintro ⟨bodyPtr, bodyLen, outSidPtr, outSidLenPtr, outXPtr, outP256FlagsPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [chpParseChCoreSpec] at hPre
  dsimp only [Func.wpRoInd, chp_parse_ch_core_body]
  by_cases hlt42 : bodyLen.toNat < 42
  · rw [ite_eq_left hlt42] at hPre
    fsteps_straight
    refine step_jnz_true_core (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
      rw [BitVec.ult, show (42 : BitVec 64).toNat = 42 from rfl]; exact decide_eq_true hlt42) ?_
    fsteps_straight; exact hPre
  · rw [ite_eq_right hlt42] at hPre
    obtain ⟨body, R, hbl, hBody⟩ := hPre
    have h42 : ¬ body.length < 42 := by omega
    have hMax : body.length < 2 ^ 64 := by rw [hbl]; exact bodyLen.isLt
    let sidReg := if outSidPtr = 0#64 then emp else region outSidPtr 32
    let xPre : Mem 64 → Prop :=
      match chpParseChCorePure body with
      | .err _ => if outXPtr = 0#64 then emp else region outXPtr 32
      | .ok _ _ _ ox _ => if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32
    obtain ⟨hm0, hBr0, hErrExit⟩ := core_pre_unpack ro bodyPtr outSidPtr outSidLenPtr outXPtr
      outP256FlagsPtr body R m Q hBody
    have hBrM : BytesReadable ro m bodyPtr body :=
      bytesReadable_of_disj (by fperm hm0 : (_ ⋆ R) m) hBr0
    fsteps_straight
    refine step_jnz_false_core (by
      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
      rw [BitVec.ult, show (42 : BitVec 64).toNat = 42 from rfl]; exact decide_eq_false hlt42) ?_
    fsteps_straight
    refine step_u16_core hU16 (off := 0) (by simp [Arg.val]) (by omega) hMax hBrM ?_
    by_cases hver : beU16 body 0 < 0x0300#16
    · have hRes : chpParseChCorePure body = .err (-70#32) := by
        unfold chpParseChCorePure; simp [h42, hver]
      fsteps_straight
      refine step_jnz_true_core (by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
        rw [BitVec.ult, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (beU16 body 0).isLt (by decide : 2 ^ 16 < 2 ^ 32)),
          show (768 : BitVec 32).toNat = 0x0300 from rfl]
        rw [BitVec.lt_def] at hver; exact decide_eq_true hver) ?_
      fsteps_straight; exact hErrExit (-70#32) m hRes hm0
    · fsteps_straight
      refine step_jnz_false_core (by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
        rw [BitVec.ult, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (beU16 body 0).isLt (by decide : 2 ^ 16 < 2 ^ 32)),
          show (768 : BitVec 32).toNat = 0x0300 from rfl]
        rw [BitVec.lt_def] at hver; exact decide_eq_false hver) ?_
      fsteps_straight
      refine ⟨(body.getD 34 0).toBitVec, by
        dsimp only [lift2, Arg.val]
        simpa [show BitVec.signExtend 64 (34 : BitVec 32) = 34#64 from rfl] using
          load_byte_getD (off := 34) (by omega) hMax hBrM, ?_⟩
      let sidLen := (body.getD 34 0).toNat
      have hSid64 : (BitVec.setWidth 64 (body.getD 34 0).toBitVec).toNat = sidLen :=
        bv_zext_toNat (by decide) _
      have hSidLt256 : sidLen < 256 := (body.getD 34 0).toBitVec.isLt
      have hPos0Add : (35#64 + BitVec.setWidth 64 (body.getD 34 0).toBitVec).toNat =
          35 + sidLen := by
        rw [BitVec.toNat_add, show (35#64 : BitVec 64).toNat = 35 from rfl, hSid64,
          Nat.mod_eq_of_lt (by omega)]
      by_cases hSidBad : sidLen > 32 ∨ 35 + sidLen + 2 > body.length
      · have hRes : chpParseChCorePure body = .err (-50#32) := by
          unfold chpParseChCorePure
          have hC : (decide (sidLen > 32) || decide (35 + sidLen + 2 > body.length)) = true := by
            rcases hSidBad with h1 | h2
            · simp [h1]
            · simp [h2]
          simp only [h42, hver, ↓reduceIte]
          change (if (decide (sidLen > 32) ||
              decide (35 + sidLen + 2 > body.length)) then _ else _) = _
          rw [hC]; rfl
        have hQ50 := hErrExit (-50#32) m hRes hm0
        clear hErrExit
        rcases hSidBad with h1 | h2
        · sym => fsteps
        · by_cases h1 : sidLen > 32 <;> (sym => fsteps)
      · have hSidLe : sidLen ≤ 32 := Nat.le_of_not_lt fun h => hSidBad (Or.inl h)
        have hPos0Fit : 35 + sidLen + 2 ≤ body.length :=
          Nat.le_of_not_lt fun h => hSidBad (Or.inr h)
        let sid := (body.drop 35).take sidLen
        have hSidL : sid.length = sidLen := by rw [List.length_take, List.length_drop]; omega
        let sidPost : Mem 64 → Prop :=
          if outSidPtr = 0#64 then emp
          else Eq (sid.At outSidPtr) ⋆
            region (outSidPtr + BitVec.ofNat 64 sidLen) (32 - sidLen)
        fsteps_straight
        refine join_group_core (as := []) (fun _ _ => False) (fun _ _ _ h => False.elim h)
          (fun _ _ => ?_)
        fsteps_straight
        refine step_jnz_false_core (by
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
          rw [BitVec.ult, hSid64, show (32 : BitVec 64).toNat = 32 from rfl]
          exact decide_eq_false (by omega)) ?_
        fsteps_straight
        refine step_jnz_false_core (by
          dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
          rw [BitVec.ult, BitVec.toNat_add, show (35 : BitVec 64) = 35#64 from rfl, hPos0Add,
            show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
          exact decide_eq_false (by omega)) ?_
        fsteps_straight
        refine join_group_core (as := []) (fun () m1 =>
          (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) ∧
          (sidPost ⋆ region outSidLenPtr 8 ⋆ xPre ⋆ region outP256FlagsPtr 71 ⋆ R) m1) ?_
          (fun JsSid hJSid => by
            fsteps_straight
            exact core_sid_memcpy_step (Rest := region outSidLenPtr 8 ⋆ xPre ⋆
              region outP256FlagsPtr 71) hMemcpy hSidLe (by omega) hMax hSid64
              (by fperm hm0) hBr0
              (fun m1 hD1 hm1 => hJSid () m1 ⟨hD1, by fperm hm1⟩))
        rintro _ ⟨⟩ m1 ⟨hDm1, hm1⟩
        fsteps_straight
        refine step_store_i64_reg_ro_core (a0 := outSidLenPtr) (v0 := BitVec.ofNat 64 sidLen)
          rfl (BitVec.eq_of_toNat_eq (by
            dsimp only [Arg.val]; rw [hSid64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
          (by fperm hm1) fun m2 hDm2Step hm2 => ?_
        have hDm2 : m.inter ro.mem = ∅ → m2.inter ro.mem = ∅ := fun hd => hDm2Step (hDm1 hd)
        have hErr2 : ∀ code, chpParseChCorePure body = .err code → Q (code, ()) m2 := fun c hc => by
          have h1 := sidPost_to_sidReg outSidPtr sid (by omega)
            (F := cell64 outSidLenPtr (BitVec.ofNat 64 sidLen) ⋆ xPre ⋆
              region outP256FlagsPtr 71 ⋆ R) (by rw [hSidL]; fperm hm2)
          exact hErrExit c m2 hc (by dsimp only [xPre] at h1 ⊢; framecalc using h1)
        have hBr2 : BytesReadable ro m2 bodyPtr body := by
          rcases hBr0 with hR | ⟨hd0, R_ro, hro⟩
          · exact bytesReadable_of_disj (by fperm hm2 : (_ ⋆ R) m2) (Or.inl hR)
          · exact Or.inr ⟨hDm2 hd0, R_ro, hro⟩
        have hPos0Bv : (35 : BitVec 64) + BitVec.setWidth 64 (body.getD 34 0).toBitVec =
            BitVec.ofNat 64 (35 + sidLen) :=
          BitVec.eq_of_toNat_eq (by rw [show (35 : BitVec 64) = 35#64 from rfl, hPos0Add,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        fsteps_straight
        refine step_u16_core hU16 (off := 35 + sidLen)
          (by dsimp only [lift2, Arg.val]; rw [hPos0Bv]) (by omega) hMax hBr2 ?_
        let csLen := (beU16 body (35 + sidLen)).toNat
        have hCsLt : csLen < 65536 := (beU16 body (35 + sidLen)).isLt
        have hCs64 : (BitVec.setWidth 64 (beU16 body (35 + sidLen))).toNat = csLen :=
          bv_zext_toNat (by decide) _
        let pos1 := 35 + sidLen + 2
        by_cases hCsBad : csLen < 2 ∨ csLen % 2 ≠ 0 ∨ pos1 + csLen + 1 > body.length
        · have hRes : chpParseChCorePure body = .err (-50#32) := by
            unfold chpParseChCorePure
            have hC1 : (decide (sidLen > 32) ||
                decide (35 + sidLen + 2 > body.length)) = false := by
              simp [show ¬ sidLen > 32 by omega, show ¬ 35 + sidLen + 2 > body.length by omega]
            have hC2 : (decide (csLen < 2) || (csLen % 2 != 0) ||
                decide (pos1 + csLen + 1 > body.length)) = true := by
              rcases hCsBad with h1 | h2 | h3
              · simp [h1]
              · rw [show (csLen % 2 != 0) = true from bne_iff_ne.mpr h2]; simp
              · simp [h3]
            simp only [h42, hver, ↓reduceIte]
            change (if (decide (sidLen > 32) || _) then _ else _) = _
            rw [hC1]; simp only [Bool.false_eq_true, ↓reduceIte]
            change (if (decide (csLen < 2) || _ || _) then _ else _) = _
            rw [hC2]; rfl
          have hQ50 := hErr2 (-50#32) hRes
          clear hErr2 hErrExit
          have hBit1 : ∀ (b : Bool), (csLen % 2 ≠ 0 ↔ b = true) →
              decide ((BitVec.setWidth 64 (beU16 body (35 + sidLen)) &&& 1#64) ≠ 0#64) = b := by
            intro b hb
            have hEq : (BitVec.setWidth 64 (beU16 body (35 + sidLen)) &&& 1#64).toNat =
                csLen % 2 := by
              rw [BitVec.toNat_and, hCs64, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]
            cases b
            · refine decide_eq_false (fun hne => hne (BitVec.eq_of_toNat_eq ?_))
              rw [hEq, show (0#64 : BitVec 64).toNat = 0 from rfl]
              exact Classical.not_not.mp fun h => Bool.noConfusion ((hb.mp h))
            · refine decide_eq_true (fun hz => (hb.mpr rfl) ?_)
              have := congrArg BitVec.toNat hz; rw [hEq] at this; exact this
          rcases hCsBad with h1 | h2 | h3
          · sym => fsteps
          · by_cases h1 : csLen < 2
            · sym => fsteps
            · have := hBit1 true (by simp [h2]); sym => fsteps
          · by_cases h1 : csLen < 2
            · sym => fsteps
            · by_cases h2 : csLen % 2 ≠ 0
              · have := hBit1 true (by simp [h2]); sym => fsteps
              · have := hBit1 false (by simp [h2]); sym => fsteps
        · have hCsGe2 : 2 ≤ csLen := Nat.le_of_not_lt fun h => hCsBad (Or.inl h)
          have hCsEv : csLen % 2 = 0 := Classical.not_not.mp fun h => hCsBad (Or.inr (Or.inl h))
          have hCsFit : pos1 + csLen + 1 ≤ body.length :=
            Nat.le_of_not_lt fun h => hCsBad (Or.inr (Or.inr h))
          have hEvenBv : (BitVec.setWidth 64 (beU16 body (35 + sidLen)) &&& 1#64) = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, hCs64, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, hCsEv]; rfl
          fsteps_straight
          refine join_group_core (as := []) (fun _ _ => False) (fun _ _ _ h => False.elim h)
            (fun _ _ => ?_)
          fsteps_straight
          refine step_jnz_false_core (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
            rw [BitVec.ult, hCs64, show (2 : BitVec 64).toNat = 2 from rfl]
            exact decide_eq_false (by omega)) ?_
          fsteps_straight
          refine step_jnz_false_core (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
            rw [show (1 : BitVec 64) = 1#64 from rfl, hEvenBv]; rfl) ?_
          fsteps_straight
          refine step_jnz_false_core (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
            rw [hPos0Bv, BitVec.ult, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
              BitVec.toNat_ofNat, hCs64, show (2 : BitVec 64).toNat = 2 from rfl,
              show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : 35 + sidLen < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 35 + sidLen + 2 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 35 + sidLen + 2 + csLen < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_false (by omega)) ?_
          -- Step 3: cipher-suite scan loop!
          let CInv : Nat → Tup Val [i8, i64] → Mem 64 → Prop := fun n (cmask, i, ()) ml =>
            ml = m2 ∧ i.toNat ≤ csLen ∧ i.toNat % 2 = 0 ∧ n = csLen - i.toNat ∧
            chpScanCiphersFrom body pos1 csLen n i.toNat cmask =
              chpScanCiphersFrom body pos1 csLen csLen 0 0#8
          fsteps_straight
          refine wpRoInd_loop_group _ _ CInv ?_ (fun JsC hJC => by
            fsteps_straight
            exact hJC csLen (0#8, 0#64, ()) m2 ⟨rfl, by simp, by simp, by simp, by simp⟩)
          rintro JsC n ⟨cmask, i, ⟨⟩⟩ ml hRecC ⟨hmlEq, hiLe, hiEv, rfl, hScanEq⟩; subst ml
          by_cases hiLt : i.toNat < csLen
          · have hStepScan :
                chpScanCiphersFrom body pos1 csLen (csLen - i.toNat) i.toNat cmask =
                let c := beU16 body (pos1 + i.toNat)
                let cm' := if c == 0x1301#16 then cmask ||| 1#8
                  else if c == 0x1302#16 then cmask ||| 2#8
                  else if c == 0x1303#16 then cmask ||| 4#8 else cmask
                chpScanCiphersFrom body pos1 csLen (csLen - i.toNat - 1) (i.toNat + 2) cm' := by
              conv => lhs; rw [show csLen - i.toNat = (csLen - i.toNat - 1) + 1 by omega]
              conv => lhs; unfold chpScanCiphersFrom
              simp only [hiLt, ↓reduceIte]
            fsteps_straight
            refine step_jnz_true_core (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
              rw [BitVec.ult, hCs64]; exact decide_eq_true hiLt) ?_
            fsteps_straight
            refine step_u16_core hU16 (off := pos1 + i.toNat)
              (by dsimp only [lift2, Arg.val]; rw [hPos0Bv]; simp only [BitVec.add_assoc]; congr 1
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, pos1,
                    show (2 : BitVec 64).toNat = 2 from rfl]; omega)
              (by omega) hMax hBr2 ?_
            have hi2 : (i + 2#64).toNat = i.toNat + 2 := by
              rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hStepRec : ∀ cm', cm' = (if beU16 body (pos1 + i.toNat) == 0x1301#16 then
                cmask ||| 1#8 else if beU16 body (pos1 + i.toNat) == 0x1302#16 then
                cmask ||| 2#8 else if beU16 body (pos1 + i.toNat) == 0x1303#16 then
                cmask ||| 4#8 else cmask) → JsC.fst (cm', i + 2#64, ()) m2 := fun cm' hcm' => by
              refine hRecC (csLen - (i + 2#64).toNat) (cm', i + 2#64, ()) m2 (by omega)
                ⟨rfl, by omega, by omega, rfl, ?_⟩
              rw [hi2, hcm', ← hScanEq, hStepScan]
              exact chpScanCiphersFrom_fuel_mono body pos1 csLen _ _ _ _ (by omega) (by omega)
            by_cases hc1 : beU16 body (pos1 + i.toNat) = 0x1301#16
            · sym => fsteps; tactic => exact hStepRec _ (by simp [hc1])
            · by_cases hc2 : beU16 body (pos1 + i.toNat) = 0x1302#16
              · sym => fsteps; tactic => exact hStepRec _ (by simp [hc2])
              · by_cases hc3 : beU16 body (pos1 + i.toNat) = 0x1303#16
                · sym => fsteps; tactic => exact hStepRec _ (by simp [hc3])
                · sym => fsteps; tactic => exact hStepRec _ (by simp [hc1, hc2, hc3])
          · -- Cipher loop exit (`i = csLen`)
            rw [show csLen - i.toNat = 0 by omega] at hScanEq
            simp only [chpScanCiphersFrom] at hScanEq
            let chosen := chpSelectCipher cmask
            let pos2 := pos1 + csLen
            have hPos2Bv : ((35 : BitVec 64) + BitVec.setWidth 64 (body.getD 34 0).toBitVec +
                (2 : BitVec 64)) + BitVec.setWidth 64 (beU16 body (35 + sidLen)) =
                BitVec.ofNat 64 pos2 := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, pos2, pos1,
                show (35 : BitVec 64).toNat = 35 from rfl, hSid64, hCs64,
                show (2 : BitVec 64).toNat = 2 from rfl]; omega
            fsteps_straight
            refine step_jnz_false_core (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
              rw [BitVec.ult, hCs64]; exact decide_eq_false (by omega)) ?_
            fsteps_straight
            refine join_group_core (as := [i16]) (fun (ch, ()) mX => mX = m2 ∧ ch = chosen) ?_
              (fun JsCh hJCh => by
                by_cases hb1 : (cmask &&& 1#8) = 0#8
                · have h1 : (BitVec.setWidth 32 cmask &&& 1#32) = 0#32 :=
                    (bv8_and_zext32_eq_zero_iff cmask 1#8).mpr hb1
                  by_cases hb2 : (cmask &&& 2#8) = 0#8
                  · have h2 : (BitVec.setWidth 32 cmask &&& 2#32) = 0#32 :=
                      (bv8_and_zext32_eq_zero_iff cmask 2#8).mpr hb2
                    by_cases hb4 : (cmask &&& 4#8) = 0#8
                    · have h4 : (BitVec.setWidth 32 cmask &&& 4#32) = 0#32 :=
                        (bv8_and_zext32_eq_zero_iff cmask 4#8).mpr hb4
                      sym => fsteps_nogrp; tactic =>
                        exact hJCh (0#16, ()) m2
                          ⟨rfl, by simp [chosen, chpSelectCipher, hb1, hb2, hb4]⟩
                    · have h4 : (BitVec.setWidth 32 cmask &&& 4#32) ≠ 0#32 :=
                        fun h => hb4 ((bv8_and_zext32_eq_zero_iff cmask 4#8).mp h)
                      sym => fsteps_nogrp; tactic =>
                        exact hJCh (0x1303#16, ()) m2
                          ⟨rfl, by simp [chosen, chpSelectCipher, hb1, hb2, hb4]⟩
                  · have h2 : (BitVec.setWidth 32 cmask &&& 2#32) ≠ 0#32 :=
                      fun h => hb2 ((bv8_and_zext32_eq_zero_iff cmask 2#8).mp h)
                    sym => fsteps_nogrp; tactic =>
                      exact hJCh (0x1302#16, ()) m2
                        ⟨rfl, by simp [chosen, chpSelectCipher, hb1, hb2]⟩
                · have h1 : (BitVec.setWidth 32 cmask &&& 1#32) ≠ 0#32 :=
                    fun h => hb1 ((bv8_and_zext32_eq_zero_iff cmask 1#8).mp h)
                  sym => fsteps_nogrp; tactic =>
                    exact hJCh (0x1301#16, ()) m2 ⟨rfl, by simp [chosen, chpSelectCipher, hb1]⟩)
            rintro _ ⟨vCh, ⟨⟩⟩ mX ⟨hmX, hvCh⟩; subst mX; subst hvCh
            fsteps_straight
            refine ⟨(body.getD pos2 0).toBitVec, by
              dsimp only [lift2, Arg.val]; rw [hPos2Bv]
              exact load_byte_getD (off := pos2) (by omega) hMax hBr2, ?_⟩
            let compLen := (body.getD pos2 0).toNat
            have hCompLt : compLen < 256 := (body.getD pos2 0).toBitVec.isLt
            have hComp64 : (BitVec.setWidth 64 (body.getD pos2 0).toBitVec).toNat = compLen :=
              bv_zext_toNat (by decide) _
            by_cases hCompBad : compLen = 0 ∨ pos2 + 1 + compLen > body.length
            · have hRes : chpParseChCorePure body = .err (-50#32) := by
                unfold chpParseChCorePure
                have hC1 : (decide (sidLen > 32) ||
                    decide (35 + sidLen + 2 > body.length)) = false := by
                  simp [show ¬ sidLen > 32 by omega, show ¬ 35 + sidLen + 2 > body.length by omega]
                have hC2 : (decide (csLen < 2) || (csLen % 2 != 0) ||
                    decide (pos1 + csLen + 1 > body.length)) = false := by
                  simp [show ¬ csLen < 2 by omega, hCsEv,
                    show ¬ pos1 + csLen + 1 > body.length by omega]
                have hC3 : ((compLen == 0) ||
                    decide (pos2 + 1 + compLen > body.length)) = true := by
                  rcases hCompBad with h1 | h2
                  · simp [h1]
                  · simp [h2]
                simp only [h42, hver, ↓reduceIte]
                change (if (decide (sidLen > 32) || _) then _ else _) = _
                rw [hC1]; simp only [Bool.false_eq_true, ↓reduceIte]
                change (if (decide (csLen < 2) || _ || _) then _ else _) = _
                rw [hC2]; simp only [Bool.false_eq_true, ↓reduceIte]
                change (if ((compLen == 0) || _) then _ else _) = _
                rw [hC3]; rfl
              have hQ50 := hErr2 (-50#32) hRes
              clear hErr2 hErrExit
              rcases hCompBad with h1 | h2
              · sym => fsteps
              · by_cases h1 : compLen = 0 <;> (sym => fsteps)
            · have hCompPos : 0 < compLen := Nat.pos_of_ne_zero fun h => hCompBad (Or.inl h)
              have hCompFit : pos2 + 1 + compLen ≤ body.length :=
                Nat.le_of_not_lt fun h => hCompBad (Or.inr h)
              let badComp : Bool := compLen != 1 || body.getD (pos2 + 1) 0 != 0
              let pos3 := pos2 + 1 + compLen
              have hTail0 : chpParseChCorePure body =
                  chpParseChCoreTail body sid chosen badComp pos3 := by
                have hEq := chpParseChCorePure_eq_tail body h42 hver hSidLe hPos0Fit
                  hCsGe2 hCsEv hCsFit hCompPos hCompFit
                dsimp only at hEq; rw [← hScanEq] at hEq; exact hEq
              have hPos2P1 : BitVec.ofNat 64 pos2 + (1 : BitVec 64) =
                  BitVec.ofNat 64 (pos2 + 1) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (1 : BitVec 64).toNat = 1 from rfl]; omega
              have hPos3Bv : (BitVec.ofNat 64 pos2 + (1 : BitVec 64)) +
                  BitVec.setWidth 64 (body.getD pos2 0).toBitVec = BitVec.ofNat 64 pos3 := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hComp64, pos3,
                  show (1 : BitVec 64).toNat = 1 from rfl]; omega
              fsteps_straight
              refine join_group_core (as := []) (fun _ _ => False) (fun _ _ _ h => False.elim h)
                (fun _ _ => ?_)
              fsteps_straight
              refine step_jnz_false_core (by
                dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                exact decide_eq_false (fun h => by
                  have := congrArg BitVec.toNat h
                  rw [hComp64, show (0 : BitVec 64).toNat = 0 from rfl] at this; omega)) ?_
              fsteps_straight
              refine step_jnz_false_core (by
                dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                rw [hPos2Bv, hPos2P1, BitVec.ult, BitVec.toNat_add, hComp64, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : pos2 + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
                exact decide_eq_false (by omega)) ?_
              fsteps_straight
              refine join_group_core (as := [i32])
                (fun (bc32, ()) mX => mX = m2 ∧ bc32 = (if badComp then 1#32 else 0#32)) ?_
                (fun JsBc hJBc => by
                  by_cases hcl1 : compLen = 1
                  · fsteps_straight
                    refine step_jnz_false_core (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                      have h1 : BitVec.setWidth 64 (body.getD pos2 0).toBitVec = 1#64 :=
                        BitVec.eq_of_toNat_eq (by rw [hComp64, hcl1]; rfl)
                      rw [h1]; rfl) ?_
                    fsteps_straight
                    refine ⟨(body.getD (pos2 + 1) 0).toBitVec, by
                      dsimp only [lift2, Arg.val]; rw [hPos2Bv, hPos2P1]
                      exact load_byte_getD (off := pos2 + 1) (by omega) hMax hBr2, ?_⟩
                    by_cases hc0 : body.getD (pos2 + 1) 0 = 0
                    · fsteps_straight
                      refine step_jnz_false_core (by
                        dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hc0]; rfl) ?_
                      fsteps_straight
                      have hbcF : badComp = false := by
                        dsimp only [badComp]; rw [hcl1, hc0]; rfl
                      exact hJBc (0#32, ()) m2 ⟨rfl, by rw [hbcF]; rfl⟩
                    · fsteps_straight
                      refine step_jnz_true_core (by
                        dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                        exact decide_eq_true (fun h => hc0 (UInt8.eq_of_toBitVec_eq
                          ((bv8_zext32_eq_zero_iff _).mp h)))) ?_
                      fsteps_straight
                      have hbcT : badComp = true := by
                        dsimp only [badComp]
                        rw [hcl1, show (body.getD (pos2 + 1) 0 != 0) = true from bne_iff_ne.mpr hc0]
                        rfl
                      exact hJBc (1#32, ()) m2 ⟨rfl, by rw [hbcT]; rfl⟩
                  · fsteps_straight
                    refine step_jnz_true_core (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
                      exact decide_eq_true (fun h => hcl1 (by
                        have := congrArg BitVec.toNat h
                        rw [hComp64, show (1 : BitVec 64).toNat = 1 from rfl] at this
                        exact this))) ?_
                    fsteps_straight; exact hJBc (1#32, ()) m2 ⟨rfl, by simp [badComp, hcl1]⟩)
              rintro _ ⟨bc32, ⟨⟩⟩ mX ⟨hmX, hbc32⟩; subst mX
              exact core_tail_wp ro Γ Ψ hU16 hExts bodyPtr bodyLen outSidPtr outSidLenPtr outXPtr
                outP256FlagsPtr
                (((35 : BitVec 64) + BitVec.setWidth 64 (body.getD 34 0).toBitVec +
                  (2 : BitVec 64)) + BitVec.setWidth 64 (beU16 body (35 + sidLen)))
                (BitVec.setWidth 64 (body.getD pos2 0).toBitVec) chosen bc32 body sid sidLen pos2
                pos3 badComp R m m2 Q X hbl hMax hSidLe hSidL hCompFit (by omega) hPos2Bv hPos3Bv
                hbc32 hTail0 hDm2 hBr0 hBr2 (by dsimp only [sidPost, xPre] at hm2; fperm hm2) hErr2
                hErrExit hBody

#assert_std3 chp_parse_ch_core_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
