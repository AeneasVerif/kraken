/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for AIGER Parsing & Remapping (`Cec/FrontDoor/Proofs/ParseAiger.lean`)

Proves `fd_parse_aig_hdr_wp`, `fd_remap_gold_lit_wp`, `fd_remap_impl_lit_wp`,
`fd_parse_latches_wp`, `fd_parse_outs_wp`, and `fd_emit_ands_wp`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem u32_ofBV_toNat (x : BitVec 32) : (UInt32.ofBitVec x).toNat = x.toNat := rfl

private theorem bv32_lsr1_toNat (l : BitVec 32) : (l >>> 1#32).toNat = l.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

private theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#64).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

private theorem bv32_two_mul_plus1_toNat {v : BitVec 32} (h : 2 * v.toNat + 1 < 2 ^ 32) :
    (2#32 * v + 1#32).toNat = 2 * v.toNat + 1 := by
  have hv : 2#32 * v + 1#32 = BitVec.ofNat 32 (2 * v.toNat + 1) := by
    simp [BitVec.ofNat_add, BitVec.ofNat_mul]
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv32_two_mul_add1_toNat {a b : BitVec 32} (h : a.toNat + 1 + b.toNat < 2 ^ 31) :
    (2 * (a + 1 + b)).toNat = 2 * (a.toNat + 1 + b.toNat) := by
  have hv : (2 : BitVec 32) * (a + 1 + b) = BitVec.ofNat 32 (2 * (a.toNat + 1 + b.toNat)) := by
    change 2#32 * (a + 1#32 + b) = _
    simp [BitVec.ofNat_mul, BitVec.ofNat_add]
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv_xor_u32 (a : UInt32) (l : BitVec 32) :
    (a ^^^ (UInt32.ofBitVec l &&& 1)).toBitVec = a.toBitVec ^^^ (l &&& 1) := by
  simp [UInt32.toBitVec_xor, UInt32.toBitVec_and]

private theorem fdPiValList_length (rm : RMap) (I0 : Nat) :
    (fdPiValList rm I0).length = I0 := by
  simp [fdPiValList]

private theorem fdPiValList_get (rm : RMap) (I0 i : Nat) (hi : i < I0) :
    (fdPiValList rm I0)[i]'(by simp [fdPiValList, hi]) =
      match piConstLookup rm.piConsts i with
      | some true => 1#32
      | some false => 0#32
      | none => fdNone32 := by
  simp only [fdPiValList, List.getElem_ofFn]; rfl

private theorem fdRemap1LatchList_length (I0 L0 : Nat) (rm : RMap) :
    (fdRemap1LatchList I0 L0 rm).length = rm.entries.size := by
  simp [fdRemap1LatchList]

private theorem fdRemap1LatchList_get (I0 L0 : Nat) (rm : RMap) (i : Nat)
    (hi : i < rm.entries.size) :
    (fdRemap1LatchList I0 L0 rm)[i]'(by simp [fdRemap1LatchList, hi]) =
      match rm.entries[i] with
      | .goldBit idx inv =>
        (UInt32.ofNat (2 * (I0 + 1 + idx)) ^^^ (if inv then 1 else 0)).toBitVec
      | .constVal true => 1#32
      | .constVal false => 0#32
      | .free => (UInt32.ofNat (2 * (I0 + L0 + 1 + countFreeBefore rm.entries i))).toBitVec := by
  simp only [fdRemap1LatchList, List.getElem_ofFn]; rfl

private theorem u32_ofNat_bv_eq (x : BitVec 32) (n : Nat) (_hn : n < 2 ^ 32) (h : x.toNat = n) :
    x = (UInt32.ofNat n).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt _hn] using h

private theorem bv64_setWidth32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat :=
  (BitVec.toNat_setWidth 64 x).trans (Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)))

private theorem bv64_sum3_u32_toNat (I L A : BitVec 32) :
    (BitVec.setWidth 64 I + BitVec.setWidth 64 L + BitVec.setWidth 64 A).toNat =
      I.toNat + L.toNat + A.toNat := by
  have hI := I.isLt; have hL := L.isLt; have hA := A.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, bv64_setWidth32_toNat,
    bv64_setWidth32_toNat, bv64_setWidth32_toNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem aig_hdr_check_iff (M I L A : BitVec 32) :
    (¬ 0x03FFFFFE#32 < M ∧
      BitVec.setWidth 64 M =
        BitVec.setWidth 64 I + BitVec.setWidth 64 L + BitVec.setWidth 64 A) ↔
      (M.toNat ≤ aigerMaxM ∧ M.toNat = I.toNat + L.toNat + A.toNat) := by
  have hMax : (0x03FFFFFE#32 : BitVec 32).toNat = aigerMaxM := rfl
  constructor
  · rintro ⟨h1, h2⟩
    have hle : M.toNat ≤ aigerMaxM :=
      hMax ▸ Nat.le_of_not_lt (fun hlt => h1 (BitVec.lt_def.mpr hlt))
    have h2n := congrArg BitVec.toNat h2
    rw [bv64_setWidth32_toNat, bv64_sum3_u32_toNat] at h2n
    exact ⟨hle, h2n⟩
  · rintro ⟨hle, heq⟩
    refine ⟨fun hlt => Nat.not_lt_of_ge hle (hMax ▸ BitVec.lt_def.mp hlt), ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [bv64_setWidth32_toNat, bv64_sum3_u32_toNat]
    exact heq

private theorem bind_some {α β : Type} {x : α} {o : Option α}
    (h : o = some x) (f : α → Option β) : (o >>= f) = f x := by
  rw [h]; rfl

private theorem parseAigerHdr_of_steps {bs : List UInt8}
    {p0 p1 p2 p3 pM p4 pI p5 pL p6 pO p7 pA p8 : Nat}
    {vM vI vL vO vA : BitVec 32}
    (hp0 : parseCh bs 0 97 = some p0) (hp1 : parseCh bs p0 105 = some p1)
    (hp2 : parseCh bs p1 103 = some p2) (hp3 : parseCh bs p2 32 = some p3)
    (hpM : parseDec bs p3 = some (UInt32.ofBitVec vM, pM))
    (hp4 : parseCh bs pM 32 = some p4)
    (hpI : parseDec bs p4 = some (UInt32.ofBitVec vI, pI))
    (hp5 : parseCh bs pI 32 = some p5)
    (hpL : parseDec bs p5 = some (UInt32.ofBitVec vL, pL))
    (hp6 : parseCh bs pL 32 = some p6)
    (hpO : parseDec bs p6 = some (UInt32.ofBitVec vO, pO))
    (hp7 : parseCh bs pO 32 = some p7)
    (hpA : parseDec bs p7 = some (UInt32.ofBitVec vA, pA))
    (hp8 : parseCh bs pA 10 = some p8)
    (hLe : vM.toNat ≤ aigerMaxM) (hSum : vM.toNat = vI.toNat + vL.toNat + vA.toNat) :
    parseAigerHdr bs =
      some ({ M := vM.toNat, I := vI.toNat, L := vL.toNat,
              O := vO.toNat, A := vA.toNat }, p8) := by
  unfold parseAigerHdr
  rw [bind_some hp0, bind_some hp1, bind_some hp2, bind_some hp3, bind_some hpM]; dsimp only
  rw [bind_some hp4, bind_some hpI]; dsimp only
  rw [bind_some hp5, bind_some hpL]; dsimp only
  rw [bind_some hp6, bind_some hpO]; dsimp only
  rw [bind_some hp7, bind_some hpA, bind_some hp8]; dsimp only
  simp only [u32_ofBV_toNat]
  have hCond :
      (decide (vM.toNat ≤ aigerMaxM) && vM.toNat == vI.toNat + vL.toNat + vA.toNat) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨hLe, hSum⟩
  rw [hCond]; rfl

private theorem toFdCtx_set_hdr0 (s : FdCtxState) (vM vI vL vO vA : BitVec 32) (p8 : BitVec 64) :
    ((((((toFdCtx s).set_M0 vM).set_I0 vI).set_L0 vL).set_O0 vO).set_A0 vA).set_pos0 p8 =
      toFdCtx { s with M0 := vM, I0 := vI, L0 := vL, O0 := vO, A0 := vA, pos0 := p8 } := rfl

private theorem toFdCtx_set_hdr1 (s : FdCtxState) (vM vI vL vO vA : BitVec 32) (p8 : BitVec 64) :
    ((((((toFdCtx s).set_M1 vM).set_I1 vI).set_L1 vL).set_O1 vO).set_A1 vA).set_pos1 p8 =
      toFdCtx { s with M1 := vM, I1 := vI, L1 := vL, O1 := vO, A1 := vA, pos1 := p8 } := rfl

private theorem wp_hdr_pch (Γ : Env) (hPch : Γ.Has "fd_pch" fdPchSpec)
    {ret : List Ty} {Q : Post ret} {X : XPost} {b n : BitVec 64} {pArg : Arg Val i64}
    {c32 : BitVec 32} {bs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hLen : n.toNat ≤ bs.length) (hNw : b.toNat + n.toNat < 2 ^ 64)
    (hTake : bs.take n.toNat = bs)
    (hm : (bytesMem b bs ⋆ R') m)
    {kFalse : Expr Val Cont ret} (hFail : wp Γ Q X kFalse m)
    {kTrue : Tup Val [.bool, i64] → Expr Val Cont ret}
    (hOk : ∀ (p' : BitVec 64),
      parseCh bs pArg.val.toNat (UInt8.ofBitVec (BitVec.truncate 8 c32)) = some p'.toNat →
      wp Γ Q X (kTrue (true, p', ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm c32, ()) }
        fun p_c =>
        Expr.call "fd_pch" (as := [i64, i64, i64, .bits 8]) (bs := [.bool, i64])
          (Arg.var b, Arg.var n, pArg, Arg.var p_c.1, ()) fun r =>
          Expr.jnz (Arg.var r.1) (kTrue r) kFalse) m := by
  apply wp_call_of_spec; apply hPch
  dsimp only [vals]
  refine ⟨bs, R', hLen, hNw, hm, ?_⟩
  intro ok p' hT _; dsimp only
  rw [wp_jnz]; refine ⟨fun h => ?_, fun _ => hFail⟩
  dsimp only [Arg.val] at h; subst h
  have hSome := hT rfl
  change parseCh (bs.take n.toNat) pArg.val.toNat _ = some p'.toNat at hSome
  rw [hTake] at hSome
  exact hOk p' hSome

private theorem wp_hdr_pnum (Γ : Env) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    {ret : List Ty} {Q : Post ret} {X : XPost} {b n : BitVec 64} {pArg : Arg Val i64}
    {bs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hLen : n.toNat ≤ bs.length) (hNw : b.toNat + n.toNat < 2 ^ 64)
    (hTake : bs.take n.toNat = bs)
    (hm : (bytesMem b bs ⋆ R') m)
    {kFalse : Expr Val Cont ret} (hFail : wp Γ Q X kFalse m)
    {kTrue : Tup Val [.bool, i64, i32] → Expr Val Cont ret}
    (hOk : ∀ (p' : BitVec 64) (v : BitVec 32),
      parseDec bs pArg.val.toNat = some (UInt32.ofBitVec v, p'.toNat) →
      wp Γ Q X (kTrue (true, p', v, ())) m) :
    wp Γ Q X
      (Expr.call "fd_pnum" (as := [i64, i64, i64]) (bs := [.bool, i64, i32])
        (Arg.var b, Arg.var n, pArg, ()) fun r =>
        Expr.jnz (Arg.var r.1) (kTrue r) kFalse) m := by
  apply wp_call_of_spec; apply hPnum
  dsimp only [vals]
  refine ⟨bs, R', hLen, hNw, hm, ?_⟩
  intro ok p' v hT _; dsimp only
  rw [wp_jnz]; refine ⟨fun h => ?_, fun _ => hFail⟩
  dsimp only [Arg.val] at h; subst h
  have hSome := hT rfl
  change parseDec (bs.take n.toNat) pArg.val.toNat = some (UInt32.ofBitVec v, p'.toNat) at hSome
  rw [hTake] at hSome
  exact hOk p' v hSome

/-- WP soundness proof for `fd_parse_aig_hdr` against `fdParseAigHdrSpec`. -/
public theorem fd_parse_aig_hdr_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseAigHdrSpec xs m Q X → Func.wp Γ fd_parse_aig_hdr_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X ⟨s, bs, R, hLen, hNoWrap, hm, hQ⟩
  let bufPtr := if isImpl == 0#32 then s.aig0_ptr else s.aig1_ptr
  let bufLen := if isImpl == 0#32 then s.aig0_len else s.aig1_len
  have hLenLe : bufLen.toNat ≤ bs.length := Nat.le_of_eq hLen
  have hTake : bs.take bufLen.toNat = bs := by rw [hLen, List.take_length]
  rw [fdCtxMem_eq_At] at hm
  unfold Func.wp fd_parse_aig_hdr_body
  refine wp_join_group (ts := [i64])
    (fun (b, ()) m' => b = bufPtr ∧ (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bs ⋆ R) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨by simp [bufPtr, ‹isImpl = 0#32›], hm⟩
        · ftactic =>
            have hne : (isImpl == 0#32) = false := beq_false_of_ne ‹isImpl ≠ 0#32›
            exact ⟨by simp [bufPtr, hne], hm⟩)
  rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b; dsimp only [Blocks.get]
  refine wp_join_group (ts := [i64])
    (fun (n, ()) m' => n = bufLen ∧ (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bs ⋆ R) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨by simp [bufLen, ‹isImpl = 0#32›], hm1⟩
        · ftactic =>
            have hne : (isImpl == 0#32) = false := beq_false_of_ne ‹isImpl ≠ 0#32›
            exact ⟨by simp [bufLen, hne], hm1⟩)
  rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n; dsimp only [Blocks.get]
  have hm2' : (bytesMem bufPtr bs ⋆ (Eq ((toFdCtx s).At cx) ⋆ R)) m2 := by framecalc using hm2
  have hFailQ : ∀ m', (bytesMem bufPtr bs ⋆ (Eq ((toFdCtx s).At cx) ⋆ R)) m' →
      Q (false, ()) m' := by
    intro m' hm'
    refine hQ false s m' (fun h => by cases h) ?_
    rw [fdCtxMem_eq_At]; framecalc using hm'
  have hFail : wp Γ Q X (Expr.ret (Arg.imm false, ())) m2 := by
    rw [wp_ret]; exact hFailQ m2 hm2'
  clear hm hm1 hm2
  refine wp_hdr_pch Γ hPch hLenLe hNoWrap hTake hm2' hFail fun p0 hp0 => ?_
  refine wp_hdr_pch Γ hPch hLenLe hNoWrap hTake hm2' hFail fun p1 hp1 => ?_
  refine wp_hdr_pch Γ hPch hLenLe hNoWrap hTake hm2' hFail fun p2 hp2 => ?_
  refine wp_hdr_pch Γ hPch hLenLe hNoWrap hTake hm2' hFail fun p3 hp3 => ?_
  refine wp_hdr_pnum Γ hPnum hLenLe hNoWrap hTake hm2' hFail fun pM vM hpM => ?_
  refine wp_hdr_pch Γ hPch hLenLe hNoWrap hTake hm2' hFail fun p4 hp4 => ?_
  refine wp_hdr_pnum Γ hPnum hLenLe hNoWrap hTake hm2' hFail fun pI vI hpI => ?_
  refine wp_hdr_pch Γ hPch hLenLe hNoWrap hTake hm2' hFail fun p5 hp5 => ?_
  refine wp_hdr_pnum Γ hPnum hLenLe hNoWrap hTake hm2' hFail fun pL vL hpL => ?_
  refine wp_hdr_pch Γ hPch hLenLe hNoWrap hTake hm2' hFail fun p6 hp6 => ?_
  refine wp_hdr_pnum Γ hPnum hLenLe hNoWrap hTake hm2' hFail fun pO vO hpO => ?_
  refine wp_hdr_pch Γ hPch hLenLe hNoWrap hTake hm2' hFail fun p7 hp7 => ?_
  refine wp_hdr_pnum Γ hPnum hLenLe hNoWrap hTake hm2' hFail fun pA vA hpA => ?_
  refine wp_hdr_pch Γ hPch hLenLe hNoWrap hTake hm2' hFail fun p8 hp8 => ?_
  sym =>
    fsteps_nogrp
    · ftactic => exact hFailQ _ hm2'
    · ftactic => exact hFailQ _ hm2'
    · ftactic =>
        rename_i hNotMax
        have ⟨hLe, hSum⟩ := (aig_hdr_check_iff vM vI vL vA).mp ⟨hNotMax, hc⟩
        have hHdr := parseAigerHdr_of_steps
          hp0 hp1 hp2 hp3 hpM hp4 hpI hp5 hpL hp6 hpO hp7 hpA hp8 hLe hSum
        obtain ⟨s', hs'⟩ : ∃ s' : FdCtxState, s' =
            if isImpl == 0#32 then
              { s with M0 := vM, I0 := vI, L0 := vL, O0 := vO, A0 := vA, pos0 := p8 }
            else
              { s with M1 := vM, I1 := vI, L1 := vL, O1 := vO, A1 := vA, pos1 := p8 } :=
          ⟨_, rfl⟩
        refine wp_join_group (ts := []) (fun () m' =>
          (Eq ((toFdCtx s').At cx) ⋆ bytesMem bufPtr bs ⋆ R) m') ?_ ?_
        · intro _ ⟨⟩ m'' hm''
          change Q (true, ()) m''
          refine hQ true s' m''
            (fun _ => ⟨⟨vM.toNat, vI.toNat, vL.toNat, vO.toNat, vA.toNat⟩,
              p8.toNat, hHdr, ?_⟩) ?_
          · rw [hs']; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; split <;> rfl
          · rw [fdCtxMem_eq_At]; exact hm''
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have heq : (isImpl == 0#32) = true := beq_iff_eq.mpr ‹isImpl = 0#32›
                simp only [hs', heq, ↓reduceIte, ← toFdCtx_set_hdr0]; framecalc
            · ftactic =>
                have hne : (isImpl == 0#32) = false := beq_false_of_ne ‹isImpl ≠ 0#32›
                simp only [hs', hne, Bool.false_eq_true, ↓reduceIte, ← toFdCtx_set_hdr1]; framecalc

private theorem remap_u32_le_2p61 (x : BitVec 32) {n : Nat} (h : n = x.toNat) : n ≤ 2 ^ 61 :=
  h ▸ Nat.le_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 61))

private theorem remap_pi_idx (l i0 : BitVec 32) {len : Nat}
    (hLen : len = i0.toNat) (hNe : (l >>> 1#32).toNat ≠ 0) (hLe : (l >>> 1#32).toNat ≤ i0.toNat) :
    l.toNat / 2 - 1 < i0.toNat ∧ ((l >>> 1) - 1#32).toNat = (l >>> 1#32).toNat - 1 ∧
      ((l >>> 1) - 1#32).toNat < len := by
  have hDiv : (l >>> 1#32).toNat = l.toNat / 2 := bv32_lsr1_toNat l
  have hSub : ((l >>> 1) - 1#32).toNat = (l >>> 1#32).toNat - 1 := by
    rw [show l >>> 1 = l >>> 1#32 from rfl,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by show 1 ≤ (l >>> 1#32).toNat; omega))]
    rfl
  exact ⟨by omega, hSub, by rw [hLen, hSub]; omega⟩

private theorem remap_two_mul_lt32 {nd nPi : Nat} (hLe : nd ≤ nPi)
    (hMax : nPi + 1 < fdCecMaxNodesNat) : 2 * nd < 2 ^ 32 := by
  unfold fdCecMaxNodesNat at hMax; omega

private theorem remap_il_add_toNat (i0 lx m : BitVec 32) {ax : Nat}
    (hSum : m.toNat = i0.toNat + lx.toNat + ax) :
    (i0 + lx).toNat = i0.toNat + lx.toNat := by
  have hm := m.isLt
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem remap_and_out_lt32 {nd il a off : Nat}
    (hGt : ¬ nd ≤ il) (hLe : nd ≤ il + a) (hMax : off + a < fdCecMaxNodesNat) :
    2 * (off + (nd - (il + 1))) < 2 ^ 32 := by
  unfold fdCecMaxNodesNat at hMax; omega

private theorem remap_impl_latch_idx (l i0 l1 : BitVec 32) {len : Nat}
    (hLen : len = l1.toNat)
    (hGt : ¬ (l >>> 1#32).toNat ≤ i0.toNat) (hLe : (l >>> 1#32).toNat ≤ i0.toNat + l1.toNat) :
    ((l >>> 1) - (i0 + 1#32)).toNat = (l >>> 1#32).toNat - (i0.toNat + 1) ∧
      ((l >>> 1) - (i0 + 1#32)).toNat < len := by
  have hl : (l >>> 1#32).toNat < 2 ^ 32 := (l >>> 1#32).isLt
  have hI1 : (i0 + 1#32).toNat = i0.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hSub : ((l >>> 1) - (i0 + 1#32)).toNat = (l >>> 1#32).toNat - (i0.toNat + 1) := by
    rw [show l >>> 1 = l >>> 1#32 from rfl,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hI1]; omega)), hI1]
  exact ⟨hSub, by rw [hLen, hSub]; omega⟩

/-- WP soundness proof for `fd_remap_gold_lit` against `fdRemapGoldLitSpec`. -/
public theorem fd_remap_gold_lit_wp (Γ : Env) :
    ∀ xs m Q X, fdRemapGoldLitSpec xs m Q X → Func.wp Γ fd_remap_gold_lit_body xs m Q X := by
  rintro ⟨cx, l, ⟨⟩⟩ m Q X ⟨s, rm, R, hM, hSum, hPiM, hMax, hm, hQ⟩
  rw [fdCtxMem_eq_At] at hm
  have hPiLen : (fdPiValList rm s.I0.toNat).length = s.I0.toNat := fdPiValList_length rm s.I0.toNat
  have hPiFit : (fdPiValList rm s.I0.toNat).length ≤ 2 ^ 61 := remap_u32_le_2p61 s.I0 hPiLen
  have hPiMax : s.n_pi_m.toNat + 1 < fdCecMaxNodesNat :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hMax
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [i32])
        (fun (rn, ()) m' => m' = m ∧
          rn = (remapGoldNode s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
            ((l >>> 1#32).toNat)).toBitVec)
        ?_ ?_
      · rintro _ ⟨rn, ⟨⟩⟩ m1 ⟨rfl, hrn⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            have hsft : (UInt32.ofBitVec l >>> 1).toNat = (l >>> 1#32).toNat := rfl
            rw [hrn, ← bv_xor_u32]
            simpa only [remapGoldLit, hsft] using hQ
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h0 : l.toNat >>> 1 = 0 := by
                have h := congrArg BitVec.toNat ‹l >>> 1#32 = 0#32›
                simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h
              refine ⟨rfl, ?_⟩
              simp [remapGoldNode, h0]
          · ftactic =>
              refine wp_join_group (ts := [i32])
                (fun (rn, ()) m' => m' = m ∧
                  rn = (remapGoldNode s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
                    ((l >>> 1#32).toNat)).toBitVec)
                (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
              intro J1 hJ1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                      ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                    have hNdLe : (l >>> 1#32).toNat ≤ s.I0.toNat :=
                      BitVec.le_def.mp ‹l >>> 1#32 ≤ s.I0›
                    have hDiv : (l >>> 1#32).toNat = l.toNat / 2 := bv32_lsr1_toNat l
                    obtain ⟨hIdxI, _hSub1, hIdxLt⟩ := remap_pi_idx l s.I0 hPiLen hNdNe hNdLe
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [i32])
                          (fun (rn, ()) m' => m' = m ∧
                            rn = (remapGoldNode s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
                              ((l >>> 1#32).toNat)).toBitVec)
                          (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
                        intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hGet := fdPiValList_get rm s.I0.toNat (l.toNat / 2 - 1) hIdxI
                              have hPV : (fdPiValList rm s.I0.toNat)[l.toNat / 2 - 1] =
                                  4294967295#32 := by assumption
                              rw [hGet, ← hDiv] at hPV
                              have hNone : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1) =
                                  none := by
                                cases hpc : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1)
                                · rfl
                                · rename_i b
                                  rw [hpc] at hPV
                                  exfalso; cases b <;> exact absurd hPV (by decide)
                              refine ⟨rfl, ?_⟩
                              simp only [remapGoldNode, hNdNe, hNdLe, hNone, beq_iff_eq, ↓reduceIte]
                              exact u32_ofNat_bv_eq _ _
                                (remap_two_mul_lt32
                                  (Nat.le_trans hNdLe
                                    (Nat.le_trans (Nat.le_add_right _ _) hPiM)) hPiMax)
                                (by wnf; simp only [Nat.pow_one])
                          · ftactic =>
                              have hGet := fdPiValList_get rm s.I0.toNat (l.toNat / 2 - 1) hIdxI
                              have hPVNe : (fdPiValList rm s.I0.toNat)[l.toNat / 2 - 1] ≠
                                  4294967295#32 := by assumption
                              rw [hGet, ← hDiv] at hPVNe
                              refine ⟨rfl, ?_⟩
                              simp only [remapGoldNode, hNdNe, hNdLe, beq_iff_eq, ↓reduceIte]
                              rw [hGet, ← hDiv]
                              cases hpc : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1)
                              · exfalso; rw [hpc] at hPVNe; exact hPVNe rfl
                              · rename_i b; cases b <;> rfl
                · ftactic =>
                    refine wp_join_group (ts := [i32])
                      (fun (rn, ()) m' => m' = m ∧
                        rn = (remapGoldNode s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
                          ((l >>> 1#32).toNat)).toBitVec)
                      (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
                    intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                            ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                          have hNdGtI : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0› (BitVec.le_def.mpr hle)
                          have hIL32 := remap_il_add_toNat s.I0 s.L0 s.M0 hSum
                          have hNdLeIL : (l >>> 1#32).toNat ≤ s.I0.toNat + s.L0.toNat := by
                            rw [← hIL32]; exact BitVec.le_def.mp ‹l >>> 1#32 ≤ s.I0 + s.L0›
                          refine ⟨rfl, ?_⟩
                          simp only [remapGoldNode, hNdNe, hNdGtI, hNdLeIL, beq_iff_eq, ↓reduceIte]
                          exact u32_ofNat_bv_eq _ _
                            (remap_two_mul_lt32 (Nat.le_trans hNdLeIL hPiM) hPiMax)
                            (by wnf; simp only [Nat.pow_one])
                      · ftactic =>
                          have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                            ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                          have hNdGtI : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0› (BitVec.le_def.mpr hle)
                          have hIL32 := remap_il_add_toNat s.I0 s.L0 s.M0 hSum
                          have hNdGtIL :
                              ¬ (l >>> 1#32).toNat ≤ s.I0.toNat + s.L0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0 + s.L0› (BitVec.le_def.mpr (by rwa [hIL32]))
                          have hNdLeM :
                              (l >>> 1#32).toNat ≤ s.I0.toNat + s.L0.toNat + s.A0.toNat := by
                            rw [← hSum]
                            simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hM
                          have hOutLt := remap_and_out_lt32 hNdGtIL hNdLeM hMax
                          refine ⟨rfl, ?_⟩
                          simp only [remapGoldNode, hNdNe, hNdGtI, hNdGtIL, beq_iff_eq, ↓reduceIte]
                          apply u32_ofNat_bv_eq _ _ hOutLt
                          wnf; simp only [Nat.pow_one]

/-- WP soundness proof for `fd_remap_impl_lit` against `fdRemapImplLitSpec`. -/
public theorem fd_remap_impl_lit_wp (Γ : Env) :
    ∀ xs m Q X, fdRemapImplLitSpec xs m Q X → Func.wp Γ fd_remap_impl_lit_body xs m Q X := by
  rintro ⟨cx, l, ⟨⟩⟩ m Q X ⟨s, rm, R, hWf, hM, hSum, hPiM, hMax, hm, hQ⟩
  rw [fdCtxMem_eq_At] at hm
  have hPiLen : (fdPiValList rm s.I0.toNat).length = s.I0.toNat := fdPiValList_length rm s.I0.toNat
  have hPiFit : (fdPiValList rm s.I0.toNat).length ≤ 2 ^ 61 := remap_u32_le_2p61 s.I0 hPiLen
  have hR1Len : (fdRemap1LatchList s.I0.toNat s.L0.toNat rm).length = s.L1.toNat := by
    rw [fdRemap1LatchList_length, hWf.entries_sz]
  have hR1Fit : (fdRemap1LatchList s.I0.toNat s.L0.toNat rm).length ≤ 2 ^ 61 :=
    remap_u32_le_2p61 s.L1 hR1Len
  have hPiMax : s.n_pi_m.toNat + 1 < fdCecMaxNodesNat :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hMax
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [i32])
        (fun (rn, ()) m' => m' = m ∧
          rn = (remapImplNode s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
            ((l >>> 1#32).toNat)).toBitVec)
        ?_ ?_
      · rintro _ ⟨rn, ⟨⟩⟩ m1 ⟨rfl, hrn⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            have hsft : (UInt32.ofBitVec l >>> 1).toNat = (l >>> 1#32).toNat := rfl
            rw [hrn, ← bv_xor_u32]
            simpa only [remapImplLit, hsft] using hQ
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h0 : l.toNat >>> 1 = 0 := by
                have h := congrArg BitVec.toNat ‹l >>> 1#32 = 0#32›
                simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h
              refine ⟨rfl, ?_⟩
              simp [remapImplNode, h0]
          · ftactic =>
              refine wp_join_group (ts := [i32])
                (fun (rn, ()) m' => m' = m ∧
                  rn = (remapImplNode s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
                    ((l >>> 1#32).toNat)).toBitVec)
                (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
              intro J1 hJ1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                      ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                    have hNdLe : (l >>> 1#32).toNat ≤ s.I0.toNat :=
                      BitVec.le_def.mp ‹l >>> 1#32 ≤ s.I0›
                    have hDiv : (l >>> 1#32).toNat = l.toNat / 2 := bv32_lsr1_toNat l
                    obtain ⟨hIdxI, _hSub1, hIdxLt⟩ := remap_pi_idx l s.I0 hPiLen hNdNe hNdLe
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [i32])
                          (fun (rn, ()) m' => m' = m ∧
                            rn = (remapImplNode s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
                              ((l >>> 1#32).toNat)).toBitVec)
                          (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
                        intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hGet := fdPiValList_get rm s.I0.toNat (l.toNat / 2 - 1) hIdxI
                              have hPV : (fdPiValList rm s.I0.toNat)[l.toNat / 2 - 1] =
                                  4294967295#32 := by assumption
                              rw [hGet, ← hDiv] at hPV
                              have hNone : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1) =
                                  none := by
                                cases hpc : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1)
                                · rfl
                                · rename_i b
                                  rw [hpc] at hPV
                                  exfalso; cases b <;> exact absurd hPV (by decide)
                              refine ⟨rfl, ?_⟩
                              simp only [remapImplNode, hNdNe, hNdLe, hNone, beq_iff_eq, ↓reduceIte]
                              exact u32_ofNat_bv_eq _ _
                                (remap_two_mul_lt32
                                  (Nat.le_trans hNdLe
                                    (Nat.le_trans (Nat.le_add_right _ _)
                                      (Nat.le_trans (Nat.le_add_right _ _)
                                        (Nat.le_of_eq hPiM.symm)))) hPiMax)
                                (by wnf; simp only [Nat.pow_one])
                          · ftactic =>
                              have hGet := fdPiValList_get rm s.I0.toNat (l.toNat / 2 - 1) hIdxI
                              have hPVNe : (fdPiValList rm s.I0.toNat)[l.toNat / 2 - 1] ≠
                                  4294967295#32 := by assumption
                              rw [hGet, ← hDiv] at hPVNe
                              refine ⟨rfl, ?_⟩
                              simp only [remapImplNode, hNdNe, hNdLe, beq_iff_eq, ↓reduceIte]
                              rw [hGet, ← hDiv]
                              cases hpc : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1)
                              · exfalso; rw [hpc] at hPVNe; exact hPVNe rfl
                              · rename_i b; cases b <;> rfl
                · ftactic =>
                    refine wp_join_group (ts := [i32])
                      (fun (rn, ()) m' => m' = m ∧
                        rn = (remapImplNode s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
                          ((l >>> 1#32).toNat)).toBitVec)
                      (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
                    intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                            ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                          have hNdGtI : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0› (BitVec.le_def.mpr hle)
                          have hIL32 := remap_il_add_toNat s.I0 s.L1 s.M1 hSum
                          have hNdLeIL : (l >>> 1#32).toNat ≤ s.I0.toNat + s.L1.toNat := by
                            rw [← hIL32]; exact BitVec.le_def.mp ‹l >>> 1#32 ≤ s.I0 + s.L1›
                          obtain ⟨hSub, hIdxLt⟩ :=
                            remap_impl_latch_idx l s.I0 s.L1 hR1Len hNdGtI hNdLeIL
                          have hIdxL : ((l >>> 1) - (s.I0 + 1#32)).toNat < rm.entries.size := by
                            have := hIdxLt
                            rw [fdRemap1LatchList_length] at this
                            exact this
                          have hGet := fdRemap1LatchList_get s.I0.toNat s.L0.toNat rm
                            ((l >>> 1 - (s.I0 + 1#32)).toNat) hIdxL
                          have hNdLeIR : (l >>> 1#32).toNat ≤
                              s.I0.toNat + rm.entries.size := by
                            rw [hWf.entries_sz]; exact hNdLeIL
                          have hDiv : (l >>> 1#32).toNat = l.toNat / 2 := bv32_lsr1_toNat l
                          have hIdxSz :
                              (l >>> 1#32).toNat - (s.I0.toNat + 1) < rm.entries.size := by
                            rw [← hSub]; exact hIdxL
                          have hIdxDiv : l.toNat / 2 - (s.I0.toNat + 1) < rm.entries.size := by
                            rwa [← hDiv]
                          have hGetDiv := fdRemap1LatchList_get s.I0.toNat s.L0.toNat rm
                            (l.toNat / 2 - (s.I0.toNat + 1)) hIdxDiv
                          have hGetD :
                              rm.entries.getD ((l >>> 1#32).toNat - (s.I0.toNat + 1)) .free =
                                rm.entries[(l >>> 1#32).toNat - (s.I0.toNat + 1)] := by
                            unfold Array.getD
                            split
                            · rfl
                            · exact absurd hIdxSz ‹_›
                          have hEntDiv : rm.entries[l.toNat / 2 - (s.I0.toNat + 1)] =
                              rm.entries[(l >>> 1#32).toNat - (s.I0.toNat + 1)] := by
                            have : (⟨l.toNat / 2 - (s.I0.toNat + 1), hIdxDiv⟩ :
                                Fin rm.entries.size) =
                                ⟨(l >>> 1#32).toNat - (s.I0.toNat + 1), hIdxSz⟩ :=
                              Fin.ext (congrArg (· - (s.I0.toNat + 1)) hDiv.symm)
                            exact congrArg (fun k : Fin rm.entries.size => rm.entries[k.val]) this
                          refine ⟨rfl, ?_⟩
                          simp only [remapImplNode, hNdNe, hNdGtI, hNdLeIR, beq_iff_eq,
                            ↓reduceIte, hGetD]
                          rw [hGetDiv, hEntDiv]
                          cases rm.entries[(l >>> 1#32).toNat - (s.I0.toNat + 1)] with
                          | goldBit idx inv => rfl
                          | constVal val => cases val <;> rfl
                          | free => rw [← hDiv]
                      · ftactic =>
                          have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                            ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                          have hNdGtI : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0› (BitVec.le_def.mpr hle)
                          have hIL32 := remap_il_add_toNat s.I0 s.L1 s.M1 hSum
                          have hNdGtIL :
                              ¬ (l >>> 1#32).toNat ≤ s.I0.toNat + s.L1.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0 + s.L1› (BitVec.le_def.mpr (by rwa [hIL32]))
                          have hNdGtIR : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat + rm.entries.size := by
                            rw [hWf.entries_sz]; exact hNdGtIL
                          have hNdLeM :
                              (l >>> 1#32).toNat ≤ s.I0.toNat + s.L1.toNat + s.A1.toNat := by
                            rw [← hSum]
                            simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hM
                          have hMax' : (s.n_pi_m.toNat + 1 + s.A0.toNat) + s.A1.toNat <
                              fdCecMaxNodesNat := by rwa [Nat.add_assoc (s.n_pi_m.toNat + 1)]
                          have hOutLt1 : 2 * (s.n_pi_m.toNat + 1 + s.A0.toNat +
                              ((l >>> 1#32).toNat - (s.I0.toNat + s.L1.toNat + 1))) < 2 ^ 32 :=
                            remap_and_out_lt32 hNdGtIL hNdLeM hMax'
                          have hOutLt : 2 * (s.n_pi_m.toNat + 1 + s.A0.toNat +
                              ((l >>> 1#32).toNat - (s.I0.toNat + rm.entries.size + 1))) <
                              2 ^ 32 := by
                            rwa [hWf.entries_sz]
                          refine ⟨rfl, ?_⟩
                          simp only [remapImplNode, hNdNe, hNdGtI, hNdGtIR, beq_iff_eq, ↓reduceIte]
                          apply u32_ofNat_bv_eq _ _ hOutLt
                          rw [hWf.entries_sz]
                          wnf; simp only [Nat.pow_one]

public theorem latch_prefix_push {curLnxt : List (BitVec 32)} {accNxt : Array UInt32}
    {idx : Nat} {nxt : BitVec 32} (hIdx : idx < curLnxt.length) (hAcc : accNxt.size = idx)
    (hPref : ∀ k, k < idx → curLnxt.getD k 0#32 = (accNxt.getD k 0).toBitVec) :
    ∀ k, k < idx + 1 →
      (curLnxt.set idx nxt).getD k 0#32 =
        ((accNxt.push (UInt32.ofBitVec nxt)).getD k 0).toBitVec := by
  intro k hk
  by_cases hlt : k < idx
  · have hkl : k < (curLnxt.set idx nxt).length := by simp; omega
    have hka : k < (accNxt.push (UInt32.ofBitVec nxt)).size := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some,
      List.getElem_set_ne (by omega)]
    rw [Array.getD, dite_eq_left_of_eq_true (eq_true hka)]
    change curLnxt[k]'(by omega) = ((accNxt.push (UInt32.ofBitVec nxt))[k]'hka).toBitVec
    rw [Array.getElem_push_lt (by omega)]
    have h := hPref k hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < curLnxt.length),
      Option.getD_some, Array.getD,
      dite_eq_left_of_eq_true (eq_true (by omega : k < accNxt.size))] at h
    exact h
  · have hkeq : k = idx := by omega
    subst hkeq
    have hkl : k < (curLnxt.set k nxt).length := by simp; omega
    have hka : k < (accNxt.push (UInt32.ofBitVec nxt)).size := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some,
      List.getElem_set_self (by omega)]
    rw [Array.getD, dite_eq_left_of_eq_true (eq_true hka)]
    change nxt = ((accNxt.push (UInt32.ofBitVec nxt))[k]'hka).toBitVec
    rw [Array.getElem_push]
    split
    · exact absurd ‹_› (by omega)
    · rfl

public theorem list_eq_map_toBitVec_of_prefix {xs : List (BitVec 32)} {acc : Array UInt32}
    {n : Nat} (hLen : xs.length = n) (hAcc : acc.size = n)
    (hPref : ∀ k, k < n → xs.getD k 0#32 = (acc.getD k 0).toBitVec) :
    xs = acc.toList.map UInt32.toBitVec := by
  apply List.ext_getElem
  · simp [hLen, hAcc]
  · intro i hi1 hi2
    simp only [List.getElem_map, Array.getElem_toList]
    have h := hPref i (by omega)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Array.getD,
      (by omega : i < acc.size)] using h

private theorem parseLatchesAux_step_nl {bs : List UInt8} {I M total idx pos pos1 : Nat}
    {accNxt : Array UInt32} {accRst : Array LatchReset} {nxt : UInt32}
    (hIdx : idx < total) (hDec : parseDec bs pos = some (nxt, pos1))
    (hMax : nxt.toNat ≤ 2 * M + 1) (hPos : pos1 < bs.length) (hCh : bs[pos1] = 10) :
    parseLatchesAux bs I M total idx pos accNxt accRst =
      parseLatchesAux bs I M total (idx + 1) (pos1 + 1) (accNxt.push nxt) (accRst.push .zero) := by
  conv => lhs; unfold parseLatchesAux
  have hN : ¬ 2 * M + 1 < nxt.toNat := by omega
  simp only [hIdx, ↓reduceDIte, hDec, hN, ↓reduceIte, hPos, hCh, beq_self_eq_true]

private theorem parseLatchesAux_step_sp {bs : List UInt8} {I M total idx pos pos1 pos2 pos3 : Nat}
    {accNxt : Array UInt32} {accRst : Array LatchReset} {nxt rst : UInt32} {lr : LatchReset}
    (hIdx : idx < total) (hDec : parseDec bs pos = some (nxt, pos1))
    (hMax : nxt.toNat ≤ 2 * M + 1) (hPos : pos1 < bs.length) (hCh : bs[pos1] = 32)
    (hDecR : parseDec bs (pos1 + 1) = some (rst, pos2)) (hChNl : parseCh bs pos2 10 = some pos3)
    (hLr : (if rst == 0 then some LatchReset.zero
            else if rst == 1 then some LatchReset.one
            else if rst.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
            else none) = some lr) :
    parseLatchesAux bs I M total idx pos accNxt accRst =
      parseLatchesAux bs I M total (idx + 1) pos3 (accNxt.push nxt) (accRst.push lr) := by
  conv => lhs; unfold parseLatchesAux
  have hN : ¬ 2 * M + 1 < nxt.toNat := by omega
  have hNe10 : (bs[pos1] == 10) = false := by simp [hCh]
  have hEq32 : (bs[pos1] == 32) = true := by simp [hCh]
  simp only [hIdx, ↓reduceDIte, hDec, hN, ↓reduceIte, hPos, hNe10, Bool.false_eq_true, hEq32,
    hDecR, hChNl]
  simp only [hLr]

private theorem u8_eq_of_zext_nat {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 k) : b = UInt8.ofNat k := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h32 := congrArg BitVec.toNat h
  have hbt := b.toNat_lt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)] at h32
  simpa [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk] using h32

private theorem nat_sub_add1_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by omega

private theorem fd_maxlit_lt32 {x : Nat} (h : x ≤ 0x03FFFFFE) : 2 * x + 1 < 2 ^ 32 := by omega

private theorem fd_latch_sum_lt {M I L A idx : Nat}
    (hMax : M ≤ 0x03FFFFFE) (hEq : M = I + L + A) (hIdx : idx < L) :
    I + 1 + idx < 2 ^ 31 := by omega

private theorem fd_parse_latches_core (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (cx : BitVec 64) (isImpl : BitVec 32) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (s : FdCtxState) (bufPtr bufLen pos0 : BitVec 64) (vI vL vM : BitVec 32)
    (lnxtPtr : BitVec 64) (hdr : AigerHdr) (lnxtInit : List (BitVec 32))
    (bufBytes : List UInt8) (Rloop : Mem 64 → Prop)
    (hPtr0 : isImpl = 0#32 → bufPtr = s.aig0_ptr) (hPtr1 : isImpl ≠ 0#32 → bufPtr = s.aig1_ptr)
    (hLen0 : isImpl = 0#32 → bufLen = s.aig0_len) (hLen1 : isImpl ≠ 0#32 → bufLen = s.aig1_len)
    (hPos0 : isImpl = 0#32 → pos0 = s.pos0) (hPos1 : isImpl ≠ 0#32 → pos0 = s.pos1)
    (hI0 : isImpl = 0#32 → vI = s.I0) (hI1 : isImpl ≠ 0#32 → vI = s.I1)
    (hL0 : isImpl = 0#32 → vL = s.L0) (hL1 : isImpl ≠ 0#32 → vL = s.L1)
    (hM0 : isImpl = 0#32 → vM = s.M0) (hM1 : isImpl ≠ 0#32 → vM = s.M1)
    (hLn0 : isImpl = 0#32 → lnxtPtr = s.lnxt0) (hLn1 : isImpl ≠ 0#32 → lnxtPtr = s.lnxt1)
    (hBufLen : bufLen.toNat = bufBytes.length)
    (hBufNoWrap : bufPtr.toNat + bufLen.toNat < 2 ^ 64)
    (hBufFit : bufBytes.length ≤ 2 ^ 64)
    (hHdrProps : hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A)
    (hVI : vI.toNat = hdr.I) (hVL : vL.toNat = hdr.L) (hVM : vM.toNat = hdr.M)
    (hLnxtLen : lnxtInit.length = hdr.L) (hLnxtFit : lnxtInit.length ≤ 2 ^ 61)
    (hmLoop :
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m)
    (hRetFalse :
      ∀ (lnxt' : List (BitVec 32)) m', lnxt'.length = hdr.L →
        (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
          array (t := i32) lnxtPtr lnxt' ⋆ Rloop) m' → Q (false, ()) m')
    (hRetTrue :
      ∀ (pCur : BitVec 64) (lnxt' : List (BitVec 32)) (accNxt : Array UInt32)
        (accRst : Array LatchReset) m',
        lnxt'.length = hdr.L → lnxt' = accNxt.toList.map UInt32.toBitVec →
        parseLatchesAux bufBytes hdr.I hdr.M hdr.L 0 pos0.toNat #[] #[] =
          some (accNxt, accRst, pCur.toNat) →
        (Eq ((toFdCtx (if isImpl == 0#32 then { s with pos0 := pCur }
                        else { s with pos1 := pCur })).At cx) ⋆
          bytesMem bufPtr bufBytes ⋆ array (t := i32) lnxtPtr lnxt' ⋆ Rloop) m' →
        Q (true, ()) m') :
    Func.wp Γ fd_parse_latches_body (cx, isImpl, ()) m Q X := by
  have hTakeBuf : bufBytes.take bufLen.toNat = bufBytes := by rw [hBufLen, List.take_length]
  have hMaxM : hdr.M ≤ aigerMaxM := hHdrProps.1
  unfold aigerMaxM at hMaxM
  have hMaxLit : (2#32 * vM + 1#32).toNat = 2 * hdr.M + 1 := by
    rw [← hVM]; exact bv32_two_mul_plus1_toNat (fd_maxlit_lt32 (hVM.symm ▸ hMaxM))
  unfold Func.wp fd_parse_latches_body
  refine wp_join_group (ts := [i64])
    (fun (b, ()) m' => b = bufPtr ∧
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hPtr0 ‹_›).symm, hmLoop⟩
        · ftactic => exact ⟨(hPtr1 ‹_›).symm, hmLoop⟩)
  rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
  refine wp_join_group (ts := [i64])
    (fun (n, ()) m' => n = bufLen ∧
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hLen0 ‹_›).symm, hm1⟩
        · ftactic => exact ⟨(hLen1 ‹_›).symm, hm1⟩)
  rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
  refine wp_join_group (ts := [i64])
    (fun (p, ()) m' => p = pos0 ∧
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hPos0 ‹_›).symm, hm2⟩
        · ftactic => exact ⟨(hPos1 ‹_›).symm, hm2⟩)
  rintro _ ⟨pInit, ⟨⟩⟩ m3 ⟨hpI, hm3⟩; subst pInit
  refine wp_join_group (ts := [i32])
    (fun (v, ()) m' => v = vI ∧
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hI0 ‹_›).symm, hm3⟩
        · ftactic => exact ⟨(hI1 ‹_›).symm, hm3⟩)
  rintro _ ⟨iInit, ⟨⟩⟩ m4 ⟨hiI, hm4⟩; subst iInit
  refine wp_join_group (ts := [i32])
    (fun (v, ()) m' => v = vL ∧
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hL0 ‹_›).symm, hm4⟩
        · ftactic => exact ⟨(hL1 ‹_›).symm, hm4⟩)
  rintro _ ⟨lInit, ⟨⟩⟩ m5 ⟨hlI, hm5⟩; subst lInit
  refine wp_join_group (ts := [i32])
    (fun (v, ()) m' => v = vM ∧
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hM0 ‹_›).symm, hm5⟩
        · ftactic => exact ⟨(hM1 ‹_›).symm, hm5⟩)
  rintro _ ⟨mInit, ⟨⟩⟩ m6 ⟨hmI, hm6⟩; subst mInit
  refine wp_join_group (ts := [i64])
    (fun (v, ()) m' => v = lnxtPtr ∧
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hLn0 ‹_›).symm, hm6⟩
        · ftactic => exact ⟨(hLn1 ‹_›).symm, hm6⟩)
  rintro _ ⟨lnxtInitPtr, ⟨⟩⟩ m7 ⟨hlnI, hm7⟩; subst lnxtInitPtr
  sym =>
                                fsteps_nogrp
                                floop (pCur : BitVec 64) (idx : BitVec 32) (_ok : Bool)
                                    (_nxt : BitVec 32) (_rst : BitVec 32)
                                  ghost (curLnxt : List (BitVec 32)) (accNxt : Array UInt32)
                                    (accRst : Array LatchReset)
                                  inv
                                    (hIdx : idx.toNat ≤ hdr.L)
                                    (hLen : curLnxt.length = hdr.L)
                                    (hAcc : accNxt.size = idx.toNat)
                                    (hPref : ∀ k, k < idx.toNat →
                                      curLnxt.getD k 0#32 = (accNxt.getD k 0).toBitVec)
                                    (hParse :
                                      parseLatchesAux bufBytes hdr.I hdr.M hdr.L 0
                                          pos0.toNat #[] #[] =
                                        parseLatchesAux bufBytes hdr.I hdr.M hdr.L idx.toNat
                                          pCur.toNat accNxt accRst)
                                  mem (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                                    array (t := i32) lnxtPtr curLnxt ⋆ Rloop)
                                  decreasing (hdr.L - idx.toNat)
                                · fsteps_nogrp
                                  ftactic =>
                                    refine ⟨(lnxtInit, #[], #[]), Nat.zero_le _, hLnxtLen,
                                      rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl, hm7⟩
                                · fsteps_nogrp
                                  · fcall hPnum
                                    fsteps_nogrp
                                    · ftactic => apply hRetFalse curLnxt _ hLen; framecalc
                                    · ftactic => apply hRetFalse curLnxt _ hLen; framecalc
                                    · ftactic =>
                                        rename_i ok1 p1 nxt1 hNumT hNumF hk1 hNxtLe
                                        have hIdxLt : idx.toNat < hdr.L :=
                                          hVL ▸ BitVec.lt_def.mp ‹idx < vL›
                                        have hp1Lt : p1.toNat < bufBytes.length :=
                                          hBufLen ▸ Nat.lt_of_not_le
                                            (fun hle => hc (BitVec.le_def.mpr hle))
                                        have hp1Add : (p1 + 1).toNat = p1.toNat + 1 :=
                                          bv64_add1_toNat (Nat.lt_of_le_of_lt
                                            (hBufLen ▸ hp1Lt) bufLen.isLt)
                                        have hNxt1Le : nxt1.toNat ≤ 2 * hdr.M + 1 :=
                                          Nat.le_of_not_lt (hMaxLit ▸
                                            fun hlt => hNxtLe (BitVec.lt_def.mpr hlt))
                                        have hNum1 : parseDec bufBytes pCur.toNat =
                                            some (UInt32.ofBitVec nxt1, p1.toNat) := by
                                          simpa [hTakeBuf] using hNumT hk1
                                        rw [bytesMem_eq_bytes bufPtr bufBytes hBufFit] at *
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rw [← bytesMem_eq_bytes bufPtr bufBytes hBufFit] at *
                                            refine wp_join_group (ts := [i64, .bool, i32])
                                              (fun (pAfter, _, _, ()) m' =>
                                                (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                                                  array (t := i32) lnxtPtr curLnxt ⋆ Rloop) m' ∧
                                                ∃ lr : LatchReset,
                                                  parseLatchesAux bufBytes hdr.I hdr.M hdr.L 0
                                                    pos0.toNat #[] #[] =
                                                  parseLatchesAux bufBytes hdr.I hdr.M hdr.L
                                                    (idx.toNat + 1) pAfter.toNat
                                                    (accNxt.push (UInt32.ofBitVec nxt1))
                                                    (accRst.push lr))
                                              ?_ ?_
                                            · rintro _ ⟨pAfter, okJ, rstJ, ⟨⟩⟩ mJ ⟨hmJ, lr, hPNext⟩
                                              have hCurFit : curLnxt.length ≤ 2 ^ 61 := by
                                                rw [hLen, ← hLnxtLen]; exact hLnxtFit
                                              have hIdxCur : idx.toNat < curLnxt.length :=
                                                hLen.symm ▸ hIdxLt
                                              have hIdxAdd : (idx + 1).toNat = idx.toNat + 1 :=
                                                bv32_add1_toNat (Nat.lt_of_le_of_lt
                                                  (hVL ▸ hIdxLt) vL.isLt)
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine ⟨(curLnxt.set idx.toNat nxt1,
                                                      accNxt.push (UInt32.ofBitVec nxt1),
                                                      accRst.push lr),
                                                    ⟨by
                                                        rw [hIdxAdd]
                                                        exact Nat.succ_le_of_lt hIdxLt,
                                                      by simp [hLen],
                                                      by rw [Array.size_push, hAcc, hIdxAdd],
                                                      fun k hk => by
                                                        rw [hIdxAdd] at hk
                                                        exact latch_prefix_push (nxt := nxt1)
                                                          hIdxCur
                                                          hAcc hPref k hk,
                                                      by rw [hIdxAdd]; exact hPNext,
                                                      by framecalc⟩,
                                                    by rw [hIdxAdd]; exact nat_sub_add1_lt hIdxLt⟩
                                            · intro J2 hJ2
                                              have hByteCh :
                                                  BitVec.ofInt 8 (Int.ofBytes
                                                    ((bufBytes.drop p1.toNat).take 1)) =
                                                    (bufBytes[p1.toNat]'hp1Lt).toBitVec := by
                                                rw [FC.ofInt_ofBytes_take1 bufBytes p1.toNat hp1Lt]
                                              sym =>
                                                fsteps_nogrp
                                                · fcall hPnum
                                                  fsteps_nogrp
                                                  · fcall hPch
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        apply hRetFalse curLnxt _ hLen; framecalc
                                                    · ftactic =>
                                                        rename_i hCh32Raw ok2 p2 rst2 hN2T hN2F hk2
                                                          ok3 p3 hC3T hC3F hk3 hNe0 hNe1
                                                        have hCh32 : bufBytes[p1.toNat] = 32 :=
                                                          u8_eq_of_zext_nat (by decide) (by
                                                            simpa +zetaDelta [hByteCh] using
                                                              hCh32Raw)
                                                        have hEq2' : rst2 = 2 * (vI + 1 + idx) := hc
                                                        have hNe0' : (UInt32.ofBitVec rst2 == 0) =
                                                            false :=
                                                          beq_false_of_ne (fun heq =>
                                                            hNe0 (congrArg UInt32.toBitVec heq))
                                                        have hNe1' : (UInt32.ofBitVec rst2 == 1) =
                                                            false :=
                                                          beq_false_of_ne (fun heq =>
                                                            hNe1 (congrArg UInt32.toBitVec heq))
                                                        have h2Eq : (UInt32.ofBitVec rst2).toNat =
                                                            2 * (hdr.I + 1 + idx.toNat) := by
                                                          have hSum :
                                                              hdr.I + 1 + idx.toNat < 2 ^ 31 :=
                                                            fd_latch_sum_lt hMaxM hHdrProps.2 hIdxLt
                                                          rw [u32_ofBV_toNat, hEq2', ← hVI]
                                                          exact bv32_two_mul_add1_toNat
                                                            (by rwa [hVI])
                                                        have hDecR :
                                                            parseDec bufBytes (p1.toNat + 1) =
                                                              some
                                                                (UInt32.ofBitVec rst2,
                                                                p2.toNat) := by
                                                          have h := hN2T hk2
                                                          rwa [hTakeBuf, hp1Add] at h
                                                        have hChNl : parseCh bufBytes p2.toNat 10 =
                                                            some p3.toNat := by
                                                          simpa [hTakeBuf] using hC3T hk3
                                                        refine ⟨by framecalc, .undef, ?_⟩
                                                        rw [hParse]
                                                        exact parseLatchesAux_step_sp hIdxLt hNum1
                                                          hNxt1Le hp1Lt hCh32 hDecR hChNl
                                                          (by simp [hNe0', hNe1', h2Eq])
                                                    · ftactic =>
                                                        rename_i hCh32Raw ok2 p2 rst2 hN2T hN2F hk2
                                                          ok3 p3 hC3T hC3F hk3 hNe0
                                                        have hCh32 : bufBytes[p1.toNat] = 32 :=
                                                          u8_eq_of_zext_nat (by decide) (by
                                                            simpa +zetaDelta [hByteCh] using
                                                              hCh32Raw)
                                                        have hEq1' : rst2 = 1 := hc
                                                        have hNe0' : (UInt32.ofBitVec rst2 == 0) =
                                                            false :=
                                                          beq_false_of_ne (fun heq =>
                                                            hNe0 (congrArg UInt32.toBitVec heq))
                                                        have hEq1U : UInt32.ofBitVec rst2 = 1 :=
                                                          UInt32.eq_of_toBitVec_eq hEq1'
                                                        have hDecR :
                                                            parseDec bufBytes (p1.toNat + 1) =
                                                              some
                                                                (UInt32.ofBitVec rst2,
                                                                p2.toNat) := by
                                                          have h := hN2T hk2
                                                          rwa [hTakeBuf, hp1Add] at h
                                                        have hChNl : parseCh bufBytes p2.toNat 10 =
                                                            some p3.toNat := by
                                                          simpa [hTakeBuf] using hC3T hk3
                                                        refine ⟨by framecalc, .one, ?_⟩
                                                        rw [hParse]
                                                        exact parseLatchesAux_step_sp hIdxLt hNum1
                                                          hNxt1Le hp1Lt hCh32 hDecR hChNl
                                                          (by simp [hEq1U])
                                                    · ftactic =>
                                                        rename_i hCh32Raw ok2 p2 rst2 hN2T hN2F hk2
                                                          ok3 p3 hC3T hC3F hk3
                                                        have hCh32 : bufBytes[p1.toNat] = 32 :=
                                                          u8_eq_of_zext_nat (by decide) (by
                                                            simpa +zetaDelta [hByteCh] using
                                                              hCh32Raw)
                                                        have hEq0' : rst2 = 0 := hc
                                                        have hEq0U : UInt32.ofBitVec rst2 = 0 :=
                                                          UInt32.eq_of_toBitVec_eq hEq0'
                                                        have hDecR :
                                                            parseDec bufBytes (p1.toNat + 1) =
                                                              some
                                                                (UInt32.ofBitVec rst2,
                                                                p2.toNat) := by
                                                          have h := hN2T hk2
                                                          rwa [hTakeBuf, hp1Add] at h
                                                        have hChNl : parseCh bufBytes p2.toNat 10 =
                                                            some p3.toNat := by
                                                          simpa [hTakeBuf] using hC3T hk3
                                                        refine ⟨by framecalc, .zero, ?_⟩
                                                        rw [hParse]
                                                        exact parseLatchesAux_step_sp hIdxLt hNum1
                                                          hNxt1Le hp1Lt hCh32 hDecR hChNl
                                                          (by simp [hEq0U])
                                                    · ftactic =>
                                                        apply hRetFalse curLnxt _ hLen; framecalc
                                                  · ftactic =>
                                                     apply hRetFalse curLnxt _ hLen; framecalc
                                                · ftactic =>
                                                    apply hRetFalse curLnxt _ hLen; framecalc
                                                · ftactic =>
                                                    have hCh10 : bufBytes[p1.toNat] = 10 := by
                                                      have h0 : BitVec.setWidth 32
                                                          (bufBytes[p1.toNat]'hp1Lt).toBitVec =
                                                          10#32 := by
                                                        simpa +zetaDelta [hByteCh] using hc
                                                      exact u8_eq_of_zext_nat (by decide) h0
                                                    refine ⟨by framecalc, .zero, ?_⟩
                                                    rw [hParse, hp1Add]
                                                    exact parseLatchesAux_step_nl hIdxLt hNum1
                                                      hNxt1Le hp1Lt hCh10
                                    · ftactic => apply hRetFalse curLnxt _ hLen; framecalc
                                  · ftactic =>
                                      refine wp_join_group (ts := [])
                                        (fun () m' =>
                                          (Eq ((toFdCtx (if isImpl == 0#32 then
                                              { s with pos0 := pCur } else
                                              { s with pos1 := pCur })).At cx) ⋆
                                            bytesMem bufPtr bufBytes ⋆
                                            array (t := i32) lnxtPtr curLnxt ⋆ Rloop) m')
                                        ?_ ?_
                                      · rintro _ ⟨⟩ mEnd hmEnd
                                        have hIdxEq : idx.toNat = hdr.L :=
                                          Nat.le_antisymm hIdx (Nat.le_of_not_lt
                                            (hVL ▸ fun hlt => ‹¬ idx < vL› (BitVec.lt_def.mpr hlt)))
                                        have hArr := list_eq_map_toBitVec_of_prefix hLen
                                          (by rw [hAcc, hIdxEq]) (by simpa [hIdxEq] using hPref)
                                        have hEnd :
                                            parseLatchesAux bufBytes hdr.I hdr.M hdr.L 0 pos0.toNat
                                              #[] #[] = some (accNxt, accRst, pCur.toNat) := by
                                          rw [hParse]; unfold parseLatchesAux
                                          simp [hIdxEq]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hRetTrue pCur curLnxt accNxt accRst mEnd hLen hArr
                                              hEnd hmEnd
                                      · intro J hJ
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hEq : (if isImpl == 0#32 then
                                                  { s with pos0 := pCur } else
                                                  { s with pos1 := pCur }) =
                                                  { s with pos0 := pCur } := by
                                                simp [‹isImpl = 0#32›]
                                              rw [hEq]
                                              framecalc
                                          · ftactic =>
                                              have hEq : (if isImpl == 0#32 then
                                                  { s with pos0 := pCur } else
                                                  { s with pos1 := pCur }) =
                                                  { s with pos1 := pCur } := by
                                                simp [beq_false_of_ne ‹isImpl ≠ 0#32›]
                                              rw [hEq]
                                              framecalc

private theorem sep_pull (Q P R : Mem 64 → Prop) : P ⋆ (Q ⋆ R) = Q ⋆ (P ⋆ R) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm P Q, Std.ExtHashMap.sep_assoc]

private theorem fdArenaMem_frame_lnxt0 (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs cec2Bs : List UInt8)
    (piVal r1Latch _lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (R : Mem 64 → Prop) :
    ∃ Rloop,
      (∀ (s' : FdCtxState) (lnxt0' : List (BitVec 32)),
        s'.work_ptr = s.work_ptr → s'.work_cap = s.work_cap → s'.cec2_len = s.cec2_len →
        s'.pi_val = s.pi_val → s'.remap1_latch = s.remap1_latch →
        s'.lnxt0 = s.lnxt0 → s'.out0 = s.out0 → s'.lnxt1 = s.lnxt1 → s'.out1 = s.out1 →
        s'.I0 = s.I0 → s'.L0 = s.L0 → s'.O0 = s.O0 → s'.L1 = s.L1 → s'.O1 = s.O1 →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cx cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 ⋆ R) =
        (Eq ((toFdCtx s').At cx) ⋆ bytesMem s.aig0_ptr aig0Bs ⋆
          array (t := i32) s.lnxt0 lnxt0' ⋆ Rloop)) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    array (t := i32) s.pi_val piVal ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    array (t := i32) s.remap1_latch r1Latch ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro s' lnxt0' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fdCtxMem_eq_At]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (array (t := i32) s.lnxt0 lnxt0')]
  simp only [sep_pull (bytesMem s.aig0_ptr aig0Bs)]
  simp only [sep_pull (Eq ((toFdCtx s').At cx))]

private theorem fdArenaMem_frame_lnxt1 (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 _lnxt1 out1 : List (BitVec 32)) (R : Mem 64 → Prop) :
    ∃ Rloop,
      (∀ (s' : FdCtxState) (lnxt1' : List (BitVec 32)),
        s'.work_ptr = s.work_ptr → s'.work_cap = s.work_cap → s'.cec2_len = s.cec2_len →
        s'.pi_val = s.pi_val → s'.remap1_latch = s.remap1_latch →
        s'.lnxt0 = s.lnxt0 → s'.out0 = s.out0 → s'.lnxt1 = s.lnxt1 → s'.out1 = s.out1 →
        s'.I0 = s.I0 → s'.L0 = s.L0 → s'.O0 = s.O0 → s'.L1 = s.L1 → s'.O1 = s.O1 →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1' out1 ⋆ R) =
        (Eq ((toFdCtx s').At cx) ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          array (t := i32) s.lnxt1 lnxt1' ⋆ Rloop)) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    array (t := i32) s.pi_val piVal ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    array (t := i32) s.remap1_latch r1Latch ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro s' lnxt1' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fdCtxMem_eq_At]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (array (t := i32) s.lnxt1 lnxt1')]
  simp only [sep_pull (bytesMem s.aig1_ptr aig1Bs)]
  simp only [sep_pull (Eq ((toFdCtx s').At cx))]

/-- Base WP soundness proof for `fd_parse_latches` over `FdInitBase`. -/
private theorem fd_parse_latches_base_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseLatchesSpecOf (fun h => h) FdInitBase xs m Q X →
      Func.wp Γ fd_parse_latches_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm,
      R, hInit, hm, hQ⟩
  rcases hInit with ⟨hHdr0P, hHdr1P, t⟩
  have hM0 := t.2.2.2.2.1
  have hI0 := t.2.2.2.2.2.1
  have hL0 := t.2.2.2.2.2.2.1
  have hM1 := t.2.2.2.2.2.2.2.2.2.1
  have hI1 := t.2.2.2.2.2.2.2.2.2.2.1
  have hL1 := t.2.2.2.2.2.2.2.2.2.2.2.1
  have tBuf := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hL0Len := tBuf.2.2.2.1
  have hL1Len := tBuf.2.2.2.2.2.1
  have hLay := tBuf.2.2.2.2.2.2.2
  have hA0Len := hLay.1
  have hA1Len := hLay.2.1
  have hNw0 := hLay.2.2.2.2.2.1
  have hNw1 := hLay.2.2.2.2.2.2.1
  by_cases hIs : isImpl = 0#32
  · have hIsB : (isImpl == 0#32) = true := beq_iff_eq.mpr hIs
    simp only [hIsB, ↓reduceIte] at hQ
    obtain ⟨Rloop, hFrame⟩ := fdArenaMem_frame_lnxt0 s cx aig0Bs aig1Bs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 R
    have hF0 := hFrame s lnxt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine fd_parse_latches_core Γ hPch hPnum cx isImpl m Q X s
      s.aig0_ptr s.aig0_len s.pos0 s.I0 s.L0 s.M0 s.lnxt0 hdr0 lnxt0 aig0Bs Rloop
      (fun _ => rfl) (fun h => absurd hIs h) (fun _ => rfl) (fun h => absurd hIs h)
      (fun _ => rfl) (fun h => absurd hIs h) (fun _ => rfl) (fun h => absurd hIs h)
      (fun _ => rfl) (fun h => absurd hIs h) (fun _ => rfl) (fun h => absurd hIs h)
      (fun _ => rfl) (fun h => absurd hIs h)
      hA0Len hNw0 (Nat.le_of_lt (hA0Len ▸ s.aig0_len.isLt)) hHdr0P hI0 hL0 hM0 hL0Len
      (Nat.le_trans (Nat.le_of_lt (hL0Len ▸ hL0 ▸ s.L0.isLt)) (by decide))
      (hF0 ▸ hm) ?_ ?_
    · intro lnxt' m' hlen hm'
      refine hQ false s lnxt' lnxt1 m' (fun h => by cases h) (fun _ => rfl) hlen hL1Len ?_
      rwa [hFrame s lnxt' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    · intro pCur lnxt' accNxt accRst m' hlen harr hEnd hm'
      simp only [hIsB, ↓reduceIte] at hm'
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = { s with pos0 := pCur } := ⟨_, rfl⟩
      rw [← hs1] at hm'
      refine hQ true s1 lnxt' lnxt1 m' ?_ (fun h => by cases h) hlen hL1Len ?_
      · intro _; exact ⟨accNxt, accRst, pCur.toNat, hEnd, hs1 ▸ by simp, harr, rfl⟩
      · rwa [hFrame s1 lnxt' (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)]
  · have hIsB : (isImpl == 0#32) = false := beq_false_of_ne hIs
    simp only [hIsB, Bool.false_eq_true, ↓reduceIte] at hQ
    obtain ⟨Rloop, hFrame⟩ := fdArenaMem_frame_lnxt1 s cx aig0Bs aig1Bs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 R
    have hF0 := hFrame s lnxt1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine fd_parse_latches_core Γ hPch hPnum cx isImpl m Q X s
      s.aig1_ptr s.aig1_len s.pos1 s.I1 s.L1 s.M1 s.lnxt1 hdr1 lnxt1 aig1Bs Rloop
      (fun h => absurd h hIs) (fun _ => rfl) (fun h => absurd h hIs) (fun _ => rfl)
      (fun h => absurd h hIs) (fun _ => rfl) (fun h => absurd h hIs) (fun _ => rfl)
      (fun h => absurd h hIs) (fun _ => rfl) (fun h => absurd h hIs) (fun _ => rfl)
      (fun h => absurd h hIs) (fun _ => rfl)
      hA1Len hNw1 (Nat.le_of_lt (hA1Len ▸ s.aig1_len.isLt)) hHdr1P hI1 hL1 hM1 hL1Len
      (Nat.le_trans (Nat.le_of_lt (hL1Len ▸ hL1 ▸ s.L1.isLt)) (by decide))
      (hF0 ▸ hm) ?_ ?_
    · intro lnxt' m' hlen hm'
      refine hQ false s lnxt0 lnxt' m' (fun h => by cases h) (fun _ => rfl) hL0Len hlen ?_
      rwa [hFrame s lnxt' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    · intro pCur lnxt' accNxt accRst m' hlen harr hEnd hm'
      simp only [hIsB, Bool.false_eq_true, ↓reduceIte] at hm'
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = { s with pos1 := pCur } := ⟨_, rfl⟩
      rw [← hs1] at hm'
      refine hQ true s1 lnxt0 lnxt' m' ?_ (fun h => by cases h) hL0Len hlen ?_
      · intro _; exact ⟨accNxt, accRst, pCur.toNat, hEnd, hs1 ▸ by simp, harr, rfl⟩
      · rwa [hFrame s1 lnxt' (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)]

/-- Header-parametric WP soundness for `fd_parse_latches` (`v07` and `v19`). -/
public theorem fd_parse_latches_wp_of {Hdr : Type} (toHdr : Hdr → AigerHdr)
    (initOk : FdInitOkPred Hdr)
    (hToBase : ∀ {s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      FdInitBase s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 (toHdr h0) (toHdr h1) rm)
    (Γ : Env) (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseLatchesSpecOf toHdr initOk xs m Q X →
      Func.wp Γ fd_parse_latches_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, a0, a1, rmBs, cec2, pv, r1, l0, o0, l1, o1, h0, h1, rm, R, hInit, hm, hQ⟩
  exact fd_parse_latches_base_wp Γ hPch hPnum (cx, isImpl, ()) m Q X
    ⟨s, a0, a1, rmBs, cec2, pv, r1, l0, o0, l1, o1, toHdr h0, toHdr h1, rm, R,
      hToBase hInit, hm, hQ⟩

/-- WP soundness proof for `fd_parse_latches` against `fdParseLatchesSpec`. -/
public theorem fd_parse_latches_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseLatchesSpec xs m Q X → Func.wp Γ fd_parse_latches_body xs m Q X :=
  fd_parse_latches_wp_of (fun h => h) FdInitOk fdInitOk_to_base Γ hPch hPnum

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
