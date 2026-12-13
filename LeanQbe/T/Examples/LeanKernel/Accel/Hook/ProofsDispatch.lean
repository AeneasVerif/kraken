/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Proofs
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvVerify
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# End-to-End Read-Only Hook Dispatch `WP` Proofs (`Accel/Hook/ProofsDispatch`)

Proves all `3` remaining `Hook/Dispatch` functions against their `SpecEnv` contracts, closing the
end-to-end refinement from `lk_hook_eval_ro` straight through verified `CoreVM.lqb0_exec` to
`Lqb0.InterpSpec.runSafeLqb0` and `Det.evalFuelFree` (`0` `sorry`/`admit`/`native_decide`,
`<= std3`, preserving `Eq m_ro` identically):
- `lk_ro_recognize_trigger_wp`
- `lk_hook_prepare_ro_wp`
- `lk_hook_eval_ro_wp`
- `lk_hook_eval_ro_ok_eq_evalFuelFree`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsDispatch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvVerify

/-! ## 1. Pure & Spatial Bridge Helpers (`RoExpr`, `CoreVmCfg`, `loadLE`/`decodeU64LE`) -/

private theorem bv32_lit0 : (0 : BitVec 32) = 0#32 := rfl
private theorem bv32_lit1 : (1 : BitVec 32) = 1#32 := rfl
private theorem bv32_lit5 : (5 : BitVec 32) = 5#32 := rfl
private theorem bv32_lit6 : (6 : BitVec 32) = 6#32 := rfl
private theorem bv32_lit7 : (7 : BitVec 32) = 7#32 := rfl
private theorem bv64_lit0 : (0 : BitVec 64) = 0#64 := rfl
private theorem bv64_lit4 : (4 : BitVec 64) = 4#64 := rfl
private theorem bv64_lit8 : (8 : BitVec 64) = 8#64 := rfl
private theorem bv64_lit16 : (16 : BitVec 64) = 16#64 := rfl
private theorem bv64_lit24 : (24 : BitVec 64) = 24#64 := rfl
private theorem bv64_lit32 : (32 : BitVec 64) = 32#64 := rfl
private theorem bv64_lit40 : (40 : BitVec 64) = 40#64 := rfl
private theorem bv64_lit64 : (64 : BitVec 64) = 64#64 := rfl
private theorem bv64_lit72 : (72 : BitVec 64) = 72#64 := rfl
private theorem bv64_lit80 : (80 : BitVec 64) = 80#64 := rfl
private theorem bv64_lit88 : (88 : BitVec 64) = 88#64 := rfl
private theorem bv64_lit96 : (96 : BitVec 64) = 96#64 := rfl

private theorem roCell64_f1 {m_ro : Mem 64} {o v : BitVec 64}
    (h : RoCell64 m_ro (o + 16#64) v) : RoCell64 m_ro (o + 8#64 + 8#64) v := by
  rw [BitVec.add_assoc]; exact h

private def roExprTag : RoExprVal → BitVec 32
  | .bvar _ _ => 0#32
  | .fvar _ _ => 1#32
  | .mvar _ _ => 2#32
  | .sort _ _ => 3#32
  | .const _ _ _ => 4#32
  | .app _ _ _ => 5#32
  | .lam _ _ _ _ _ => 6#32
  | .forallE _ _ _ _ _ => 7#32
  | .letE _ _ _ _ _ _ => 8#32
  | .lit _ _ => 9#32
  | .mdata _ _ => 10#32
  | .proj _ _ _ _ => 11#32

private theorem roExpr_hdr_props {m_ro : Mem 64} {o : BitVec 64} {e : RoExprVal}
    (he : RoExpr m_ro o e) :
    ∃ numObjs : BitVec 32,
      (roExprTag e).toNat ≤ 11 ∧ RoExprHdr m_ro o (roExprTag e) numObjs e.data := by
  cases e with
  | bvar _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | fvar _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | mvar _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | sort _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | const _ _ _ => rcases he with ⟨_, _, hh, _⟩; exact ⟨2#32, by simp [roExprTag], hh⟩
  | app _ _ _ => rcases he with ⟨_, _, hh, _⟩; exact ⟨2#32, by simp [roExprTag], hh⟩
  | lam _ _ _ _ _ => rcases he with ⟨_, _, _, hh, _⟩; exact ⟨3#32, by simp [roExprTag], hh⟩
  | forallE _ _ _ _ _ => rcases he with ⟨_, _, _, hh, _⟩; exact ⟨3#32, by simp [roExprTag], hh⟩
  | letE _ _ _ _ _ _ => rcases he with ⟨_, _, _, _, hh, _⟩; exact ⟨4#32, by simp [roExprTag], hh⟩
  | lit _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | mdata _ _ => rcases he with ⟨_, _, hh, _⟩; exact ⟨2#32, by simp [roExprTag], hh⟩
  | proj _ _ _ _ => rcases he with ⟨_, _, _, hh, _⟩; exact ⟨3#32, by simp [roExprTag], hh⟩

private theorem wp_call_ro_expr_is_ground {Γ : Env}
    (h : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {e : RoExprVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (he : RoExpr m_ro a.val e) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (if exprDataIsGround e.data then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_expr_is_ground" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  obtain ⟨numObjs, hle11, hh⟩ := roExpr_hdr_props he
  obtain ⟨hdr, hne, hev, htag, hno, hc1, hc2⟩ := hh
  let off : BitVec 64 := 8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64))
  have hsh : (numObjs.setWidth 64 <<< (3 : BitVec 64)).toNat = numObjs.toNat * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have := numObjs.isLt
    rw [show (3 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega : numObjs.toNat < 2 ^ 64), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hoffNat : off.toNat = 8 + numObjs.toNat * 8 := by
    change (8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64))).toNat = _
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, hsh]
    have := numObjs.isLt; exact Nat.mod_eq_of_lt (by omega)
  have hc2' : RoCell64 m_ro (a.val + off) e.data := by
    change RoCell64 m_ro (a.val + (8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64)))) e.data
    rwa [← BitVec.add_assoc]
  obtain ⟨R0, hR0⟩ := roCell64_disjoint_pair hc1 hc2' (by omega) (by have := numObjs.isLt; omega)
  have hR0' : (cell64 a.val hdr ⋆
      cell64 (a.val + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) e.data ⋆ R0) m_ro
    := by rw [hno, BitVec.add_assoc]; exact hR0
  have hlift := ro_lift hR0' hm
  have hult11 : (11#32 : BitVec 32).ult (hdrTag hdr) = false := by
    rw [htag]; unfold BitVec.ult; simp; omega
  apply wp_call_of_spec; apply h
  exact .inr (.inr ⟨hdr, e.data, R0 ⋆ F, hne, hev, by sep_ac hlift, hult11, hk⟩)

private theorem wp_call_ro_extract_nat_lit {Γ : Env}
    (h : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a outPtr : Arg Val i64} {e : RoExprVal} {old : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (he : RoExpr m_ro a.val e) (hm : (Eq m_ro ⋆ cell64 outPtr.val old ⋆ F) m)
    (hkNat : ∀ (d : BitVec 64) (n : Nat) (natPtr : BitVec 64),
      e = .lit d (.natVal n) → RoNat m_ro natPtr n →
      ∀ m', (Eq m_ro ⋆ cell64 outPtr.val natPtr ⋆ F) m' → wp Γ Q X (k (1#32, ())) m')
    (hkFail : (∀ d n, e ≠ .lit d (.natVal n)) → wp Γ Q X (k (0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_extract_nat_lit" (as := [i64, i64]) (bs := [i32])
      (a, outPtr, ()) k) m := by
  cases e with
  | lit d lv =>
    rcases he with ⟨litPtr, ⟨eHdr, ene, eev, etag, _, hceH, _⟩, hce0, hlit⟩
    cases lv with
    | natVal n =>
      rcases hlit with ⟨lHdr, natPtr, lne, lev, ltag, hclH, hcl0, hnat⟩
      apply wp_call_of_spec; apply h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨m_ro, eHdr, litPtr, lHdr, natPtr, old, F, ene, eev, lne, lev,
          hceH, hce0, hclH, hcl0, etag, ltag, hm, hkNat d n natPtr rfl hnat⟩))))))
    | strVal s =>
      rcases hlit with ⟨lHdr, strPtr, lne, lev, ltag, hclH, _, _⟩
      apply wp_call_of_spec; apply h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨m_ro, eHdr, litPtr, lHdr, cell64 outPtr.val old ⋆ F, ene, eev, lne, lev,
          hceH, hce0, hclH, etag, by rw [ltag]; decide, by sep_ac hm,
          hkFail (fun _ _ h => by cases h)⟩))))))
  | bvar _ _ | fvar _ _ | mvar _ _ | sort _ _ | const _ _ _ | app _ _ _
  | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | mdata _ _ | proj _ _ _ _ =>
    obtain ⟨_, _, hdr, hne, hev, htag, _, hcH, _⟩ := roExpr_hdr_props he
    obtain ⟨R', hR'⟩ := roCell64_lift hcH (by sep_ac hm : (Eq m_ro ⋆ (cell64 outPtr.val old ⋆ F)) m)
    apply wp_call_of_spec; apply h
    refine .inr (.inl ⟨hdr, R', hne, hev, hR', ?_, hkFail (fun _ _ h => by cases h)⟩)
    rw [htag]; simp [roExprTag]

private theorem wp_call_ro_nat_to_u64_ro {Γ : Env}
    (h : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a outPtr : Arg Val i64} {n : Nat} {old : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoNat m_ro a.val n) (hm : (Eq m_ro ⋆ cell64 outPtr.val old ⋆ F) m)
    (hkOk : n < u64Mod → ∀ m', (Eq m_ro ⋆ cell64 outPtr.val (BitVec.ofNat 64 n) ⋆ F) m' →
      wp Γ Q X (k (1#32, ())) m')
    (hkBig : u64Mod ≤ n → wp Γ Q X (k (0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_nat_to_u64" (as := [i64, i64]) (bs := [i32]) (a, outPtr, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact .inr (.inr ⟨m_ro, n, old, F, ha, hm, hkOk, hkBig⟩)

private theorem wp_cmp_ne_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ne (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a != b) = true → wp Γ Q X eT m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (bne_iff_ne.mp h), fun h => hF (by simpa using h)⟩

private theorem int_nat_take8_toUInt8 (n : Nat) :
    ((n : Int).take 8).toNat.toUInt8 = UInt8.ofNat (n % 256) := by
  unfold Int.take
  change (Int.toNat ((n : Int) % (256 : Int))).toUInt8 = UInt8.ofNat (n % 256)
  have h : (n : Int) % (256 : Int) = ((n % 256 : Nat) : Int) := by omega
  rw [h, Int.toNat_natCast]

private theorem int_nat_ediv (n : Nat) : (n : Int) / (256 : Int) = ((n / 256 : Nat) : Int) := by
  rfl

private theorem nat_and_255 (n : Nat) : n &&& 0xFF = n % 256 := by
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem int_toBytes8_eq_encodeU64LE (v : BitVec 64) :
    Int.toBytes 8 v.toInt = encodeU64LE v.toNat := by
  have hmod : v.toInt.take (8 * 8) = (v.toNat : Int).take (8 * 8) := by
    have hv := v.isLt
    unfold Int.take
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · rfl
    · omega
  rw [← Int.toBytes_emod, hmod, Int.toBytes_emod]
  unfold encodeU64LE
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Int.toBytes, Nat.shiftRight_eq_div_pow,
    nat_and_255, int_nat_ediv, int_nat_take8_toUInt8, Nat.div_div_eq_div_mul,
    show 2 ^ (8 * 0) = 1 from rfl, show 2 ^ (8 * 1) = 256 from rfl,
    show 2 ^ (8 * 2) = 256 * 256 from rfl, show 2 ^ (8 * 3) = 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 4) = 256 * 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 5) = 256 * 256 * 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 6) = 256 * 256 * 256 * 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 7) = 256 * 256 * 256 * 256 * 256 * 256 * 256 from rfl,
    Nat.div_one]

private theorem cell64_eq_encodeU64LE_At (p v : BitVec 64) :
    cell64 p v = Eq ((encodeU64LE v.toNat).At p) := by
  rw [cell64, int_toBytes8_eq_encodeU64LE]

private theorem cell64_three_eq_coreVmCfg (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) =
      Eq ((encodeCoreVmCfg a.toNat b.toNat c.toNat).At p) := by
  unfold encodeCoreVmCfg
  rw [cell64_eq_encodeU64LE_At p a, cell64_eq_encodeU64LE_At (p + 8#64) b,
    cell64_eq_encodeU64LE_At (p + 16#64) c]
  have hl := encodeU64LE_length
  rw [eq_append_At p (encodeU64LE a.toNat ++ encodeU64LE b.toNat) (encodeU64LE c.toNat)
      (by simp [hl])]
  rw [List.length_append, hl, hl, show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl]
  rw [eq_append_At p (encodeU64LE a.toNat) (encodeU64LE b.toNat) (by simp [hl]), hl]

private theorem loadLE_zero8_eq_decodeU64LE (bs : List UInt8) (h8 : 8 ≤ bs.length) :
    loadLE (bytesToNats bs) 0 8 = decodeU64LE (bs.take 8) := by
  unfold decodeU64LE
  simpa using (loadLE_slice_eq (bs := bs) (off := 0) (len := 8) (by omega)).symm

private theorem loadLE_eight8_eq_decodeU64LE (bs : List UInt8) (h16 : 16 ≤ bs.length) :
    loadLE (bytesToNats bs) 8 8 = decodeU64LE ((bs.drop 8).take 8) := by
  unfold decodeU64LE
  exact (loadLE_slice_eq (bs := bs) (off := 8) (len := 8) (by omega)).symm

private theorem coreVmExecRel_ok_extract {progBs inBs workBs' : List UInt8}
    {scrLen fuel workLen : Nat}
    (hrel : CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOk workBs') :
    workBs'.length = workLen ∧
    16 ≤ workLen ∧
    ∃ (m0 : FlatMod0) (rc outBuf : Nat),
      rc < u64Mod ∧
      m0.outLen < u64Mod ∧
      runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel = .ok (rc, outBuf) ∧
      decodeU64LE (workBs'.take 8) = rc ∧
      decodeU64LE ((workBs'.drop 8).take 8) = m0.outLen ∧
      encodeBytesU8 ((workBs'.drop (16 + inBs.length)).take m0.outLen) = outBuf := by
  rcases hrel with ⟨hwl, hbody⟩
  cases hdec : decodeMod0 (encodeBytesU8 progBs) with
  | none => rw [hdec] at hbody; cases hbody
  | some m0 =>
    rw [hdec] at hbody
    by_cases hplen : progBs.length < maxArenaLen
    · simp only [hplen, ↓reduceIte] at hbody
      cases hinit : initState m0 (encodeBytesU8 inBs) scrLen with
      | none => rw [hinit] at hbody; cases hbody
      | some st0 =>
        rw [hinit] at hbody
        by_cases hsmall : workLen < requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth
        · simp only [hsmall, ↓reduceIte] at hbody; cases hbody
        · simp only [hsmall, ↓reduceIte] at hbody
          cases hrun : runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel with
          | stuck => rw [hrun] at hbody; cases hbody
          | outOfFuel => rw [hrun] at hbody; cases hbody
          | ok res =>
            rcases res with ⟨rc, outBuf⟩
            rw [hrun] at hbody
            rcases hbody with ⟨_, hrc, houtL, houtB⟩
            have h16 : 16 ≤ workLen := by
              have : 16 ≤ requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth := by
                unfold requiredWorkLen vmResultHdrBytes; omega
              omega
            have hrcLt : rc < u64Mod := by
              rw [← hrc]; exact decodeU64LE_lt _
            have houtLt : m0.outLen < u64Mod := by
              rw [← houtL]; exact decodeU64LE_lt _
            exact ⟨hwl, h16, m0, rc, outBuf, hrcLt, houtLt, rfl, hrc, houtL, houtB⟩
    · simp only [hplen, ↓reduceIte] at hbody; cases hbody

private theorem wp_cmp_eq_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .eq (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a == b) = true → wp Γ Q X eT m) ∧ ((a == b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (beq_iff_eq.mp h), fun h => hF (by simpa using h)⟩

private theorem wp_peel_app {Γ : Env}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {ePtr : BitVec 64} {ev : RoExprVal} {ok1 ok2}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i32]}
    (he : RoExpr m_ro ePtr ev) (hm : (Eq m_ro ⋆ F) m) (hFail : Q (1#32, ()) m)
    (hk : ∀ d fnV argV fnP argP, ev = .app d fnV argV →
      RoExpr m_ro fnP fnV → RoExpr m_ro argP argV → wp Γ Q X (k (argP, ()) (fnP, ())) m) :
    wp Γ Q X
      (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (Arg.var ePtr, ()) fun p1 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok1,
          args := (Arg.var p1.fst, Arg.imm 0, ()) } fun p2 =>
       .jnz (Arg.var p2.fst) (.ret (Arg.imm 1, ()))
       (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var ePtr, ()) fun p3 =>
        .let_ (ts := [Ty.bool])
         { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok2,
           args := (Arg.var p3.fst, Arg.imm 5, ()) } fun p4 =>
        .jnz (Arg.var p4.fst) (.ret (Arg.imm 1, ()))
        (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var ePtr, Arg.imm 1, ()) fun p5 =>
         .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var ePtr, Arg.imm 0, ()) fun p6 =>
         k p5 p6))) m := by
  obtain ⟨_, _, hdr, hne, hev, htag, _, hcH, _⟩ := roExpr_hdr_props he
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htag]
  cases ev with
  | app d fnV argV =>
    rcases he with ⟨fnP, argP, _, hcfn, hcarg, hfn, harg⟩
    dsimp only [roExprTag]
    refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_f1 hcarg) hm ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hcfn) hm ?_
    exact hk d fnV argV fnP argP rfl hfn harg
  | _ =>
    dsimp only [roExprTag]
    exact wp_cmp_ne_jnz (fun _ => hFail) (fun h => by cases h)

private theorem wp_peel_const_nil {Γ : Env}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {ePtr : BitVec 64} {ev : RoExprVal} {ok1 ok2 ok3}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (he : RoExpr m_ro ePtr ev) (hm : (Eq m_ro ⋆ F) m) (hFail : Q (1#32, ()) m)
    (hk : ∀ d hnm hnPtr, ev = .const d hnm [] → RoName m_ro hnPtr hnm →
      wp Γ Q X (k (hnPtr, ())) m) :
    wp Γ Q X
      (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (Arg.var ePtr, ()) fun p1 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok1,
          args := (Arg.var p1.fst, Arg.imm 0, ()) } fun p2 =>
       .jnz (Arg.var p2.fst) (.ret (Arg.imm 1, ()))
       (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var ePtr, ()) fun p3 =>
        .let_ (ts := [Ty.bool])
         { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok2,
           args := (Arg.var p3.fst, Arg.imm 4, ()) } fun p4 =>
        .jnz (Arg.var p4.fst) (.ret (Arg.imm 1, ()))
        (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var ePtr, Arg.imm 1, ()) fun p5 =>
         .let_ (ts := [Ty.bool])
          { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool ok3,
            args := (Arg.var p5.fst, Arg.imm 1, ()) } fun p6 =>
         .jnz (Arg.var p6.fst) (.ret (Arg.imm 1, ()))
         (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
           (Arg.var ePtr, Arg.imm 0, ()) fun p7 =>
          k p7)))) m := by
  obtain ⟨_, _, hdr, hne, hev, htag, _, hcH, _⟩ := roExpr_hdr_props he
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htag]
  cases ev with
  | const dC hnm us =>
    rcases he with ⟨hnPtr, usPtr, _, hchn, hcus, hhn, hus⟩
    dsimp only [roExprTag]
    refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_f1 hcus) hm ?_
    cases us with
    | cons _ _ =>
      rcases hus with ⟨_, _, _, _, hevu, _⟩
      have hne1 : usPtr ≠ 1#64 := fun h => by rw [h] at hevu; cases hevu
      exact wp_cmp_ne_jnz (fun _ => hFail) (fun h => absurd h hne1)
    | nil =>
      have hus1 : usPtr = 1#64 := hus; subst hus1
      refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
      refine wp_call_ro_ctor_get hGet (by simpa using hchn) hm ?_
      exact hk dC hnm hnPtr rfl hhn
  | _ =>
    dsimp only [roExprTag]
    exact wp_cmp_ne_jnz (fun _ => hFail) (fun h => by cases h)

/-! ## 2. `lk_ro_recognize_trigger_wp` & `lk_hook_prepare_ro_wp` -/

public section

theorem lk_ro_recognize_trigger_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatU64 : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hExtNat : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec) :
    ∀ xs m Q X, lkRoRecognizeTriggerSpec xs m Q X →
      Func.wp Γ lk_ro_recognize_trigger.body xs m Q X := by
  dsimp [lk_ro_recognize_trigger]
  rintro ⟨(exprPtr : BitVec 64), (rslPtr : BitVec 64), (outPtr : BitVec 64), ⟨⟩⟩ m Q X
    ⟨m_ro, ex, rslOpt, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
      hex, hrsl, houtNe, hm, hQ⟩
  unfold Func.wp lk_ro_recognize_trigger_body; dsimp only
  have hFail : ∀ (rc : BitVec 32) (tK' : BitVec 32) (tPr' tIn' tSc' tFu' tPf' : BitVec 64)
      (m' : Mem 64), rc ≠ 0#32 →
      (Eq m_ro ⋆ triggerMem outPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m' → Q (rc, ()) m' :=
    fun rc tK' tPr' tIn' tSc' tFu' tPf' m' hne hm' =>
      hQ rc tK' tPr' tIn' tSc' tFu' tPf' m' (fun h => absurd h hne) hm'
  unfold triggerMem at hm
  have hmS : (Eq m_ro ⋆ (cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
      cell64 (outPtr + 8#64) tPr ⋆ cell64 (outPtr + 16#64) tIn ⋆
      cell64 (outPtr + 24#64) tSc ⋆ cell64 (outPtr + 32#64) tFu ⋆
      cell64 (outPtr + 40#64) tPf ⋆ R)) m := by sep_ac hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1 m2 hm2 m3 hm3 m4 hm4 m5 hm5 m6 hm6
      have hm6R : (Eq m_ro ⋆ (cell (t := i32) outPtr 0#32 ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
          cell64 (outPtr + 8#64) 0#64 ⋆ cell64 (outPtr + 16#64) 0#64 ⋆
          cell64 (outPtr + 24#64) 0#64 ⋆ cell64 (outPtr + 32#64) 0#64 ⋆
          cell64 (outPtr + 40#64) 0#64 ⋆ R)) m6 := by sep_ac hm6
      have hTrig0 : (Eq m_ro ⋆ triggerMem outPtr 0#32 tP 0#64 0#64 0#64 0#64 0#64 ⋆ R) m6 := by
        unfold triggerMem; sep_ac hm6
      clear hm6
      have hFail1 : Q (1#32, ()) m6 := hFail 1#32 _ _ _ _ _ _ _ (by decide) hTrig0
      obtain ⟨_, _, hdr0, hne0, hev0, htag0, _, hc0H, _⟩ := roExpr_hdr_props hex
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hne0, hev0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
      refine wp_call_ro_obj_tag_ptr hTag hne0 hev0 hc0H hm6R ?_; rw [htag0]
      cases ex with
      | app d3 e3Val a3Val =>
        have hex0 := hex
        obtain ⟨e3Ptr, a3Ptr, _, hce3, hca3, he3, ha3⟩ := hex0
        dsimp only [roExprTag]
        refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
        refine wp_call_ro_expr_is_ground hGround hex hm6R ?_
        cases hgnd : exprDataIsGround d3 with
        | false =>
          simp only [RoExprVal.data, hgnd]
          exact wp_cmp_eq_jnz (fun _ => hFail 2#32 _ _ _ _ _ _ _ (by decide) hTrig0)
            (fun h => absurd rfl h)
        | true =>
          simp only [RoExprVal.data, hgnd]
          refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_call_ro_ctor_get hGet (roCell64_f1 hca3) hm6R ?_
          refine wp_call_ro_ctor_get hGet (by simpa using hce3) hm6R ?_
          dsimp only
          refine wp_peel_app hIsPtr hTag hGet he3 hm6R hFail1
            fun d2 e2Val a2Val e2Ptr a2Ptr h3 he2 ha2 => ?_
          subst h3; dsimp only
          refine wp_peel_app hIsPtr hTag hGet he2 hm6R hFail1
            fun d1 e1Val a1Val e1Ptr a1Ptr h2 he1 ha1 => ?_
          subst h2; dsimp only
          refine wp_peel_app hIsPtr hTag hGet he1 hm6R hFail1
            fun d0 hdVal a0Val hdPtr a0Ptr h1 hhd ha0 => ?_
          subst h1; dsimp only
          refine wp_peel_const_nil hIsPtr hTag hGet hhd hm6R hFail1
            fun dC hnm hnPtr hhdEq hhn => ?_
          subst hhdEq; dsimp only
          cases rslOpt with
          | none =>
            have hr0 : rslPtr = 0#64 := hrsl; subst hr0
            sym => fsteps; tactic => exact hFail1
          | some rn =>
            rcases hrsl with ⟨hrNe, hrNm, _⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_ro_name_eq hNameEq (by simpa using hhn) (by simpa using hrNm)
                  hm6R ?_
                intro r hrSound _ hr01; rcases hr01 with rfl | rfl
                · sym => fsteps; tactic => exact hFail1
                have hrslEq : some rn = some hnm := congrArg some (hrSound rfl).symm
                let Pfail : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 → Mem 64 → Prop :=
                  fun (tPr', tIn', tSc', tFu') mF =>
                    (Eq m_ro ⋆ triggerMem outPtr 0#32 tP tPr' tIn' tSc' tFu' 0#64 ⋆ R) mF
                have hFail4 : ∀ (J : Cont []) (tPr' tIn' tSc' tFu' : BitVec 64) (mF : Mem 64),
                    Pfail (tPr', tIn', tSc', tFu') mF →
                    (∀ st mF', Pfail st mF' → J () mF') → J () mF :=
                  fun _ tPr' tIn' tSc' tFu' mF hPF hJ => hJ (tPr', tIn', tSc', tFu') mF hPF
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state0 (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
                      Pfail (fun _ (tPr', tIn', tSc', tFu') mF hmF => by
                        dsimp only [Pfail, triggerMem] at hmF
                        sym =>
                          fsteps
                          tactic =>
                            rename_i hmF4
                            exact hFail 4#32 0#32 0#64 0#64 0#64 0#64 0#64 _
                              (by decide)
                              (by unfold triggerMem; dsimp only [i32] at hmF4 ⊢; sep_ac hmF4))
                      (fun _ hJf1 => ?_)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hmA0 : (Eq m_ro ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
                            (cell (t := i32) outPtr 0#32 ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                             cell64 (outPtr + 16#64) 0#64 ⋆ cell64 (outPtr + 24#64) 0#64 ⋆
                             cell64 (outPtr + 32#64) 0#64 ⋆
                             cell64 (outPtr + 40#64) 0#64 ⋆ R)) m6 := by
                          sep_ac hm6R
                        refine wp_call_ro_extract_nat_lit hExtNat ha0 hmA0
                          (fun dA0 progN progNatP ha0Eq hprogN mA hmA => ?_)
                          (fun _ => by
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                exact hJf1 (0#64, 0#64, 0#64, 0#64) m6 hTrig0)
                        dsimp only [Arg.val] at hmA; rw [bv64_lit8] at hmA
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hmB0 : (Eq m_ro ⋆ cell64 (outPtr + 16#64) 0#64 ⋆
                                (cell (t := i32) outPtr 0#32 ⋆
                                 cell (t := i32) (outPtr + 4#64) tP ⋆
                                 cell64 (outPtr + 8#64) progNatP ⋆ cell64 (outPtr + 24#64) 0#64 ⋆
                                 cell64 (outPtr + 32#64) 0#64 ⋆
                                 cell64 (outPtr + 40#64) 0#64 ⋆ R)) mA := by
                              sep_ac hmA
                            refine wp_call_ro_extract_nat_lit hExtNat ha1 hmB0
                              (fun dA1 inN inNatP ha1Eq hinN mB hmB => ?_)
                              (fun _ => by
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    exact hJf1 (progNatP, 0#64, 0#64, 0#64) mA
                                      (by unfold Pfail triggerMem; sep_ac hmA))
                            dsimp only [Arg.val] at hmB; rw [bv64_lit16] at hmB
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hmC0 : (Eq m_ro ⋆ cell64 (outPtr + 24#64) 0#64 ⋆
                                    (cell (t := i32) outPtr 0#32 ⋆
                                     cell (t := i32) (outPtr + 4#64) tP ⋆
                                     cell64 (outPtr + 8#64) progNatP ⋆
                                     cell64 (outPtr + 16#64) inNatP ⋆
                                     cell64 (outPtr + 32#64) 0#64 ⋆
                                     cell64 (outPtr + 40#64) 0#64 ⋆ R)) mB := by
                                  sep_ac hmB
                                refine wp_call_ro_extract_nat_lit hExtNat ha2 hmC0
                                  (fun dA2 scrN scrNatP ha2Eq hscrN mC hmC => ?_)
                                  (fun _ => by
                                    sym =>
                                      fsteps_nogrp
                                      tactic =>
                                        exact hJf1 (progNatP, inNatP, 0#64, 0#64) mB
                                          (by unfold Pfail triggerMem; sep_ac hmB))
                                dsimp only [Arg.val] at hmC; rw [bv64_lit24] at hmC
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    have hmD0 : (Eq m_ro ⋆ cell64 (outPtr + 32#64) 0#64 ⋆
                                        (cell (t := i32) outPtr 0#32 ⋆
                                         cell (t := i32) (outPtr + 4#64) tP ⋆
                                         cell64 (outPtr + 8#64) progNatP ⋆
                                         cell64 (outPtr + 16#64) inNatP ⋆
                                         cell64 (outPtr + 24#64) scrNatP ⋆
                                         cell64 (outPtr + 40#64) 0#64 ⋆ R)) mC := by
                                      sep_ac hmC
                                    refine wp_call_ro_extract_nat_lit hExtNat ha3 hmD0
                                      (fun dA3 fuelN fuelNatP ha3Eq hfuelN mD hmD => ?_)
                                      (fun _ => by
                                        sym =>
                                          fsteps_nogrp
                                          tactic =>
                                            exact hJf1 (progNatP, inNatP, scrNatP, 0#64) mC
                                              (by unfold Pfail triggerMem; sep_ac hmC))
                                    dsimp only [Arg.val] at hmD; rw [bv64_lit32] at hmD
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rename_i mE hmE
                                        refine wp_join_state0 Pfail
                                          (fun _ (tPr', tIn', tSc', tFu') mF hmF => by
                                            dsimp only [Pfail, triggerMem] at hmF
                                            sym =>
                                              fsteps
                                              tactic =>
                                                rename_i hmF4
                                                exact hFail 4#32 0#32 0#64 0#64 0#64 0#64 0#64 _
                                                  (by decide)
                                                  (by unfold triggerMem
                                                      dsimp only [i32] at hmF4 ⊢; sep_ac hmF4))
                                          (fun _ hJf2 => ?_)
                                        have hmE0 : (Eq m_ro ⋆ cell64 (outPtr + 24#64) 0#64 ⋆
                                            (cell (t := i32) outPtr 0#32 ⋆
                                             cell (t := i32) (outPtr + 4#64) tP ⋆
                                             cell64 (outPtr + 8#64) progNatP ⋆
                                             cell64 (outPtr + 16#64) inNatP ⋆
                                             cell64 (outPtr + 32#64) fuelNatP ⋆
                                             cell64 (outPtr + 40#64) 0#64 ⋆ R)) mE := by
                                          sep_ac hmE
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine wp_call_ro_nat_to_u64_ro hNatU64 hscrN hmE0
                                              (fun hscrLt mF hmF => ?_)
                                              (fun _ => by
                                                sym =>
                                                  fsteps_nogrp
                                                  tactic =>
                                                    exact hJf2
                                                      (progNatP, inNatP, 0#64, fuelNatP) mE
                                                      (by unfold Pfail triggerMem; sep_ac hmE))
                                            dsimp only [Arg.val] at hmF; rw [bv64_lit24] at hmF
                                            have hMaxLt64 : maxArenaLen < 2 ^ 64 := by
                                              unfold maxArenaLen; decide
                                            by_cases hscrMax : maxArenaLen < scrN
                                            · have hgt : (BitVec.ofNat 64 maxArenaLen).ult
                                                  (BitVec.ofNat 64 scrN) = true := by
                                                unfold BitVec.ult
                                                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                                  Nat.mod_eq_of_lt hMaxLt64,
                                                  Nat.mod_eq_of_lt hscrLt]
                                                simpa using hscrMax
                                              sym =>
                                                fsteps_nogrp
                                                tactic =>
                                                  exact hJf2
                                                    (progNatP, inNatP, BitVec.ofNat 64 scrN,
                                                      fuelNatP)
                                                    mF (by unfold Pfail triggerMem; sep_ac hmF)
                                            · have hle : scrN ≤ maxArenaLen := by omega
                                              have hgt : (BitVec.ofNat 64 maxArenaLen).ult
                                                  (BitVec.ofNat 64 scrN) = false := by
                                                unfold BitVec.ult
                                                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                                  Nat.mod_eq_of_lt hMaxLt64,
                                                  Nat.mod_eq_of_lt hscrLt]
                                                simp [hscrMax]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  rename_i hmG
                                                  refine wp_call_ro_nat_to_u64_ro
                                                    (F := cell (t := i32) outPtr 0#32 ⋆
                                                      cell (t := i32) (outPtr + 4#64) tP ⋆
                                                      cell64 (outPtr + 8#64) progNatP ⋆
                                                      cell64 (outPtr + 16#64) inNatP ⋆
                                                      cell64 (outPtr + 24#64)
                                                        (BitVec.ofNat 64 scrN) ⋆
                                                      cell64 (outPtr + 40#64) 0#64 ⋆ R)
                                                    hNatU64 hfuelN
                                                    (by dsimp only [Arg.val]; rw [bv64_lit32]
                                                        sep_ac hmG)
                                                    (fun hfuelLt mH hmH => ?_)
                                                    (fun _ => by
                                                      sym =>
                                                        fsteps
                                                        tactic =>
                                                          rename_i hmGf
                                                          exact hFail 4#32 0#32 0#64 0#64 0#64
                                                            0#64 0#64 _ (by decide)
                                                            (by unfold triggerMem
                                                                dsimp only [Arg.val, i32] at hmGf ⊢
                                                                sep_ac hmGf))
                                                  dsimp only [Arg.val] at hmH
                                                  rw [bv64_lit32] at hmH
                                                  sym =>
                                                    fsteps
                                                    tactic =>
                                                      rename_i hmFin
                                                      refine hQ 0#32 1#32 progNatP inNatP
                                                        (BitVec.ofNat 64 scrN)
                                                        (BitVec.ofNat 64 fuelN) 0#64 _
                                                        (fun _ =>
                                                          ⟨⟨1#32, progN, inN, scrN, fuelN⟩,
                                                            by subst ha0Eq ha1Eq ha2Eq ha3Eq
                                                               simp [roRecognizeTriggerPure,
                                                                 RoExprVal.data, hgnd, hle,
                                                                 hfuelLt, hrslEq],
                                                            rfl, hprogN, hinN,
                                                            by rw [BitVec.toNat_ofNat,
                                                                 Nat.mod_eq_of_lt hscrLt],
                                                            by rw [BitVec.toNat_ofNat,
                                                                 Nat.mod_eq_of_lt hfuelLt]⟩)
                                                        (by unfold triggerMem
                                                            dsimp only [Arg.val, i32] at hmFin ⊢
                                                            sep_ac hmFin)
      | _ =>
        dsimp only [roExprTag]
        exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => by cases h)

theorem lk_hook_prepare_ro_wp (Γ : Env)
    (hRec : Γ.Has "lk_ro_recognize_trigger" lkRoRecognizeTriggerSpec)
    (hVerify : Γ.Has "lk_ro_verify_env_pinned" lkRoVerifyEnvPinnedSpec) :
    ∀ xs m Q X, lkHookPrepareRoSpec xs m Q X → Func.wp Γ lk_hook_prepare_ro.body xs m Q X := by
  dsimp [lk_hook_prepare_ro]
  rintro ⟨env, exprPtr, cfgPtr, wlPtr, trigPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, em, ex, rslOpt, pins, pairsPtr, capPairs, maxSteps, ws,
      tK, tP, tPr, tIn, tSc, tFu, tPf, R,
      henv, hex, hcfg, hwlNe, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_hook_prepare_ro_body; dsimp only
  rcases hcfg with ⟨rslPtr, pinsPtr, hcfgNe, hcRsl, hcPins, hcNumP, hrsl, hpinsNe, hpins⟩
  by_cases htrig0 : trigPtr = 0#64
  · subst htrig0
    sym =>
      fsteps
      tactic => exact hQ 1#32 ws tK tPr tIn tSc tFu tPf m rfl (fun h => by cases h) hm
  have hmR : (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆
      triggerMem trigPtr tK tP tPr tIn tSc tFu tPf ⋆ R)) m := by sep_ac hm
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load_ro64 hcRsl hmR ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hRec
      refine ⟨m_ro, ex, rslOpt, tK, tP, tPr, tIn, tSc, tFu, tPf,
        (worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R),
        hex, hrsl, htrig0, by sep_ac hm, ?_⟩
      intro rc tK' tPr' tIn' tSc' tFu' tPf' m1 hrc hm1
      by_cases hrcNe : rc ≠ 0#32
      · sym =>
          fsteps
          tactic =>
            exact hQ rc ws tK' tPr' tIn' tSc' tFu' tPf' m1 rfl (fun h => absurd h hrcNe)
              (by sep_ac hm1)
      have hrc0 : rc = 0#32 := Classical.not_not.mp hrcNe
      subst hrc0
      have hm1R : (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆
          triggerMem trigPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R)) m1 := by sep_ac hm1
      sym =>
        fsteps_nogrp
        ftactic => refine wp_load_ro64 hcPins hm1R ?_
        fsteps_nogrp
        ftactic => refine wp_load_ro64 hcNumP hm1R ?_
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hVerify
          refine ⟨m_ro, em, pins, pairsPtr, capPairs, maxSteps, ws,
            (triggerMem trigPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R),
            henv, hpins,
            by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := hpins.1; omega)],
            hpinsNe, hwlNe, hwsL, hcap16, by sep_ac hm1, ?_⟩
          intro ok ws1 m2 hws1L hok hok01 hm2; rcases hok01 with rfl | rfl
          · unfold triggerMem at hm2
            sym =>
              fsteps
              tactic =>
                rename_i m3 hm3
                exact hQ 3#32 ws1 0#32 tPr' tIn' tSc' tFu' tPf' m3 hws1L (fun h => by cases h)
                  (by unfold triggerMem; sep_ac hm3)
          · sym =>
              fsteps
              tactic =>
                exact hQ 0#32 ws1 tK' tPr' tIn' tSc' tFu' tPf' m2 hws1L
                  (fun _ => ⟨hok rfl, hrc rfl⟩) (by sep_ac hm2)

/-! ## 3. `lk_hook_eval_ro_wp` (Wired Straight to Verified `CoreVM.lqb0_exec`) -/

private theorem sc_hdr_split (sc pB pC pL iB iC iL wB wC cS cF cW oO : BitVec 64)
    (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64) :
    lqb0ScratchHdrMem sc pB pC pL iB iC iL wB wC cS cF cW oO tK tP tPr tIn tSc tFu tPf =
      ((cell64 sc pB ⋆ cell64 (sc + 8#64) pC ⋆ cell64 (sc + 16#64) pL ⋆
        cell64 (sc + 24#64) iB ⋆ cell64 (sc + 32#64) iC ⋆ cell64 (sc + 40#64) iL ⋆
        cell64 (sc + 48#64) wB ⋆ cell64 (sc + 56#64) wC ⋆ cell64 (sc + 64#64) cS ⋆
        cell64 (sc + 72#64) cF ⋆ cell64 (sc + 80#64) cW ⋆ cell64 (sc + 88#64) oO) ⋆
       triggerMem (sc + 96#64) tK tP tPr tIn tSc tFu tPf) := rfl

theorem lk_hook_eval_ro_wp (Γ : Env)
    (hCopy : Γ.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec)
    (hPrep : Γ.Has "lk_hook_prepare_ro" lkHookPrepareRoSpec)
    (hLoadLe : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hValMod : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec)
    (hExec : Γ.Has "lqb0_exec" lqb0ExecSpec) :
    ∀ xs m Q X, lkHookEvalRoSpec xs m Q X → Func.wp Γ lk_hook_eval_ro.body xs m Q X := by
  dsimp [lk_hook_eval_ro]
  rintro ⟨(env : BitVec 64), (exprPtr : BitVec 64), (cfgPtr : BitVec 64),
    (wlPtr : BitVec 64), (scPtr : BitVec 64), (outPtr : BitVec 64), ⟨⟩⟩ m Q X
    ⟨m_ro, em, ex, rslOpt, pins, pairsPtr, capPairs, maxSteps, ws,
      progBuf, progCap, progLen, inBuf, inCap, inLen, workBuf, workCap,
      cfgScr, cfgFuel, cfgWork, outOff, tK, tP, tPr, tIn, tSc, tFu, tPf,
      progBs, inBs, workBs, oOk, oErr, oRc, oLen, oRsvd, R,
      henv, hex, hcfg, hwlNe, hscNe, houtNe, hpbNe, hibNe, hwbNe,
      hwsL, hcap16, hprogL, hinL, hworkL, hworkLt, hm, hQ⟩
  unfold Func.wp lk_hook_eval_ro_body; dsimp only
  have hcfgNe : cfgPtr ≠ 0#64 := by rcases hcfg with ⟨_, _, h, _⟩; exact h
  have hFail : ∀ (ws' : List (BitVec 64)) (pL' iL' cS' cF' cW' oO' : BitVec 64)
      (tK' : BitVec 32) (tPr' tIn' tSc' tFu' tPf' : BitVec 64)
      (pBs' iBs' wBs' : List UInt8) (oErr' : BitVec 32) (m' : Mem 64),
      ws'.length = ws.length → pBs'.length = progBs.length →
      iBs'.length = inBs.length → wBs'.length = workBs.length →
      oErr' ≠ 0#32 →
      (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆
        lqb0ScratchHdrMem scPtr progBuf progCap pL' inBuf inCap iL' workBuf workCap
          cS' cF' cW' oO' tK' tP tPr' tIn' tSc' tFu' tPf' ⋆
        Eq (pBs'.At progBuf) ⋆ Eq (iBs'.At inBuf) ⋆ Eq (wBs'.At workBuf) ⋆
        hookOutMem outPtr 0#32 oErr' 0#64 0#64 0#64 ⋆ R) m' → Q (0#32, ()) m' :=
    fun ws' pL' iL' cS' cF' cW' oO' tK' tPr' tIn' tSc' tFu' tPf' pBs' iBs' wBs' oErr' m'
        hwL hpL hiL hwBL hoErrNe hm' =>
      hQ 0#32 ws' pL' iL' cS' cF' cW' oO' tK' tPr' tIn' tSc' tFu' tPf'
        pBs' iBs' wBs' 0#32 oErr' 0#64 0#64 m' hwL hpL hiL hwBL
        (Or.inr rfl) ⟨fun h => (by cases h), fun h => (by cases h)⟩
        (fun _ => ⟨rfl, hoErrNe⟩) (fun h => by cases h) hm'
  unfold hookOutMem at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m5 hm5 _ _
      rw [sc_hdr_split] at hm5
      let sc96 := cell64 scPtr progBuf ⋆ cell64 (scPtr + 8#64) progCap ⋆
        cell64 (scPtr + 16#64) progLen ⋆ cell64 (scPtr + 24#64) inBuf ⋆
        cell64 (scPtr + 32#64) inCap ⋆ cell64 (scPtr + 40#64) inLen ⋆
        cell64 (scPtr + 48#64) workBuf ⋆ cell64 (scPtr + 56#64) workCap ⋆
        cell64 (scPtr + 64#64) cfgScr ⋆ cell64 (scPtr + 72#64) cfgFuel ⋆
        cell64 (scPtr + 80#64) cfgWork ⋆ cell64 (scPtr + 88#64) outOff
      have hm5' : (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆
          triggerMem (scPtr + 96#64) tK tP tPr tIn tSc tFu tPf ⋆
          (sc96 ⋆ Eq (progBs.At progBuf) ⋆ Eq (inBs.At inBuf) ⋆ Eq (workBs.At workBuf) ⋆
           hookOutMem outPtr 0#32 1#32 0#64 0#64 0#64 ⋆ R)) m5 := by
        dsimp only [sc96]; unfold hookOutMem; sep_ac hm5
      apply wp_call_of_spec; apply hPrep
      refine ⟨m_ro, em, ex, rslOpt, pins, pairsPtr, capPairs, maxSteps, ws,
        tK, tP, tPr, tIn, tSc, tFu, tPf,
        (sc96 ⋆ Eq (progBs.At progBuf) ⋆ Eq (inBs.At inBuf) ⋆ Eq (workBs.At workBuf) ⋆
          hookOutMem outPtr 0#32 1#32 0#64 0#64 0#64 ⋆ R),
        henv, hex, hcfg, hwlNe, hwsL, hcap16,
        by simp only [Arg.val, bv64_lit96]; exact hm5', ?_⟩
      intro prep ws1 tK' tPr' tIn' tSc' tFu' tPf' m6 hws1L hprep hm6
      simp only [Arg.val, bv64_lit96] at hm6
      refine wp_cmp_ne_jnz (fun hprepNe => ?_) (fun hprep0 => ?_)
      · unfold hookOutMem at hm6
        sym =>
          fsteps
          tactic =>
            rename_i m7 hm7
            exact hFail ws1 progLen inLen cfgScr cfgFuel cfgWork outOff tK' tPr' tIn' tSc' tFu' tPf'
              progBs inBs workBs prep m7 hws1L rfl rfl rfl hprepNe
              (by rw [sc_hdr_split]; unfold hookOutMem; dsimp only [sc96, i32] at hm7 ⊢
                  sep_ac hm7)
      · obtain ⟨hEnvOk, tr, hTrigPure, htK', hPrNat, hInNat, hScNat, hFuNat⟩ := hprep hprep0
        have h96_8 : scPtr + 96#64 + 8#64 = scPtr + 104#64 := by bv_omega
        have h96_16 : scPtr + 96#64 + 16#64 = scPtr + 112#64 := by bv_omega
        have h96_24 : scPtr + 96#64 + 24#64 = scPtr + 120#64 := by bv_omega
        have h96_32 : scPtr + 96#64 + 32#64 = scPtr + 128#64 := by bv_omega
        have hm6S : (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆
            cell64 scPtr progBuf ⋆ cell64 (scPtr + 8#64) progCap ⋆
            cell64 (scPtr + 16#64) progLen ⋆ cell64 (scPtr + 24#64) inBuf ⋆
            cell64 (scPtr + 32#64) inCap ⋆ cell64 (scPtr + 40#64) inLen ⋆
            cell64 (scPtr + 48#64) workBuf ⋆ cell64 (scPtr + 56#64) workCap ⋆
            cell64 (scPtr + 64#64) cfgScr ⋆ cell64 (scPtr + 72#64) cfgFuel ⋆
            cell64 (scPtr + 80#64) cfgWork ⋆ cell64 (scPtr + 88#64) outOff ⋆
            cell (t := i32) (scPtr + 96#64) tK' ⋆ cell (t := i32) (scPtr + 96#64 + 4#64) tP ⋆
            cell64 (scPtr + 104#64) tPr' ⋆ cell64 (scPtr + 112#64) tIn' ⋆
            cell64 (scPtr + 120#64) tSc' ⋆ cell64 (scPtr + 128#64) tFu' ⋆
            cell64 (scPtr + 96#64 + 40#64) tPf' ⋆
            Eq (progBs.At progBuf) ⋆ Eq (inBs.At inBuf) ⋆ Eq (workBs.At workBuf) ⋆
            hookOutMem outPtr 0#32 1#32 0#64 0#64 0#64 ⋆ R) m6 := by
          dsimp only [sc96] at hm6; unfold triggerMem at hm6
          rw [← h96_8, ← h96_16, ← h96_24, ← h96_32]; sep_ac hm6
        clear hm6
        sym =>
          ftactic =>
            refine wp_join_group (fun () _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
          fsteps_nogrp
          ftactic =>
            let Fp := worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆
              cell64 scPtr progBuf ⋆ cell64 (scPtr + 8#64) progCap ⋆
              cell64 (scPtr + 24#64) inBuf ⋆ cell64 (scPtr + 32#64) inCap ⋆
              cell64 (scPtr + 40#64) inLen ⋆ cell64 (scPtr + 48#64) workBuf ⋆
              cell64 (scPtr + 56#64) workCap ⋆ cell64 (scPtr + 64#64) cfgScr ⋆
              cell64 (scPtr + 72#64) cfgFuel ⋆ cell64 (scPtr + 80#64) cfgWork ⋆
              cell64 (scPtr + 88#64) outOff ⋆
              cell (t := i32) (scPtr + 96#64) tK' ⋆ cell (t := i32) (scPtr + 96#64 + 4#64) tP ⋆
              cell64 (scPtr + 104#64) tPr' ⋆ cell64 (scPtr + 112#64) tIn' ⋆
              cell64 (scPtr + 120#64) tSc' ⋆ cell64 (scPtr + 128#64) tFu' ⋆
              cell64 (scPtr + 96#64 + 40#64) tPf' ⋆
              Eq (inBs.At inBuf) ⋆ Eq (workBs.At workBuf) ⋆
              hookOutMem outPtr 0#32 1#32 0#64 0#64 0#64 ⋆ R
            apply wp_call_of_spec; apply hCopy
            refine ⟨m_ro, tr.progNat, progBs, progLen, Fp, hPrNat, hprogL,
              by simp only [Arg.val, bv64_lit16]; dsimp only [Fp]; sep_ac hm6S, ?_, ?_⟩
            · intro cProg tProg m7 hPLSum hPLMax hProgEnc hm7
              simp only [Arg.val, bv64_lit16] at hm7
              have hProgCatL : (cProg ++ tProg).length = progBs.length := by simp [hPLSum, hprogL]
              dsimp only [Fp] at hm7
              sym =>
                fsteps_nogrp
                ftactic =>
                  let Fi := worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆
                    cell64 scPtr progBuf ⋆ cell64 (scPtr + 8#64) progCap ⋆
                    cell64 (scPtr + 16#64) (BitVec.ofNat 64 cProg.length) ⋆
                    cell64 (scPtr + 24#64) inBuf ⋆ cell64 (scPtr + 32#64) inCap ⋆
                    cell64 (scPtr + 48#64) workBuf ⋆ cell64 (scPtr + 56#64) workCap ⋆
                    cell64 (scPtr + 64#64) cfgScr ⋆ cell64 (scPtr + 72#64) cfgFuel ⋆
                    cell64 (scPtr + 80#64) cfgWork ⋆ cell64 (scPtr + 88#64) outOff ⋆
                    cell (t := i32) (scPtr + 96#64) tK' ⋆
                    cell (t := i32) (scPtr + 96#64 + 4#64) tP ⋆
                    cell64 (scPtr + 104#64) tPr' ⋆ cell64 (scPtr + 112#64) tIn' ⋆
                    cell64 (scPtr + 120#64) tSc' ⋆ cell64 (scPtr + 128#64) tFu' ⋆
                    cell64 (scPtr + 96#64 + 40#64) tPf' ⋆
                    Eq ((cProg ++ tProg).At progBuf) ⋆ Eq (workBs.At workBuf) ⋆
                    hookOutMem outPtr 0#32 1#32 0#64 0#64 0#64 ⋆ R
                  apply wp_call_of_spec; apply hCopy
                  refine ⟨m_ro, tr.inBufNat, inBs, inLen, Fi, hInNat, hinL,
                    by simp only [Arg.val, bv64_lit40]; dsimp only [Fi]; sep_ac hm7, ?_, ?_⟩
                  · intro cIn tIn m8 hILSum hILMax hInEnc hm8
                    simp only [Arg.val, bv64_lit40] at hm8
                    have hInCatL : (cIn ++ tIn).length = inBs.length := by simp [hILSum, hinL]
                    have hProgSplit : Eq ((cProg ++ tProg).At progBuf) =
                        (Eq (cProg.At progBuf) ⋆
                          Eq (tProg.At (progBuf + BitVec.ofNat 64 cProg.length))) :=
                      eq_append_At progBuf cProg tProg
                        (by rw [← List.length_append, hProgCatL, hprogL]
                            exact Nat.le_of_lt progCap.isLt)
                    have hInSplit : Eq ((cIn ++ tIn).At inBuf) =
                        (Eq (cIn.At inBuf) ⋆
                          Eq (tIn.At (inBuf + BitVec.ofNat 64 cIn.length))) :=
                      eq_append_At inBuf cIn tIn
                        (by rw [← List.length_append, hInCatL, hinL]
                            exact Nat.le_of_lt inCap.isLt)
                    have hPLBv : (BitVec.ofNat 64 cProg.length).toNat = cProg.length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hILBv : (BitVec.ofNat 64 cIn.length).toNat = cIn.length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    dsimp only [Fi] at hm8
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [hProgSplit] at hm8
                        let Fv := Eq (tProg.At (progBuf + BitVec.ofNat 64 cProg.length)) ⋆
                          Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆
                          cell64 scPtr progBuf ⋆ cell64 (scPtr + 8#64) progCap ⋆
                          cell64 (scPtr + 16#64) (BitVec.ofNat 64 cProg.length) ⋆
                          cell64 (scPtr + 24#64) inBuf ⋆ cell64 (scPtr + 32#64) inCap ⋆
                          cell64 (scPtr + 40#64) (BitVec.ofNat 64 cIn.length) ⋆
                          cell64 (scPtr + 48#64) workBuf ⋆ cell64 (scPtr + 56#64) workCap ⋆
                          cell64 (scPtr + 64#64) cfgScr ⋆ cell64 (scPtr + 72#64) cfgFuel ⋆
                          cell64 (scPtr + 80#64) cfgWork ⋆ cell64 (scPtr + 88#64) outOff ⋆
                          cell (t := i32) (scPtr + 96#64) tK' ⋆
                          cell (t := i32) (scPtr + 96#64 + 4#64) tP ⋆
                          cell64 (scPtr + 104#64) tPr' ⋆ cell64 (scPtr + 112#64) tIn' ⋆
                          cell64 (scPtr + 120#64) tSc' ⋆ cell64 (scPtr + 128#64) tFu' ⋆
                          cell64 (scPtr + 96#64 + 40#64) tPf' ⋆
                          Eq ((cIn ++ tIn).At inBuf) ⋆ Eq (workBs.At workBuf) ⋆
                          hookOutMem outPtr 0#32 1#32 0#64 0#64 0#64 ⋆ R
                        apply wp_call_of_spec; apply hValMod
                        refine ⟨cProg, Fv, hPLBv.symm,
                          by simp only [Arg.val]; dsimp only [Fv]; sep_ac hm8, ?_, ?_⟩
                        · intro m0 _
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m10 hm10 m11 hm11 m12 hm12
                              rw [hInSplit] at hm12
                              have hCfgPack : (cell64 (scPtr + 64#64) tSc' ⋆
                                  cell64 (scPtr + 72#64) tFu' ⋆
                                  cell64 (scPtr + 80#64) workCap) =
                                Eq ((encodeCoreVmCfg tSc'.toNat tFu'.toNat
                                  workCap.toNat).At (scPtr + 64#64)) := by
                                have h :=
                                  cell64_three_eq_coreVmCfg (scPtr + 64#64) tSc' tFu' workCap
                                rwa [show scPtr + 64#64 + 8#64 = scPtr + 72#64 by bv_omega,
                                  show scPtr + 64#64 + 16#64 = scPtr + 80#64 by bv_omega] at h
                              let Fexec : Mem 64 → Prop :=
                                Eq (tProg.At (progBuf + BitVec.ofNat 64 cProg.length)) ⋆
                                Eq (tIn.At (inBuf + BitVec.ofNat 64 cIn.length)) ⋆
                                Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆
                                cell64 scPtr progBuf ⋆ cell64 (scPtr + 8#64) progCap ⋆
                                cell64 (scPtr + 16#64) (BitVec.ofNat 64 cProg.length) ⋆
                                cell64 (scPtr + 24#64) inBuf ⋆ cell64 (scPtr + 32#64) inCap ⋆
                                cell64 (scPtr + 40#64) (BitVec.ofNat 64 cIn.length) ⋆
                                cell64 (scPtr + 48#64) workBuf ⋆
                                cell64 (scPtr + 56#64) workCap ⋆
                                cell64 (scPtr + 88#64) 0#64 ⋆
                                cell (t := i32) (scPtr + 96#64) tK' ⋆
                                cell (t := i32) (scPtr + 96#64 + 4#64) tP ⋆
                                cell64 (scPtr + 104#64) tPr' ⋆
                                cell64 (scPtr + 112#64) tIn' ⋆
                                cell64 (scPtr + 120#64) tSc' ⋆
                                cell64 (scPtr + 128#64) tFu' ⋆
                                cell64 (scPtr + 96#64 + 40#64) tPf' ⋆
                                hookOutMem outPtr 0#32 1#32 0#64 0#64 0#64 ⋆ R
                              have hmExec : (Eq (cProg.At progBuf) ⋆ Eq (cIn.At inBuf) ⋆
                                  Eq (workBs.At workBuf) ⋆
                                  Eq ((encodeCoreVmCfg tSc'.toNat tFu'.toNat
                                    workCap.toNat).At (scPtr + 64#64)) ⋆ Fexec) m12 := by
                                rw [← hCfgPack]; dsimp only [Fexec]; sep_ac hm12
                              apply wp_call_of_spec; apply hExec
                              refine ⟨cProg, cIn, workBs,
                                encodeCoreVmCfg tSc'.toNat tFu'.toNat workCap.toNat, Fexec,
                                hPLBv.symm, hILBv.symm, encodeCoreVmCfg_length _ _ _,
                                by rw [decodeU64LE_cfg_work workCap.isLt, hworkL], hworkLt,
                                by simp only [Arg.val, bv64_lit64]; exact hmExec, ?_⟩
                              intro st workBs' m13 hrel hm13
                              simp only [Arg.val, bv64_lit64] at hm13
                              rw [decodeU64LE_cfg_scr tSc'.isLt,
                                decodeU64LE_cfg_fuel tFu'.isLt,
                                decodeU64LE_cfg_work workCap.isLt] at hrel
                              have hworkBs'L : workBs'.length = workBs.length := by
                                rw [hrel.1, hworkL]
                              have hm13Un : (Eq m_ro ⋆
                                  worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆
                                  lqb0ScratchHdrMem scPtr progBuf progCap
                                    (BitVec.ofNat 64 cProg.length) inBuf inCap
                                    (BitVec.ofNat 64 cIn.length) workBuf workCap
                                    tSc' tFu' workCap 0#64 tK' tP tPr' tIn' tSc' tFu' tPf' ⋆
                                  Eq ((cProg ++ tProg).At progBuf) ⋆
                                  Eq ((cIn ++ tIn).At inBuf) ⋆ Eq (workBs'.At workBuf) ⋆
                                  hookOutMem outPtr 0#32 1#32 0#64 0#64 0#64 ⋆ R) m13 := by
                                rw [← hCfgPack] at hm13; dsimp only [Fexec] at hm13
                                rw [hProgSplit, hInSplit]
                                unfold lqb0ScratchHdrMem triggerMem
                                rw [h96_8, h96_16, h96_24, h96_32]; sep_ac hm13
                              refine wp_cmp_eq_jnz (fun _ => ?_) (fun _ => ?_)
                              · unfold hookOutMem at hm13Un
                                sym =>
                                  fsteps
                                  tactic =>
                                    rename_i m14 hm14
                                    exact hFail ws1 (BitVec.ofNat 64 cProg.length)
                                      (BitVec.ofNat 64 cIn.length) tSc' tFu' workCap 0#64
                                      tK' tPr' tIn' tSc' tFu' tPf'
                                      (cProg ++ tProg) (cIn ++ tIn) workBs' 6#32 m14
                                      hws1L hProgCatL hInCatL hworkBs'L (by decide)
                                      (by unfold hookOutMem; dsimp only [i32] at hm14 ⊢
                                          sep_ac hm14)
                              · refine wp_cmp_ne_jnz (fun _ => ?_) (fun hst0 => ?_)
                                · unfold hookOutMem at hm13Un
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i m14 hm14
                                      exact hFail ws1 (BitVec.ofNat 64 cProg.length)
                                        (BitVec.ofNat 64 cIn.length) tSc' tFu' workCap 0#64
                                        tK' tPr' tIn' tSc' tFu' tPf'
                                        (cProg ++ tProg) (cIn ++ tIn) workBs' 7#32 m14
                                        hws1L hProgCatL hInCatL hworkBs'L (by decide)
                                        (by unfold hookOutMem; dsimp only [i32] at hm14 ⊢
                                            sep_ac hm14)
                                · dsimp only at hst0; rw [hst0] at hrel
                                  obtain ⟨hwl13, h16, m0', rc, outBuf, hrcLt, houtLt,
                                    hRunOk, hDecRc, hDecOutL, hDecOutB⟩ :=
                                    coreVmExecRel_ok_extract hrel
                                  have hLoad0 : loadLE (bytesToNats workBs') 0 8 = rc := by
                                    rw [loadLE_zero8_eq_decodeU64LE workBs' (by omega), hDecRc]
                                  have hLoad8 : loadLE (bytesToNats workBs') 8 8 = m0'.outLen := by
                                    rw [loadLE_eight8_eq_decodeU64LE workBs' (by omega), hDecOutL]
                                  unfold lqb0ScratchHdrMem hookOutMem at hm13Un
                                  let Fld1 := Eq m_ro ⋆
                                    worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆
                                    cell64 scPtr progBuf ⋆ cell64 (scPtr + 8#64) progCap ⋆
                                    cell64 (scPtr + 16#64) (BitVec.ofNat 64 cProg.length) ⋆
                                    cell64 (scPtr + 24#64) inBuf ⋆
                                    cell64 (scPtr + 32#64) inCap ⋆
                                    cell64 (scPtr + 40#64) (BitVec.ofNat 64 cIn.length) ⋆
                                    cell64 (scPtr + 48#64) workBuf ⋆
                                    cell64 (scPtr + 56#64) workCap ⋆
                                    cell64 (scPtr + 64#64) tSc' ⋆
                                    cell64 (scPtr + 72#64) tFu' ⋆
                                    cell64 (scPtr + 80#64) workCap ⋆
                                    cell64 (scPtr + 88#64) 0#64 ⋆
                                    triggerMem (scPtr + 96#64) tK' tP tPr' tIn' tSc' tFu' tPf' ⋆
                                    Eq ((cProg ++ tProg).At progBuf) ⋆
                                    Eq ((cIn ++ tIn).At inBuf) ⋆
                                    cell (t := i32) outPtr 0#32 ⋆
                                    cell (t := i32) (outPtr + 4#64) 1#32 ⋆
                                    cell64 (outPtr + 8#64) 0#64 ⋆
                                    cell64 (outPtr + 16#64) 0#64 ⋆
                                    cell64 (outPtr + 24#64) 0#64 ⋆ R
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hLoadLe
                                      refine ⟨workBs', Fld1, by omega, by decide,
                                        by simp [Arg.val]; omega,
                                        by simp only [Arg.val]; dsimp only [Fld1, i32] at hm13Un ⊢
                                           sep_ac hm13Un, ?_⟩
                                      dsimp only [Arg.val]
                                      rw [bv64_lit0, bv64_lit8,
                                        show (0#64 : BitVec 64).toNat = 0 from rfl,
                                        show (8#64 : BitVec 64).toNat = 8 from rfl, hLoad0]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i m14 hm14
                                          let Fld2 := Eq m_ro ⋆
                                            worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆
                                            cell64 scPtr progBuf ⋆
                                            cell64 (scPtr + 8#64) progCap ⋆
                                            cell64 (scPtr + 16#64) (BitVec.ofNat 64 cProg.length) ⋆
                                            cell64 (scPtr + 24#64) inBuf ⋆
                                            cell64 (scPtr + 32#64) inCap ⋆
                                            cell64 (scPtr + 40#64) (BitVec.ofNat 64 cIn.length) ⋆
                                            cell64 (scPtr + 48#64) workBuf ⋆
                                            cell64 (scPtr + 56#64) workCap ⋆
                                            cell64 (scPtr + 64#64) tSc' ⋆
                                            cell64 (scPtr + 72#64) tFu' ⋆
                                            cell64 (scPtr + 80#64) workCap ⋆
                                            cell64 (scPtr + 88#64) 0#64 ⋆
                                            triggerMem (scPtr + 96#64) tK' tP tPr' tIn' tSc' tFu'
                                              tPf' ⋆
                                            Eq ((cProg ++ tProg).At progBuf) ⋆
                                            Eq ((cIn ++ tIn).At inBuf) ⋆
                                            cell (t := i32) outPtr 0#32 ⋆
                                            cell (t := i32) (outPtr + 4#64) 1#32 ⋆
                                            cell64 (outPtr + 8#64) (BitVec.ofNat 64 rc) ⋆
                                            cell64 (outPtr + 16#64) 0#64 ⋆
                                            cell64 (outPtr + 24#64) 0#64 ⋆ R
                                          apply wp_call_of_spec; apply hLoadLe
                                          refine ⟨workBs', Fld2, by omega, by decide,
                                            by simp [Arg.val]; omega,
                                            by simp only [Arg.val]
                                               dsimp only [Fld2, i32] at hm14 ⊢
                                               sep_ac hm14, ?_⟩
                                          dsimp only [Arg.val]
                                          rw [show (8#64 : BitVec 64).toNat = 8 from rfl, hLoad8]
                                          sym =>
                                            fsteps
                                            tactic =>
                                              rename_i m15 hm15 m16 hm16 m17 hm17 m18 hm18
                                              have hoffNat :
                                                  (16#64 + BitVec.ofNat 64 cIn.length).toNat =
                                                    16 + cIn.length := by
                                                rw [BitVec.toNat_add,
                                                  show (16#64 : BitVec 64).toNat = 16 from rfl,
                                                  hILBv, Nat.mod_eq_of_lt (by omega)]
                                              refine hQ 1#32 ws1
                                                (BitVec.ofNat 64 cProg.length)
                                                (BitVec.ofNat 64 cIn.length) tSc' tFu' workCap
                                                (16#64 + BitVec.ofNat 64 cIn.length)
                                                tK' tPr' tIn' tSc' tFu' tPf'
                                                (cProg ++ tProg) (cIn ++ tIn) workBs'
                                                1#32 0#32 (BitVec.ofNat 64 rc)
                                                (BitVec.ofNat 64 m0'.outLen) m18
                                                hws1L hProgCatL hInCatL hworkBs'L
                                                (Or.inl rfl) ⟨fun _ => rfl, fun _ => rfl⟩
                                                (fun h => by cases h) (fun _ => ?_)
                                                (by unfold lqb0ScratchHdrMem hookOutMem
                                                    dsimp only [i32] at hm18 ⊢
                                                    sep_ac hm18)
                                              refine ⟨rfl, rfl, hEnvOk, tr, hTrigPure, ?_⟩
                                              rw [← hProgEnc, ← hInEnc, ← hScNat, ← hFuNat,
                                                hoffNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                                Nat.mod_eq_of_lt hrcLt, Nat.mod_eq_of_lt houtLt,
                                                hRunOk, hDecOutB]
                        · intro _
                          rw [← hProgSplit] at hm8; unfold hookOutMem at hm8
                          sym =>
                            fsteps
                            tactic =>
                              rename_i m9 hm9
                              exact hFail ws1 (BitVec.ofNat 64 cProg.length)
                                (BitVec.ofNat 64 cIn.length) cfgScr cfgFuel cfgWork outOff
                                tK' tPr' tIn' tSc' tFu' tPf'
                                (cProg ++ tProg) (cIn ++ tIn) workBs 5#32 m9
                                hws1L hProgCatL hInCatL rfl (by decide)
                                (by unfold lqb0ScratchHdrMem triggerMem hookOutMem
                                    rw [h96_8, h96_16, h96_24, h96_32]
                                    dsimp only [i32] at hm9 ⊢; sep_ac hm9)
                  · intro v' m8 hm8
                    simp only [Arg.val, bv64_lit40] at hm8
                    dsimp only [Fi] at hm8; unfold hookOutMem at hm8
                    sym =>
                      fsteps
                      tactic =>
                        rename_i m9 hm9
                        exact hFail ws1 (BitVec.ofNat 64 cProg.length) v'
                          cfgScr cfgFuel cfgWork outOff tK' tPr' tIn' tSc' tFu' tPf'
                          (cProg ++ tProg) inBs workBs 6#32 m9
                          hws1L hProgCatL rfl rfl (by decide)
                          (by unfold lqb0ScratchHdrMem triggerMem hookOutMem
                              rw [h96_8, h96_16, h96_24, h96_32]
                              dsimp only [i32] at hm9 ⊢; sep_ac hm9)
            · intro v' m7 hm7
              simp only [Arg.val, bv64_lit16] at hm7
              dsimp only [Fp] at hm7; unfold hookOutMem at hm7
              sym =>
                fsteps
                tactic =>
                  rename_i m8 hm8
                  exact hFail ws1 v' inLen cfgScr cfgFuel cfgWork outOff
                    tK' tPr' tIn' tSc' tFu' tPf' progBs inBs workBs 5#32 m8
                    hws1L rfl rfl rfl (by decide)
                    (by unfold lqb0ScratchHdrMem triggerMem hookOutMem
                        rw [h96_8, h96_16, h96_24, h96_32]
                        dsimp only [i32] at hm8 ⊢; sep_ac hm8)

/-- End-to-end `evalFuelFree` propositional agreement corollary for a verified `lk_hook_eval_ro`
success (`tr.kind = 1#32` from `runSafeLqb0` with `tr.fuel = 2 ^ e`, given `hAcc`). -/
theorem lk_hook_eval_ro_ok_implies_evalFuelFree
    {tr : RoTrigVal} {e oRc : Nat} {outBytes : List UInt8}
    (hFuelPow : tr.fuel = 2 ^ e)
    (hAcc : ∃ e', (runSafeLqb0 tr.progNat tr.inBufNat tr.scrLen (2 ^ e')).isOk)
    (hRun : runSafeLqb0 tr.progNat tr.inBufNat tr.scrLen tr.fuel =
      .ok (oRc, encodeBytesU8 outBytes)) :
    evalFuelFree tr.progNat tr.inBufNat tr.scrLen hAcc = (oRc, encodeBytesU8 outBytes) := by
  rw [hFuelPow] at hRun
  exact evalFuelFree_eq_of_runSafe hRun hAcc

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsDispatch
