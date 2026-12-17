/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.WebPkiTime
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `bssl_utc_time14_from_posix`

Proves `bssl_utc_time14_from_posix_wp` against `bsslUtcTime14FromPosixSpec ro`
(`utcTime14FromPosix`, DOIT-safe division-free POSIX-to-Gregorian UTC conversion).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem findMarchMonthAux_bounds (doy : Nat) (hdoy : doy ≤ 365) :
    let r := findMarchMonthAux marchMonthTable 0 doy
    r.1 ≤ 11 ∧ r.2 < 31 ∧ (10 ≤ r.1 → 306 ≤ doy) := by
  have hall : ∀ d : Fin 366,
      let r := findMarchMonthAux marchMonthTable 0 d.1
      r.1 ≤ 11 ∧ r.2 < 31 ∧ (10 ≤ r.1 → 306 ≤ d.1) := by decide +kernel
  exact hall ⟨doy, by omega⟩

private theorem min3_div_unique (r d c rem : Nat) (hd : 0 < d)
    (hc : c ≤ 3) (hsum : c * d + rem = r) (hstop : c = 3 ∨ rem < d) :
    c = min 3 (r / d) ∧ rem = r - min 3 (r / d) * d := by
  rcases hstop with rfl | hlt
  · have hdiv : 3 ≤ r / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    rw [Nat.min_eq_left hdiv]; omega
  · have hdiv : r / d = c := by
      have h1 : r = rem + c * d := by omega
      rw [h1, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [hdiv, Nat.min_eq_right hc]; omega

private theorem marchMonthTable_lt_256 (i : Nat) (hi : i < marchMonthTable.length) :
    marchMonthTable[i]'hi < 256 := by
  have hall : ∀ k : Fin marchMonthTable.length, marchMonthTable[k.1]'k.2 < 256 := by decide
  exact hall ⟨i, hi⟩

private theorem region_14_split2 (p : BitVec 64) :
    region p 14 =
      (region p 2 ⋆ region (p + 2#64) 2 ⋆ region (p + 4#64) 2 ⋆ region (p + 6#64) 2 ⋆
       region (p + 8#64) 2 ⋆ region (p + 10#64) 2 ⋆ region (p + 12#64) 2) := by
  have s0 := region_split (a := p) (n1 := 2) (n2 := 12) (by decide)
  have s1 := region_split (a := p + 2#64) (n1 := 2) (n2 := 10) (by decide)
  have s2 := region_split (a := p + 4#64) (n1 := 2) (n2 := 8) (by decide)
  have s3 := region_split (a := p + 6#64) (n1 := 2) (n2 := 6) (by decide)
  have s4 := region_split (a := p + 8#64) (n1 := 2) (n2 := 4) (by decide)
  have s5 := region_split (a := p + 10#64) (n1 := 2) (n2 := 2) (by decide)
  simp only [BitVec.add_assoc,
    show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl,
    show (4#64 : BitVec 64) + 2#64 = 6#64 from rfl,
    show (6#64 : BitVec 64) + 2#64 = 8#64 from rfl,
    show (8#64 : BitVec 64) + 2#64 = 10#64 from rfl,
    show (10#64 : BitVec 64) + 2#64 = 12#64 from rfl] at s1 s2 s3 s4 s5
  change region p (2 + 12) = _
  rw [s0, show (12 : Nat) = 2 + 10 from rfl, s1, show (10 : Nat) = 2 + 8 from rfl, s2,
    show (8 : Nat) = 2 + 6 from rfl, s3, show (6 : Nat) = 2 + 4 from rfl, s4,
    show (4 : Nat) = 2 + 2 from rfl, s5]
  simp only [sep_assoc]

private theorem cell64_to_region {p v : BitVec 64} {m : Mem 64} (h : cell64 p v m) :
    region p 8 m :=
  cell_to_region (b := 8) (cell64_eq_cell (a := p) (v := v) ▸ h)

private theorem wpRoInd_add64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} (hk : wpRoInd ro Γ Ψ Q X (k (a.val + b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k) m :=
  hk

private theorem wpRoInd_sub64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} (hk : wpRoInd ro Γ Ψ Q X (k (a.val - b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k) m :=
  hk

private theorem eq_At_14_join2 (p : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    (Eq ((enc2Ascii v0).At p) ⋆ Eq ((enc2Ascii v1).At (p + 2#64)) ⋆
     Eq ((enc2Ascii v2).At (p + 4#64)) ⋆ Eq ((enc2Ascii v3).At (p + 6#64)) ⋆
     Eq ((enc2Ascii v4).At (p + 8#64)) ⋆ Eq ((enc2Ascii v5).At (p + 10#64)) ⋆
     Eq ((enc2Ascii v6).At (p + 12#64))) =
    Eq ((enc2Ascii v0 ++ enc2Ascii v1 ++ enc2Ascii v2 ++ enc2Ascii v3 ++
         enc2Ascii v4 ++ enc2Ascii v5 ++ enc2Ascii v6).At p) := by
  have hl : ∀ v, (enc2Ascii v).length = 2 := fun _ => rfl
  simp only [List.append_assoc]
  rw [Mem.At_append_sep _ _ p (by simp [hl]), hl,
    Mem.At_append_sep _ _ (p + 2#64) (by simp [hl]), hl,
    Mem.At_append_sep _ _ (p + 2#64 + 2#64) (by simp [hl]), hl,
    Mem.At_append_sep _ _ (p + 2#64 + 2#64 + 2#64) (by simp [hl]), hl,
    Mem.At_append_sep _ _ (p + 2#64 + 2#64 + 2#64 + 2#64) (by simp [hl]), hl,
    Mem.At_append_sep _ _ (p + 2#64 + 2#64 + 2#64 + 2#64 + 2#64) (by simp [hl]), hl]
  simp only [BitVec.add_assoc,
    show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl,
    show (4#64 : BitVec 64) + 2#64 = 6#64 from rfl,
    show (6#64 : BitVec 64) + 2#64 = 8#64 from rfl,
    show (8#64 : BitVec 64) + 2#64 = 10#64 from rfl,
    show (10#64 : BitVec 64) + 2#64 = 12#64 from rfl, sep_assoc]

private theorem wpRoInd_sa_u64_zero1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (cell64 p 0#64 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 8) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 8) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 8 8 (fun p done =>
      .store (t := i64) (Arg.imm 0) (Arg.var p)
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p, Arg.var b.fst, ()) } fun c =>
       .store (t := i64) (Arg.imm 0) (Arg.var c.fst) (body p done))) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun p m0 hm0 hDisj0 _ _ _ done hdone => ?_
  obtain ⟨v0, hm0c⟩ := region_to_cell64 hm0
  obtain ⟨s1, hm1⟩ := store_cell64 0#64 hm0c
  refine ⟨s1, ?_⟩
  have hOff0 : p + BitVec.signExtend 64 (0 : BitVec 32) * 8 = p := by
    rw [bv_m0_8, BitVec.add_zero]
  change wpRoInd ro Γ Ψ _ _
    (.store (t := i64) (Arg.imm 0) (Arg.var (p + BitVec.signExtend 64 (0 : BitVec 32) * 8))
      (body p done)) _
  rw [hOff0]
  obtain ⟨s2, hm2⟩ := store_cell64 0#64 hm1
  refine ⟨s2, ?_⟩
  exact hbody p _ hm2
    (fun hd => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (hDisj0 hd) s1) s2)
    done hdone

private theorem wpRoInd_call_udivrem_idx0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {x d bits : Nat} {old p : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hDiv : Γ.Has "asym_udivrem_bits" asymUdivremBitsSpec)
    (hdPos : 0 < d) (hbitsLe : bits ≤ 63) (hdFit : d * 2 ^ bits < 2 ^ 64)
    (hxLt : x < d * 2 ^ bits) (hm : (cell64 p old ⋆ R) m)
    (hk : ∀ m', (cell64 p (BitVec.ofNat 64 (x % d)) ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (k (BitVec.ofNat 64 (x / d), ())) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p, Arg.var b.fst, ()) } fun c =>
       .call (as := [i64, i64, i32, i64]) (bs := [i64]) "asym_udivrem_bits"
         (Arg.var (BitVec.ofNat 64 x), Arg.imm (BitVec.ofNat 64 d),
           Arg.imm (BitVec.ofNat 32 bits), Arg.var c.fst, ()) k) m := by
  have hOff0 : p + BitVec.signExtend 64 (0 : BitVec 32) * 8 = p := by
    rw [bv_m0_8, BitVec.add_zero]
  change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i32, i64]) (bs := [i64]) "asym_udivrem_bits"
    (Arg.var (BitVec.ofNat 64 x), Arg.imm (BitVec.ofNat 64 d),
      Arg.imm (BitVec.ofNat 32 bits),
      Arg.var (p + BitVec.signExtend 64 (0 : BitVec 32) * 8), ()) k) m
  rw [hOff0]
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm : (R ⋆ cell64 p old) m)
  have hmEq : (region p 8 ⋆ Eq mR) m :=
    sep_mono (fun _ => cell64_to_region) (by fperm hmSplit)
  have hxToNat : (BitVec.ofNat 64 x).toNat = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdToNat : (BitVec.ofNat 64 d).toNat = d := by
    have hpow : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
    have hdLt : d < 2 ^ 64 := by
      have : d * 1 ≤ d * 2 ^ bits := Nat.mul_le_mul_left d hpow; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt]
  have hbToNat : (BitVec.ofNat 32 bits).toNat = bits := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hud := udivremBits_eq_div_mod x d bits hdPos hxLt
  refine wpRoInd_call_has hDiv
    (fun r m' => r.1 = BitVec.ofNat 64 (x / d) ∧
      (cell64 p (BitVec.ofNat 64 (x % d)) ⋆ Eq mR) m') ?_ ?_
  · dsimp only [asymUdivremBitsSpec, vals, Arg.val]
    rw [hxToNat, hdToNat, hbToNat, hud]
    exact ⟨hdPos, hbitsLe, hdFit, hxLt, Eq mR, hmEq, fun _ h => ⟨rfl, h⟩⟩
  · rintro ⟨q, ⟨⟩⟩ m' ⟨hq, hm'Eq⟩; subst hq
    have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
      sep_eq_same_dom (fun _ _ => cell64_region_same_dom) hmEq hm'Eq
    exact hk m' (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom

private theorem wpRoInd_call_put2 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {dst : BitVec 64} {v : Nat}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hPut : Γ.Has "asym_put_2digits" asymPut2DigitsSpec)
    (hv : v < 100) (hm : (region dst 2 ⋆ R) m)
    (hk : ∀ m', (Eq ((enc2Ascii v).At dst) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := []) "asym_put_2digits"
      (Arg.var dst, Arg.var (BitVec.ofNat 64 v), ()) k) m := by
  have hvToNat : (BitVec.ofNat 64 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wpRoInd_call_has hPut (fun () m' => (Eq ((enc2Ascii v).At dst) ⋆ R) m') ?_
    fun () m' hm' => hk m' hm'
  dsimp only [asymPut2DigitsSpec, vals, Arg.val]
  rw [hvToNat]; exact ⟨hv, R, hm, fun _ h => h⟩

private theorem wpRoInd_div_cap3_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {pRem : BitVec 64} {r0 step : Nat}
    {H : Mem 64 → Prop} {afterLoop : Tup Val [i64] → Expr Val Cont rs}
    (hStepPos : 0 < step) (hStepLt : step < 2 ^ 64) (hr0Lt : r0 < 2 ^ 64)
    (hm : (cell64 pRem (BitVec.ofNat 64 r0) ⋆ H) m)
    (hk : ∀ m',
      let c := min 3 (r0 / step)
      (cell64 pRem (BitVec.ofNat 64 (r0 - c * step)) ⋆ H) m' →
      (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (afterLoop (BitVec.ofNat 64 c, ())) m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun cArg =>
          .group (sig := [[]])
            (fun _ => .cons (fun _ => afterLoop cArg) .nil)
            (fun Js1 =>
              .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var cArg.fst, Arg.imm 3, ()) } fun p =>
              .jnz (Arg.var p.fst)
                (.let_ { sig := [i32], code := OpCode.sext 32 64,
                         args := (Arg.imm 0, ()) } fun a0 =>
                 .let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a0.fst, Arg.imm 8, ()) } fun b0 =>
                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var pRem, Arg.var b0.fst, ()) } fun c0 =>
                 .load i64 (Arg.var c0.fst) fun ld =>
                 .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                         args := (Arg.var ld, Arg.imm (BitVec.ofNat 64 step), ()) } fun p =>
                 .jnz (Arg.var p.fst)
                   (.let_ { sig := [i32], code := OpCode.sext 32 64,
                            args := (Arg.imm 0, ()) } fun a1 =>
                    .let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var a1.fst, Arg.imm 8, ()) } fun b1 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var pRem, Arg.var b1.fst, ()) } fun dst =>
                    .let_ { sig := [i32], code := OpCode.sext 32 64,
                            args := (Arg.imm 0, ()) } fun a2 =>
                    .let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var a2.fst, Arg.imm 8, ()) } fun b2 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var pRem, Arg.var b2.fst, ()) } fun src =>
                    .load i64 (Arg.var src.fst) fun ld =>
                    .let_ { sig := [i64, i64], code := OpCode.sub i64,
                            args := (Arg.var ld, Arg.imm (BitVec.ofNat 64 step), ()) } fun nv =>
                    .store (t := i64) (Arg.var nv.fst) (Arg.var dst.fst)
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var cArg.fst, Arg.imm 1, ()) } fun nc =>
                       .jump Js.fst (Arg.var nc.fst, ())))
                   (.jump Js1.fst ()))
                (.jump Js1.fst ()))) .nil)
        (fun Js => .jump Js.fst (Arg.imm 0, ()))) m := by
  have hOff0 : pRem + BitVec.signExtend 64 (0 : BitVec 32) * 8 = pRem := by
    rw [bv_m0_8, BitVec.add_zero]
  refine wpRoInd_loop_group
    (Inv := fun remCnt xs ml =>
      ∃ c r, xs = (BitVec.ofNat 64 c, ()) ∧ c ≤ 3 ∧ remCnt = 3 - c ∧
        c * step + r = r0 ∧ (cell64 pRem (BitVec.ofNat 64 r) ⋆ H) ml ∧
        (∀ a, a ∈ m ↔ a ∈ ml))
    ?_ (fun J hJ => hJ 3 (0#64, ()) m ⟨0, r0, rfl, by omega, rfl, by simp, hm, fun _ => Iff.rfl⟩)
  rintro J _ xs ml ih ⟨c, r, rfl, hcLe, rfl, hsum, hml, hdom⟩
  have hExit : c = 3 ∨ r < step →
      wpRoInd ro Γ Ψ Q X (afterLoop (BitVec.ofNat 64 c, ())) ml := fun hstop => by
    obtain ⟨hcEq, hrEq⟩ := min3_div_unique r0 step c r hStepPos hcLe hsum hstop
    rw [hcEq]; rw [hrEq] at hml; exact hk ml hml hdom
  refine wpRoInd_join_group
    (P := fun () m_out => m_out = ml ∧ (c = 3 ∨ r < step))
    (fun _ () m_out ⟨hmEq, hstop⟩ => by subst hmEq; exact hExit hstop)
    fun J1 hJ1 => ?_
  have hUlt : (BitVec.ofNat 64 c).ult 3#64 = decide (c < 3) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
      show (3#64 : BitVec 64).toNat = 3 from rfl]
  by_cases hcLt : c < 3
  · refine ⟨fun _ => ?_, fun hf => absurd (by
      change (BitVec.ofNat 64 c).ult 3#64 = false at hf
      rw [hUlt, decide_eq_true hcLt] at hf; exact hf) (by decide)⟩
    have hLd : loadVal (roLoadMem ro.mem ml) i64
        (pRem + BitVec.signExtend 64 (0 : BitVec 32) * 8) = some (BitVec.ofNat 64 r) := by
      rw [hOff0]; exact load_cell64_ro hml
    refine ⟨BitVec.ofNat 64 r, hLd, ?_⟩
    have hUge : (BitVec.ofNat 64 step).ule (BitVec.ofNat 64 r) = decide (step ≤ r) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStepLt,
        Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
    by_cases hge : step ≤ r
    · refine ⟨fun _ => ?_, fun hf => absurd (by
        change (BitVec.ofNat 64 step).ule (BitVec.ofNat 64 r) = false at hf
        rw [hUge, decide_eq_true hge] at hf; exact hf) (by decide)⟩
      refine ⟨BitVec.ofNat 64 r, hLd, ?_⟩
      have hSub : BitVec.ofNat 64 r - BitVec.ofNat 64 step = BitVec.ofNat 64 (r - step) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hStepLt, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]; exact hge),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hStepLt, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : r - step < 2 ^ 64)]
      obtain ⟨hs, hml'⟩ := store_cell64 (BitVec.ofNat 64 (r - step)) hml
      refine ⟨by dsimp only [Arg.val, lift2, i64]; rw [hOff0]; exact hs, ?_⟩
      have hdom' : ∀ a, a ∈ m ↔ a ∈ storeMem ml i64 pRem (BitVec.ofNat 64 (r - step)) := by
        obtain ⟨mH, hmSp, _⟩ := sep_exists_split (by fperm hml : (H ⋆ cell64 pRem _) ml)
        have h1 : (cell64 pRem (BitVec.ofNat 64 r) ⋆ Eq mH) ml := by fperm hmSp
        obtain ⟨_, h2⟩ := store_cell64 (BitVec.ofNat 64 (r - step)) h1
        have hsd := sep_eq_same_dom (fun _ _ ha hb =>
          region_same_dom (cell64_to_region ha) (cell64_to_region hb)) h1 h2
        intro a; exact (hdom a).trans (hsd a)
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
      rw [hOff0, hSub, show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq c (by omega)]
      exact ih (3 - (c + 1)) (BitVec.ofNat 64 (c + 1), ()) _ (by omega)
        ⟨c + 1, r - step, rfl, by omega, rfl, by rw [Nat.add_mul, Nat.one_mul]; omega,
          hml', hdom'⟩
    · refine ⟨fun ht => absurd (by
        change (BitVec.ofNat 64 step).ule (BitVec.ofNat 64 r) = true at ht
        rw [hUge, decide_eq_false hge] at ht; exact ht) (by decide), fun _ => ?_⟩
      exact hJ1 () ml ⟨rfl, Or.inr (by omega)⟩
  · refine ⟨fun ht => absurd (by
      change (BitVec.ofNat 64 c).ult 3#64 = true at ht
      rw [hUlt, decide_eq_false hcLt] at ht; exact ht) (by decide), fun _ => ?_⟩
    exact hJ1 () ml ⟨rfl, Or.inl (by omega)⟩

private theorem utc_format_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q' : Post [i32]} {X' : XPost} {dRemSec : Cont [i32]}
    {outPtr pRemSec : BitVec 64} {year mon day remSec : Nat}
    {R : Mem 64 → Prop} {m mCur : Mem 64}
    (hDiv : Γ.Has "asym_udivrem_bits" asymUdivremBitsSpec)
    (hPut : Γ.Has "asym_put_2digits" asymPut2DigitsSpec)
    (hyLe : year ≤ 9999) (hmonLe : mon ≤ 12) (hdayLe : day ≤ 31) (hremLt : remSec < 86400)
    (hm0 : (region outPtr 14 ⋆ R) m)
    (hmCur : (cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ Eq m) mCur)
    (hDone : ∀ m_out,
      let t14 := enc2Ascii (year / 100) ++ enc2Ascii (year % 100) ++ enc2Ascii mon ++
        enc2Ascii day ++ enc2Ascii (remSec / 3600) ++ enc2Ascii ((remSec % 3600) / 60) ++
        enc2Ascii (remSec % 60)
      (region pRemSec 8 ⋆ Eq (t14.At outPtr) ⋆ R) m_out → dRemSec (1#32, ()) m_out) :
    wpRoInd ro Γ Ψ Q' X'
      (.stackalloc (ts := [i32]) 8 8 (fun pYlo done =>
        .store (t := i64) (Arg.imm 0) (Arg.var pYlo)
        (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
         .let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
         .let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pYlo, Arg.var b.fst, ()) } fun c =>
         .store (t := i64) (Arg.imm 0) (Arg.var c.fst)
         (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pYlo, Arg.var b.fst, ()) } fun c =>
          .call (as := [i64, i64, i32, i64]) (bs := [i64]) "asym_udivrem_bits"
            (Arg.var (BitVec.ofNat 64 year), Arg.imm 100, Arg.imm 7, Arg.var c.fst, ())
            fun yHi =>
          .stackalloc (ts := [i32]) 8 8 (fun pRemM done =>
            .store (t := i64) (Arg.imm 0) (Arg.var pRemM)
            (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
             .let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pRemM, Arg.var b.fst, ()) } fun c =>
             .store (t := i64) (Arg.imm 0) (Arg.var c.fst)
             (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
              .let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pRemSec, Arg.var b.fst, ()) } fun c =>
              .load i64 (Arg.var c.fst) fun ldRs =>
              .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
              .let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pRemM, Arg.var b.fst, ()) } fun c =>
              .call (as := [i64, i64, i32, i64]) (bs := [i64]) "asym_udivrem_bits"
                (Arg.var ldRs, Arg.imm 3600, Arg.imm 5, Arg.var c.fst, ()) fun hr =>
              .stackalloc (ts := [i32]) 8 8 (fun pSec done =>
                .store (t := i64) (Arg.imm 0) (Arg.var pSec)
                (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
                 .let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var pSec, Arg.var b.fst, ()) } fun c =>
                 .store (t := i64) (Arg.imm 0) (Arg.var c.fst)
                 (.let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 0, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pRemM, Arg.var b.fst, ()) } fun c =>
                  .load i64 (Arg.var c.fst) fun ldRm =>
                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 0, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pSec, Arg.var b.fst, ()) } fun c =>
                  .call (as := [i64, i64, i32, i64]) (bs := [i64]) "asym_udivrem_bits"
                    (Arg.var ldRm, Arg.imm 60, Arg.imm 6, Arg.var c.fst, ()) fun mn =>
                  .call (as := [i64, i64]) (bs := []) "asym_put_2digits"
                    (Arg.var outPtr, Arg.var yHi.fst, ()) fun _ =>
                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 2, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.var a.fst, ()) } fun p2 =>
                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 0, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pYlo, Arg.var b.fst, ()) } fun c =>
                  .load i64 (Arg.var c.fst) fun ldYl =>
                  .call (as := [i64, i64]) (bs := []) "asym_put_2digits"
                    (Arg.var p2.fst, Arg.var ldYl, ()) fun _ =>
                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 4, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.var a.fst, ()) } fun p4 =>
                  .call (as := [i64, i64]) (bs := []) "asym_put_2digits"
                    (Arg.var p4.fst, Arg.var (BitVec.ofNat 64 mon), ()) fun _ =>
                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 6, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.var a.fst, ()) } fun p6 =>
                  .call (as := [i64, i64]) (bs := []) "asym_put_2digits"
                    (Arg.var p6.fst, Arg.var (BitVec.ofNat 64 day), ()) fun _ =>
                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 8, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.var a.fst, ()) } fun p8 =>
                  .call (as := [i64, i64]) (bs := []) "asym_put_2digits"
                    (Arg.var p8.fst, Arg.var hr.fst, ()) fun _ =>
                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 10, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.var a.fst, ()) } fun p10 =>
                  .call (as := [i64, i64]) (bs := []) "asym_put_2digits"
                    (Arg.var p10.fst, Arg.var mn.fst, ()) fun _ =>
                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 12, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.var a.fst, ()) } fun p12 =>
                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 0, ()) } fun a =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pSec, Arg.var b.fst, ()) } fun c =>
                  .load i64 (Arg.var c.fst) fun ldS =>
                  .call (as := [i64, i64]) (bs := []) "asym_put_2digits"
                    (Arg.var p12.fst, Arg.var ldS, ()) fun _ =>
                  .jump done (Arg.imm 1, ()))))
                fun r => .jump done (Arg.var r.fst, ()))))
            fun r => .jump done (Arg.var r.fst, ()))))
        fun r => .jump dRemSec (Arg.var r.fst, ())) mCur := by
  have hmExp : (cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ region outPtr 14 ⋆ R) mCur := by
    have h1 := sep_subst_eq_l (by fperm hmCur) hm0; fperm h1
  refine wpRoInd_sa_u64_zero1 hmExp fun pYlo m1 hm1 _ dYlo hdYlo => ?_
  refine wpRoInd_call_udivrem_idx0 (x := year) (d := 100) (bits := 7) hDiv (by decide) (by decide)
    (by decide) (by omega) hm1 fun m2 hm2 _ => ?_
  refine wpRoInd_sa_u64_zero1 hm2 fun pRemM m3 hm3 _ dRemM hdRemM => ?_
  have hOff0 : ∀ q : BitVec 64, q + BitVec.signExtend 64 (0 : BitVec 32) * 8 = q := fun q => by
    rw [bv_m0_8, BitVec.add_zero]
  refine ⟨BitVec.ofNat 64 remSec,
    by dsimp only [Arg.val, lift2, i64]; rw [hOff0]; exact load_cell64_ro (by fperm hm3), ?_⟩
  refine wpRoInd_call_udivrem_idx0 (x := remSec) (d := 3600) (bits := 5) hDiv (by decide)
    (by decide) (by decide) (by omega) hm3 fun m4 hm4 _ => ?_
  refine wpRoInd_sa_u64_zero1 hm4 fun pSec m5 hm5 _ dSec hdSec => ?_
  refine ⟨BitVec.ofNat 64 (remSec % 3600),
    by dsimp only [Arg.val, lift2, i64]; rw [hOff0]; exact load_cell64_ro (by fperm hm5), ?_⟩
  refine wpRoInd_call_udivrem_idx0 (x := remSec % 3600) (d := 60) (bits := 6) hDiv (by decide)
    (by decide) (by decide) (by omega) hm5 fun m6 hm6 _ => ?_
  rw [region_14_split2] at hm6
  refine wpRoInd_call_put2 hPut (by omega : year / 100 < 100) (by fperm hm6) fun m7 hm7 => ?_
  refine ⟨BitVec.ofNat 64 (year % 100),
    by dsimp only [Arg.val, lift2, i64]; rw [hOff0]; exact load_cell64_ro (by fperm hm7), ?_⟩
  change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "asym_put_2digits"
    (Arg.var (outPtr + BitVec.signExtend 64 (2 : BitVec 32)),
      Arg.var (BitVec.ofNat 64 (year % 100)), ()) _) m7
  rw [show BitVec.signExtend 64 (2 : BitVec 32) = 2#64 by decide]
  refine wpRoInd_call_put2 hPut (by omega : year % 100 < 100) (by fperm hm7) fun m8 hm8 => ?_
  change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "asym_put_2digits"
    (Arg.var (outPtr + BitVec.signExtend 64 (4 : BitVec 32)),
      Arg.var (BitVec.ofNat 64 mon), ()) _) m8
  rw [show BitVec.signExtend 64 (4 : BitVec 32) = 4#64 by decide]
  refine wpRoInd_call_put2 hPut (by omega : mon < 100) (by fperm hm8) fun m9 hm9 => ?_
  change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "asym_put_2digits"
    (Arg.var (outPtr + BitVec.signExtend 64 (6 : BitVec 32)),
      Arg.var (BitVec.ofNat 64 day), ()) _) m9
  rw [show BitVec.signExtend 64 (6 : BitVec 32) = 6#64 by decide]
  refine wpRoInd_call_put2 hPut (by omega : day < 100) (by fperm hm9) fun m10 hm10 => ?_
  change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "asym_put_2digits"
    (Arg.var (outPtr + BitVec.signExtend 64 (8 : BitVec 32)),
      Arg.var (BitVec.ofNat 64 (remSec / 3600)), ()) _) m10
  rw [show BitVec.signExtend 64 (8 : BitVec 32) = 8#64 by decide]
  refine wpRoInd_call_put2 hPut (by omega : remSec / 3600 < 100) (by fperm hm10) fun m11 hm11 => ?_
  change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "asym_put_2digits"
    (Arg.var (outPtr + BitVec.signExtend 64 (10 : BitVec 32)),
      Arg.var (BitVec.ofNat 64 ((remSec % 3600) / 60)), ()) _) m11
  rw [show BitVec.signExtend 64 (10 : BitVec 32) = 10#64 by decide]
  refine wpRoInd_call_put2 hPut (by omega : (remSec % 3600) / 60 < 100) (by fperm hm11)
    fun m12 hm12 => ?_
  refine ⟨BitVec.ofNat 64 ((remSec % 3600) % 60),
    by dsimp only [Arg.val, lift2, i64]; rw [hOff0]; exact load_cell64_ro (by fperm hm12), ?_⟩
  change wpRoInd ro Γ Ψ _ _ (.call (as := [i64, i64]) (bs := []) "asym_put_2digits"
    (Arg.var (outPtr + BitVec.signExtend 64 (12 : BitVec 32)),
      Arg.var (BitVec.ofNat 64 ((remSec % 3600) % 60)), ()) _) m12
  rw [show BitVec.signExtend 64 (12 : BitVec 32) = 12#64 by decide]
  have hMod60 : (remSec % 3600) % 60 = remSec % 60 := by omega
  rw [hMod60]
  refine wpRoInd_call_put2 hPut (by omega : remSec % 60 < 100) (by fperm hm12) fun m13 hm13 => ?_
  have hmJoin : (Eq ((enc2Ascii (year / 100) ++ enc2Ascii (year % 100) ++ enc2Ascii mon ++
      enc2Ascii day ++ enc2Ascii (remSec / 3600) ++ enc2Ascii ((remSec % 3600) / 60) ++
      enc2Ascii (remSec % 60)).At outPtr) ⋆
      region pRemSec 8 ⋆ region pYlo 8 ⋆ region pRemM 8 ⋆ region pSec 8 ⋆ R) m13 := by
    rw [← eq_At_14_join2]
    have h1 := sep_mono (fun _ => cell64_to_region) (by fperm hm13 : (cell64 pRemSec _ ⋆ _) m13)
    have h2 := sep_mono (fun _ => cell64_to_region) (by fperm h1 : (cell64 pYlo _ ⋆ _) m13)
    have h3 := sep_mono (fun _ => cell64_to_region) (by fperm h2 : (cell64 pRemM _ ⋆ _) m13)
    have h4 := sep_mono (fun _ => cell64_to_region) (by fperm h3 : (cell64 pSec _ ⋆ _) m13)
    fperm h4
  exact hdSec (1#32, ()) m13
    (region pRemSec 8 ⋆ region pYlo 8 ⋆ region pRemM 8 ⋆
      Eq ((enc2Ascii (year / 100) ++ enc2Ascii (year % 100) ++ enc2Ascii mon ++
        enc2Ascii day ++ enc2Ascii (remSec / 3600) ++ enc2Ascii ((remSec % 3600) / 60) ++
        enc2Ascii (remSec % 60)).At outPtr) ⋆ R)
    (by fperm hmJoin) fun _ h1 =>
      hdRemM (1#32, ()) _
        (region pRemSec 8 ⋆ region pYlo 8 ⋆
          Eq ((enc2Ascii (year / 100) ++ enc2Ascii (year % 100) ++ enc2Ascii mon ++
            enc2Ascii day ++ enc2Ascii (remSec / 3600) ++ enc2Ascii ((remSec % 3600) / 60) ++
            enc2Ascii (remSec % 60)).At outPtr) ⋆ R)
        (by fperm h1) fun _ h2 =>
          hdYlo (1#32, ()) _
            (region pRemSec 8 ⋆
              Eq ((enc2Ascii (year / 100) ++ enc2Ascii (year % 100) ++ enc2Ascii mon ++
                enc2Ascii day ++ enc2Ascii (remSec / 3600) ++ enc2Ascii ((remSec % 3600) / 60) ++
                enc2Ascii (remSec % 60)).At outPtr) ⋆ R)
            (by fperm h2) hDone

private theorem utc_march_calendar_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q' : Post [i32]} {X' : XPost} {Jymd : Cont [i64, i64, i64]}
    {pRemSec pMdays : BitVec 64} {days remSec : Nat} {m m1 : Mem 64}
    (hDiv : Γ.Has "asym_udivrem_bits" asymUdivremBitsSpec)
    (hGe60 : 60 ≤ days) (hDaysLe : days ≤ 3652424)
    (hm1 : (cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ Eq m) m1)
    (hDisj1 : m.inter ro.mem = ∅ → m1.inter ro.mem = ∅)
    (hMdaysAddr : ro.addr "k_mar_mdays" = some pMdays)
    (hMdaysBr : BytesReadable ro m pMdays (marchMonthTable.map UInt8.ofNat))
    (hJymd : ∀ year mon day m_out,
      let dMar := days - 60
      let c400 := dMar / 146097
      let r400 := dMar % 146097
      let c100 := min 3 (r400 / 36524)
      let r100 := r400 - c100 * 36524
      let c4 := r100 / 1461
      let r4 := r100 % 1461
      let c1 := min 3 (r4 / 365)
      let doy := r4 - c1 * 365
      let baseYear := c400 * 400 + c100 * 100 + c4 * 4 + c1
      let mm := findMarchMonthAux marchMonthTable 0 doy
      (year, mon, day) = (if mm.1 < 10 then (baseYear, mm.1 + 3, mm.2 + 1)
                          else (baseYear + 1, mm.1 - 9, mm.2 + 1)) →
      (cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ Eq m) m_out →
      Jymd (BitVec.ofNat 64 year, BitVec.ofNat 64 mon, BitVec.ofNat 64 day, ()) m_out) :
    wpRoInd ro Γ Ψ Q' X'
      (.let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var (BitVec.ofNat 64 days), Arg.imm 60, ()) } fun dMarV =>
       .stackalloc (ts := [i64, i64, i64]) 8 8 (fun pR400 done =>
         .store (t := i64) (Arg.imm 0) (Arg.var pR400)
         (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pR400, Arg.var b.fst, ()) } fun c =>
          .store (t := i64) (Arg.imm 0) (Arg.var c.fst)
          (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun a =>
           .let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var pR400, Arg.var b.fst, ()) } fun c =>
           .call (as := [i64, i64, i32, i64]) (bs := [i64]) "asym_udivrem_bits"
             (Arg.var dMarV.fst, Arg.imm 146097, Arg.imm 5, Arg.var c.fst, ()) fun c400V =>
           .group (sig := [[i64]])
             (fun Js => .cons (fun c100V =>
               .group (sig := [[]])
                 (fun _ => .cons (fun _ =>
                   .stackalloc (ts := [i64, i64, i64]) 8 8 (fun pR4 done =>
                     .store (t := i64) (Arg.imm 0) (Arg.var pR4)
                     (.let_ { sig := [i32], code := OpCode.sext 32 64,
                              args := (Arg.imm 0, ()) } fun a =>
                      .let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
                      .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pR4, Arg.var b.fst, ()) } fun c =>
                      .store (t := i64) (Arg.imm 0) (Arg.var c.fst)
                      (.let_ { sig := [i32], code := OpCode.sext 32 64,
                               args := (Arg.imm 0, ()) } fun a =>
                       .let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
                       .let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var pR400, Arg.var b.fst, ()) } fun c =>
                       .load i64 (Arg.var c.fst) fun ldR100 =>
                       .let_ { sig := [i32], code := OpCode.sext 32 64,
                               args := (Arg.imm 0, ()) } fun a =>
                       .let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
                       .let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var pR4, Arg.var b.fst, ()) } fun c =>
                       .call (as := [i64, i64, i32, i64]) (bs := [i64]) "asym_udivrem_bits"
                         (Arg.var ldR100, Arg.imm 1461, Arg.imm 5, Arg.var c.fst, ()) fun c4V =>
                       .group (sig := [[i64]])
                         (fun Js => .cons (fun c1V =>
                           .group (sig := [[]])
                             (fun _ => .cons (fun _ =>
                               .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                       args := (Arg.var c400V.fst, Arg.imm 400, ()) } fun y0 =>
                               .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                       args := (Arg.var c100V.fst, Arg.imm 100, ()) } fun y1 =>
                               .let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var y0.fst, Arg.var y1.fst, ()) } fun y2 =>
                               .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                       args := (Arg.var c4V.fst, Arg.imm 4, ()) } fun y3 =>
                               .let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var y2.fst, Arg.var y3.fst, ()) } fun y4 =>
                               .let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var y4.fst, Arg.var c1V.fst, ()) } fun byV =>
                               .let_ { sig := [i32], code := OpCode.sext 32 64,
                                       args := (Arg.imm 0, ()) } fun a =>
                               .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                       args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
                               .let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var pR4, Arg.var b.fst, ()) } fun c =>
                               .load i64 (Arg.var c.fst) fun ldDoy =>
                               .group (sig := [[i64, i64]])
                                 (fun JsM => .cons (fun mdm =>
                                   .group (sig := [[]])
                                     (fun _ => .cons (fun _ =>
                                       .let_ { sig := [i64, i64], code := OpCode.add i64,
                                               args := (Arg.var mdm.snd.fst, Arg.imm 1, ()) }
                                         fun dayV =>
                                       .group (sig := [[i64, i64]])
                                         (fun _ => .cons (fun ym =>
                                           .jump done (Arg.var ym.fst, Arg.var ym.snd.fst,
                                             Arg.var dayV.fst, ())) .nil)
                                         (fun JsY =>
                                           .let_ { sig := [i64, i64],
                                                   code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                                   args := (Arg.var mdm.fst, Arg.imm 10, ()) }
                                             fun c =>
                                           .jnz (Arg.var c.fst)
                                             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var mdm.fst, Arg.imm 3, ()) }
                                               fun m1 =>
                                              .jump JsY.fst (Arg.var byV.fst, Arg.var m1.fst, ()))
                                             (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                                      args := (Arg.var mdm.fst, Arg.imm 9, ()) }
                                               fun m2 =>
                                              .let_ { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var byV.fst, Arg.imm 1, ()) }
                                                fun y2 =>
                                              .jump JsY.fst (Arg.var y2.fst, Arg.var m2.fst, ()))))
                                       .nil)
                                     (fun JsM1 =>
                                       .let_ { sig := [i64, i64],
                                               code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                               args := (Arg.var mdm.fst, Arg.imm 11, ()) } fun c =>
                                       .jnz (Arg.var c.fst)
                                         (.roAddr "k_mar_mdays" fun roM =>
                                          .let_ { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var roM, Arg.var mdm.fst, ()) }
                                            fun p =>
                                          .load i8 (Arg.var p.fst) fun ldB =>
                                          .let_ { sig := [i8], code := OpCode.zext 8 64,
                                                  args := (Arg.var ldB, ()) } fun zb =>
                                          .let_ { sig := [i64, i64],
                                                  code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                                  args := (Arg.var mdm.snd.fst,
                                                    Arg.var zb.fst, ()) } fun c =>
                                          .jnz (Arg.var c.fst)
                                            (.roAddr "k_mar_mdays" fun roM =>
                                             .let_ { sig := [i64, i64], code := OpCode.add i64,
                                                     args := (Arg.var roM, Arg.var mdm.fst, ()) }
                                               fun p =>
                                             .load i8 (Arg.var p.fst) fun ldB =>
                                             .let_ { sig := [i8], code := OpCode.zext 8 64,
                                                     args := (Arg.var ldB, ()) } fun zb =>
                                             .let_ { sig := [i64, i64], code := OpCode.sub i64,
                                                     args := (Arg.var mdm.snd.fst,
                                                       Arg.var zb.fst, ()) } fun ndm =>
                                             .let_ { sig := [i64, i64], code := OpCode.add i64,
                                                     args := (Arg.var mdm.fst, Arg.imm 1, ()) }
                                               fun nm =>
                                             .jump JsM.fst (Arg.var nm.fst, Arg.var ndm.fst, ()))
                                            (.jump JsM1.fst ()))
                                         (.jump JsM1.fst ()))) .nil)
                                 (fun JsM => .jump JsM.fst (Arg.imm 0, Arg.var ldDoy, ()))) .nil)
                             (fun Js1 =>
                               .let_ { sig := [i64, i64],
                                       code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                       args := (Arg.var c1V.fst, Arg.imm 3, ()) } fun p =>
                               .jnz (Arg.var p.fst)
                                 (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                          args := (Arg.imm 0, ()) } fun a0 =>
                                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var a0.fst, Arg.imm 8, ()) } fun b0 =>
                                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var pR4, Arg.var b0.fst, ()) } fun c0 =>
                                  .load i64 (Arg.var c0.fst) fun ld =>
                                  .let_ { sig := [i64, i64],
                                          code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                          args := (Arg.var ld, Arg.imm 365, ()) } fun p =>
                                  .jnz (Arg.var p.fst)
                                    (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                             args := (Arg.imm 0, ()) } fun a1 =>
                                     .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                             args := (Arg.var a1.fst, Arg.imm 8, ()) } fun b1 =>
                                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var pR4, Arg.var b1.fst, ()) } fun dst =>
                                     .let_ { sig := [i32], code := OpCode.sext 32 64,
                                             args := (Arg.imm 0, ()) } fun a2 =>
                                     .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                             args := (Arg.var a2.fst, Arg.imm 8, ()) } fun b2 =>
                                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var pR4, Arg.var b2.fst, ()) } fun src =>
                                     .load i64 (Arg.var src.fst) fun ld =>
                                     .let_ { sig := [i64, i64], code := OpCode.sub i64,
                                             args := (Arg.var ld, Arg.imm 365, ()) } fun nv =>
                                     .store (t := i64) (Arg.var nv.fst) (Arg.var dst.fst)
                                       (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var c1V.fst, Arg.imm 1, ()) } fun nc =>
                                        .jump Js.fst (Arg.var nc.fst, ())))
                                    (.jump Js1.fst ()))
                                 (.jump Js1.fst ()))) .nil)
                         (fun Js => .jump Js.fst (Arg.imm 0, ())))))
                     fun r => .jump done (Arg.var r.fst, Arg.var r.snd.fst,
                       Arg.var r.snd.snd.fst, ())) .nil)
                 (fun Js1 =>
                   .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                           args := (Arg.var c100V.fst, Arg.imm 3, ()) } fun p =>
                   .jnz (Arg.var p.fst)
                     (.let_ { sig := [i32], code := OpCode.sext 32 64,
                              args := (Arg.imm 0, ()) } fun a0 =>
                      .let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var a0.fst, Arg.imm 8, ()) } fun b0 =>
                      .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pR400, Arg.var b0.fst, ()) } fun c0 =>
                      .load i64 (Arg.var c0.fst) fun ld =>
                      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                              args := (Arg.var ld, Arg.imm 36524, ()) } fun p =>
                      .jnz (Arg.var p.fst)
                        (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                 args := (Arg.imm 0, ()) } fun a1 =>
                         .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var a1.fst, Arg.imm 8, ()) } fun b1 =>
                         .let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var pR400, Arg.var b1.fst, ()) } fun dst =>
                         .let_ { sig := [i32], code := OpCode.sext 32 64,
                                 args := (Arg.imm 0, ()) } fun a2 =>
                         .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var a2.fst, Arg.imm 8, ()) } fun b2 =>
                         .let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var pR400, Arg.var b2.fst, ()) } fun src =>
                         .load i64 (Arg.var src.fst) fun ld =>
                         .let_ { sig := [i64, i64], code := OpCode.sub i64,
                                 args := (Arg.var ld, Arg.imm 36524, ()) } fun nv =>
                         .store (t := i64) (Arg.var nv.fst) (Arg.var dst.fst)
                           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var c100V.fst, Arg.imm 1, ()) } fun nc =>
                            .jump Js.fst (Arg.var nc.fst, ())))
                        (.jump Js1.fst ()))
                     (.jump Js1.fst ()))) .nil)
             (fun Js => .jump Js.fst (Arg.imm 0, ())))))
         fun r => .jump Jymd (Arg.var r.fst, Arg.var r.snd.fst, Arg.var r.snd.snd.fst, ())) m1 := by
  let dMar := days - 60
  have hdMarEq : BitVec.ofNat 64 days - (60 : BitVec 64) = BitVec.ofNat 64 dMar := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : days < 2 ^ 64)]
      change 60 ≤ days; exact hGe60),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : days < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : dMar < 2 ^ 64)]
    rfl
  refine wpRoInd_sub64 ?_
  dsimp only [Arg.val]
  rw [hdMarEq]
  refine wpRoInd_sa_u64_zero1 hm1 fun pR400 m2 hm2 hDisj2 dR400 hdR400 => ?_
  refine wpRoInd_call_udivrem_idx0 (x := dMar) (d := 146097) (bits := 5) hDiv (by decide)
    (by decide) (by decide) (by omega) hm2 fun m3 hm3 hdom3 => ?_
  let c400 := dMar / 146097
  let r400 := dMar % 146097
  refine wpRoInd_div_cap3_loop (r0 := r400) (step := 36524) (by decide) (by decide) (by omega) hm3
    fun m4 hm4 hdom4 => ?_
  let c100 := min 3 (r400 / 36524)
  let r100 := r400 - c100 * 36524
  have hr100Le : r100 ≤ 36524 := by dsimp only [r100, c100, r400]; omega
  refine wpRoInd_sa_u64_zero1 hm4 fun pR4 m5 hm5 hDisj5 dR4 hdR4 => ?_
  have hOff0 : ∀ q : BitVec 64, q + BitVec.signExtend 64 (0 : BitVec 32) * 8 = q := fun q => by
    rw [bv_m0_8, BitVec.add_zero]
  refine ⟨BitVec.ofNat 64 r100,
    by dsimp only [Arg.val, lift2, i64]; rw [hOff0]; exact load_cell64_ro (by fperm hm5), ?_⟩
  refine wpRoInd_call_udivrem_idx0 (x := r100) (d := 1461) (bits := 5) hDiv (by decide)
    (by decide) (by decide) (by omega) hm5 fun m6 hm6 hdom6 => ?_
  let c4 := r100 / 1461
  let r4 := r100 % 1461
  refine wpRoInd_div_cap3_loop (r0 := r4) (step := 365) (by decide) (by decide) (by omega) hm6
    fun m7 hm7 hdom7 => ?_
  let c1 := min 3 (r4 / 365)
  let doy := r4 - c1 * 365
  have hdoyLe : doy ≤ 365 := by dsimp only [doy, c1, r4]; omega
  let baseYear := c400 * 400 + c100 * 100 + c4 * 4 + c1
  have hBaseEq : BitVec.ofNat 64 c400 * (400 : BitVec 64) +
      BitVec.ofNat 64 c100 * (100 : BitVec 64) + BitVec.ofNat 64 c4 * (4 : BitVec 64) +
      BitVec.ofNat 64 c1 = BitVec.ofNat 64 baseYear := by
    apply BitVec.eq_of_toNat_eq
    have hc400 : c400 ≤ 24 := by dsimp only [c400, dMar]; omega
    have hc100 : c100 ≤ 3 := by dsimp only [c100]; omega
    have hc4 : c4 ≤ 24 := by dsimp only [c4]; omega
    have hc1 : c1 ≤ 3 := by dsimp only [c1]; omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, baseYear]
    have h400 : (400 : BitVec 64).toNat = 400 := rfl
    have h100 : (100 : BitVec 64).toNat = 100 := rfl
    have h4 : (4 : BitVec 64).toNat = 4 := rfl
    rw [h400, h100, h4, Nat.mod_eq_of_lt (by omega : c400 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : c100 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : c1 < 2 ^ 64)]
    omega
  refine ⟨BitVec.ofNat 64 doy,
    by dsimp only [Arg.val, lift2, i64]; rw [hOff0]; exact load_cell64_ro (by fperm hm7), ?_⟩
  have hDisj7 : m.inter ro.mem = ∅ → m7.inter ro.mem = ∅ := fun hd =>
    mem_inter_ro_of_same_dom hdom7 (mem_inter_ro_of_same_dom hdom6
      (hDisj5 (mem_inter_ro_of_same_dom hdom4 (mem_inter_ro_of_same_dom hdom3
        (hDisj2 (hDisj1 hd))))))
  have hMdaysBr7 : BytesReadable ro m7 pMdays (marchMonthTable.map UInt8.ofNat) :=
    webPkiFrameBytesReadable_to_bytesReadable (by fperm hm7) (fbr_of_br_eq hMdaysBr hDisj7)
  refine wpRoInd_loop_pure (α := Nat × Nat)
    (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2, ()))
    (μ := fun s => 11 - s.1)
    (Inv := fun s => s.1 ≤ 11 ∧ s.2 ≤ 365 ∧
      findMarchMonthAux (marchMonthTable.drop s.1) s.1 s.2 =
        findMarchMonthAux marchMonthTable 0 doy)
    (fun J hJ => hJ (0, doy) ⟨by omega, hdoyLe, rfl⟩)
    fun J ⟨mN, dmN⟩ ⟨hmLe, hdmLe, hInv⟩ ih => ?_
  refine wpRoInd_join_group
    (P := fun () m_out => m_out = m7 ∧ findMarchMonthAux marchMonthTable 0 doy = (mN, dmN))
    ?_ fun J1 hJ1 => ?_
  · rintro _ ⟨⟩ m_out ⟨hmEq, hFind⟩; subst m_out
    have hDayEq : BitVec.ofNat 64 dmN + (1 : BitVec 64) = BitVec.ofNat 64 (dmN + 1) := by
      rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq dmN (by omega)]
    dsimp only [Blocks.get]
    refine wpRoInd_add64 ?_
    dsimp only [Arg.val]; rw [hDayEq]
    refine wpRoInd_join_group
      (P := fun ym m_out => m_out = m7 ∧
        ym = (if mN < 10 then (BitVec.ofNat 64 baseYear, BitVec.ofNat 64 (mN + 3), ())
              else (BitVec.ofNat 64 (baseYear + 1), BitVec.ofNat 64 (mN - 9), ())))
      (fun _ ym m_out ⟨hmEq, hym⟩ => by
        subst m_out; subst hym
        have hm7Unw : ((cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ Eq m) ⋆
            region pR400 8 ⋆ region pR4 8) m7 := by
          have h1 := sep_mono (fun _ => cell64_to_region) (by fperm hm7 : (cell64 pR400 _ ⋆ _) m7)
          have h2 := sep_mono (fun _ => cell64_to_region) (by fperm h1 : (cell64 pR4 _ ⋆ _) m7)
          fperm h2
        by_cases hm10 : mN < 10
        · simp only [hm10, ↓reduceIte]
          exact hdR4 _ m7 ((cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ Eq m) ⋆ region pR400 8)
            (by fperm hm7Unw) fun _ h1 =>
              hdR400 _ _ (cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ Eq m) h1 fun _ h2 =>
                hJymd baseYear (mN + 3) (dmN + 1) _
                  (by rw [hFind]; simp only [hm10, ↓reduceIte]; rfl) h2
        · simp only [hm10, ↓reduceIte]
          exact hdR4 _ m7 ((cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ Eq m) ⋆ region pR400 8)
            (by fperm hm7Unw) fun _ h1 =>
              hdR400 _ _ (cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ Eq m) h1 fun _ h2 =>
                hJymd (baseYear + 1) (mN - 9) (dmN + 1) _
                  (by rw [hFind]; simp only [hm10, ↓reduceIte]; rfl) h2)
      fun JY hJY => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
      CmpOp.evalBits, i64]
    rw [hBaseEq]
    have hUlt10 : (BitVec.ofNat 64 mN).ult (10 : BitVec 64) = decide (mN < 10) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mN < 2 ^ 64),
        show (10 : BitVec 64).toNat = 10 from rfl]
    by_cases hm10 : mN < 10
    · refine ⟨fun _ => ?_, fun hf => absurd (by rw [hUlt10, decide_eq_true hm10] at hf; exact hf)
        (by decide)⟩
      have hm3 : BitVec.ofNat 64 mN + (3 : BitVec 64) = BitVec.ofNat 64 (mN + 3) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : mN < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : mN + 3 < 2 ^ 64)]
      rw [hm3]; exact hJY _ m7 ⟨rfl, by simp [hm10]⟩
    · refine ⟨fun ht => absurd (by rw [hUlt10, decide_eq_false hm10] at ht; exact ht) (by decide),
        fun _ => ?_⟩
      have hm9 : BitVec.ofNat 64 mN - (9 : BitVec 64) = BitVec.ofNat 64 (mN - 9) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mN < 2 ^ 64)]
          change 9 ≤ mN; omega)]
        simp [Nat.mod_eq_of_lt (by omega : mN < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : mN - 9 < 2 ^ 64)]
      have hBaseLt : baseYear + 1 < 2 ^ 64 := by
        have hc400 : c400 ≤ 24 := by dsimp only [c400, dMar]; omega
        have hc100 : c100 ≤ 3 := by dsimp only [c100]; omega
        have hc4 : c4 ≤ 24 := by dsimp only [c4]; omega
        have hc1 : c1 ≤ 3 := by dsimp only [c1]; omega
        dsimp only [baseYear]; omega
      rw [hm9, show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq baseYear hBaseLt]
      exact hJY _ m7 ⟨rfl, by simp [hm10]⟩
  · dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i64]
    have hUlt11 : (BitVec.ofNat 64 mN).ult (11 : BitVec 64) = decide (mN < 11) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mN < 2 ^ 64),
        show (11 : BitVec 64).toNat = 11 from rfl]
    by_cases hm11 : mN < 11
    · refine ⟨fun _ => ?_, fun hf => absurd (by rw [hUlt11, decide_eq_true hm11] at hf; exact hf)
        (by decide)⟩
      refine ⟨pMdays, hMdaysAddr, ?_⟩
      have hHi : mN < (marchMonthTable.map UInt8.ofNat).length := by
        simp [marchMonthTable]; omega
      have hHi0 : mN < marchMonthTable.length := by simp [marchMonthTable]; omega
      let dCur := marchMonthTable[mN]'hHi0
      have hdCur256 : dCur < 256 := marchMonthTable_lt_256 mN hHi0
      have hLdB := load_byte_of_bytesReadable hMdaysBr7 hHi (by decide)
      have hElem : (marchMonthTable.map UInt8.ofNat)[mN]'hHi = UInt8.ofNat dCur := by simp [dCur]
      rw [hElem] at hLdB
      refine ⟨(UInt8.ofNat dCur).toBitVec, hLdB, ?_⟩
      have hz64 : BitVec.setWidth 64 (UInt8.ofNat dCur).toBitVec = BitVec.ofNat 64 dCur := by
        apply BitVec.eq_of_toNat_eq
        rw [bv8_zext64_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hdCur256, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      rw [hz64]
      have hUge : (BitVec.ofNat 64 dCur).ule (BitVec.ofNat 64 dmN) = decide (dCur ≤ dmN) := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dCur < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : dmN < 2 ^ 64)]
      have hDropEq : marchMonthTable.drop mN = dCur :: marchMonthTable.drop (mN + 1) :=
        List.drop_eq_getElem_cons hHi0
      have hTailNe : (marchMonthTable.drop (mN + 1)).isEmpty = false := by
        cases h : marchMonthTable.drop (mN + 1) with
        | nil =>
          have hlen := congrArg List.length h
          simp [marchMonthTable] at hlen; omega
        | cons _ _ => rfl
      rw [hDropEq, findMarchMonthAux, hTailNe] at hInv
      by_cases hge : dCur ≤ dmN
      · refine ⟨fun _ => ?_, fun hf => absurd (by rw [hUge, decide_eq_true hge] at hf; exact hf)
          (by decide)⟩
        refine ⟨pMdays, hMdaysAddr, (UInt8.ofNat dCur).toBitVec, hLdB, ?_⟩
        rw [hz64]
        have hSub : BitVec.ofNat 64 dmN - BitVec.ofNat 64 dCur = BitVec.ofNat 64 (dmN - dCur) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : dCur < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : dmN < 2 ^ 64)]; exact hge)]
          simp [Nat.mod_eq_of_lt (by omega : dCur < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : dmN < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : dmN - dCur < 2 ^ 64)]
        rw [hSub, show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq mN (by omega)]
        simp only [hge, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte] at hInv
        exact ih (mN + 1, dmN - dCur) (by dsimp only; omega) ⟨by omega, by omega, hInv⟩
      · refine ⟨fun ht => absurd (by rw [hUge, decide_eq_false hge] at ht; exact ht) (by decide),
          fun _ => ?_⟩
        simp only [hge, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hInv
        exact hJ1 () m7 ⟨rfl, hInv.symm⟩
    · refine ⟨fun ht => absurd (by rw [hUlt11, decide_eq_false hm11] at ht; exact ht) (by decide),
        fun _ => ?_⟩
      have hm11Eq : mN = 11 := by omega
      subst hm11Eq
      have hDrop11 : marchMonthTable.drop 11 = [29] := rfl
      rw [hDrop11] at hInv
      simp only [findMarchMonthAux, List.isEmpty_nil, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte] at hInv
      exact hJ1 () m7 ⟨rfl, hInv.symm⟩

/-- Canonical FrameCalc V2.9 WP proof for `bssl_utc_time14_from_posix`. -/
public theorem bssl_utc_time14_from_posix_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDiv : Γ.Has "asym_udivrem_bits" asymUdivremBitsSpec)
    (hPut : Γ.Has "asym_put_2digits" asymPut2DigitsSpec) :
    ∀ a m Q X, bsslUtcTime14FromPosixSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_utc_time14_from_posix_body a m Q X := by
  rintro ⟨epochBv, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_utc_time14_from_posix_body
  dsimp only [bsslUtcTime14FromPosixSpec] at hspec
  by_cases ho0 : outPtr = 0#64
  · subst ho0; rw [ite_eq_left rfl] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  rw [ite_eq_right ho0] at hspec
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  have hMinVal : (-(62167219200 : BitVec 64)).toInt = -62167219200 := by decide
  have hMaxVal : (253402300799 : BitVec 64).toInt = 253402300799 := by decide
  have hSltMin : epochBv.slt (-(62167219200 : BitVec 64)) =
      decide (epochBv.toInt < -62167219200) := by
    rw [BitVec.slt, hMinVal]
  have hSgtMax : (253402300799 : BitVec 64).slt epochBv =
      decide (253402300799 < epochBv.toInt) := by
    rw [BitVec.slt, hMaxVal]
  by_cases hLo : epochBv.toInt < -62167219200
  · have hNone : utcTime14FromPosix epochBv.toInt = none := by
      unfold utcTime14FromPosix; simp [hLo]
    rw [hNone] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd (by
      change epochBv.slt (-(62167219200 : BitVec 64)) = false at hf
      rw [hSltMin, decide_eq_true hLo] at hf; exact hf) (by decide)⟩
  refine ⟨fun ht => absurd (by
    change epochBv.slt (-(62167219200 : BitVec 64)) = true at ht
    rw [hSltMin, decide_eq_false hLo] at ht; exact ht) (by decide), fun _ => ?_⟩
  by_cases hHi : 253402300799 < epochBv.toInt
  · have hNone : utcTime14FromPosix epochBv.toInt = none := by
      unfold utcTime14FromPosix; simp [show epochBv.toInt > 253402300799 from hHi]
    rw [hNone] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd (by
      change (253402300799 : BitVec 64).slt epochBv = false at hf
      rw [hSgtMax, decide_eq_true hHi] at hf; exact hf) (by decide)⟩
  refine ⟨fun ht => absurd (by
    change (253402300799 : BitVec 64).slt epochBv = true at ht
    rw [hSgtMax, decide_eq_false hHi] at ht; exact ht) (by decide), fun _ => ?_⟩
  have hNotOob : (epochBv.toInt < -62167219200 || epochBv.toInt > 253402300799) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  let shifted : Nat := (epochBv.toInt + 62167219200).toNat
  have hShLe : shifted ≤ 315569519999 := by dsimp only [shifted]; omega
  let days := shifted / 86400
  let remSec := shifted % 86400
  let ymd : Nat × Nat × Nat :=
    if days < 60 then
      if days < 31 then (0, 1, days + 1) else (0, 2, days - 30)
    else
      let dMar := days - 60
      let c400 := dMar / 146097
      let r400 := dMar % 146097
      let c100 := min 3 (r400 / 36524)
      let r100 := r400 - c100 * 36524
      let c4 := r100 / 1461
      let r4 := r100 % 1461
      let c1 := min 3 (r4 / 365)
      let doy := r4 - c1 * 365
      let baseYear := c400 * 400 + c100 * 100 + c4 * 4 + c1
      let (m, dm) := findMarchMonthAux marchMonthTable 0 doy
      if m < 10 then (baseYear, m + 3, dm + 1) else (baseYear + 1, m - 9, dm + 1)
  let t14 := enc2Ascii (ymd.1 / 100) ++ enc2Ascii (ymd.1 % 100) ++ enc2Ascii ymd.2.1 ++
    enc2Ascii ymd.2.2 ++ enc2Ascii (remSec / 3600) ++ enc2Ascii ((remSec % 3600) / 60) ++
    enc2Ascii (remSec % 60)
  have hSome : utcTime14FromPosix epochBv.toInt = some t14 := by
    unfold utcTime14FromPosix; simp only [hNotOob, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hSome] at hspec
  obtain ⟨_, R, hm0, ⟨pMdays, hMdaysAddr, hMdaysBr⟩, hQ⟩ := hspec
  have hShEq : epochBv + (62167219200 : BitVec 64) = BitVec.ofNat 64 shifted := by
    have h1 : epochBv = BitVec.ofInt 64 epochBv.toInt := BitVec.ofInt_toInt.symm
    have h2 : (62167219200 : BitVec 64) = BitVec.ofInt 64 62167219200 := by decide
    rw [h1, h2, ← BitVec.ofInt_add]
    have hnn : (shifted : Int) = epochBv.toInt + 62167219200 := by dsimp only [shifted]; omega
    rw [← hnn]; exact BitVec.ofInt_natCast 64 shifted
  have hDaysLe : days ≤ 3652424 := by dsimp only [days]; omega
  have hRemLt : remSec < 86400 := Nat.mod_lt _ (by decide)
  have hYmdBounds : ymd.1 ≤ 9999 ∧ ymd.2.1 ≤ 12 ∧ ymd.2.2 ≤ 31 := by
    dsimp only [ymd]
    by_cases h60 : days < 60
    · simp only [h60, ↓reduceIte]; by_cases h31 : days < 31 <;> simp [h31] <;> omega
    · simp only [h60, ↓reduceIte]
      have hdMarLe : days - 60 ≤ 3652364 := by omega
      let dMar := days - 60
      let c400 := dMar / 146097
      let r400 := dMar % 146097
      let c100 := min 3 (r400 / 36524)
      let r100 := r400 - c100 * 36524
      let c4 := r100 / 1461
      let r4 := r100 % 1461
      let c1 := min 3 (r4 / 365)
      let doy := r4 - c1 * 365
      have hdoyLe : doy ≤ 365 := by dsimp only [doy, c1, r4, r100, c100, r400]; omega
      have hb := findMarchMonthAux_bounds doy hdoyLe
      have hSum : c400 * 146097 + c100 * 36524 + c4 * 1461 + c1 * 365 + doy = dMar := by
        dsimp only [doy, c1, r4, c4, r100, c100, r400, c400]; omega
      have hc400 : c400 ≤ 24 := by dsimp only [c400, dMar]; omega
      have hc100 : c100 ≤ 3 := by dsimp only [c100]; omega
      have hc4 : c4 ≤ 24 := by dsimp only [c4, r100, c100, r400]; omega
      have hc1 : c1 ≤ 3 := by dsimp only [c1]; omega
      let mm := findMarchMonthAux marchMonthTable 0 doy
      let res : Nat × Nat × Nat :=
        if mm.1 < 10 then (c400 * 400 + c100 * 100 + c4 * 4 + c1, mm.1 + 3, mm.2 + 1)
        else (c400 * 400 + c100 * 100 + c4 * 4 + c1 + 1, mm.1 - 9, mm.2 + 1)
      change res.1 ≤ 9999 ∧ res.2.1 ≤ 12 ∧ res.2.2 ≤ 31
      dsimp only [res]
      by_cases hm10 : mm.1 < 10 <;> simp only [hm10, ↓reduceIte] <;>
        dsimp only [mm] at hb hm10 ⊢ <;> omega
  refine wpRoInd_add64 ?_
  dsimp only [Arg.val]
  rw [hShEq]
  refine wpRoInd_sa_u64_zero1 (H := Eq m) rfl fun pRemSec m1 hm1 hDisj1 dRemSec hdRemSec => ?_
  refine wpRoInd_call_udivrem_idx0 (x := shifted) (d := 86400) (bits := 22) hDiv (by decide)
    (by decide) (by decide) (by omega) hm1 fun m2 hm2 hdom2 => ?_
  have hDisj2 : m.inter ro.mem = ∅ → m2.inter ro.mem = ∅ :=
    fun hd => mem_inter_ro_of_same_dom hdom2 (hDisj1 hd)
  refine wpRoInd_join_group
    (P := fun r mj =>
      r = (BitVec.ofNat 64 ymd.1, BitVec.ofNat 64 ymd.2.1, BitVec.ofNat 64 ymd.2.2, ()) ∧
      (cell64 pRemSec (BitVec.ofNat 64 remSec) ⋆ Eq m) mj)
    ?_ ?_
  · rintro _ ⟨yBv, mBv, dBv, ⟨⟩⟩ mj ⟨hr, hmj⟩
    injection hr with hyEq hr1; injection hr1 with hmEq hr2; injection hr2 with hdEq
    subst hyEq; subst hmEq; subst hdEq
    exact utc_format_stage hDiv hPut hYmdBounds.1 hYmdBounds.2.1 hYmdBounds.2.2 hRemLt hm0 hmj
      fun m_out hmOut => hdRemSec (1#32, ()) m_out (Eq (t14.At outPtr) ⋆ R) (by fperm hmOut) hQ
  · intro Jymd hJymd
    have hUlt60 : (BitVec.ofNat 64 days).ult 60#64 = decide (days < 60) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : days < 2 ^ 64),
        show (60#64 : BitVec 64).toNat = 60 from rfl]
    by_cases h60 : days < 60
    · refine ⟨fun _ => ?_, fun hf => absurd (by
        change (BitVec.ofNat 64 days).ult 60#64 = false at hf
        rw [hUlt60, decide_eq_true h60] at hf; exact hf) (by decide)⟩
      refine wpRoInd_join_group
        (P := fun md mj => mj = m2 ∧
          md = (if days < 31 then (1#64, BitVec.ofNat 64 (days + 1), ())
                else (2#64, BitVec.ofNat 64 (days - 30), ())))
        (fun _ ⟨monBv, dayBv, ⟨⟩⟩ mj ⟨hmj, hmd⟩ => by
          subst hmj
          by_cases h31 : days < 31
          · simp only [h31, ↓reduceIte] at hmd
            injection hmd with h1 h2; injection h2 with h3; subst h1; subst h3
            exact hJymd (0#64, 1#64, BitVec.ofNat 64 (days + 1), ()) mj
              ⟨by simp [ymd, h60, h31], hm2⟩
          · simp only [h31, ↓reduceIte] at hmd
            injection hmd with h1 h2; injection h2 with h3; subst h1; subst h3
            exact hJymd (0#64, 2#64, BitVec.ofNat 64 (days - 30), ()) mj
              ⟨by simp [ymd, h60, h31], hm2⟩)
        fun J1 hJ1 => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      have hUlt31 : (BitVec.ofNat 64 days).ult 31#64 = decide (days < 31) := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : days < 2 ^ 64),
          show (31#64 : BitVec 64).toNat = 31 from rfl]
      by_cases h31 : days < 31
      · refine ⟨fun _ => ?_, fun hf => absurd (by
          change (BitVec.ofNat 64 days).ult 31#64 = false at hf
          rw [hUlt31, decide_eq_true h31] at hf; exact hf) (by decide)⟩
        rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq days (by omega)]
        exact hJ1 _ m2 ⟨rfl, by simp [h31]⟩
      · refine ⟨fun ht => absurd (by
          change (BitVec.ofNat 64 days).ult 31#64 = true at ht
          rw [hUlt31, decide_eq_false h31] at ht; exact ht) (by decide), fun _ => ?_⟩
        have hSub30 : BitVec.ofNat 64 days - (30 : BitVec 64) = BitVec.ofNat 64 (days - 30) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : days < 2 ^ 64)]
            change 30 ≤ days; omega)]
          simp [Nat.mod_eq_of_lt (by omega : days < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : days - 30 < 2 ^ 64)]
        rw [hSub30]; exact hJ1 _ m2 ⟨rfl, by simp [h31]⟩
    · refine ⟨fun ht => absurd (by
        change (BitVec.ofNat 64 days).ult 60#64 = true at ht
        rw [hUlt60, decide_eq_false h60] at ht; exact ht) (by decide), fun _ => ?_⟩
      refine utc_march_calendar_stage hDiv (by omega) hDaysLe hm2 hDisj2 hMdaysAddr hMdaysBr
        fun year mon day m_out hEq hmOut =>
          hJymd (BitVec.ofNat 64 year, BitVec.ofNat 64 mon, BitVec.ofNat 64 day, ()) m_out
            ⟨by
              have hymdEq : ymd = (year, mon, day) := by
                dsimp only [ymd]; simp only [h60, ↓reduceIte]; exact hEq.symm
              rw [hymdEq], hmOut⟩

#assert_std3 bssl_utc_time14_from_posix_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
