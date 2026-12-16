/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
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
# Compositional `wpRoInd` Helpers for X.509 Parsers (`Proofs.Crypto.X509.X509.DerHelpers`)

Provides domain-preserving `wpRoInd` wrappers for `bssl_der_get_tlv`, `bssl_cbs_init`,
`asym_is_valid_bitstring`, `asym_is_valid_der_integer`, `asym_oid_eq3`, `asym_is_ed25519_alg_seq`,
`asym_parse_der_uint64_sat`, `asym_check_der_name`, `asym_check_der_time`, `asym_time14_le`,
`asym_check_v3_extensions`, and `bssl_memcpy_u8` (`<= std3`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Domain-Preservation Lemmas for Fixed-Size Footprints -/

public theorem cbs_At_is_region (cbs : CBS) (p : BitVec 64) {m : Mem 64} (h : Eq (cbs.At p) m) :
    region p 16 m :=
  ⟨cbs.toBytes, by simp [CBS.toBytes, Int.toBytes_length], h.symm⟩

public theorem cbs_At_same_dom {c1 c2 : CBS} {p : BitVec 64} {m1 m2 : Mem 64}
    (h1 : Eq (c1.At p) m1) (h2 : Eq (c2.At p) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom (cbs_At_is_region c1 p h1) (cbs_At_is_region c2 p h2)

public theorem cbs_region_same_dom {c : CBS} {p : BitVec 64} {m1 m2 : Mem 64}
    (h1 : region p 16 m1) (h2 : Eq (c.At p) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom h1 (cbs_At_is_region c p h2)

public theorem cell64_region_same_dom {v : BitVec 64} {p : BitVec 64} {m1 m2 : Mem 64}
    (h1 : region p 8 m1) (h2 : cell64 p v m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom h1 ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, h2.symm⟩

public theorem bytes_region_same_dom {bs : List UInt8} {n : Nat} {p : BitVec 64} {m1 m2 : Mem 64}
    (hl : bs.length = n) (h1 : region p n m1) (h2 : Eq (bs.At p) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom h1 ⟨bs, hl, h2.symm⟩

public theorem sep_eq_same_dom {A1 A2 : Mem 64 → Prop} {mR m1 m2 : Mem 64}
    (hA : ∀ ma1 ma2, A1 ma1 → A2 ma2 → ∀ k, k ∈ ma1 ↔ k ∈ ma2)
    (h1 : (A1 ⋆ Eq mR) m1) (h2 : (A2 ⋆ Eq mR) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  sep_same_dom hA (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl) h1 h2

public theorem same_dom_sep_2 {A1 A2 B1 B2 : Mem 64 → Prop}
    (hA : ∀ a1 a2, A1 a1 → A2 a2 → ∀ k, k ∈ a1 ↔ k ∈ a2)
    (hB : ∀ b1 b2, B1 b1 → B2 b2 → ∀ k, k ∈ b1 ↔ k ∈ b2) :
    ∀ m1 m2, (A1 ⋆ B1) m1 → (A2 ⋆ B2) m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  intro m1 m2 hm1 hm2
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hm1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hm2
  intro k; rw [← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, hA a1 a2 ha1 ha2 k, hB b1 b2 hb1 hb2 k]

public theorem wpRoInd_loop_group {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) n xs ml,
      (∀ n' ys ml', n' < n → Inv n' ys ml' → J ys ml') →
      Inv n xs ml → wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml)
    (hentry : ∀ J : Cont ts, (∀ n xs ml, Inv n xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  refine hentry J (fun n => ?_)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs ml hi; exact hc1 xs ml (hbody J n xs ml (fun n' ys ml' h => ih n' h ys ml') hi)

/-! ## 2. Stack Allocation Wrappers (`wpRoInd_sa_cbs_zero`, `wpRoInd_sa_cbs_copy`) -/

public theorem wpRoInd_sa_cbs_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (region p 16 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (x509NullReserved ro m → x509NullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 16) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 16) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 16 8 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
          fun q => .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) (body p done))) k) m :=
  wpRoInd_sa_cbs_init (dArg := Arg.imm 0#64) (lArg := Arg.imm 0#64) hm
    fun p m1 hm1 hDisj _ hNull done hdone =>
      hbody p m1 (cbs_At_to_region hm1) hDisj hNull done hdone

public theorem wpRoInd_sa_cbs_copy {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {R : Mem 64 → Prop} {m : Mem 64}
    {srcPtr : BitVec 64} {cbs : CBS}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : (Eq (cbs.At srcPtr) ⋆ R) m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (Eq (cbs.At p) ⋆ Eq m) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (x509NullReserved ro m → x509NullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 16) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 16) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 16 8 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
          fun q => .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst)
            (.load i64 (Arg.var srcPtr) fun ldD =>
             .store (t := i64) (Arg.var ldD) (Arg.var p)
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var srcPtr, Arg.imm 8#64, ()) } fun s1 =>
                .load i64 (Arg.var s1.fst) fun ldL =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p, Arg.imm 8#64, ()) } fun s2 =>
                .store (t := i64) (Arg.var ldL) (Arg.var s2.fst) (body p done))))) k) m := by
  refine wpRoInd_sa_cbs_init (dArg := Arg.imm 0#64) (lArg := Arg.imm 0#64) (H := Eq m) rfl
    fun p m1 hm1 hDisj1 _ hNull1 done hdone => ?_
  have hm1S := sep_subst_eq_l (by fperm hm1 : (Eq m ⋆ _) m1) hm
  have hLdD : loadVal (roLoadMem ro.mem m1) i64 srcPtr = some cbs.data :=
    load_cbs_data_ro (p := srcPtr) (by fperm hm1S)
  refine ⟨cbs.data, hLdD, ?_⟩
  rw [cbs_At_eq_sep (p := p)] at hm1
  obtain ⟨hs1, hm2⟩ := store_cell64 cbs.data
    (by fperm hm1 : (cell64 p 0#64 ⋆ (cell64 (p + 8#64) 0#64 ⋆ Eq m)) m1)
  refine ⟨hs1, ?_⟩
  have hm2S := sep_subst_eq_l (by fperm hm2 : (Eq m ⋆ _) _) hm
  have hLdL : loadVal (roLoadMem ro.mem _) i64 (srcPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro (p := srcPtr) (by fperm hm2S)
  refine ⟨cbs.len, hLdL, ?_⟩
  obtain ⟨hs2, hm3⟩ := store_cell64 cbs.len
    (by fperm hm2 : (cell64 (p + 8#64) 0#64 ⋆ (cell64 p cbs.data ⋆ Eq m)) _)
  refine ⟨hs2, ?_⟩
  have hm3c : (Eq (cbs.At p) ⋆ Eq m)
      (storeMem (storeMem m1 i64 p cbs.data) i64 (p + 8#64) cbs.len) := by
    rw [cbs_At_eq_sep (p := p)]; fperm hm3
  exact hbody p _ hm3c
    (fun hd => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (hDisj1 hd) hs1) hs2)
    (fun hn => let ⟨hn1, hp⟩ := hNull1 hn
      ⟨nullReserved_of_store (nullReserved_of_store hn1), hp⟩)
    done hdone

/-! ## 3. Master `bssl_der_get_tlv` Call Combinators -/

/-- Master SLRO call wrapper for `bssl_der_get_tlv(cbsPtr, tagArg, outPtr)`.
Automatically preserves `x509NullReserved`, `m.inter ro.mem = ∅`, and `X509FrameBytesReadable`,
and derives slice facts on the `some (val, rem)` branch. -/
public theorem wpRoInd_call_der_get_tlv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {cbsPtr outPtr : BitVec 64} {tagArg : Arg Val i8}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hcNe : cbsPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64) (hdNe : cbs.data ≠ 0#64)
    (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) m)
    (hfb : X509FrameBytesReadable ro m R cbs.data bs)
    (hkNone : derGetTlv bs (UInt8.ofBitVec tagArg.val) = none →
      wpRoInd ro Γ Ψ Q X (k (0#32, ())) m)
    (hkSome : ∀ (val rem : List UInt8) (m' : Mem 64),
      derGetTlv bs (UInt8.ofBitVec tagArg.val) = some (val, rem) →
      (bs.length - (val.length + rem.length) = 2 ∨
       bs.length - (val.length + rem.length) = 3 ∨
       bs.length - (val.length + rem.length) = 4) →
      bs.length - (val.length + rem.length) + val.length + rem.length = bs.length →
      val = (bs.drop (bs.length - (val.length + rem.length))).take val.length →
      rem = bs.drop (bs.length - (val.length + rem.length) + val.length) →
      (Eq (({ data := cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)) +
                BitVec.ofNat 64 val.length,
              len := BitVec.ofNat 64 rem.length } : CBS).At cbsPtr) ⋆
       Eq (({ data := cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)),
              len := BitVec.ofNat 64 val.length } : CBS).At outPtr) ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') →
      X509FrameBytesReadable ro m' R
        (cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)) +
          BitVec.ofNat 64 val.length) rem →
      X509FrameBytesReadable ro m' R
        (cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length))) val →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
      (Arg.var cbsPtr, tagArg, Arg.var outPtr, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm :
    (R ⋆ (Eq (cbs.At cbsPtr) ⋆ region outPtr 16)) m)
  have hmEq : (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ Eq mR) m := by fperm hmSplit
  have hbsM : BytesReadable ro m cbs.data bs :=
    bytesReadable_of_frame (by fperm hm : ((Eq (cbs.At cbsPtr) ⋆ region outPtr 16) ⋆ R) m) hfb
  have hfit : bs.length ≤ 2 ^ 64 := hbsLen ▸ Nat.le_of_lt cbs.len.isLt
  let tag := UInt8.ofBitVec tagArg.val
  let PostD : Post [i32] := fun r m' =>
    match derGetTlv bs tag with
    | none => r.1 = 0#32 ∧ m' = m
    | some (val, rem) =>
      let hdr := bs.length - (val.length + rem.length)
      let cbs' : CBS :=
        { data := cbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length
          len := BitVec.ofNat 64 rem.length }
      let out' : CBS :=
        { data := cbs.data + BitVec.ofNat 64 hdr
          len := BitVec.ofNat 64 val.length }
      r.1 = 1#32 ∧ (Eq (cbs'.At cbsPtr) ⋆ Eq (out'.At outPtr) ⋆ Eq mR) m'
  refine wpRoInd_call_has hDer PostD ?_ ?_
  · dsimp only [bsslDerGetTlvSpec, vals]
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hcNe h; exact hoNe h)]
    refine ⟨cbs, region outPtr 16 ⋆ R, by fperm hm, ?_⟩
    rw [ite_eq_right hdNe]
    refine ⟨bs, hbsLen, hbsM, ?_⟩
    cases hD : derGetTlv bs tag with
    | none => dsimp only [PostD]; rw [hD]; exact ⟨rfl, rfl⟩
    | some p =>
      rcases p with ⟨val, rem⟩
      refine ⟨Eq mR, hmEq, fun m' hm' => ?_⟩
      dsimp only [PostD]; rw [hD]; exact ⟨rfl, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost
    dsimp only [PostD] at hPost
    cases hD : derGetTlv bs tag with
    | none =>
      rw [hD] at hPost; obtain ⟨rfl, rfl⟩ := hPost
      exact hkNone hD
    | some p =>
      rcases p with ⟨val, rem⟩; rw [hD] at hPost; obtain ⟨rfl, hm'Eq⟩ := hPost
      obtain ⟨hhdr, hsum, hval, hrem⟩ := derGetTlv_some_slice hD
      let hdr := bs.length - (val.length + rem.length)
      have hdom : ∀ k, k ∈ m ↔ k ∈ m' :=
        sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
          (fun _ _ => cbs_region_same_dom)) hmEq hm'Eq
      have hm'R : (Eq (({ data := cbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length,
                           len := BitVec.ofNat 64 rem.length } : CBS).At cbsPtr) ⋆
                   Eq (({ data := cbs.data + BitVec.ofNat 64 hdr,
                           len := BitVec.ofNat 64 val.length } : CBS).At outPtr) ⋆ R) m' := by
        have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h
      have hfb' : X509FrameBytesReadable ro m' R cbs.data bs :=
        frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom)
      have hfbVal : X509FrameBytesReadable ro m' R (cbs.data + BitVec.ofNat 64 hdr) val := by
        have hs := frameBytesReadable_slice hfb' (off := hdr) (len := val.length) (by omega) hfit
        exact hval.symm ▸ hs
      have hfbRem : X509FrameBytesReadable ro m' R
          (cbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length) rem := by
        have hOff : BitVec.ofNat 64 (hdr + val.length) =
            BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length := by
          rw [BitVec.ofNat_add]
        have hs := frameBytesReadable_slice hfb' (off := hdr + val.length) (len := rem.length)
          (by omega) hfit
        rw [hOff, List.take_of_length_le (by simp [List.length_drop]; omega),
          ← BitVec.add_assoc] at hs
        exact hrem.symm ▸ hs
      exact hkSome val rem m' hD hhdr hsum hval hrem hm'R hdom hfbRem hfbVal

/-- Specialized `wpRoInd_call_der_get_tlv` with immediate `trunc 32 8` + `rc != 0` branch. -/
public theorem wpRoInd_call_der_u32_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {cbsPtr outPtr : BitVec 64} {tag32 : BitVec 32}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop}
    {t e : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hcNe : cbsPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64) (hdNe : cbs.data ≠ 0#64)
    (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) m)
    (hfb : X509FrameBytesReadable ro m R cbs.data bs)
    (hkNone : derGetTlv bs (UInt8.ofBitVec (tag32.setWidth 8)) = none → wpRoInd ro Γ Ψ Q X e m)
    (hkSome : ∀ (val rem : List UInt8) (m' : Mem 64),
      derGetTlv bs (UInt8.ofBitVec (tag32.setWidth 8)) = some (val, rem) →
      (bs.length - (val.length + rem.length) = 2 ∨
       bs.length - (val.length + rem.length) = 3 ∨
       bs.length - (val.length + rem.length) = 4) →
      bs.length - (val.length + rem.length) + val.length + rem.length = bs.length →
      val = (bs.drop (bs.length - (val.length + rem.length))).take val.length →
      rem = bs.drop (bs.length - (val.length + rem.length) + val.length) →
      (Eq (({ data := cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)) +
                BitVec.ofNat 64 val.length,
              len := BitVec.ofNat 64 rem.length } : CBS).At cbsPtr) ⋆
       Eq (({ data := cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)),
              len := BitVec.ofNat 64 val.length } : CBS).At outPtr) ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') →
      X509FrameBytesReadable ro m' R
        (cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length)) +
          BitVec.ofNat 64 val.length) rem →
      X509FrameBytesReadable ro m' R
        (cbs.data + BitVec.ofNat 64 (bs.length - (val.length + rem.length))) val →
      wpRoInd ro Γ Ψ Q X t m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm tag32, ()) } fun tg =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var cbsPtr, Arg.var tg.fst, Arg.var outPtr, ()) fun r =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun c =>
       .jnz (Arg.var c.fst) t e) m := by
  change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
    (Arg.var cbsPtr, Arg.var (tag32.setWidth 8), Arg.var outPtr, ()) fun r =>
    .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun c =>
    .jnz (Arg.var c.fst) t e) m
  refine wpRoInd_call_der_get_tlv hDer hcNe hoNe hdNe hbsLen hm hfb ?_ ?_
  · intro hN; exact wpRoInd_jnz_ne0_0 (hkNone hN)
  · intro val rem m' hS hh hs hv hr hm' hdom hfR hfV
    exact wpRoInd_jnz_ne0_1 (hkSome val rem m' hS hh hs hv hr hm' hdom hfR hfV)

/-! ## 4. Wrappers for `bssl_cbs_init`, `bssl_memcpy_u8`, & `asym_*` Callees -/

public theorem wpRoInd_call_cbs_init {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {cbsPtr dataPtr len : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hInit : Γ.Has "bssl_cbs_init" bsslCbsInitSpec)
    (hm : (region cbsPtr 16 ⋆ R) m)
    (hk : ∀ m', (Eq (({ data := dataPtr, len := len } : CBS).At cbsPtr) ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_cbs_init"
      (Arg.var cbsPtr, Arg.var dataPtr, Arg.var len, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm : (R ⋆ region cbsPtr 16) m)
  have hmEq : (region cbsPtr 16 ⋆ Eq mR) m := by fperm hmSplit
  refine wpRoInd_call_has hInit
    (fun () m' => (Eq (({ data := dataPtr, len := len } : CBS).At cbsPtr) ⋆ Eq mR) m')
    ⟨Eq mR, hmEq, fun _ h => h⟩ fun () m' hm'Eq => ?_
  have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
    sep_eq_same_dom (fun _ _ => cbs_region_same_dom) hmEq hm'Eq
  exact hk m' (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom

public theorem wpRoInd_call_memcpy_frame {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {dst src : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hl : bs.length = n) (hn : n < 2 ^ 64)
    (hm : (region dst n ⋆ R) m) (hfb : X509FrameBytesReadable ro m R src bs)
    (hk : ∀ m', (Eq (bs.At dst) ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
      (Arg.var dst, Arg.var src, Arg.imm (BitVec.ofNat 64 n), ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm : (R ⋆ region dst n) m)
  have hmEq : (region dst n ⋆ Eq mR) m := by fperm hmSplit
  have hsrc : (∀ mr, Eq mR mr → ∃ R', (Eq (bs.At src) ⋆ R') mr) ∨
      (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At src) ⋆ R_ro) ro.mem) := by
    rcases hfb with hram | hro
    · exact Or.inl fun mr hmr => hmr ▸ hram mR hR
    · exact Or.inr hro
  refine wpRoInd_call_has hCpy (fun () m' => (Eq (bs.At dst) ⋆ Eq mR) m') ?_ fun () m' hm'Eq => ?_
  · dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    exact Or.inr (Or.inr ⟨bs, Eq mR, hl, hmEq, hsrc, fun _ h => h⟩)
  · have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
      sep_eq_same_dom (fun _ _ => bytes_region_same_dom hl) hmEq hm'Eq
    exact hk m' (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom

public theorem wpRoInd_call_is_valid_bitstring {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {bsPtr : BitVec 64}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hpNe : bsPtr ≠ 0#64) (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At bsPtr) ⋆ R) m) (hbr : BytesReadable ro m cbs.data bs)
    (hk : wpRoInd ro Γ Ψ Q X (k (if derBitstringValid bs then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64]) (bs := [i32]) "asym_is_valid_bitstring"
      (Arg.var bsPtr, ()) k) m := by
  refine wpRoInd_call_has hBs
    (fun r m' => r.1 = (if derBitstringValid bs then 1#32 else 0#32) ∧ m' = m) ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk
  dsimp only [asymIsValidBitstringSpec, vals, Arg.val]
  rw [ite_eq_right hpNe]; refine ⟨cbs, R, hm, ?_⟩
  by_cases hl0 : cbs.len = 0#64
  · rw [ite_eq_left hl0]
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbsLen, hl0]; rfl)
    subst hnil; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hl0]; exact ⟨bs, hbsLen, hbr, rfl, rfl⟩

public theorem wpRoInd_call_is_valid_der_integer {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {inPtr : BitVec 64} {req : BitVec 32}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro))
    (hpNe : inPtr ≠ 0#64) (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At inPtr) ⋆ R) m) (hbr : BytesReadable ro m cbs.data bs)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (if derIntegerValid bs (decide (req ≠ 0#32)) then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i32]) (bs := [i32]) "asym_is_valid_der_integer"
      (Arg.var inPtr, Arg.imm req, ()) k) m := by
  refine wpRoInd_call_has hInt
    (fun r m' => r.1 = (if derIntegerValid bs (decide (req ≠ 0#32)) then 1#32 else 0#32) ∧ m' = m)
    ?_ fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk
  dsimp only [asymIsValidDerIntegerSpec, vals, Arg.val]
  rw [ite_eq_right hpNe]; refine ⟨cbs, R, hm, ?_⟩
  by_cases hl0 : cbs.len = 0#64
  · rw [ite_eq_left hl0]
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbsLen, hl0]; rfl)
    subst hnil; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hl0]; exact ⟨bs, hbsLen, hbr, rfl, rfl⟩

public theorem wpRoInd_call_oid_eq3 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {oidData oidLen : BitVec 64}
    {b0 b1 b2 : BitVec 8} {oidBs : List UInt8} {k : Tup Val [i32] → Expr Val Cont rs}
    (hOid : Γ.Has "asym_oid_eq3" (asymOidEq3Spec ro))
    (hlen : oidBs.length = oidLen.toNat) (hbr : BytesReadable ro m oidData oidBs)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (if oidBs = [UInt8.ofBitVec b0, UInt8.ofBitVec b1, UInt8.ofBitVec b2]
          then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i8, i8, i8]) (bs := [i32]) "asym_oid_eq3"
      (Arg.var oidData, Arg.var oidLen, Arg.var b0, Arg.var b1, Arg.var b2, ()) k) m := by
  refine wpRoInd_call_has hOid
    (fun r m' => r.1 = (if oidBs = [UInt8.ofBitVec b0, UInt8.ofBitVec b1, UInt8.ofBitVec b2]
      then 1#32 else 0#32) ∧ m' = m) ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk
  dsimp only [asymOidEq3Spec, vals, Arg.val]
  by_cases hl3 : oidLen = 3#64
  · rw [ite_eq_right (fun h => h hl3)]
    exact ⟨oidBs, by rw [hlen, hl3]; rfl, hbr, rfl, rfl⟩
  · rw [ite_eq_left hl3]
    have hne : oidBs ≠ [UInt8.ofBitVec b0, UInt8.ofBitVec b1, UInt8.ofBitVec b2] := by
      intro heq; apply hl3; apply BitVec.eq_of_toNat_eq
      rw [← hlen, heq]; rfl
    rw [ite_eq_right hne]; exact ⟨rfl, rfl⟩

public theorem wpRoInd_call_is_ed25519_alg_seq {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {algData algLen : BitVec 64}
    {algBs : List UInt8} {k : Tup Val [i32] → Expr Val Cont rs}
    (hAlg : Γ.Has "asym_is_ed25519_alg_seq" (asymIsEd25519AlgSeqSpec ro))
    (hdNe : algData ≠ 0#64) (hNull : x509NullReserved ro m)
    (hlen : algBs.length = algLen.toNat) (hbr : BytesReadable ro m algData algBs)
    (hk : wpRoInd ro Γ Ψ Q X (k (if isEd25519AlgSeq algBs then 1#32 else 0#32, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_is_ed25519_alg_seq"
      (Arg.var algData, Arg.var algLen, ()) k) m := by
  refine wpRoInd_call_has hAlg
    (fun r m' => r.1 = (if isEd25519AlgSeq algBs then 1#32 else 0#32) ∧ m' = m) ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; subst m'; exact hk
  dsimp only [asymIsEd25519AlgSeqSpec, vals, Arg.val]
  rw [ite_eq_right hdNe]; exact ⟨hNull, algBs, hlen, hbr, rfl, rfl⟩

public theorem wpRoInd_call_parse_uint64_sat {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {inPtr outPtr : BitVec 64}
    {cbs : CBS} {bs : List UInt8} {R0 R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hParse : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro))
    (hiNe : inPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64) (hbsLen : bs.length = cbs.len.toNat)
    (hmCbs : (Eq (cbs.At inPtr) ⋆ R0) m) (hmOut : (region outPtr 8 ⋆ R) m)
    (hbr : BytesReadable ro m cbs.data bs)
    (hkNone : parseDerUint64Sat bs = none → wpRoInd ro Γ Ψ Q X (k (0#32, ())) m)
    (hkSome : ∀ v m', parseDerUint64Sat bs = some v →
      (cell64 outPtr (BitVec.ofNat 64 v) ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_parse_der_uint64_sat"
      (Arg.var inPtr, Arg.var outPtr, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hmOut : (R ⋆ region outPtr 8) m)
  have hmEq : (region outPtr 8 ⋆ Eq mR) m := by fperm hmSplit
  let PostP : Post [i32] := fun r m' =>
    match parseDerUint64Sat bs with
    | none => r.1 = 0#32 ∧ m' = m
    | some v => r.1 = 1#32 ∧ (cell64 outPtr (BitVec.ofNat 64 v) ⋆ Eq mR) m'
  refine wpRoInd_call_has hParse PostP ?_ ?_
  · dsimp only [asymParseDerUint64SatSpec, vals, Arg.val]
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hoNe h; exact hiNe h)]
    refine ⟨cbs, R0, hmCbs, ?_⟩
    by_cases hl0 : cbs.len = 0#64
    · rw [ite_eq_left hl0]
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbsLen, hl0]; rfl)
      subst hnil; dsimp only [PostP]; simp [parseDerUint64Sat, derIntegerValid]
    · rw [ite_eq_right hl0]; refine ⟨bs, hbsLen, hbr, ?_⟩
      cases hP : parseDerUint64Sat bs with
      | none => dsimp only [PostP]; rw [hP]; exact ⟨rfl, rfl⟩
      | some v =>
        refine ⟨Eq mR, hmEq, fun m' hm' => ?_⟩
        dsimp only [PostP]; rw [hP]; exact ⟨rfl, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost
    dsimp only [PostP] at hPost
    cases hP : parseDerUint64Sat bs with
    | none => rw [hP] at hPost; obtain ⟨rfl, rfl⟩ := hPost; exact hkNone hP
    | some v =>
      rw [hP] at hPost; obtain ⟨rfl, hm'Eq⟩ := hPost
      have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
        sep_eq_same_dom (fun _ _ => cell64_region_same_dom) hmEq hm'Eq
      exact hkSome v m' hP (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom

#assert_std3 cbs_At_is_region
#assert_std3 cbs_At_same_dom
#assert_std3 cbs_region_same_dom
#assert_std3 cell64_region_same_dom
#assert_std3 bytes_region_same_dom
#assert_std3 sep_eq_same_dom
#assert_std3 same_dom_sep_2
#assert_std3 wpRoInd_loop_group
#assert_std3 wpRoInd_sa_cbs_zero
#assert_std3 wpRoInd_sa_cbs_copy
#assert_std3 wpRoInd_call_der_get_tlv
#assert_std3 wpRoInd_call_der_u32_jnz
#assert_std3 wpRoInd_call_cbs_init
#assert_std3 wpRoInd_call_memcpy_frame
#assert_std3 wpRoInd_call_is_valid_bitstring
#assert_std3 wpRoInd_call_is_valid_der_integer
#assert_std3 wpRoInd_call_oid_eq3
#assert_std3 wpRoInd_call_is_ed25519_alg_seq
#assert_std3 wpRoInd_call_parse_uint64_sat

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
