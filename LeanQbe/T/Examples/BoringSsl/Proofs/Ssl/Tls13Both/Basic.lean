/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Proof Infrastructure for `Proofs.Ssl.Tls13Both` (`Basic`)

FrameCalc V2.9 helpers (`0` `public section`, `<= std3`) shared across all `12` per-function
`Ssl.Tls13Both` WP proof leaves:
1. Generic `wpRoInd` call/loop/join/stackalloc & byte-cell helpers.
2. `.rodata` string extraction for `bssl_tls13_both_rodata` (`Tls13BothRo`).
3. `BytesReadable`, wire reader (`cw_read_u16`/`cw_read_u24`), and `recBuffersAlias` lemmas.
4. `SSL_HANDSHAKE` + `bssl_tls_{seal,open}_record` + `bssl_tls13_fail_closed` focus/repack
   & stack-framing lifters.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Generic `wpRoInd`, Separation-Logic, & Stackalloc Helpers -/

public theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_call_post {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {P : Post bs} {Q : Post rs} {X : XPost}
    (hpre : S (vals args) m P X)
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨P, X, hS _ _ _ _ hpre, hk, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_loop_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs ml, Inv xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys ml' < μ xs ml → Inv ys ml' → J ys ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  refine hentry J fun xs ml hi => ?_
  have hRec : ∀ n ys ml', μ ys ml' = n → Inv ys ml' → J ys ml' := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys ml' hμ hI
      exact hc1 ys ml' (hbody J ys ml' hI fun zs ml'' hlt hI' =>
        ih (μ zs ml'') (hμ ▸ hlt) zs ml'' rfl hI')
  exact hRec (μ xs ml) xs ml rfl hi

public theorem wpRoInd_join {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hjoin : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (fun _ => .cons b .nil) entry) m :=
  FC.Head.wpRoInd_unroll_group fun J hJ => hentry J fun xs m' hi => hJ xs m' (hjoin xs m' hi)

public theorem stackalloc_reclaim {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop} {mo : Mem 64}
    (h : (region p sz ⋆ P) mo) : ∃ m', (Eq m' ⋆ region p sz) mo ∧ P m' := by
  have h' : (P ⋆ region p sz) mo := by fperm h
  rcases sep_iff.mp h' with ⟨m1, m2, hu, hd, hP, hR⟩
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

public theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m :=
  sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm

public theorem cell64_to_region_sep {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hc => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hc.symm⟩) hm

public theorem cell8_to_region_sep {p : BitVec 64} {v : BitVec 8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i8) p v ⋆ R) m) : (region p 1 ⋆ R) m :=
  sep_mono (fun _ hc => ⟨Int.toBytes 1 v.toInt, Int.toBytes_length 1 _, hc.symm⟩) hm

public theorem sep_eq_m_elim {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m ma : Mem 64} (hm : P m) (hall : (Eq m ⋆ bytes p bs) ma) : (P ⋆ Eq (bs.At p)) ma := by
  dsimp only [bytes] at hall; rcases sep_iff.mp hall with ⟨_, m2, hu, hd, rfl, h2⟩
  exact sep_iff.mpr ⟨m, m2, hu, hd, hm, h2⟩

public theorem bv64_add_sext0 (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) = p := by
  rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero, BitVec.add_zero]

public theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, not_and]

public theorem nullReserved_of_sep_eq_l {ro : RoState} {m0 m1 : Mem 64} {P : Mem 64 → Prop}
    (hnr : tlsBothNullReserved ro m0) (hm : (Eq m0 ⋆ P) m1) : tlsBothNullReserved ro m1 := by
  rcases hnr with hm0 | hro0
  · left; rcases sep_iff.mp hm with ⟨_, _, hu, _, rfl, _⟩
    exact hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hm0)
  · exact Or.inr hro0

public theorem stackalloc_ptr_ne_zero {ro : RoState} {m mAll : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hpos : 0 < bs.length) (hnr : tlsBothNullReserved ro m)
    (hro : (bs.At p).inter ro.mem = ∅) (hall : (Eq m ⋆ bytes p bs) mAll) : p ≠ 0#64 := by
  intro hp0; subst hp0
  have h0in : (0#64 : BitVec 64) ∈ bs.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, hpos, by simp⟩
  rcases hnr with hm0 | hro0
  · rcases sep_iff.mp hall with ⟨_, _, _, hdisj, rfl, rfl⟩
    exact mem_inter_empty_iff.mp hdisj 0#64 hm0 h0in
  · exact mem_inter_empty_iff.mp hro 0#64 h0in hro0

public theorem bytes2_at_cells (p : BitVec 64) (b0 b1 : UInt8) :
    Eq ([b0, b1].At p) =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec) := by
  have h : [b0, b1] = [b0] ++ [b1] := rfl
  rw [h, Mem.At_append_sep _ _ _ (by simp)]
  simp only [List.length_singleton, byte_At_eq_cell_i8]

public theorem bytes6_at_cells (p : BitVec 64) (b0 b1 b2 b3 b4 b5 : UInt8) :
    Eq ([b0, b1, b2, b3, b4, b5].At p) =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
        cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
        cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec) := by
  have h : [b0, b1, b2, b3, b4, b5] = [b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ [b5])))) := rfl
  rw [h, Mem.At_append_sep _ _ _ (by simp), Mem.At_append_sep _ _ _ (by simp),
    Mem.At_append_sep _ _ _ (by simp), Mem.At_append_sep _ _ _ (by simp),
    Mem.At_append_sep _ _ _ (by simp)]
  simp only [List.length_singleton, byte_At_eq_cell_i8, BitVec.add_assoc]
  rw [show (1#64 + (1#64 + (1#64 + (1#64 + 1#64)))) = 5#64 from rfl,
    show (1#64 + (1#64 + (1#64 + 1#64))) = 4#64 from rfl,
    show (1#64 + (1#64 + 1#64)) = 3#64 from rfl, show (1#64 + 1#64) = 2#64 from rfl]
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

public theorem bytes7_at_cells (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : UInt8) :
    Eq ([b0, b1, b2, b3, b4, b5, b6].At p) =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
        cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
        cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec ⋆
        cell (t := i8) (p + 6#64) b6.toBitVec) := by
  have h : [b0, b1, b2, b3, b4, b5, b6] = [b0, b1, b2, b3, b4, b5] ++ [b6] := rfl
  rw [h, Mem.At_append_sep _ _ _ (by simp), bytes6_at_cells, byte_At_eq_cell_i8]
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

public theorem region_to_bytes6 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 6 ⋆ R) m) :
    ∃ b0 b1 b2 b3 b4 b5 : UInt8,
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
        cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
        cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩
  all_goals (try simp at hl)
  have hm' : (Eq ([b0, b1, b2, b3, b4, b5].At p) ⋆ R) m :=
    sep_iff.mpr ⟨_, m2, hu, hd, rfl, hR⟩
  rw [bytes6_at_cells] at hm'
  exact ⟨b0, b1, b2, b3, b4, b5, by fperm hm'⟩

public theorem region_to_bytes7 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 7 ⋆ R) m) :
    ∃ b0 b1 b2 b3 b4 b5 b6 : UInt8,
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
        cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
        cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec ⋆
        cell (t := i8) (p + 6#64) b6.toBitVec ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals (try simp at hl)
  have hm' : (Eq ([b0, b1, b2, b3, b4, b5, b6].At p) ⋆ R) m :=
    sep_iff.mpr ⟨_, m2, hu, hd, rfl, hR⟩
  rw [bytes7_at_cells] at hm'
  exact ⟨b0, b1, b2, b3, b4, b5, b6, by fperm hm'⟩

public theorem region_to_cell64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 p v ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  let v : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs)
  have hb : Int.toBytes 8 v.toInt = bs := FC.toBytes_ofInt_ofBytes 64 8 rfl hl
  exact ⟨v, sep_iff.mpr ⟨_, m2, hu, hd, by change (Int.toBytes 8 v.toInt).At p = bs.At p; rw [hb],
    hR⟩⟩

/-! ## 2. `Tls13BothRo`: `.rodata` CertificateVerify Context String Extraction -/

/-- `.rodata` availability for the two `bssl_tls13_both_rodata` CertificateVerify context strings
(`"TLS 1.3, server CertificateVerify"` and `"TLS 1.3, client CertificateVerify"`). -/
@[expose] public def Tls13BothRo (ro : RoState) : Prop :=
  ∃ R : Mem 64 → Prop, (rodataMemAt ro.addr ro.codeAddr bssl_tls13_both_rodata ⋆ R) ro.mem

public theorem tls13BothRo_cert_verify_labels {ro : RoState} (hRo : Tls13BothRo ro) :
    ∃ (sPtr cPtr : BitVec 64) (R_s R_c : Mem 64 → Prop),
      ro.addr
        "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Both_bssl_tls13_both_4ca93eb6_str_0"
        = some sPtr ∧
      ro.addr
        "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13Both_bssl_tls13_both_4ca93eb6_str_1"
        = some cPtr ∧
      (Eq ((CbsCbb.asciiBytes "TLS 1.3, server CertificateVerify").At sPtr) ⋆ R_s) ro.mem ∧
      (Eq ((CbsCbb.asciiBytes "TLS 1.3, client CertificateVerify").At cPtr) ⋆ R_c) ro.mem := by
  rcases hRo with ⟨R, hmem⟩
  rcases sep_iff.mp hmem with ⟨m0, mR, hu, hd, hro0, hR⟩
  dsimp only [bssl_tls13_both_rodata, rodataMemAt] at hro0
  rcases hro0 with ⟨sPtr, bs0, hsAddr, hsEval, _, _, _, hsep0⟩
  rcases sep_iff.mp hsep0 with ⟨mS, m1, hu1, hd1, rfl, hro1⟩
  rcases hro1 with ⟨cPtr, bs1, hcAddr, hcEval, _, _, _, hsep1⟩
  rcases sep_iff.mp hsep1 with ⟨mC, mEmp, hu2, hd2, rfl, hEmp⟩
  have hbs0 : bs0 = CbsCbb.asciiBytes "TLS 1.3, server CertificateVerify" ++ [0] := by
    rw [RodataDef.evalBytesAt_of_noRelocs (by decide)] at hsEval
    injection hsEval with heq; rw [← heq]; decide
  have hbs1 : bs1 = CbsCbb.asciiBytes "TLS 1.3, client CertificateVerify" ++ [0] := by
    rw [RodataDef.evalBytesAt_of_noRelocs (by decide)] at hcEval
    injection hcEval with heq; rw [← heq]; decide
  have hfull : (Eq (bs0.At sPtr) ⋆ Eq (bs1.At cPtr) ⋆ (Eq mEmp ⋆ Eq mR)) ro.mem := by
    have h2 : (Eq (bs1.At cPtr) ⋆ Eq mEmp) m1 := sep_iff.mpr ⟨_, mEmp, hu2, hd2, rfl, rfl⟩
    have h1 : (Eq (bs0.At sPtr) ⋆ (Eq (bs1.At cPtr) ⋆ Eq mEmp)) m0 :=
      sep_iff.mpr ⟨_, m1, hu1, hd1, rfl, h2⟩
    have h0 : ((Eq (bs0.At sPtr) ⋆ (Eq (bs1.At cPtr) ⋆ Eq mEmp)) ⋆ Eq mR) ro.mem :=
      sep_iff.mpr ⟨m0, mR, hu, hd, h1, rfl⟩
    fperm h0
  rw [hbs0, Mem.At_append_sep _ _ sPtr (by decide),
    hbs1, Mem.At_append_sep _ _ cPtr (by decide)] at hfull
  exact ⟨sPtr, cPtr, _, _, hsAddr, hcAddr, by fperm hfull, by fperm hfull⟩

/-! ## 3. `BytesReadable`, Wire Readers, & Disjointness / Aliasing Helpers -/

public theorem bytesReadable_of_sep {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {R : Mem 64 → Prop} (hm : (Eq (bs.At p) ⋆ R) m) :
    BytesReadable ro m p bs :=
  Or.inl ⟨R, hm⟩

public theorem bytesReadable_subslice {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off n : Nat} (hbr : BytesReadable ro m p bs)
    (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64) :
    BytesReadable ro m (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  rcases hbr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · left
    have hf := sep_slice_focus p bs bs.length off n R m rfl hfit hmax hm
    exact ⟨_, hf⟩
  · right
    have hf := sep_slice_focus p bs bs.length off n R_ro ro.mem rfl hfit hmax hro
    exact ⟨hdisj, _, hf⟩

public theorem load_byte_of_bytesReadable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} (hbr : BytesReadable ro m p bs)
    (hlt : off < bs.length) (hmax : bs.length < 2 ^ 64) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) = some (bs[off]'hlt).toBitVec := by
  rcases hbr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact load_byte_off_ro ro p bs bs.length off R m rfl hlt hmax hm
  · exact load_byte_off_ro_mem ro p bs bs.length off R_ro m hdisj rfl hlt hmax hro

private theorem bv8_getLsbD_ge8 (b : BitVec 8) (i : Nat) (hi : 8 ≤ i) :
    b.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hi))

public theorem cwReadU16Bv_toNat (b0 b1 : UInt8) :
    (cwReadU16Bv b0 b1).toNat = b0.toNat * 256 + b1.toNat := by
  dsimp only [cwReadU16Bv]
  have h0 := b0.toBitVec.isLt
  have h1 := b1.toBitVec.isLt
  have h0' : (BitVec.setWidth 16 b0.toBitVec).toNat = b0.toNat := by
    rw [bv_zext_toNat (by decide : 8 ≤ 16)]; rfl
  have h1' : (BitVec.setWidth 16 b1.toBitVec).toNat = b1.toNat := by
    rw [bv_zext_toNat (by decide : 8 ≤ 16)]; rfl
  have hsh : (BitVec.setWidth 16 b0.toBitVec <<< 8).toNat = b0.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, h0', Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h0 ⊢; omega)
  have hdisj : (BitVec.setWidth 16 b0.toBitVec <<< 8) &&&
      BitVec.setWidth 16 b1.toBitVec = 0#16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · simp [show ¬ (8 ≤ i) by omega]
    · simp [bv8_getLsbD_ge8 b1.toBitVec i (by omega)]
  have hadd : (BitVec.setWidth 16 b0.toBitVec <<< 8) ||| BitVec.setWidth 16 b1.toBitVec =
      (BitVec.setWidth 16 b0.toBitVec <<< 8) + BitVec.setWidth 16 b1.toBitVec :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  rw [hadd, BitVec.toNat_add, hsh, h1']
  exact Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h0 h1 ⊢; omega)

public theorem cwReadU24Bv_toNat (b0 b1 b2 : UInt8) :
    (cwReadU24Bv b0 b1 b2).toNat = b0.toNat * 65536 + b1.toNat * 256 + b2.toNat := by
  dsimp only [cwReadU24Bv]
  have h0 := b0.toBitVec.isLt
  have h1 := b1.toBitVec.isLt
  have h2 := b2.toBitVec.isLt
  have h0' : (BitVec.setWidth 32 b0.toBitVec).toNat = b0.toNat := by
    rw [bv_zext_toNat (by decide : 8 ≤ 32)]; rfl
  have h1' : (BitVec.setWidth 32 b1.toBitVec).toNat = b1.toNat := by
    rw [bv_zext_toNat (by decide : 8 ≤ 32)]; rfl
  have h2' : (BitVec.setWidth 32 b2.toBitVec).toNat = b2.toNat := by
    rw [bv_zext_toNat (by decide : 8 ≤ 32)]; rfl
  have hsh0 : (BitVec.setWidth 32 b0.toBitVec <<< 16).toNat = b0.toNat * 65536 := by
    rw [BitVec.toNat_shiftLeft, h0', Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h0 ⊢; omega)
  have hsh1 : (BitVec.setWidth 32 b1.toBitVec <<< 8).toNat = b1.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, h1', Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h1 ⊢; omega)
  have hd01 : (BitVec.setWidth 32 b0.toBitVec <<< 16) &&&
      (BitVec.setWidth 32 b1.toBitVec <<< 8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero]
    by_cases h16 : i < 16
    · simp [show ¬ (16 ≤ i) by omega]
    · simp [bv8_getLsbD_ge8 b1.toBitVec (i - 8) (by omega)]
  have hd012 : ((BitVec.setWidth 32 b0.toBitVec <<< 16) |||
      (BitVec.setWidth 32 b1.toBitVec <<< 8)) &&& BitVec.setWidth 32 b2.toBitVec = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · simp [show ¬ (16 ≤ i) by omega, show ¬ (8 ≤ i) by omega]
    · simp [bv8_getLsbD_ge8 b2.toBitVec i (by omega)]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hd012, ← BitVec.add_eq_or_of_and_eq_zero _ _ hd01,
    BitVec.toNat_add, BitVec.toNat_add, hsh0, hsh1, h2',
    Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h0 h1 ⊢; omega),
    Nat.mod_eq_of_lt (by dsimp only [UInt8.toNat] at h0 h1 h2 ⊢; omega)]

public theorem call_cw_read_u16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {bs : List UInt8} {off : Nat} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i16] → Expr Val Cont rs}
    (hU16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hbr : BytesReadable ro m base bs) (hfit : off + 2 ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (ha : a.val = base + BitVec.ofNat 64 off)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (cwReadU16Bv (bs.getD off 0) (bs.getD (off + 1) 0), ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "cw_read_u16" (as := [i64]) (bs := [i16]) (a, ()) k) m := by
  have hsub := bytesReadable_subslice hbr hfit hmax
  have hsl : (bs.drop off).take 2 = [bs.getD off 0, bs.getD (off + 1) 0] := by
    have h0 : off < bs.length := by omega
    have h1 : off + 1 < bs.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      Option.getD_some]
    rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
      List.drop_eq_getElem_cons h1, List.take_succ_cons, List.take_zero]
  rw [hsl] at hsub
  refine wpRoInd_call_m hU16 ?_
  dsimp only [vals, cwReadU16Spec]; rw [ha]
  exact ⟨bs.getD off 0, bs.getD (off + 1) 0, hsub, hk⟩

public theorem call_cw_read_u24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {bs : List UInt8} {off : Nat} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hU24 : Γ.Has "cw_read_u24" (cwReadU24Spec ro))
    (hbr : BytesReadable ro m base bs) (hfit : off + 3 ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (ha : a.val = base + BitVec.ofNat 64 off)
    (hk : wpRoInd ro Γ Ψ Q X
      (k (cwReadU24Bv (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0), ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "cw_read_u24" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  have hsub := bytesReadable_subslice hbr hfit hmax
  have hsl : (bs.drop off).take 3 =
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0] := by
    have h0 : off < bs.length := by omega
    have h1 : off + 1 < bs.length := by omega
    have h2 : off + 2 < bs.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some]
    rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
      List.drop_eq_getElem_cons h1, List.take_succ_cons,
      List.drop_eq_getElem_cons h2, List.take_succ_cons, List.take_zero]
  rw [hsl] at hsub
  refine wpRoInd_call_m hU24 ?_
  dsimp only [vals, cwReadU24Spec]; rw [ha]
  exact ⟨bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, hsub, hk⟩

public theorem recBuffersAlias_false_of_disjoint {a aLen b bLen : BitVec 64}
    {bs1 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hl1 : bs1.length = aLen.toNat)
    (hm : (Eq (bs1.At a) ⋆ region b bLen.toNat ⋆ R) m) :
    recBuffersAlias a aLen b bLen = false := by
  unfold recBuffersAlias
  by_cases hz : aLen = 0#64 ∨ bLen = 0#64
  · rcases hz with rfl | rfl <;> simp
  · simp only [not_or] at hz; obtain ⟨haNz, hbNz⟩ := hz
    have haPos : 0 < aLen.toNat := by
      have : aLen.toNat ≠ 0 := fun h => haNz (BitVec.eq_of_toNat_eq h); omega
    have hbPos : 0 < bLen.toNat := by
      have : bLen.toNat ≠ 0 := fun h => hbNz (BitVec.eq_of_toNat_eq h); omega
    have h1 : ((Eq (bs1.At a) ⋆ region b bLen.toNat) ⋆ R) m := by fperm hm
    rcases sep_iff.mp h1 with ⟨m12, _, _, _, h12, _⟩
    rcases sep_iff.mp h12 with ⟨_, _, _, hdisj, rfl, ⟨bs2, hl2, rfl⟩⟩
    have ha0 : a ∈ bs1.At a := (mem_At_iff _ _ _).mpr ⟨0, by omega, by simp⟩
    have hb0 : b ∈ bs2.At b := (mem_At_iff _ _ _).mpr ⟨0, by omega, by simp⟩
    have hab : a ≠ b := fun heq => mem_inter_empty_iff.mp hdisj a ha0 (heq ▸ hb0)
    have hnz0 : (aLen == 0#64 || bLen == 0#64) = false := by simp [haNz, hbNz]
    have habF : (a == b) = false := beq_eq_false_iff_ne.mpr hab
    rw [hnz0, habF]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : a.ult b = true
    · simp only [hlt, ↓reduceIte]
      have hultF : ¬ ((b - a).toNat < aLen.toNat) := by
        intro h
        have hbin : b ∈ bs1.At a := (mem_At_iff _ _ _).mpr
          ⟨(b - a).toNat, by omega, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
        exact mem_inter_empty_iff.mp hdisj b hbin hb0
      simp only [BitVec.ult, decide_eq_false_iff_not]; exact hultF
    · simp only [Bool.not_eq_true] at hlt; simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      have hultF : ¬ ((a - b).toNat < bLen.toNat) := by
        intro h
        have hain : a ∈ bs2.At b := (mem_At_iff _ _ _).mpr
          ⟨(a - b).toNat, by omega, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
        exact mem_inter_empty_iff.mp hdisj a ha0 hain
      simp only [BitVec.ult, decide_eq_false_iff_not]; exact hultF

/-! ## 4. `SSL_HANDSHAKE` Focus/Repack & Stack-Framing Lifters -/

public theorem hsPtr_add_ne_zero {hsPtr : BitVec 64} {off : Nat}
    (hv : HsPtrValid hsPtr) (hoff : off ≤ 2752) : hsPtr + BitVec.ofNat 64 off ≠ 0#64 := by
  obtain ⟨hNe, hNW⟩ := hv
  have hpos : 0 < hsPtr.toNat := by
    have : hsPtr.toNat ≠ 0 := fun h => hNe (BitVec.eq_of_toNat_eq h); omega
  intro hz; have ht := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht
  change hsPtr.toNat + off = 0 at ht; omega

private theorem sep_peel_right {A R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m' : Mem 64} (hm : (A ⋆ (R ⋆ Eq (bs.At p))) m') :
    ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) m' ∧ (A ⋆ R) m1 := by
  have hsp : ((A ⋆ R) ⋆ Eq (bs.At p)) m' := by fperm hm
  rcases sep_iff.mp hsp with ⟨m1, _, hu, hd, h1, rfl⟩
  exact ⟨m1, sep_iff.mpr ⟨m1, _, hu, hd, rfl, rfl⟩, h1⟩

public theorem bsslTls13FailClosedSpec_frame_stack {ro : RoState}
    {hsPtr : BitVec 64} {alert : BitVec 32} {p : BitVec 64} {bs : List UInt8}
    {m0 mAll : Mem 64} {Q : Post []} {X : XPost}
    (hro : (bs.At p).inter ro.mem = ∅)
    (hall : (Eq m0 ⋆ Eq (bs.At p)) mAll)
    (hspec : bsslTls13FailClosedSpec ro (hsPtr, alert, ()) m0 Q X) :
    bsslTls13FailClosedSpec ro (hsPtr, alert, ()) mAll
      (fun () m' => ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) m' ∧ Q () m1) X := by
  dsimp only [bsslTls13FailClosedSpec] at hspec ⊢
  by_cases h0 : hsPtr = 0#64
  · rw [ite_eq_left h0] at hspec ⊢; exact ⟨m0, hall, hspec⟩
  · rw [ite_eq_right h0] at hspec ⊢
    rcases hspec with ⟨hs, R, hRd, hWr, hbody⟩
    have hdisjLift : m0.inter ro.mem = ∅ → mAll.inter ro.mem = ∅ := fun hd =>
      inter_ro_empty_of_sep_bytes hd hall hro
    refine ⟨hs, R ⋆ Eq (bs.At p), fun h => let ⟨d, v⟩ := hRd h; ⟨hdisjLift d, v⟩,
      fun h => let ⟨d, v⟩ := hWr h; ⟨hdisjLift d, v⟩, ?_⟩
    by_cases htb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
    · rw [ite_eq_left htb] at hbody ⊢
      obtain ⟨hm0, hQ⟩ := hbody
      refine ⟨by have := sep_eq_m_elim hm0 hall; fperm this, fun m' hm' => ?_⟩
      obtain ⟨m1, hm1, h1⟩ := sep_peel_right (by fperm hm' :
        ((Eq ((hsFailClosed hs alert).At hsPtr) ⋆
          Eq ((List.replicate hs.transcript.buffer_len.toNat 0).At hs.transcript.buffer)) ⋆
          (R ⋆ Eq (bs.At p))) m')
      exact ⟨m1, hm1, hQ m1 (by fperm h1)⟩
    · rw [ite_eq_right htb] at hbody ⊢
      obtain ⟨hm0, hQ⟩ := hbody
      refine ⟨by have := sep_eq_m_elim hm0 hall; fperm this, fun m' hm' => ?_⟩
      obtain ⟨m1, hm1, h1⟩ := sep_peel_right hm'
      exact ⟨m1, hm1, hQ m1 h1⟩

public theorem cwFailSpec_frame_stack {ro : RoState}
    {hsPtr : BitVec 64} {alert : BitVec 32} {p : BitVec 64} {bs : List UInt8}
    {m0 mAll : Mem 64} {Q : Post [i32]} {X : XPost}
    (hro : (bs.At p).inter ro.mem = ∅)
    (hall : (Eq m0 ⋆ Eq (bs.At p)) mAll)
    (hspec : cwFailSpec ro (hsPtr, alert, ()) m0 Q X) :
    cwFailSpec ro (hsPtr, alert, ()) mAll
      (fun r m' => ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) m' ∧ Q r m1) X := by
  dsimp only [cwFailSpec] at hspec ⊢
  exact bsslTls13FailClosedSpec_frame_stack hro hall hspec

public theorem bsslTls13FailEmitSpec_frame_stack {ro : RoState}
    {hsPtr outPtr outLenPtr : BitVec 64} {alert : BitVec 32} {allowPlain : BitVec 8}
    {p : BitVec 64} {bs : List UInt8} {m0 mAll : Mem 64} {Q : Post [i32]} {X : XPost}
    (hro : (bs.At p).inter ro.mem = ∅)
    (hall : (Eq m0 ⋆ Eq (bs.At p)) mAll)
    (hspec : bsslTls13FailEmitSpec ro (hsPtr, alert, outPtr, outLenPtr, allowPlain, ()) m0 Q X) :
    bsslTls13FailEmitSpec ro (hsPtr, alert, outPtr, outLenPtr, allowPlain, ()) mAll
      (fun r m' => ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) m' ∧ Q r m1) X := by
  dsimp only [bsslTls13FailEmitSpec] at hspec ⊢
  by_cases hnull : outPtr = 0#64 ∨ outLenPtr = 0#64
  · rw [ite_eq_left hnull] at hspec ⊢
    exact bsslTls13FailClosedSpec_frame_stack hro hall hspec
  · rw [ite_eq_right hnull] at hspec ⊢
    rcases hspec with ⟨hs, R, hv, hvt, hbody⟩
    have hdisjLift : m0.inter ro.mem = ∅ → mAll.inter ro.mem = ∅ := fun hd =>
      inter_ro_empty_of_sep_bytes hd hall hro
    refine ⟨hs, R ⋆ Eq (bs.At p), hv,
      ⟨fun h => let ⟨d, v⟩ := hvt.1 h; ⟨hdisjLift d, v⟩,
       fun h => let ⟨d, v⟩ := hvt.2 h; ⟨hdisjLift d, v⟩⟩, ?_⟩
    by_cases ha0 : hs.write_aead.ctx.aead = 0#64
    · rw [ite_eq_left ha0] at hbody ⊢
      by_cases hap : allowPlain = 0#8
      · rw [ite_eq_left hap] at hbody ⊢
        obtain ⟨hm0, hQ⟩ := hbody
        refine ⟨by have := sep_eq_m_elim hm0 hall; fperm this, fun m' hm' => ?_⟩
        obtain ⟨m1, hm1, h1⟩ := sep_peel_right (by fperm hm' :
          ((Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆ cell64 outLenPtr 0#64) ⋆
            (R ⋆ Eq (bs.At p))) m')
        exact ⟨m1, hm1, hQ m1 (by fperm h1)⟩
      · rw [ite_eq_right hap] at hbody ⊢
        obtain ⟨hm0, hQ⟩ := hbody
        refine ⟨by have := sep_eq_m_elim hm0 hall; fperm this, fun m' hm' => ?_⟩
        obtain ⟨m1, hm1, h1⟩ := sep_peel_right (by fperm hm' :
          ((Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
            Eq ((plainFatalAlertRecord alert).At outPtr) ⋆ cell64 outLenPtr 7#64) ⋆
            (R ⋆ Eq (bs.At p))) m')
        exact ⟨m1, hm1, hQ m1 (by fperm h1)⟩
    · rw [ite_eq_right ha0] at hbody ⊢
      by_cases hsat : hs.write_aead.seq = 0xffffffffffffffff#64
      · rw [ite_eq_left hsat] at hbody ⊢
        obtain ⟨hm0, hQ⟩ := hbody
        refine ⟨by have := sep_eq_m_elim hm0 hall; fperm this, fun m' hm' => ?_⟩
        obtain ⟨m1, hm1, h1⟩ := sep_peel_right (by fperm hm' :
          ((Eq ((hsFailClosed (if hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧
            hs.in_handshake ≠ 0#8 then hs.set_ccs_sent 1#8 else hs) alert).At hsPtr) ⋆
            HsTrWipePost hs ⋆ (if hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
              then Eq (compatCcsRecord.At outPtr) else emp) ⋆ cell64 outLenPtr 0#64) ⋆
            (R ⋆ Eq (bs.At p))) m')
        exact ⟨m1, hm1, hQ m1 (by fperm h1)⟩
      · rw [ite_eq_right hsat] at hbody ⊢
        rcases hbody with ⟨c, keys, hnr, hccsNe, hinv, hm0, hseal⟩
        refine ⟨c, keys, nullReserved_of_sep_eq_l hnr hall, hccsNe, hinv,
          by have := sep_eq_m_elim hm0 hall; fperm this, ?_⟩
        cases hsRes : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
            [2, UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32))] 21 0 with
        | error e => rw [hsRes] at hseal; exact hseal
        | ok sealedAl =>
          rw [hsRes] at hseal
          intro m' hm'
          obtain ⟨m1, hm1, h1⟩ := sep_peel_right (by fperm hm' :
            ((Eq ((hsFailClosed (if hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧
              hs.in_handshake ≠ 0#8 then hs.set_ccs_sent 1#8 else hs) alert).At hsPtr) ⋆
              HsTrWipePost hs ⋆
              Eq (((if hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
                then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64
                ((if hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
                  then 6 else 0) + 24))) ⋆ (R ⋆ Eq (bs.At p))) m')
          exact ⟨m1, hm1, hseal m1 (by fperm h1)⟩

public theorem bsslTls13RotateTrafficKeySpec_frame_stack {ro : RoState}
    {hsPtr : BitVec 64} {isRead : BitVec 32} {p : BitVec 64} {bs : List UInt8}
    {m0 mAll : Mem 64} {Q : Post [i32]} {X : XPost}
    (hro : (bs.At p).inter ro.mem = ∅)
    (hall : (Eq m0 ⋆ Eq (bs.At p)) mAll)
    (hspec : bsslTls13RotateTrafficKeySpec ro (hsPtr, isRead, ()) m0 Q X) :
    bsslTls13RotateTrafficKeySpec ro (hsPtr, isRead, ()) mAll
      (fun r m' => ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) m' ∧ Q r m1) X := by
  dsimp only [bsslTls13RotateTrafficKeySpec] at hspec ⊢
  by_cases h0 : hsPtr = 0#64
  · rw [ite_eq_left h0] at hspec ⊢; exact ⟨m0, hall, hspec⟩
  · rw [ite_eq_right h0] at hspec ⊢
    rcases hspec with ⟨hs, R, hv, hm0, hbody⟩
    refine ⟨hs, R ⋆ Eq (bs.At p), hv, by have := sep_eq_m_elim hm0 hall; fperm this, ?_⟩
    by_cases hm0p : hs.method = 0#64
    · rw [ite_eq_left hm0p] at hbody ⊢; exact ⟨m0, hall, hbody⟩
    · rw [ite_eq_right hm0p] at hbody ⊢
      by_cases hcap : isRead ≠ 0#32 ∧ 32 ≤ hs.key_update_count.toNat
      · rw [ite_eq_left hcap] at hbody ⊢; exact ⟨m0, hall, hbody⟩
      · rw [ite_eq_right hcap] at hbody ⊢
        by_cases hhl : hs.hash_len ≠ 32#8 ∧ hs.hash_len ≠ 48#8
        · rw [ite_eq_left hhl] at hbody ⊢; exact ⟨m0, hall, hbody⟩
        · rw [ite_eq_right hhl] at hbody ⊢
          cases hc : cipherIdToCipher? hs.cipher_id with
          | none => rw [hc] at hbody; exact ⟨m0, hall, hbody⟩
          | some c =>
            rw [hc] at hbody
            rcases hbody with ⟨hd0, hhlEq, meth, R_ro, hmeth, hkl⟩
            refine ⟨inter_ro_empty_of_sep_bytes hd0 hall hro, hhlEq, meth, R_ro, hmeth, ?_⟩
            by_cases hklEq : hs.key_len.toNat = c.keyLen
            · rw [ite_eq_left hklEq] at hkl ⊢
              obtain ⟨haeadRo, hQ⟩ := hkl
              refine ⟨haeadRo, fun actx' m' hinv hp0 hp1 hm' => ?_⟩
              obtain ⟨m1, hm1, h1⟩ := sep_peel_right hm'
              exact ⟨m1, hm1, hQ actx' m1 hinv hp0 hp1 h1⟩
            · rw [ite_eq_right hklEq] at hkl ⊢
              by_cases hkl16 : hs.key_len = 16#8 ∨ hs.key_len = 32#8
              · rw [ite_eq_left hkl16] at hkl ⊢
                obtain ⟨haeadRo, hQ⟩ := hkl
                refine ⟨haeadRo, fun m' hm' => ?_⟩
                obtain ⟨m1, hm1, h1⟩ := sep_peel_right hm'
                exact ⟨m1, hm1, hQ m1 h1⟩
              · rw [ite_eq_right hkl16] at hkl ⊢
                intro m' hm'
                obtain ⟨m1, hm1, h1⟩ := sep_peel_right hm'
                exact ⟨m1, hm1, hkl m1 h1⟩

private theorem bsslTls13RotateTrafficKeySpec_mono {ro : RoState} {a : Tup Val [i64, i32]}
    {m : Mem 64} {P Q : Post [i32]} {X : XPost} (hPQ : ∀ r m', P r m' → Q r m')
    (h : bsslTls13RotateTrafficKeySpec ro a m P X) :
    bsslTls13RotateTrafficKeySpec ro a m Q X := by
  rcases a with ⟨hsPtr, isRead, ⟨⟩⟩
  dsimp only [bsslTls13RotateTrafficKeySpec] at h ⊢
  by_cases h0 : hsPtr = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hPQ _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hs, R, hv, hm0, hbody⟩
    refine ⟨hs, R, hv, hm0, ?_⟩
    by_cases hm0p : hs.method = 0#64
    · rw [ite_eq_left hm0p] at hbody ⊢; exact hPQ _ _ hbody
    · rw [ite_eq_right hm0p] at hbody ⊢
      by_cases hcap : isRead ≠ 0#32 ∧ 32 ≤ hs.key_update_count.toNat
      · rw [ite_eq_left hcap] at hbody ⊢; exact hPQ _ _ hbody
      · rw [ite_eq_right hcap] at hbody ⊢
        by_cases hhl : hs.hash_len ≠ 32#8 ∧ hs.hash_len ≠ 48#8
        · rw [ite_eq_left hhl] at hbody ⊢; exact hPQ _ _ hbody
        · rw [ite_eq_right hhl] at hbody ⊢
          cases hc : cipherIdToCipher? hs.cipher_id with
          | none => rw [hc] at hbody; exact hPQ _ _ hbody
          | some c =>
            rw [hc] at hbody
            rcases hbody with ⟨hd0, hhlEq, meth, R_ro, hmeth, hkl⟩
            refine ⟨hd0, hhlEq, meth, R_ro, hmeth, ?_⟩
            by_cases hklEq : hs.key_len.toNat = c.keyLen
            · rw [ite_eq_left hklEq] at hkl ⊢
              exact ⟨hkl.1, fun actx' m' h1 h2 h3 hm' => hPQ _ _ (hkl.2 actx' m' h1 h2 h3 hm')⟩
            · rw [ite_eq_right hklEq] at hkl ⊢
              by_cases hkl16 : hs.key_len = 16#8 ∨ hs.key_len = 32#8
              · rw [ite_eq_left hkl16] at hkl ⊢
                exact ⟨hkl.1, fun m' hm' => hPQ _ _ (hkl.2 m' hm')⟩
              · rw [ite_eq_right hkl16] at hkl ⊢
                exact fun m' hm' => hPQ _ _ (hkl m' hm')

public theorem bsslTls13SendKeyUpdateSpec_frame_stack {ro : RoState}
    {hsPtr outRecPtr outLenPtr : BitVec 64} {reqUpd : BitVec 8}
    {p : BitVec 64} {bs : List UInt8} {m0 mAll : Mem 64} {Q : Post [i32]} {X : XPost}
    (hro : (bs.At p).inter ro.mem = ∅)
    (hall : (Eq m0 ⋆ Eq (bs.At p)) mAll)
    (hspec : bsslTls13SendKeyUpdateSpec ro (hsPtr, reqUpd, outRecPtr, outLenPtr, ()) m0 Q X) :
    bsslTls13SendKeyUpdateSpec ro (hsPtr, reqUpd, outRecPtr, outLenPtr, ()) mAll
      (fun r m' => ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) m' ∧ Q r m1) X := by
  dsimp only [bsslTls13SendKeyUpdateSpec] at hspec ⊢
  rcases hspec with ⟨hs, R0, hm0, hbody⟩
  refine ⟨hs, R0 ⋆ Eq (bs.At p), by have := sep_eq_m_elim hm0 hall; fperm this, fun m1 hm1 => ?_⟩
  have hsp1 : ((Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) ⋆ Eq (bs.At p)) m1 := by fperm hm1
  rcases sep_iff.mp hsp1 with ⟨m10, _, hu1, hd1, hm10, rfl⟩
  have hall1 : (Eq m10 ⋆ Eq (bs.At p)) m1 := sep_iff.mpr ⟨m10, _, hu1, hd1, rfl, rfl⟩
  have hb := hbody m10 hm10
  by_cases hdead : hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32
  · rw [ite_eq_left hdead] at hb ⊢; exact ⟨m10, hall1, hb⟩
  · rw [ite_eq_right hdead] at hb ⊢
    by_cases hreq : 1 < reqUpd.toNat
    · rw [ite_eq_left hreq] at hb ⊢
      exact bsslTls13FailEmitSpec_frame_stack hro hall1 hb
    · rw [ite_eq_right hreq] at hb ⊢
      by_cases hpend : hs.key_update_pending ≠ 0#8
      · rw [ite_eq_left hpend] at hb ⊢; exact ⟨m10, hall1, hb⟩
      · rw [ite_eq_right hpend] at hb ⊢
        by_cases hfail : outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
            hs.write_aead.seq = 0xffffffffffffffff#64 ∨ hs.write_aead.ctx.aead = 0#64
        · rw [ite_eq_left hfail] at hb ⊢
          exact cwFailSpec_frame_stack hro hall1 hb
        · rw [ite_eq_right hfail] at hb ⊢
          rcases hb with ⟨c, keys, R, hv, hnr, hinv, hd10, hvt, hm10', hseal⟩
          refine ⟨c, keys, R ⋆ Eq (bs.At p), hv, nullReserved_of_sep_eq_l hnr hall1, hinv,
            inter_ro_empty_of_sep_bytes hd10 hall1 hro, hvt,
            by have := sep_eq_m_elim hm10' hall1; fperm this, ?_⟩
          cases hsRes : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
              [24, 0, 0, 1, UInt8.ofBitVec reqUpd] 22 0 with
          | error e => rw [hsRes] at hseal; exact hseal
          | ok sealedKu =>
            rw [hsRes] at hseal
            intro m2 hm2
            have hsp2 : ((Eq (((hs.set_write_aead
                (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))).set_key_update_count
                0#32).At hsPtr) ⋆ Eq (sealedKu.At outRecPtr) ⋆ cell64 outLenPtr 27#64 ⋆ R) ⋆
                Eq (bs.At p)) m2 := by fperm hm2
            rcases sep_iff.mp hsp2 with ⟨m20, _, hu2, hd2, hm20, rfl⟩
            have hall2 : (Eq m20 ⋆ Eq (bs.At p)) m2 := sep_iff.mpr ⟨m20, _, hu2, hd2, rfl, rfl⟩
            have hrot := bsslTls13RotateTrafficKeySpec_frame_stack hro hall2
              (hseal m20 (by fperm hm20))
            refine bsslTls13RotateTrafficKeySpec_mono (fun r m3 hm3 => ?_) hrot
            rcases r with ⟨rotOk, ⟨⟩⟩
            rcases hm3 with ⟨m30, hall3, hsR, hm30, hrest⟩
            refine ⟨hsR, by have := sep_eq_m_elim hm30 hall3; fperm this, fun m4 hm4 => ?_⟩
            have hsp4 : ((Eq ((hsR.set_key_update_count hs.key_update_count).At hsPtr) ⋆
                Eq (sealedKu.At outRecPtr) ⋆ cell64 outLenPtr 27#64 ⋆ R) ⋆ Eq (bs.At p)) m4 := by
              fperm hm4
            rcases sep_iff.mp hsp4 with ⟨m40, _, hu4, hd4, hm40, rfl⟩
            have hall4 : (Eq m40 ⋆ Eq (bs.At p)) m4 := sep_iff.mpr ⟨m40, _, hu4, hd4, rfl, rfl⟩
            have hr4 := hrest m40 (by fperm hm40)
            by_cases hrok : rotOk = 0#32
            · rw [ite_eq_left hrok] at hr4 ⊢
              exact cwFailSpec_frame_stack hro hall4 hr4
            · rw [ite_eq_right hrok] at hr4 ⊢
              intro m5 hm5
              have hsp5 : ((Eq (((hsR.set_key_update_count
                  hs.key_update_count).set_key_update_pending 1#8).At hsPtr) ⋆
                  Eq (sealedKu.At outRecPtr) ⋆ cell64 outLenPtr 27#64 ⋆ R) ⋆ Eq (bs.At p)) m5 := by
                fperm hm5
              rcases sep_iff.mp hsp5 with ⟨m50, _, hu5, hd5, hm50, rfl⟩
              exact ⟨m50, sep_iff.mpr ⟨m50, _, hu5, hd5, rfl, rfl⟩, hr4 m50 (by fperm hm50)⟩

public theorem cwHandleHsCtrlSpec_frame_stack {ro : RoState}
    {hsPtr bufPtr plen outReplyLenPtr : BitVec 64} {p : BitVec 64} {bs : List UInt8}
    {m0 mAll : Mem 64} {Q : Post [i32]} {X : XPost}
    (hro : (bs.At p).inter ro.mem = ∅)
    (hall : (Eq m0 ⋆ Eq (bs.At p)) mAll)
    (hspec : cwHandleHsCtrlSpec ro (hsPtr, bufPtr, plen, outReplyLenPtr, ()) m0 Q X) :
    cwHandleHsCtrlSpec ro (hsPtr, bufPtr, plen, outReplyLenPtr, ()) mAll
      (fun r m' => ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) m' ∧ Q r m1) X := by
  dsimp only [cwHandleHsCtrlSpec] at hspec ⊢
  rcases hspec with ⟨hs, bufBs, extraCap, R, hv, hd0, hst14, hkuMax, hplenMax, hbufL, hm0, hout⟩
  refine ⟨hs, bufBs, extraCap, R ⋆ Eq (bs.At p), hv, hd0, hst14, hkuMax, hplenMax, hbufL,
    by have := sep_eq_m_elim hm0 hall; fperm this, ?_⟩
  cases hev : evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs with
  | err kuDone alert =>
    rw [hev] at hout
    refine ⟨fun h0 => bsslTls13FailEmitSpec_frame_stack hro hall (hout.1 h0), fun hpos => ?_⟩
    rcases hout.2 hpos with ⟨c, meth, R_ro, hcid, hhl, hkl, hmethNe, hd, hmeth, haead, hmid⟩
    refine ⟨c, meth, R_ro, hcid, hhl, hkl, hmethNe,
      inter_ro_empty_of_sep_bytes hd hall hro, hmeth, haead,
      fun rdActx' m1 hinv hp0 hp1 hm1 => ?_⟩
    obtain ⟨m10, hm10All, hm10⟩ := sep_peel_right hm1
    exact bsslTls13FailEmitSpec_frame_stack hro hm10All (hmid rdActx' m10 hinv hp0 hp1 hm10)
  | ok kuDone needAck =>
    rw [hev] at hout; dsimp only at hout ⊢
    have hpost : ∀ (mL mLAll : Mem 64),
        (Eq mL ⋆ Eq (bs.At p)) mLAll →
        (if needAck then
          bsslTls13SendKeyUpdateSpec ro (hsPtr, 0#8, bufPtr, outReplyLenPtr, ()) mL
            (fun (krc, ()) mF => Q (if krc = 1#32 then 2#32 else krc, ()) mF) X
        else Q (2#32, ()) mL) →
        (if needAck then
          bsslTls13SendKeyUpdateSpec ro (hsPtr, 0#8, bufPtr, outReplyLenPtr, ()) mLAll
            (fun (krc, ()) mF => ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) mF ∧
              Q (if krc = 1#32 then 2#32 else krc, ()) m1) X
        else ∃ m1, (Eq m1 ⋆ Eq (bs.At p)) mLAll ∧ Q (2#32, ()) m1) := by
      intro mL mLAll hallL hp
      by_cases hack : needAck
      · rw [ite_eq_left hack] at hp ⊢
        exact bsslTls13SendKeyUpdateSpec_frame_stack hro hallL hp
      · rw [ite_eq_right hack] at hp ⊢
        exact ⟨mL, hallL, hp⟩
    by_cases hku0 : kuDone = 0
    · rw [ite_eq_left hku0] at hout ⊢
      exact hpost m0 mAll hall hout
    · rw [ite_eq_right hku0] at hout ⊢
      rcases hout with ⟨c, meth, R_ro, hcid, hhl, hkl, hmethNe, hd, hmeth, haead, hmid⟩
      refine ⟨c, meth, R_ro, hcid, hhl, hkl, hmethNe,
        inter_ro_empty_of_sep_bytes hd hall hro, hmeth, haead,
        fun rdActx' m1 hinv hp0 hp1 hm1 => ?_⟩
      obtain ⟨m10, hm10All, hm10⟩ := sep_peel_right hm1
      exact hpost m10 m1 hm10All (hmid rdActx' m10 hinv hp0 hp1 hm10)

/-! ## 5. `bsslOpenOutcome` Pure Soundness Helpers -/

public theorem bsslOpenOutcome_err_pos {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {seq : UInt64} {recBs : List UInt8} {al : UInt8}
    (herr : bsslOpenOutcome c keys seq recBs = .err al) : 0 < al.toNat := by
  rcases recBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  all_goals (try dsimp only [bsslOpenOutcome] at herr)
  all_goals (try (injection herr with h; subst h; decide))
  split at herr; · injection herr with h; subst h; decide
  split at herr; · injection herr with h; subst h; decide
  split at herr; · injection herr with h; subst h; decide
  split at herr; · injection herr with h; subst h; decide
  split at herr; · injection herr with h; subst h; decide
  cases ha : tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq)
      [b0, b1, b2, b3, b4] rest with
  | none => rw [ha] at herr; injection herr with h; subst h; decide
  | some inner =>
    rw [ha] at herr; dsimp only at herr
    split at herr; · injection herr with h; subst h; decide
    split at herr; · injection herr with h; subst h; decide
    cases hu : tls13UnpadScanBssl inner with
    | none => rw [hu] at herr; dsimp only at herr; injection herr with h; subst h; decide
    | some res =>
      rcases res with ⟨ct, ty⟩
      rw [hu] at herr; dsimp only at herr
      split at herr; · injection herr with h; subst h; decide
      split at herr; · injection herr with h; subst h; decide
      contradiction

public theorem bsslOpenOutcome_ok_alert_ne_empty {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {seq : UInt64} {recBs content : List UInt8} {ctype : UInt8}
    (hok : bsslOpenOutcome c keys seq recBs = .ok content ctype)
    (hct : ctype = ssl3RtAlert ∨ ctype = ssl3RtHandshake) : 0 < content.length := by
  rcases recBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  all_goals (try dsimp only [bsslOpenOutcome] at hok)
  all_goals (try contradiction)
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  cases ha : tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq)
      [b0, b1, b2, b3, b4] rest with
  | none => rw [ha] at hok; contradiction
  | some inner =>
    rw [ha] at hok; dsimp only at hok
    split at hok; · contradiction
    split at hok; · contradiction
    cases hu : tls13UnpadScanBssl inner with
    | none => rw [hu] at hok; dsimp only at hok; contradiction
    | some res =>
      rcases res with ⟨ct, ty⟩
      rw [hu] at hok; dsimp only at hok
      split at hok; · contradiction
      split at hok; · contradiction
      injection hok with h1 h2; subst ct ty
      rename_i hneEmpty
      have hty : (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) = true := by
        rcases hct with rfl | rfl <;> decide
      have : content.isEmpty = false := by
        cases he : content.isEmpty
        · rfl
        · exact absurd (by simp [hty, he]) hneEmpty
      cases content with
      | nil => simp at this
      | cons _ _ => simp

public theorem bsslOpenOutcome_ok_len_lt {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {seq : UInt64} {recBs content : List UInt8} {ctype : UInt8}
    (hok : bsslOpenOutcome c keys seq recBs = .ok content ctype) :
    content.length < 2 ^ 64 := by
  rcases recBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  all_goals (try dsimp only [bsslOpenOutcome] at hok)
  all_goals (try contradiction)
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  cases ha : tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq)
      [b0, b1, b2, b3, b4] rest with
  | none => rw [ha] at hok; contradiction
  | some inner =>
    rw [ha] at hok; dsimp only at hok
    split at hok; · contradiction
    split at hok; · contradiction
    cases hu : tls13UnpadScanBssl inner with
    | none => rw [hu] at hok; dsimp only at hok; contradiction
    | some res =>
      rcases res with ⟨ct, ty⟩
      rw [hu] at hok; dsimp only at hok
      split at hok; · contradiction
      split at hok; · contradiction
      injection hok with h1 h2; subst ct ty
      have hlen : content.length ≤ inner.length := by
        unfold tls13UnpadScanBssl tls13UnpadScanCT at hu
        dsimp only at hu
        split at hu
        · injection hu with hpair; rw [← (Prod.mk.inj hpair).1]
          simp only [List.length_take]; exact Nat.min_le_right _ _
        · contradiction
      have hinL : inner.length = rest.length - 16 := by
        dsimp only [tls13AeadOpen] at ha
        split at ha
        · cases ha
        · have htk : (rest.take (rest.length - 16)).length = rest.length - 16 :=
            List.length_take_of_le (by omega)
          cases c
          · dsimp only [AesGcm.aes128GcmOpen] at ha; split at ha
            · injection ha with hpt; subst hpt; rw [AesGcm.gctrWithRks_length, htk]
            · cases ha
          · dsimp only [AesGcm.aes256GcmOpen] at ha; split at ha
            · injection ha with hpt; subst hpt; rw [AesGcm.gctrWithRks_length, htk]
            · cases ha
          · dsimp only [ChaChaPoly.aead_chacha20_poly1305_open] at ha; split at ha
            · split at ha
              · injection ha with hpt; subst hpt; rw [ChaChaPoly.chacha20_xor_length, htk]
              · cases ha
            · cases ha
      have hlenEq : rest.length = b3.toNat * 256 + b4.toNat :=
        Classical.byContradiction fun hne => ‹¬ (rest.length != b3.toNat * 256 + b4.toNat) = true›
          (bne_iff_ne.mpr hne)
      have hmaxW : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen) := ‹_›
      dsimp only [bsslMaxEncryptedLen] at hmaxW; omega

#assert_std3 wpRoInd_call_m
#assert_std3 wpRoInd_call_post
#assert_std3 wpRoInd_loop_inv
#assert_std3 wpRoInd_join
#assert_std3 stackalloc_reclaim
#assert_std3 eq_At_to_region_sep
#assert_std3 cell64_to_region_sep
#assert_std3 cell8_to_region_sep
#assert_std3 sep_eq_m_elim
#assert_std3 bv64_add_sext0
#assert_std3 mem_inter_empty_iff
#assert_std3 nullReserved_of_sep_eq_l
#assert_std3 stackalloc_ptr_ne_zero
#assert_std3 bytes2_at_cells
#assert_std3 bytes6_at_cells
#assert_std3 bytes7_at_cells
#assert_std3 region_to_bytes6
#assert_std3 region_to_bytes7
#assert_std3 region_to_cell64
#assert_std3 tls13BothRo_cert_verify_labels
#assert_std3 bytesReadable_of_sep
#assert_std3 bytesReadable_subslice
#assert_std3 load_byte_of_bytesReadable
#assert_std3 cwReadU16Bv_toNat
#assert_std3 cwReadU24Bv_toNat
#assert_std3 call_cw_read_u16
#assert_std3 call_cw_read_u24
#assert_std3 recBuffersAlias_false_of_disjoint
#assert_std3 hsPtr_add_ne_zero
#assert_std3 bsslTls13FailClosedSpec_frame_stack
#assert_std3 cwFailSpec_frame_stack
#assert_std3 bsslTls13FailEmitSpec_frame_stack
#assert_std3 bsslTls13RotateTrafficKeySpec_frame_stack
#assert_std3 bsslTls13SendKeyUpdateSpec_frame_stack
#assert_std3 cwHandleHsCtrlSpec_frame_stack
#assert_std3 bsslOpenOutcome_err_pos
#assert_std3 bsslOpenOutcome_ok_alert_ne_empty
#assert_std3 bsslOpenOutcome_ok_len_lt

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
