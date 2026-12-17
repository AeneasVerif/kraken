/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CertModeBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk2
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Crp
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
/-!
# Shared `LIA1` (`Cutsat`) Sub-Checker & Core Entry WP Proofs (`Cpc.CheckCore.Proofs.Sub.Cutsat`)
FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`) for the final 4 C0
functions of `Cpc.CheckCore.Src.SubAcCrpLia`:
1. `cpc_match_lia_cutsat_atom_wp` (`cpcMatchLiaCutsatAtomSpec`)
2. `cpc_check_sub_lia_cutsat_wp` (`cpcCheckSubLiaCutsatSpec`)
3. `cpc_check_phase1_core_bytes_wp` (`cpcCheckPhase1CoreBytesSpec`)
4. `cpc_check_sundance_core_bytes_wp` (`cpcCheckSundanceCoreBytesSpec`)
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.Cutsat
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
local fc_recipe! cs_ok_ (e) := "
  fsteps_straight; refine wp_jnz_split' (fun _ => by fsteps_straight; exact $e) (fun _ => ?_)"
private theorem cs_ld_sh0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m) (ha : a.val = p)
    (hk : wp Γ Q X (k sh.opc_flags) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [sh.toBytes_length]; decide)
    (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags hk
private theorem cs_ld_sh_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {sh : CpcStepHdr} {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 16)
    (hsl : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [sh.toBytes_length]; exact ho)
    (by rw [sh.toBytes_length]; decide) hsl hk

/-! ## 1. Pure `Nat`/`Int`, `Cutsat` Word-Stream, Accumulator, & Memory Helpers -/
private theorem cs_sub_lt_succ {n a : Nat} (h : a < n) : n - (a + 1) < n - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem cs_eq_of_lt_succ {i j : Nat} (h1 : i < j + 1) (h2 : ¬ i < j) : i = j :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem cs_add2_mul2 (a b : Nat) : a + 2 + 2 * b = a + 2 * (b + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 2 (2 * b), ← Nat.add_assoc]
private theorem cs_sub_succ_eq {a b : Nat} (h : b < a) : a - b = (a - (b + 1)) + 1 := by
  have h1 : a - (b + 1) + (b + 1) = a := Nat.sub_add_cancel (Nat.succ_le_of_lt h)
  have h2 : a - (b + 1) + 1 + b = a := by rw [Nat.add_right_comm]; exact h1
  exact Nat.eq_sub_of_add_eq h2 |>.symm
private theorem cs_mul8_add_lt {base len i len_tot : Nat} (h : base + 8 * len ≤ len_tot)
    (hi : i < len) : base + 8 * i + 8 ≤ len_tot := by
  have h1 : 8 * i + 8 = 8 * (i + 1) := (Nat.mul_add 8 i 1).symm; rw [Nat.add_assoc, h1]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hi)) base) h
private theorem cs_mul8_lt64 {a b c : Nat} (hb : b + 8 * a ≤ c) (hc : c < 2 ^ 64) :
    8 * a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ b) hb) hc
private theorem cs_sub_toInt_exact {a b : BitVec 64}
    (ha1 : -0x10000000000000 < a.toInt) (ha2 : a.toInt < 0x10000000000000)
    (hb1 : -0x10000000000000 < b.toInt) (hb2 : b.toInt < 0x10000000000000) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hlo : -4611686018427387904 ≤ a.toInt - b.toInt := by
    have h1 := Int.sub_lt_sub_right ha1 b.toInt
    have h2 := Int.sub_lt_sub_left hb2 (-0x10000000000000 : Int)
    exact Int.le_of_lt (Int.lt_trans (by decide) (Int.lt_trans h2 h1))
  have hhi : a.toInt - b.toInt < 4611686018427387904 := by
    have h1 := Int.sub_lt_sub_right ha2 b.toInt
    have h2 := Int.sub_lt_sub_left hb1 (0x10000000000000 : Int)
    exact Int.lt_trans (Int.lt_trans h1 h2) (by decide)
  exact bv64_sub_toInt_exact hlo hhi
private theorem cs_add_mul2_add2 (a b : Nat) : a + 2 * b + 2 = a + 2 * (b + 1) := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
private theorem cs_int_cancel_mul (a b c d bv : Int) (h : a + b = c) :
    a + (-d) * bv + (b + d * bv) = c := by
  have h0 : (-d) * bv + d * bv = 0 := by rw [← Int.add_mul, Int.add_left_neg, Int.zero_mul]
  rw [Int.add_assoc a, ← Int.add_assoc ((-d) * bv), Int.add_comm ((-d) * bv) b,
    Int.add_assoc b, h0, Int.add_zero]; exact h
private theorem cs_int_sub_add_cancel (a b c d : Int) :
    a + (1 : Int) * b + (-1 : Int) * c + (-d) + d = a + b - c := by
  rw [Int.one_mul, Int.neg_mul, Int.one_mul, Int.add_assoc, Int.add_left_neg, Int.add_zero,
    ← Int.sub_eq_add_neg]
private theorem cs_work_scr_fit {workPtr workLen : BitVec 64} {scrOff : Nat}
    (hwFit : workPtr.toNat + workLen.toNat < 2 ^ 64) (hscrLe : scrOff ≤ workLen.toNat) :
    (workPtr + BitVec.ofNat 64 scrOff).toNat + (workLen.toNat - scrOff) < 2 ^ 64 := by
  have hlt := Nat.lt_of_le_of_lt hscrLe workLen.isLt
  have hsum : workPtr.toNat + scrOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hscrLe _) hwFit
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum,
    Nat.add_assoc, Nat.add_sub_of_le hscrLe]; exact hwFit
private theorem bytesOf_i64_eq_bytes64_cs :
    ∀ ws : List (BitVec 64), bytesOf (t := i64) ws = bytes64 ws
  | [] => rfl
  | w :: ws => by
    change Int.toBytes 8 w.toInt ++ bytesOf (t := i64) ws =
      Int.toBytes 8 w.toInt ++ bytes64 ws
    rw [bytesOf_i64_eq_bytes64_cs ws]
private theorem lia_mem_pack {in0Ptr certPtr workPtr lpPtr lcPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {ws : CpcWork}
    {auxOff lpOff lpLen lcOff lcLen swLen remScr : Nat} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hlpPtr : lpPtr = certPtr + BitVec.ofNat 64 (auxOff + lpOff))
    (hlcPtr : lcPtr = certPtr + BitVec.ofNat 64 (auxOff + lcOff))
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hlcEnd : auxOff + lcOff + lcLen ≤ cert.length)
    (hdisj : lpOff + lpLen ≤ lcOff ∨ lcOff + lcLen ≤ lpOff)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64)
    (hswLe : swLen ≤ remScr)
    (hm1 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m1) :
    let pb := (cert.drop (auxOff + lpOff)).take lpLen
    let cb := (cert.drop (auxOff + lcOff)).take lcLen
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ Rlia : Mem 64 → Prop,
      pb.length = lpLen ∧ cb.length = lcLen ∧
      (bytes lpPtr pb ⋆ bytes lcPtr cb ⋆ region scrBase swLen ⋆ Rlia) m1 ∧
      ∀ mF : Mem 64,
        (bytes lpPtr pb ⋆ bytes lcPtr cb ⋆ region scrBase swLen ⋆ Rlia) mF →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mF := by
  dsimp only; let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hdisj' : lcLen = 0 ∨ lpOff + lpLen ≤ lcOff ∨ lcOff + lcLen ≤ lpOff := Or.inr hdisj
  obtain ⟨hpbL, hcbL, wb, Rsub, hwbL, hmWb, hUnf⟩ := cpc_sub_aux_two_spans_ok
    hlpPtr hlcPtr hlpEnd hlcEnd hdisj' hcertFit hscrFit hswLe hm1
  have hswFit : swLen ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hswLe (Nat.le_add_left _ _)) hscrFit)
  refine ⟨Rsub, hpbL, hcbL, ?_, fun mF hmF => ?_⟩
  · have hreg : ∀ m', bytes scrBase wb m' → region scrBase swLen m' :=
      fun _ h => hwbL ▸ bytes_to_region h
    sep_frame hmWb using [hreg]
  · have hregF : (region scrBase swLen ⋆
        (bytes lpPtr (sliceBytes cert (auxOff + lpOff) lpLen) ⋆
         bytes lcPtr (sliceBytes cert (auxOff + lcOff) lcLen) ⋆ Rsub)) mF := by fperm hmF
    obtain ⟨wb', hwb'L, hmBa⟩ := region_to_byteArr_frame hswFit hregF
    have hmWb' := byteArr_to_bytes_frame (hwb'L ▸ hswFit) hmBa
    exact hUnf wb' mF hwb'L (by fperm hmWb')
private theorem parseTermsW_len (ws : List (BitVec 64)) :
    ∀ (off n : Nat), (Cutsat.parseTermsW ws off n).length = n
  | _, 0 => rfl
  | off, n + 1 => by simp [Cutsat.parseTermsW, parseTermsW_len ws (off + 2) n]
private theorem parseTermsW_getElem (ws : List (BitVec 64)) :
    ∀ (off n j : Nat) (hj : j < n),
      (Cutsat.parseTermsW ws off n)[j]'(by rw [parseTermsW_len]; exact hj) =
        ((ws.getD (off + 2 * j) 0#64).toNat, (ws.getD (off + 2 * j + 1) 0#64).toInt)
  | _, 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | off, n + 1, 0, _ => by simp [Cutsat.parseTermsW]
  | off, n + 1, j + 1, hj => by
    simp only [Cutsat.parseTermsW, List.getElem_cons_succ,
      parseTermsW_getElem ws (off + 2) n j (Nat.lt_of_succ_lt_succ hj)]
    rw [cs_add2_mul2]
private theorem parseTermsW_subslice (ws : List (BitVec 64)) (posW nt : Nat) :
    ∀ (k rem : Nat), k + rem = nt → posW + 3 + 2 * nt ≤ ws.length →
      Cutsat.parseTermsW ((ws.drop posW).take (3 + 2 * nt)) (3 + 2 * k) rem =
        Cutsat.parseTermsW ws (posW + 3 + 2 * k) rem
  | _, 0, _, _ => rfl
  | k, rem + 1, hsum, hbnd => by
    let sub := (ws.drop posW).take (3 + 2 * nt)
    have hlt2k : 2 * k + 1 < 2 * nt := by
      have hk1 : k + 1 ≤ nt := hsum ▸ Nat.add_le_add_left (Nat.succ_le_of_lt (Nat.succ_pos rem)) k
      have hm := Nat.mul_le_mul_left 2 hk1; rw [Nat.mul_add, Nat.mul_one] at hm
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hm
    have h0 : sub.getD (3 + 2 * k) 0#64 = ws.getD (posW + 3 + 2 * k) 0#64 := by
      dsimp [sub]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (Nat.add_lt_add_left (Nat.lt_of_succ_lt hlt2k) 3),
        List.getElem?_drop, Nat.add_assoc]
    have h1 : sub.getD (3 + 2 * k + 1) 0#64 = ws.getD (posW + 3 + 2 * k + 1) 0#64 := by
      dsimp [sub]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hlt2k 3),
        List.getElem?_drop, Nat.add_assoc posW, Nat.add_assoc posW]
    unfold Cutsat.parseTermsW; dsimp only
    rw [h0, h1, cs_add_mul2_add2 3 k, cs_add_mul2_add2 (posW + 3) k,
      parseTermsW_subslice ws posW nt (k + 1) rem (by rw [Nat.add_right_comm]; exact hsum) hbnd]
private theorem parseHypsW_one_inv {hypWs : List (BitVec 64)} {nVars : Nat} {h : Cutsat.LiaHyp}
    (hp : Cutsat.parseHypsW hypWs nVars 0 1 = some ([h], hypWs.length)) :
    let hw0 := hypWs.getD 0 0#64; let nt := hw0.toNat / 256
    hypWs.length = 3 + 2 * nt ∧
    h = ⟨hw0.toNat % 256, (hypWs.getD 2 0#64).toNat, (hypWs.getD 1 0#64).toInt,
         Cutsat.parseTermsW hypWs 3 nt⟩ ∧
    (∀ p ∈ h.terms, p.1 < nVars) := by
  dsimp only; unfold Cutsat.parseHypsW at hp
  rcases cpc_ite_else_none_inv hp with ⟨_, hp⟩; dsimp only at hp
  rcases cpc_ite_else_none_inv hp with ⟨_, hp⟩; (try dsimp only at hp)
  rcases cpc_ite_else_none_inv hp with ⟨hall, hp⟩
  simp only [Cutsat.parseHypsW, Nat.zero_add, Option.some.injEq, Prod.mk.injEq,
    List.cons.injEq, and_true] at hp
  rcases hp with ⟨rfl, hlen⟩
  refine ⟨hlen.symm, rfl, fun p hpMem => ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp hall p hpMem)
private theorem parseHypsW_len (ws : List (BitVec 64)) (nVars : Nat) :
    ∀ (off n : Nat) (hs : List Cutsat.LiaHyp) (endOff : Nat),
      Cutsat.parseHypsW ws nVars off n = some (hs, endOff) → hs.length = n
  | _, 0, hs, _, hp => by
    simp only [Cutsat.parseHypsW, Option.some.injEq, Prod.mk.injEq] at hp; rw [← hp.1]; rfl
  | off, n + 1, hs, endOff, hp => by
    unfold Cutsat.parseHypsW at hp
    rcases cpc_ite_else_none_inv hp with ⟨_, hp⟩; dsimp only at hp
    rcases cpc_ite_else_none_inv hp with ⟨_, hp⟩; (try dsimp only at hp)
    rcases cpc_ite_else_none_inv hp with ⟨_, hp⟩
    cases hrec : Cutsat.parseHypsW ws nVars
        (off + 3 + 2 * ((ws.getD off 0#64).toNat / 256)) n with
    | none => rw [hrec] at hp; cases hp
    | some pr =>
      rcases pr with ⟨rest, eo⟩
      rw [hrec] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
      rw [← hp.1, List.length_cons, parseHypsW_len ws nVars _ n rest eo hrec]
private theorem parseHypsW_step {P : Prop} {ws : List (BitVec 64)} {nVars posW rem endOff : Nat}
    {remHyps : List Cutsat.LiaHyp}
    (hp : Cutsat.parseHypsW ws nVars posW (rem + 1) = some (remHyps, endOff))
    (hk : let nt := (ws.getD posW 0#64).toNat / 256
      posW + 3 ≤ ws.length → posW + 3 + 2 * nt ≤ ws.length →
      ∀ (h : Cutsat.LiaHyp) (tailHyps : List Cutsat.LiaHyp),
        remHyps = h :: tailHyps →
        Cutsat.parseHypsW ((ws.drop posW).take (3 + 2 * nt)) nVars 0 1 = some ([h], 3 + 2 * nt) →
        Cutsat.parseHypsW ws nVars (posW + 3 + 2 * nt) rem = some (tailHyps, endOff) → P) : P := by
  unfold Cutsat.parseHypsW at hp
  rcases cpc_ite_else_none_inv hp with ⟨h3, hp⟩; dsimp only at hp ⊢
  rcases cpc_ite_else_none_inv hp with ⟨hcnd, hp⟩; (try dsimp only at hp)
  rcases cpc_ite_else_none_inv hp with ⟨hall, hp⟩
  cases hrec : Cutsat.parseHypsW ws nVars
      (posW + 3 + 2 * ((ws.getD posW 0#64).toNat / 256)) rem with
  | none => rw [hrec] at hp; cases hp
  | some pr =>
    rcases pr with ⟨tailHyps, eo⟩
    rw [hrec] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨hremEq, heoEq⟩; subst hremEq heoEq
    let nt := (ws.getD posW 0#64).toNat / 256; let sub := (ws.drop posW).take (3 + 2 * nt)
    have hsubL : sub.length = 3 + 2 * nt := by
      dsimp [sub]; rw [List.length_take, List.length_drop, Nat.min_eq_left
        (Nat.le_sub_of_add_le' (Nat.add_assoc posW 3 _ ▸ hcnd.2.2))]
    have hgd : ∀ i < 3, sub.getD i 0#64 = ws.getD (posW + i) 0#64 := fun i hi => by
      dsimp [sub]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right 3 _)), List.getElem?_drop]
    have htermsEq : Cutsat.parseTermsW sub 3 nt = Cutsat.parseTermsW ws (posW + 3) nt := by
      simpa using parseTermsW_subslice ws posW nt 0 nt (Nat.zero_add nt) hcnd.2.2
    refine hk h3 hcnd.2.2 _ tailHyps rfl ?_ hrec
    unfold Cutsat.parseHypsW
    have h0_3 : 0 + 3 ≤ sub.length := hsubL ▸ Nat.le_add_right 3 _
    rw [ite_eq_left h0_3]; (try dsimp only)
    have hcndSub : (ws.getD posW 0#64).toNat % 256 ≤ 2 ∧
        ((ws.getD posW 0#64).toNat % 256 = 2 → 0 < (ws.getD (posW + 2) 0#64).toNat) ∧
        0 + 3 + 2 * nt ≤ sub.length := ⟨hcnd.1, hcnd.2.1, hsubL ▸ Nat.le_refl _⟩
    rw [show sub.getD 0 0#64 = ws.getD posW 0#64 by simpa using hgd 0 (by decide),
      hgd 1 (by decide), hgd 2 (by decide), ite_eq_left hcndSub]; (try dsimp only)
    rw [htermsEq, ite_eq_left hall]; simp only [Cutsat.parseHypsW, Nat.zero_add, nt]
private theorem evalTermsList_append_single (ctx : Int.Internal.Linear.Context) (c : Int)
    (ts : List (Nat × Int)) (v : Nat) (k : Int) :
    Cutsat.evalTermsList ctx c (ts ++ [(v, k)]) =
      Cutsat.evalTermsList ctx c ts + k * ctx.get v := by
  induction ts with
  | nil => simp only [List.nil_append, Cutsat.evalTermsList]; exact Int.add_comm ..
  | cons p rest ih =>
    rcases p with ⟨v0, k0⟩
    simp only [List.cons_append, Cutsat.evalTermsList, ih, Int.add_assoc]

/-! ## 2. Pure Accumulator Lemmas & `cpc_match_lia_cutsat_atom_wp` -/
private theorem list_sum_map_range_zero :
    ∀ (n : Nat) (g : Nat → Int), (∀ k < n, g k = 0) → ((List.range n).map g).sum = 0
  | 0, _, _ => rfl
  | n + 1, g, h => by
    rw [List.range_succ, List.map_append, List.sum_append,
      list_sum_map_range_zero n g (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h n (Nat.lt_succ_self n)]
    rfl
private theorem list_map_range_congr (n : Nat) {f g : Nat → Int} (h : ∀ k < n, f k = g k) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun k hk => h k (List.mem_range.mp hk)
private theorem list_sum_map_range_add_at (g : Nat → Int) :
    ∀ (n k0 : Nat) (δ : Int), k0 < n →
      ((List.range n).map fun k => if k = k0 then g k + δ else g k).sum =
        ((List.range n).map g).sum + δ
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k0, δ, hk => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    by_cases hkn : k0 = n
    · subst hkn
      rw [list_map_range_congr k0 (g := g) (fun k hk' => by simp [Nat.ne_of_lt hk'])]
      simp only [↓reduceIte, Int.add_assoc]
    · rw [list_sum_map_range_add_at g n k0 δ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn)]
      simp only [Ne.symm hkn, ↓reduceIte, Int.add_right_comm]
private theorem laei_zero_cs (varVal : Nat → Int) {acc : List Int}
    (h0 : 0 < acc.length) (hz : ∀ i < acc.length, acc.getD i 0 = 0) :
    linAccEvalInt varVal acc = 0 := by
  unfold linAccEvalInt
  rw [hz 0 h0, list_sum_map_range_zero _ _ fun k hk => by
    rw [hz (k + 1) (Nat.add_lt_of_lt_sub hk), Int.zero_mul]]
  rfl
private theorem laei_add0_cs (varVal : Nat → Int) {acc : List Int} {d : Int}
    (h0 : 0 < acc.length) :
    linAccEvalInt varVal (acc.set 0 (acc.getD 0 0 + d)) = linAccEvalInt varVal acc + d := by
  unfold linAccEvalInt
  rw [List.length_set, cpc_list_getD_set_self _ _ 0 h0,
    list_map_range_congr _ (fun k _ => by
      rw [cpc_list_getD_set_ne _ _ 0 (Nat.succ_ne_zero k).symm]), Int.add_right_comm]
private theorem laei_addV_cs (varVal : Nat → Int) {acc : List Int} {v : Nat} {d : Int}
    (hv1 : 1 ≤ v) (hvLt : v < acc.length) :
    linAccEvalInt varVal (acc.set v (acc.getD v 0 + d)) =
      linAccEvalInt varVal acc + d * varVal v := by
  unfold linAccEvalInt
  rw [List.length_set, cpc_list_getD_set_ne _ _ 0 (Nat.ne_of_gt hv1)]
  let g : Nat → Int := fun k => acc.getD (k + 1) 0 * varVal (k + 1)
  have hvs : v - 1 + 1 = v := Nat.sub_add_cancel hv1
  have hvSubLt : v - 1 < acc.length - 1 := Nat.sub_lt_sub_right hv1 hvLt
  rw [list_map_range_congr (acc.length - 1)
      (g := fun k => if k = v - 1 then g k + d * varVal v else g k)
      (fun k _ => by
        by_cases hkv : k = v - 1 <;> simp only [hkv, ↓reduceIte] <;> dsimp only [g]
        · rw [hvs, cpc_list_getD_set_self _ _ 0 hvLt, Int.add_mul]
        · have hne : v ≠ k + 1 := fun he => hkv (by rw [he, Nat.add_sub_cancel])
          rw [cpc_list_getD_set_ne _ _ 0 hne]),
    list_sum_map_range_add_at g (acc.length - 1) (v - 1) (d * varVal v) hvSubLt]
  dsimp only [g]; rw [Int.add_assoc]
private theorem wp_load_acc64_cs {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X (.load i64 a k) m := by
  have hgd : xs.getD i 0#64 = xs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hgd] at hk
  exact FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i64) (by decide) hi hm) hk
private abbrev CsAccMem (p0 pC pW pS : BitVec 64) (in0 cert : List UInt8)
    (st : CpcState) (nv1 scrLen : Nat) (accWs : List (BitVec 64))
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
    array (t := i64) pS accWs ⋆
    region (pS + BitVec.ofNat 64 (8 * nv1)) (scrLen - 8 * nv1) ⋆ F
private theorem cs_mem_of_reg {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nv1 scrLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hscr : 8 * nv1 + 64 ≤ scrLen) (hfit : pS.toNat + scrLen < 2 ^ 64)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ F) m) :
    ∃ accWs : List (BitVec 64), accWs.length = nv1 ∧
      CsAccMem p0 pC pW pS in0 cert st nv1 scrLen accWs F m := by
  have hreg : (region pS scrLen ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F)) m := by fperm hm
  have hle : 8 * nv1 ≤ scrLen := Nat.le_trans (Nat.le_add_right _ 64) hscr
  have hscr64 : scrLen ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  obtain ⟨accWs, hlen, hm1⟩ := region_carve_array64_frame (cnt := nv1) hle hscr64 hreg
  rw [array64_eq_array] at hm1; exact ⟨accWs, hlen, by fperm [CsAccMem] hm1⟩
private theorem cs_mem_to_reg {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nv1 scrLen : Nat} {accWs : List (BitVec 64)} {F : Mem 64 → Prop}
    {m : Mem 64} (hscr : 8 * nv1 + 64 ≤ scrLen) (hfit : pS.toNat + scrLen < 2 ^ 64)
    (haL : accWs.length = nv1)
    (hm : CsAccMem p0 pC pW pS in0 cert st nv1 scrLen accWs F m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ F) m := by
  have hle : 8 * nv1 ≤ scrLen := Nat.le_trans (Nat.le_add_right _ 64) hscr
  have hscr64 : scrLen ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have h2 : ((region pS (8 * nv1) ⋆
      region (pS + BitVec.ofNat 64 (8 * nv1)) (scrLen - 8 * nv1)) ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F)) m := by
    unfold CsAccMem at hm; rw [← array64_eq_array] at hm
    sep_frame hm; exact fun _ h => array64_to_region_len haL (Nat.le_trans hle hscr64) h
  rw [region_merge_of_sum (n := scrLen) rfl (Nat.add_sub_of_le hle) hscr64] at h2
  fperm h2
private theorem cs_mem_focus_arr {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nv1 scrLen : Nat} {accWs : List (BitVec 64)} {F : Mem 64 → Prop}
    {m : Mem 64} :
    CsAccMem p0 pC pW pS in0 cert st nv1 scrLen accWs F m ↔
      (array (t := i64) pS accWs ⋆
        (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
          region (pS + BitVec.ofNat 64 (8 * nv1)) (scrLen - 8 * nv1) ⋆ F)) m :=
  ⟨fun h => by fperm [CsAccMem] h, fun h => by fperm [CsAccMem] h⟩
private theorem cmp_rhs_int_of_rawDagCtx {wfMode : WfMode} {p0 pC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har : nr.ar = .inline2)
    (ha0Int : (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int)
    {op : NodeOp} (ho : nr.op = op.toUInt16)
    (hcmp : op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt ∨ op = .eq) :
    (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .int :=
  (cmp_rhs_sort_of_rawDagCtx hctx hnid hnr har ho
    (by rcases hcmp with h | h | h | h | h <;> simp [h])).trans ha0Int
private def CsRelPred (d : DagView) (nr : NodeRec) (effNeg : Bool) :
    Tup Val [i32, i32, i32] → Prop := fun x =>
  let rB := x.1; let aB := x.2.1; let bB := x.2.2.1
  (UInt32.ofBitVec aB = nr.a0 ∨ UInt32.ofBitVec aB = nr.a1) ∧
  (UInt32.ofBitVec bB = nr.a0 ∨ UInt32.ofBitVec bB = nr.a1) ∧
  d.nodeSortExt nr.a1.toNat = .int ∧
  ((nr.op = NodeOp.intLe.toUInt16 ∧
      ((effNeg = false ∧ rB.toNat = 0 ∧ UInt32.ofBitVec aB = nr.a0 ∧ UInt32.ofBitVec bB = nr.a1) ∨
       (effNeg = true ∧ rB.toNat = 1 ∧ UInt32.ofBitVec aB = nr.a1 ∧ UInt32.ofBitVec bB = nr.a0))) ∨
   (nr.op = NodeOp.intLt.toUInt16 ∧
      ((effNeg = false ∧ rB.toNat = 1 ∧ UInt32.ofBitVec aB = nr.a0 ∧ UInt32.ofBitVec bB = nr.a1) ∨
       (effNeg = true ∧ rB.toNat = 0 ∧ UInt32.ofBitVec aB = nr.a1 ∧ UInt32.ofBitVec bB = nr.a0))) ∨
   (nr.op = NodeOp.intGe.toUInt16 ∧
      ((effNeg = false ∧ rB.toNat = 0 ∧ UInt32.ofBitVec aB = nr.a1 ∧ UInt32.ofBitVec bB = nr.a0) ∨
       (effNeg = true ∧ rB.toNat = 1 ∧ UInt32.ofBitVec aB = nr.a0 ∧ UInt32.ofBitVec bB = nr.a1))) ∨
   (nr.op = NodeOp.intGt.toUInt16 ∧
      ((effNeg = false ∧ rB.toNat = 1 ∧ UInt32.ofBitVec aB = nr.a1 ∧ UInt32.ofBitVec bB = nr.a0) ∨
       (effNeg = true ∧ rB.toNat = 0 ∧ UInt32.ofBitVec aB = nr.a0 ∧ UInt32.ofBitVec bB = nr.a1))) ∨
   (nr.op = NodeOp.eq.toUInt16 ∧ effNeg = false ∧ rB.toNat = 2 ∧
      UInt32.ofBitVec aB = nr.a0 ∧ UInt32.ofBitVec bB = nr.a1))
private def CsTightPred (h : Cutsat.LiaHyp) (relBv : Val i32) : Tup Val [i32] → Prop := fun x =>
  (x.1 = 0#32 ∨ x.1 = 1#32) ∧
  ((h.kind = 0 ∧ ((relBv.toNat = 1 ∧ x.1.toNat = 1) ∨
      ((relBv.toNat = 0 ∨ relBv.toNat = 2) ∧ x.1.toNat = 0))) ∨
   (h.kind = 1 ∧ relBv.toNat = 2 ∧ x.1.toNat = 0))
private theorem cutsat_holds_of_acc_zero {d : DagView} {vmapTids : List UInt32}
    {h : Cutsat.LiaHyp} {atomTid curTid : Nat} {effNeg neg : Bool}
    {nr : NodeRec} {nVars rel tight : Nat} {aTid bTid : UInt32} {accF : List (BitVec 64)}
    (hvmapLen : vmapTids.length = nVars)
    (haFL : accF.length = nVars + 1) (hzF : ∀ i < nVars + 1, accF.getD i 0#64 = 0#64)
    (hvars : ∀ p ∈ h.terms, p.1 < nVars)
    (hunw : (curTid = atomTid ∧ effNeg = neg) ∨
      (∃ inner, subUnwrapNot? d atomTid = some inner ∧ inner ≠ noneId ∧
        curTid = inner.toNat ∧ effNeg = !neg))
    (hcurLt : curTid < d.nNodes) (hnr : d.nodeRec? curTid = some nr) (har2 : nr.ar = .inline2)
    (ha0S : d.nodeSortExt nr.a0.toNat = .int) (ha1S : d.nodeSortExt nr.a1.toNat = .int)
    (hcmp :
      (nr.op = NodeOp.intLe.toUInt16 ∧ ((effNeg = false ∧ rel = 0 ∧ aTid = nr.a0 ∧ bTid = nr.a1) ∨
        (effNeg = true ∧ rel = 1 ∧ aTid = nr.a1 ∧ bTid = nr.a0))) ∨
      (nr.op = NodeOp.intLt.toUInt16 ∧ ((effNeg = false ∧ rel = 1 ∧ aTid = nr.a0 ∧ bTid = nr.a1) ∨
        (effNeg = true ∧ rel = 0 ∧ aTid = nr.a1 ∧ bTid = nr.a0))) ∨
      (nr.op = NodeOp.intGe.toUInt16 ∧ ((effNeg = false ∧ rel = 0 ∧ aTid = nr.a1 ∧ bTid = nr.a0) ∨
        (effNeg = true ∧ rel = 1 ∧ aTid = nr.a0 ∧ bTid = nr.a1))) ∨
      (nr.op = NodeOp.intGt.toUInt16 ∧ ((effNeg = false ∧ rel = 1 ∧ aTid = nr.a1 ∧ bTid = nr.a0) ∨
        (effNeg = true ∧ rel = 0 ∧ aTid = nr.a0 ∧ bTid = nr.a1))) ∨
      (nr.op = NodeOp.eq.toUInt16 ∧ effNeg = false ∧ rel = 2 ∧ aTid = nr.a0 ∧ bTid = nr.a1))
    (htightOk :
      (h.kind = 0 ∧ ((rel = 1 ∧ tight = 1) ∨ ((rel = 0 ∨ rel = 2) ∧ tight = 0))) ∨
      (h.kind = 1 ∧ rel = 2 ∧ tight = 0))
    (hsum : ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
      IsIntHom d ival →
      (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
      linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (accF.map BitVec.toInt) +
        Cutsat.evalTermsList ctx h.const h.terms =
        (if tight = 1 then (1 : Int) else 0) + ival aTid.toNat - ival bTid.toNat) :
    DagAtomImpliesCutsatHyp d vmapTids neg atomTid h := by
  have hzInt : ∀ i < (accF.map BitVec.toInt).length, (accF.map BitVec.toInt).getD i 0 = 0 := by
    intro i hi; simp only [List.length_map, haFL] at hi
    rw [show (0 : Int) = (0#64 : BitVec 64).toInt from rfl,
      cpc_list_getD_map BitVec.toInt accF i 0#64, hzF i hi]
  refine ⟨fun p hp => by rw [hvmapLen]; exact hvars p hp, fun ival ctx hih hctxV => ?_⟩
  have hopOk : IsIntCmpOp nr.op := by
    rcases hcmp with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [IsIntCmpOp, h1]
  refine ⟨curTid, effNeg, nr, hunw, hcurLt, hnr, har2, ha0S, ha1S, hopOk, fun hAtom => ?_⟩
  have hden := hsum ival ctx hih hctxV
  rw [laei_zero_cs _ (by simp [haFL]) hzInt, Int.zero_add] at hden
  have hrel : (rel = 0 ∧ ival aTid.toNat ≤ ival bTid.toNat) ∨
      (rel = 1 ∧ ival aTid.toNat < ival bTid.toNat) ∨
      (rel = 2 ∧ ival aTid.toNat = ival bTid.toNat) := by
    rcases hcmp with
      ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨hop, rfl, rfl, rfl, rfl⟩ <;> (
      simp [hop, NodeOp.toUInt16, Int.not_le, Int.not_lt] at hAtom
      first | exact Or.inl ⟨rfl, hAtom⟩ | exact Or.inr (Or.inl ⟨rfl, hAtom⟩)
            | exact Or.inr (Or.inr ⟨rfl, hAtom⟩))
  have sub_nonpos : ∀ {x y : Int}, x ≤ y → x - y ≤ 0 := fun {x y} h =>
    Int.sub_self y ▸ Int.sub_le_sub_right h y
  unfold Cutsat.LiaHyp.holds; dsimp only
  rcases htightOk with ⟨hk0, ⟨rfl, rfl⟩ | ⟨hr02, rfl⟩⟩ | ⟨hk1, rfl, rfl⟩
  · rw [hk0, hden]; simp only [↓reduceIte]
    rcases hrel with ⟨hr, _⟩ | ⟨_, hlt⟩ | ⟨hr, _⟩ <;>
      first | cases hr | exact sub_nonpos (Int.add_comm 1 _ ▸ hlt)
  · rw [hk0, hden]; simp only [show (0 = 1) ↔ False by decide, ↓reduceIte, Int.zero_add]
    rcases hr02 with rfl | rfl <;> rcases hrel with ⟨hr, hle⟩ | ⟨hr, _⟩ | ⟨hr, heq⟩ <;>
      first | exact absurd hr (by decide) | exact sub_nonpos hle
            | exact sub_nonpos (Int.le_of_eq heq)
  · rw [hk1, hden]; simp only [show (1 = 0) ↔ False by decide, show (0 = 1) ↔ False by decide,
      ↓reduceIte, Int.zero_add]
    rcases hrel with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨_, heq⟩ <;>
      first | cases hr | exact Int.sub_eq_zero.mpr heq
private theorem cs_cmp_op_rhs_int (op : NodeOp) {wfMode : WfMode} {p0 pC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har : nr.ar = .inline2)
    (ha0Int : (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int)
    {rawOpAr : BitVec 32} (hopRaw : (rawOpAr &&& 65535).toNat = nr.op.toNat)
    {k : BitVec 32} (hdec : rawOpAr &&& 65535#32 = k)
    (hw : k.toNat = op.toUInt16.toNat)
    (hcmp : op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt ∨ op = .eq) :
    nr.op = op.toUInt16 ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .int := by
  have ho : nr.op = op.toUInt16 := by
    have h1 := congrArg BitVec.toNat hdec
    change (rawOpAr &&& 65535).toNat = k.toNat at h1
    rw [hopRaw, hw] at h1; exact UInt16.toNat_inj.mp h1
  exact ⟨ho, cmp_rhs_int_of_rawDagCtx hctx hnid hnr har ha0Int ho hcmp⟩
local fc_recipe! cs_fwd_rel (hJ hN) := "
  refine wp_join_grp_mem (CsRelPred d nr effNeg)
    (fun xs h' => by fsteps_straight; exact $hJ xs h') fun _ $hN => ?_
  fsteps_straight"
local fc_recipe! step_cs_rel_and_tight := "
  have huA0 : UInt32.ofBitVec (rawNodeRec in0 cert (curBv).toNat).a0 = (nr).a0 := by
    rw [ha0RawEq, UInt32.ofBitVec_toBitVec]
  have huA1 : UInt32.ofBitVec (rawNodeRec in0 cert (curBv).toNat).a1 = (nr).a1 := by
    rw [ha1RawEq, UInt32.ofBitVec_toBitVec]
  have hnegB : ∀ (h0 : negBv = 0#64), effNeg = false := fun h0 => by simp [effNeg, h0]
  have hnegNB : ∀ (hne : negBv ≠ 0#64), effNeg = true := fun hne =>
    Or.elim hneg01 (fun h0 => absurd h0 hne) (fun h1 => by simp [effNeg, h1])
  refine wp_join_grp_mem (ts := [i32, i32, i32]) (CsRelPred d nr effNeg) (fun x hx => ?_)
    (fun _ hJrel => by
      fsteps_straight; refine wp_jnz_split' (fun hopLeB => ?_) (fun _ => ?_)
      · obtain ⟨ho, hs1⟩ := cs_cmp_op_rhs_int .intLe hctx hcurLt hnr har2 ha0S hopRaw
          (of_decide_eq_true hopLeB) rfl (Or.inl rfl)
        frecipe cs_fwd_rel hJrel hJb; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
        · fsteps_straight; exact hJb (0#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
            Or.inl ⟨ho, Or.inl ⟨hnegB (of_decide_eq_true hn0B), rfl, huA0, huA1⟩⟩⟩
        · fsteps_straight; exact hJb (1#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hs1,
            Or.inl ⟨ho, Or.inr ⟨hnegNB (of_decide_eq_false hneB), rfl, huA1, huA0⟩⟩⟩
      · frecipe cs_fwd_rel hJrel hJr1; refine wp_jnz_split' (fun hopLtB => ?_) (fun _ => ?_)
        · obtain ⟨ho, hs1⟩ := cs_cmp_op_rhs_int .intLt hctx hcurLt hnr har2 ha0S hopRaw
            (of_decide_eq_true hopLtB) rfl (Or.inr (Or.inl rfl))
          frecipe cs_fwd_rel hJr1 hJb; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
          · fsteps_straight; exact hJb (1#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
              Or.inr (Or.inl ⟨ho, Or.inl ⟨hnegB (of_decide_eq_true hn0B), rfl, huA0, huA1⟩⟩)⟩
          · fsteps_straight; exact hJb (0#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hs1,
              Or.inr (Or.inl ⟨ho, Or.inr ⟨hnegNB (of_decide_eq_false hneB), rfl, huA1, huA0⟩⟩)⟩
        · frecipe cs_fwd_rel hJr1 hJr2; refine wp_jnz_split' (fun hopGeB => ?_) (fun _ => ?_)
          · obtain ⟨ho, hs1⟩ := cs_cmp_op_rhs_int .intGe hctx hcurLt hnr har2 ha0S hopRaw
              (of_decide_eq_true hopGeB) rfl (Or.inr (Or.inr (Or.inl rfl)))
            frecipe cs_fwd_rel hJr2 hJb; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
            · fsteps_straight; exact hJb (0#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hs1,
                Or.inr (Or.inr (Or.inl ⟨ho,
                  Or.inl ⟨hnegB (of_decide_eq_true hn0B), rfl, huA1, huA0⟩⟩))⟩
            · fsteps_straight; exact hJb (1#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
                Or.inr (Or.inr (Or.inl ⟨ho,
                  Or.inr ⟨hnegNB (of_decide_eq_false hneB), rfl, huA0, huA1⟩⟩))⟩
          · frecipe cs_fwd_rel hJr2 hJr3; refine wp_jnz_split' (fun hopGtB => ?_) (fun _ => ?_)
            · obtain ⟨ho, hs1⟩ := cs_cmp_op_rhs_int .intGt hctx hcurLt hnr har2 ha0S hopRaw
                (of_decide_eq_true hopGtB) rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              frecipe cs_fwd_rel hJr3 hJb; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
              · fsteps_straight; exact hJb (1#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hs1,
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨ho,
                    Or.inl ⟨hnegB (of_decide_eq_true hn0B), rfl, huA1, huA0⟩⟩)))⟩
              · fsteps_straight; exact hJb (0#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨ho,
                    Or.inr ⟨hnegNB (of_decide_eq_false hneB), rfl, huA0, huA1⟩⟩)))⟩
            · fsteps_straight
              refine wp_jnz_split' (fun hopEqB => ?_) (fun _ => by fsteps_straight; exact hret0_m)
              fsteps_straight
              refine wp_jnz_split' (fun hn0B => ?_) (fun _ => by fsteps_straight; exact hret0_m)
              obtain ⟨ho, hs1⟩ := cs_cmp_op_rhs_int .eq hctx hcurLt hnr har2 ha0S hopRaw
                (of_decide_eq_true hopEqB) rfl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              fsteps_straight; exact hJr3 (2#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
                Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨ho, hnegB (of_decide_eq_true hn0B), rfl, huA0, huA1⟩)))⟩)
  rcases x with ⟨relBv, aBv, bBv, ⟨⟩⟩; dsimp only [CsRelPred] at hx
  rcases hx with ⟨haEq, hbEq, ha1S, hcmp⟩
  refine wp_join_grp_mem (ts := [i32]) (CsTightPred h relBv) (fun y hy => ?_)
    (fun _ hJtight => by
      fsteps_straight; refine wp_jnz_split' (fun hk0B => ?_) (fun hkNe0B => ?_)
      · have hk0 : (h).kind = 0 := by
          rw [(hhKindEq)]; exact congrArg BitVec.toNat (of_decide_eq_true hk0B)
        refine wp_join_grp_mem (CsTightPred h relBv)
          (fun xs h' => by fsteps_straight; exact hJtight xs h') fun _ hJt0 => ?_
        fsteps_straight; refine wp_jnz_split' (fun hr1B => ?_) (fun _ => ?_)
        · fsteps_straight; exact hJt0 (1#32, ()) ⟨Or.inr rfl, Or.inl ⟨hk0, Or.inl
            ⟨congrArg BitVec.toNat (of_decide_eq_true hr1B), rfl⟩⟩⟩
        · fsteps_straight; refine wp_jnz_split' (fun _ => ?_) (fun hr0B => ?_)
          · fguard_ok hret0_m => hr2B; fsteps_straight
            exact hJt0 (0#32, ()) ⟨Or.inl rfl, Or.inl ⟨hk0, Or.inr ⟨Or.inr
              (congrArg BitVec.toNat hr2B), rfl⟩⟩⟩
          · fsteps_straight; exact hJt0 (0#32, ()) ⟨Or.inl rfl, Or.inl ⟨hk0, Or.inr ⟨Or.inl
              (congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hr0B)), rfl⟩⟩⟩
      · have hk1 : (h).kind = 1 := by
          have hne : (hkindBv).toNat ≠ 0 := fun hz =>
            (of_decide_eq_false hkNe0B) (BitVec.eq_of_toNat_eq hz)
          rw [(hhKindEq)]
          exact cs_eq_of_lt_succ (Nat.lt_succ_of_le hkindLe1) (fun h => hne (Nat.lt_one_iff.mp h))
        fguard_ok hret0_m => hr2B; fsteps_straight
        exact hJtight (0#32, ()) ⟨Or.inl rfl, Or.inr ⟨hk1, congrArg BitVec.toNat hr2B, rfl⟩⟩)
  rcases y with ⟨tightBv, ⟨⟩⟩; dsimp only [CsTightPred] at hy; rcases hy with ⟨ht01, htightOk⟩"
private theorem wp_cs_sub_and_zero {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {ntVal hypPtr nVarsVal scratchPtr nv1Val in0Ptr certPtr workPtr : Val i64}
    {in0 cert : List UInt8} {st : CpcState} {d : DagView} {vmapTids : List UInt32}
    {hypWs : List (BitVec 64)} {h : Cutsat.LiaHyp} {nVars hypOff scrLen : Nat}
    {rhs : (Nat → Int) → Int} {F : Mem 64 → Prop} {acc4 : List (BitVec 64)} {m4 : Mem 64}
    (hvmapLen : vmapTids.length = nVars) (hntVal : ntVal.toNat = h.terms.length)
    (hnVarsVal : nVarsVal.toNat = nVars) (hnv1Val : nv1Val.toNat = nVars + 1)
    (hhypLenNt : hypWs.length = 3 + 2 * ((hypWs.getD 0 0#64).toNat / 256))
    (htermsLen : h.terms.length = (hypWs.getD 0 0#64).toNat / 256)
    (htermsEq : h.terms = Cutsat.parseTermsW hypWs 3 ((hypWs.getD 0 0#64).toNat / 256))
    (hhypPtr : hypPtr = certPtr + BitVec.ofNat 64 hypOff)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hhypBnd : hypOff + 8 * hypWs.length ≤ cert.length)
    (hhypBo : bytesOf (t := i64) hypWs = (cert.drop hypOff).take (8 * hypWs.length))
    (hscrMin : 8 * (nVars + 1) + 64 ≤ scrLen) (hscrFit : scratchPtr.toNat + scrLen < 2 ^ 64)
    (ha4L : acc4.length = nVars + 1)
    (hm4 : CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st (nVars + 1) scrLen acc4 F m4)
    (hacc4B : ∀ i < nVars + 1,
      -0x10000000000000 < (acc4.getD i 0#64).toInt ∧ (acc4.getD i 0#64).toInt < 0x10000000000000)
    (hsum0 : ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context), IsIntHom d ival →
      (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
      linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc4.map BitVec.toInt) +
        Cutsat.evalTermsList ctx h.const (h.terms.take 0) = rhs ival)
    (hret0_acc : ∀ (accWs : List (BitVec 64)) (m' : Mem 64), accWs.length = nVars + 1 →
      CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st (nVars + 1) scrLen accWs F m' →
      Q (0#64, ()) m')
    (hDone : ∀ (accF : List (BitVec 64)) (mF : Mem 64), accF.length = nVars + 1 →
      CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st (nVars + 1) scrLen accF F mF →
      (∀ i < nVars + 1, accF.getD i 0#64 = 0#64) →
      (∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context), IsIntHom d ival →
        (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (accF.map BitVec.toInt) +
          Cutsat.evalTermsList ctx h.const h.terms = rhs ival) → Q (1#64, ()) mF) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun Js => .cons (fun (p_1 : Tup Val [i64]) =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p_1.1, Arg.var ntVal, ())) fun p =>
        .jnz (Arg.var p.1)
          (.let_ (Op.mk (.shl i64) (Arg.var p_1.1, Arg.imm 1, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.imm 3, Arg.var p.1, ())) fun p =>
           .let_ (Op.mk (.shl i64) (Arg.var p.1, Arg.imm 3, ())) fun p =>
           .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (Arg.var hypPtr, Arg.var p.1, ())
             fun p =>
           .let_ (Op.mk (.shl i64) (Arg.var p_1.1, Arg.imm 1, ())) fun p_2 =>
           .let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var p_2.1, ())) fun p_3 =>
           .let_ (Op.mk (.shl i64) (Arg.var p_3.1, Arg.imm 3, ())) fun p_4 =>
           .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (Arg.var hypPtr, Arg.var p_4.1, ())
             fun p_5 =>
           .let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var p.1, Arg.var nVarsVal, ())) fun p_6 =>
           .jnz (Arg.var p_6.1) (.ret (Arg.imm 0, ()))
             (.let_ (Op.mk (.neg i64) (Arg.imm 4503599627370496, ())) fun p_7 =>
              .let_ (Op.mk (.cmp .sle i64 .bool rfl) (Arg.var p_5.1, Arg.var p_7.1, ())) fun p_8 =>
              .jnz (Arg.var p_8.1) (.ret (Arg.imm 0, ()))
                (.let_ (Op.mk (.cmp .sge i64 .bool rfl)
                   (Arg.var p_5.1, Arg.imm 4503599627370496, ())) fun p_9 =>
                 .jnz (Arg.var p_9.1) (.ret (Arg.imm 0, ()))
                   (.let_ (Op.mk (.add i64) (Arg.var p.1, Arg.imm 1, ())) fun p_10 =>
                    .let_ (Op.mk (.mul i64) (Arg.var p_10.1, Arg.imm 8, ())) fun p_11 =>
                    .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var p_11.1, ())) fun p_12 =>
                    .load i64 (Arg.var p_12.1) fun ld =>
                      .let_ (Op.mk (.sub i64) (Arg.var ld, Arg.var p_5.1, ())) fun p_13 =>
                      .let_ (Op.mk (.neg i64) (Arg.imm 4503599627370496, ())) fun p_14 =>
                      .let_ (Op.mk (.cmp .sle i64 .bool rfl) (Arg.var p_13.1, Arg.var p_14.1, ()))
                        fun p_15 => .jnz (Arg.var p_15.1) (.ret (Arg.imm 0, ()))
                        (.let_ (Op.mk (.cmp .sge i64 .bool rfl)
                           (Arg.var p_13.1, Arg.imm 4503599627370496, ())) fun p_16 =>
                         .jnz (Arg.var p_16.1) (.ret (Arg.imm 0, ()))
                           (.let_ (Op.mk (.add i64) (Arg.var p.1, Arg.imm 1, ())) fun p_17 =>
                            .let_ (Op.mk (.mul i64) (Arg.var p_17.1, Arg.imm 8, ())) fun p_18 =>
                            .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var p_18.1, ()))
                              fun p_19 => .store (t := i64) (Arg.var p_13.1) (Arg.var p_19.1)
                              (.let_ (Op.mk (.add i64) (Arg.var p_1.1, Arg.imm 1, ())) fun p_20 =>
                               .jump Js.1 (Arg.var p_20.1, ()))))))))
          (.group (sig := [[i64]])
            (fun Js => .cons (fun (p : Tup Val [i64]) =>
              .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p.1, Arg.var nv1Val, ())) fun p_2 =>
              .jnz (Arg.var p_2.1)
                (.let_ (Op.mk (.mul i64) (Arg.var p.1, Arg.imm 8, ())) fun p_3 =>
                 .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var p_3.1, ())) fun p_4 =>
                 .load i64 (Arg.var p_4.1) fun ld =>
                   .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p_5 =>
                   .jnz (Arg.var p_5.1) (.ret (Arg.imm 0, ()))
                     (.let_ (Op.mk (.add i64) (Arg.var p.1, Arg.imm 1, ())) fun p =>
                      .jump Js.1 (Arg.var p.1, ()))) (.ret (Arg.imm 1, ()))) .nil)
            fun Js => .jump Js.1 (Arg.imm 0, ()))) .nil)
      fun Js => .jump Js.1 (Arg.imm 0, ())) m4 := by
  have hscr64 : scrLen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hscrFit
  have hnv1Fit : 8 * (nVars + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 64) hscrMin) hscr64
  have hnv1Lt64 : nVars + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hnv1Fit
  have hhyp8Lt64 : 8 * hypWs.length < 2 ^ 64 :=
    cs_mul8_lt64 hhypBnd (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  have hhypLt64 : hypWs.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hhyp8Lt64
  refine wp_loop_inv (ts := [i64])
    (fun x mlJ => x.1.toNat ≤ h.terms.length ∧ ∃ accJ : List (BitVec 64), accJ.length = nVars + 1 ∧
        CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st (nVars + 1) scrLen accJ F mlJ ∧
        (∀ i < nVars + 1, -0x10000000000000 < (accJ.getD i 0#64).toInt ∧
          (accJ.getD i 0#64).toInt < 0x10000000000000) ∧
        ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context), IsIntHom d ival →
          (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
          linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (accJ.map BitVec.toInt) +
            Cutsat.evalTermsList ctx h.const (h.terms.take x.1.toNat) = rhs ival)
    (fun x _ => h.terms.length - x.1.toNat)
    (fun _ hJj0 => by
      fsteps_straight; exact hJj0 (0#64, ()) m4 ⟨Nat.zero_le _, acc4, ha4L, hm4, hacc4B, hsum0⟩)
    (fun _ x mlJ hx ihJ => ?_)
  rcases x with ⟨j, ⟨⟩⟩; rcases hx with ⟨hjLe, accJ, haJL, hmJ, haccJB, hsumJ⟩
  (try dsimp only [Blocks.get_here]); fsteps_straight
  refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : j.toNat < h.terms.length := by
      dsimp only [Arg.val] at hjLtB; rw [BitVec.ult, decide_eq_true_eq, hntVal] at hjLtB
      exact hjLtB
    have h2j1Lt : 2 * j.toNat + 1 < 2 * h.terms.length := by
      have hm := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hjLt); rw [Nat.mul_succ] at hm
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hm
    have hj4Lt : 4 + 2 * j.toNat < hypWs.length := by
      rw [hhypLenNt, ← htermsLen, show 4 + 2 * j.toNat = 3 + (2 * j.toNat + 1) by
        rw [Nat.add_right_comm 3 1, ← Nat.add_assoc]]
      exact Nat.add_lt_add_left h2j1Lt 3
    have hj3Lt : 3 + 2 * j.toNat < hypWs.length :=
      Nat.lt_trans (Nat.add_lt_add_right (by decide : 3 < 4) _) hj4Lt
    have hj2Lt64 : 2 * j.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ 3) hj3Lt) hhypLt64
    have hoffK : ∀ (k : Nat) (kv : Val i64), kv.toNat = k → k + 2 * j.toNat < hypWs.length →
        ((kv + (j <<< (OfNat.ofNat 1 : Nat))) <<< (OfNat.ofNat 3 : Nat)).toNat =
          8 * (k + 2 * j.toNat) := fun k kv hkv hk => by
      have hs1 : (j <<< (1 : Nat)).toNat = 2 * j.toNat := cpc_bv64_shl1_toNat hj2Lt64
      have ha1 : (kv + (j <<< (OfNat.ofNat 1 : Nat))).toNat = k + 2 * j.toNat := by
        rw [Index64.bv64_add_toNat (by rw [hkv, hs1]; exact Nat.lt_trans hk hhypLt64), hkv, hs1]
      rw [cpc_bv64_shl3_nat_toNat (by
        rw [ha1]; exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hk (by decide)) hhyp8Lt64), ha1]
    have hoff3 := hoffK 3 3 rfl hj3Lt; have hoff4 := hoffK 4 4 rfl hj4Lt
    have hmJCert : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆ array (t := i64) scratchPtr accJ ⋆
          region (scratchPtr + BitVec.ofNat 64 (8 * (nVars + 1))) (scrLen - 8 * (nVars + 1)) ⋆
          F)) mlJ := by fperm [CsAccMem] hmJ
    fsteps_straight; refine wp_call_aux_rd64_at hAux64 hypOff hmJCert hhypPtr hcertFit
      (by dsimp only [Arg.val]; rw [hoff3]; exact cs_mul8_add_lt hhypBnd hj3Lt) ?_
    dsimp only [Arg.val]; rw [hoff3, auxRd64_slice_i64_crp hhypBnd hhypBo hj3Lt]
    fsteps_straight; refine wp_call_aux_rd64_at hAux64 hypOff hmJCert hhypPtr hcertFit
      (by dsimp only [Arg.val]; rw [hoff4]; exact cs_mul8_add_lt hhypBnd hj4Lt) ?_
    dsimp only [Arg.val]; rw [hoff4, auxRd64_slice_i64_crp hhypBnd hhypBo hj4Lt]
    let tvBv := hypWs[3 + 2 * j.toNat]'hj3Lt; let tcBv := hypWs[4 + 2 * j.toNat]'hj4Lt
    fguard_ok (hret0_acc accJ mlJ haJL hmJ) => htvLtB
    fguard_ok (hret0_acc accJ mlJ haJL hmJ) => htcLoB
    fguard_ok (hret0_acc accJ mlJ haJL hmJ) => htcHiB
    have htvLt : tvBv.toNat < nVars := by rwa [hnVarsVal] at htvLtB
    have htv1Lt : tvBv.toNat + 1 < nVars + 1 := Nat.succ_lt_succ htvLt
    have htv1N : (tvBv + (1 : Val i64)).toNat = tvBv.toNat + 1 :=
      cpc_bv64_succ_toNat (Nat.lt_trans htv1Lt hnv1Lt64)
    have htv1Mul8 : 8 * (tvBv.toNat + 1) < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left htv1Lt (by decide)) hnv1Fit
    have htcLo : -0x10000000000000 < tcBv.toInt := bv64_gt_neg52 htcLoB
    have htcHi : tcBv.toInt < 0x10000000000000 := bv64_lt_pos52 htcHiB
    fsteps_straight; refine wp_load_acc64_cs scratchPtr (tvBv.toNat + 1) (haJL.symm ▸ htv1Lt)
      (cs_mem_focus_arr.mp hmJ)
      (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat (htv1N.symm ▸ htv1Mul8), htv1N]) ?_
    fguard_ok (hret0_acc accJ mlJ haJL hmJ) => hnvLoB
    fguard_ok (hret0_acc accJ mlJ haJL hmJ) => hnvHiB
    let nvVal := accJ.getD (tvBv.toNat + 1) 0#64 - tcBv
    have hnvLo : -0x10000000000000 < nvVal.toInt := bv64_gt_neg52 hnvLoB
    have hnvHi : nvVal.toInt < 0x10000000000000 := bv64_lt_pos52 hnvHiB
    have hcurB := haccJB (tvBv.toNat + 1) htv1Lt
    have hnvSub : nvVal.toInt = (accJ.getD (tvBv.toNat + 1) 0#64).toInt - tcBv.toInt :=
      cs_sub_toInt_exact hcurB.1 hcurB.2 htcLo htcHi
    fsteps_straight; refine wp_store_acc64 scratchPtr (tvBv.toNat + 1) (haJL.symm ▸ htv1Lt)
      (cs_mem_focus_arr.mp hmJ)
      (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat (htv1N.symm ▸ htv1Mul8), htv1N])
      fun mlJ1 hmJ1 => ?_
    dsimp only [Arg.val] at hmJ1; fsteps_straight
    have hj1 : (j + (1 : Val i64)).toNat = j.toNat + 1 :=
      cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjLt) (hntVal ▸ ntVal.isLt))
    have htermJ : h.terms[j.toNat]'hjLt = (tvBv.toNat, tcBv.toInt) := by
      have hjLt' : j.toNat < (hypWs.getD 0 0#64).toNat / 256 := by rwa [← htermsLen]
      have hget := parseTermsW_getElem hypWs 3 ((hypWs.getD 0 0#64).toNat / 256) j.toNat hjLt'
      have hlhs : h.terms[j.toNat]'hjLt =
          (Cutsat.parseTermsW hypWs 3 ((hypWs.getD 0 0#64).toNat / 256))[j.toNat]'
            (by rw [parseTermsW_len]; exact hjLt') := by simp [htermsEq]
      have h34 : 3 + 2 * j.toNat + 1 = 4 + 2 * j.toNat := by
        rw [Nat.add_right_comm 3 (2 * j.toNat) 1]
      rw [hlhs, hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj3Lt,
        Option.getD_some, h34, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj4Lt,
        Option.getD_some]
    refine ihJ (j + (1 : Val i64), ()) mlJ1 (by dsimp only; rw [hj1]; exact cs_sub_lt_succ hjLt)
      ⟨hj1.symm ▸ Nat.succ_le_of_lt hjLt, accJ.set (tvBv.toNat + 1) nvVal, by simp [haJL],
       cs_mem_focus_arr.mpr hmJ1, fun i hi => ?_, fun ival ctx hih hctxV => ?_⟩
    · by_cases hie : i = tvBv.toNat + 1
      · subst hie; rw [cpc_list_getD_set_self _ _ _ (haJL.symm ▸ htv1Lt)]; exact ⟨hnvLo, hnvHi⟩
      · rw [cpc_list_getD_set_ne _ _ _ (Ne.symm hie)]; exact haccJB i hi
    · rw [hj1, List.take_succ_eq_append_getElem hjLt, htermJ, evalTermsList_append_single]
      have hmapJ : (accJ.set (tvBv.toNat + 1) nvVal).map BitVec.toInt =
          (accJ.map BitVec.toInt).set (tvBv.toNat + 1)
            ((accJ.map BitVec.toInt).getD (tvBv.toNat + 1) 0 + (-tcBv.toInt)) := by
        rw [cpc_list_map_set, hnvSub, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl,
          cpc_list_getD_map BitVec.toInt accJ (tvBv.toNat + 1) 0#64]; rfl
      rw [hmapJ, laei_addV_cs _ (Nat.le_add_left 1 _) (by rw [List.length_map, haJL]; exact htv1Lt),
        Nat.add_sub_cancel, ← hctxV tvBv.toNat (hvmapLen.symm ▸ htvLt)]
      exact cs_int_cancel_mul _ _ _ _ _ (hsumJ ival ctx hih hctxV)
  · have hjEq : j.toNat = h.terms.length := by
      dsimp only [Arg.val] at hjGeB; rw [BitVec.ult, decide_eq_false_iff_not, hntVal] at hjGeB
      exact Nat.le_antisymm hjLe (Nat.le_of_not_lt hjGeB)
    have hsumAll : ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
        IsIntHom d ival →
        (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (accJ.map BitVec.toInt) +
          Cutsat.evalTermsList ctx h.const h.terms = rhs ival := fun ival ctx hih hctxV => by
      simpa only [hjEq, List.take_length] using hsumJ ival ctx hih hctxV
    refine wp_loop_inv (ts := [i64])
      (fun x mlV => mlV = mlJ ∧ x.1.toNat ≤ nVars + 1 ∧ ∀ i < x.1.toNat, accJ.getD i 0#64 = 0#64)
      (fun x _ => (nVars + 1) - x.1.toNat)
      (fun _ hJv => by
        fsteps_straight
        exact hJv (0#64, ()) mlJ ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun _ x mlV hx ihV => ?_)
    rcases x with ⟨v, ⟨⟩⟩; rcases hx with ⟨hmlEq, hvLe', hzV⟩
    subst mlV; (try dsimp only [Blocks.get_here]); fsteps_straight
    refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
    · have hvLt : v.toNat < nVars + 1 := by
        dsimp only [Arg.val] at hvLtB; rwa [BitVec.ult, decide_eq_true_eq, hnv1Val] at hvLtB
      fsteps_straight
      refine wp_load_acc64_cs scratchPtr v.toNat (haJL.symm ▸ hvLt) (cs_mem_focus_arr.mp hmJ)
        (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat (Nat.lt_trans
              (Nat.mul_lt_mul_of_pos_left hvLt (by decide)) hnv1Fit)]) ?_
      fguard_ok (hret0_acc accJ mlJ haJL hmJ) => hv0; fsteps_straight
      have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 :=
        cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hvLt) hnv1Lt64)
      refine ihV (v + (1 : Val i64), ()) mlJ (by dsimp only; rw [hv1]; exact cs_sub_lt_succ hvLt)
        ⟨rfl, hv1.symm ▸ Nat.succ_le_of_lt hvLt, fun i hi => ?_⟩
      rw [hv1] at hi; by_cases hie : i = v.toNat
      · subst hie; exact hv0
      · exact hzV i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hie)
    · have hvEq' : v.toNat = nVars + 1 := by
        dsimp only [Arg.val] at hvGeB; rw [BitVec.ult, decide_eq_false_iff_not, hnv1Val] at hvGeB
        exact Nat.le_antisymm hvLe' (Nat.le_of_not_lt hvGeB)
      rw [hvEq'] at hzV; fsteps_straight; exact hDone accJ mlJ haJL hmJ hzV hsumAll
local fc_recipe! step_cs_justify_hyps := "
  fsteps_straight
  have hcert64 : cert.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit
  have hp8Lt64 : 8 * pwords.length < 2 ^ 64 := cs_mul8_lt64 hpwordsBnd hcert64
  have hpLt64 : pwords.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hp8Lt64
  refine wp_loop_inv (ts := [i64, i64])
    (fun x ml =>
      x.1.toNat ≤ (pwords).length ∧ x.2.1.toNat ≤ (nHypsBv).toNat ∧ InvMem ml ∧
      Cutsat.parseHypsW pwords (nVarsBv).toNat x.1.toNat ((nHypsBv).toNat - x.2.1.toNat) =
        some ((hyps).drop x.2.1.toNat, endOff) ∧
      ∀ k (hk : k < x.2.1.toNat) (hkL : k < (hyps).length),
        DagClauseJustifies d premTerms (s).header.concl
          (fun ft => DagAtomImpliesCutsatHyp d vmapTids false ft ((hyps)[k]'hkL))
          (fun ct => DagAtomImpliesCutsatHyp d vmapTids true ct ((hyps)[k]'hkL)))
    (fun x _ => (nHypsBv).toNat - x.2.1.toNat)
    (fun _ hJ0 => by
      fsteps_straight; exact hJ0 (2#64, 0#64, ()) m1
        ⟨hpwords2, Nat.zero_le _, hm1Inv, by simpa using hparseAll,
         fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩)
    (fun _ x ml hx ihH => ?_)
  rcases x with ⟨posW, hi, ⟨⟩⟩; rcases hx with ⟨hposLe, hhiLe, hmL, hparseRem, hjustPrev⟩
  (try dsimp only [Blocks.get_here]); fsteps_straight
  refine wp_jnz_split' (fun hhiLtB => ?_) (fun hhiGeB => ?_)
  · have hhiLt : hi.toNat < (nHypsBv).toNat := by
      dsimp only [Arg.val] at hhiLtB; simpa [BitVec.ult] using hhiLtB
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL
    frecipe cs_ok_ herr0L
    rw [cs_sub_succ_eq hhiLt] at hparseRem
    refine parseHypsW_step hparseRem fun hpos3Le hposNtLe hCur tailHyps hdropCons
      hparseSub hparseNext => ?_
    have hposLt : posW.toNat < (pwords).length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hpos3Le
    have hmCertL : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) ml := by fperm hmL
    have hp8Lt : 8 * posW.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hposLt (by decide)) hp8Lt64
    have hp8 : (posW <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * posW.toNat :=
      cpc_bv64_shl3_nat_toNat hp8Lt
    fsteps_straight
    refine wp_call_aux_rd64_at hAux64 (auxOff + (lpOffBv).toNat) hmCertL hlpPtrEq hcertFit
      (by dsimp only [Arg.val]; rw [hp8]; exact cs_mul8_add_lt hpwordsBnd hposLt) ?_
    dsimp only [Arg.val]; rw [hp8, auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' hposLt]
    frecipe cs_ok_ herr0L; frecipe cs_ok_ herr0L; frecipe cs_ok_ herr0L
    let nt := ((pwords).getD posW.toNat 0#64).toNat / 256
    have hntEq : (((pwords)[posW.toNat]'hposLt) >>> (OfNat.ofNat 8 : Nat)).toNat = nt := by
      change (((pwords)[posW.toNat]'hposLt) >>> (8 : Nat)).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; dsimp [nt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hposLt, Option.getD_some]
    let subWs := ((pwords).drop posW.toNat).take (3 + 2 * nt)
    have hposNtLe' : posW.toNat + (3 + 2 * nt) ≤ (pwords).length :=
      Nat.add_assoc posW.toNat 3 (2 * nt) ▸ hposNtLe
    rcases bytesOf64_subslice_crp hpwordsBnd hpwordsBo' posW.toNat (3 + 2 * nt) hposNtLe' with
      ⟨hsubL, hsubBo⟩
    have hhypPtrSub : certPtr + BitVec.ofNat 64 (c).header.layout.auxOff + lpOffBv +
        (posW <<< (OfNat.ofNat 3 : Nat)) =
        certPtr + BitVec.ofNat 64 (auxOff + (lpOffBv).toNat + 8 * posW.toNat) := by
      rw [(hlpPtrEq), show (posW <<< (OfNat.ofNat 3 : Nat)) = BitVec.ofNat 64 (8 * posW.toNat) from
        BitVec.eq_of_toNat_eq (by rw [hp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp8Lt]),
        ptr_add_ofNat_assoc]
    have hsubCert : auxOff + (lpOffBv).toNat + 8 * posW.toNat + 8 * subWs.length ≤ cert.length := by
      rw [hsubL, Nat.add_assoc (auxOff + (lpOffBv).toNat), ← Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hposNtLe') _) hpwordsBnd
    fsteps_straight; c0_hcall hJust
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
      auxOff + (vmapOffBv).toNat, auxOff + (lpOffBv).toNat + 8 * posW.toNat,
      subWs, hCur, remScr, F,
      hstepPtr, hactCopy, hnvPos, hnvMax, Nat.le_add_right _ _,
      hvmapPtrEq, hvmapBnd, hhypPtrSub, hsubL.symm ▸ Nat.le_add_right 3 _,
      hsubCert, by rw [hsubL]; exact hsubBo,
      by rw [hsubL]; exact hparseSub, rfl, rfl, hscrMin, hmL,
      fun rj mlJ hrj01 hmJ hrjOk => ?_⟩
    fguard_ok (herr0 mlJ hmJ) => hrjNz; fsteps_straight
    have hjOk := hrjOk (hrj01.resolve_left hrjNz)
    have hnextPos : ((posW + (3 : Val i64)) +
        ((((pwords)[posW.toNat]'hposLt) >>> (OfNat.ofNat 8 : Nat)) <<<
          (OfNat.ofNat 1 : Nat))).toNat = posW.toNat + 3 + 2 * nt := by
      have ha3 : (posW + (3 : Val i64)).toNat = posW.toNat + 3 :=
        Index64.bv64_add_toNat (Nat.lt_of_le_of_lt hpos3Le hpLt64)
      have h2ntLt : 2 * nt < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hposNtLe) hpLt64
      have hs1 : ((((pwords)[posW.toNat]'hposLt) >>> (OfNat.ofNat 8 : Nat)) <<<
          (OfNat.ofNat 1 : Nat)).toNat = 2 * nt := by
        rw [BitVec.toNat_shiftLeft, show (OfNat.ofNat 1 : Nat) = 1 from rfl,
          Nat.shiftLeft_eq, Nat.pow_one, hntEq, Nat.mul_comm nt 2, Nat.mod_eq_of_lt h2ntLt]
      have hsumLt : posW.toNat + 3 + 2 * nt < 2 ^ 64 := Nat.lt_of_le_of_lt hposNtLe hpLt64
      rw [Index64.bv64_add_toNat (by rw [ha3, hs1]; exact hsumLt), ha3, hs1]
    have hhi1 : (hi + (1 : Val i64)).toNat = hi.toNat + 1 :=
      cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hhiLt) nHypsBv.isLt)
    have hhiLtH : hi.toNat < (hyps).length := by rw [(hhypsLen)]; exact hhiLt
    have hcurEq : (hyps)[hi.toNat]'hhiLtH = hCur := by
      have hd := List.drop_eq_getElem_cons hhiLtH
      rw [hdropCons] at hd; exact (List.cons.inj hd).1.symm
    have htailEq : (hyps).drop (hi.toNat + 1) = tailHyps := by
      have hd := List.drop_eq_getElem_cons hhiLtH
      rw [hdropCons] at hd; exact (List.cons.inj hd).2.symm
    refine ihH (_, hi + (1 : Val i64), ()) mlJ
      (by dsimp only; rw [hhi1]; exact cs_sub_lt_succ hhiLt)
      ⟨by rw [hnextPos]; exact hposNtLe, hhi1.symm ▸ Nat.succ_le_of_lt hhiLt, hmJ,
       by rw [hnextPos, hhi1, htailEq]; exact hparseNext, fun k hk hkL => ?_⟩
    rw [hhi1] at hk
    by_cases hkl : k < hi.toNat
    · exact hjustPrev k hkl hkL
    · have hkEq : k = hi.toNat := cs_eq_of_lt_succ hk hkl
      subst hkEq; rw [hcurEq]; exact hjOk
  · have hhiEq : hi.toNat = (nHypsBv).toNat := by
      dsimp only [Arg.val] at hhiGeB
      have h1 : ¬ hi.toNat < (nHypsBv).toNat := by simpa [BitVec.ult] using hhiGeB
      exact Nat.le_antisymm hhiLe (Nat.le_of_not_lt h1)
    frecipe cs_ok_ (herr0 ml hmL); fsteps_straight
    refine hQ 1#64 ml (Or.inr rfl) hmL fun _ => ?_
    refine ⟨hopcLia, hsFl1, rfl, pwords, (nVarsBv).toNat, hyps, vmapTids,
      hnvPos, by simp [vmapTids, auxVmapTids], hvmapOk, hparseP, hunsat, fun h hhMem => ?_⟩
    rcases List.mem_iff_getElem.mp hhMem with ⟨k, hk, hkEq⟩
    rw [← hkEq]; exact hjustPrev k (by rw [hhiEq, ← (hhypsLen)]; exact hk) hk"
private theorem cs_step_arg_bounds {P : Prop} {auxBytesVal : BitVec 32}
    {lpOffBv lpLenBv lcOffBv lcLenBv certPtr : BitVec 64} {auxOff : Nat}
    (hlpOLeB : lpOffBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal).toNat)
    (hlpLLeB : lpLenBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal - lpOffBv).toNat)
    (hlcOLeB : lcOffBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal).toNat)
    (hlcLLeB : lcLenBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal - lcOffBv).toNat)
    (hlpL8B : (lpLenBv &&& 7#64) = 0#64) (hlcL8B : (lcLenBv &&& 7#64) = 0#64)
    (hlpGe16 : 16 ≤ lpLenBv.toNat) (hlcGe24 : 24 ≤ lcLenBv.toNat)
    (hk : lpOffBv.toNat ≤ auxBytesVal.toNat → lpLenBv.toNat ≤ auxBytesVal.toNat - lpOffBv.toNat →
      lcOffBv.toNat ≤ auxBytesVal.toNat → lcLenBv.toNat ≤ auxBytesVal.toNat - lcOffBv.toNat →
      lpLenBv.toNat % 8 = 0 → lcLenBv.toNat % 8 = 0 → 16 ≤ lpLenBv.toNat → 24 ≤ lcLenBv.toNat →
      certPtr + BitVec.ofNat 64 auxOff + lpOffBv =
        certPtr + BitVec.ofNat 64 (auxOff + lpOffBv.toNat) →
      certPtr + BitVec.ofNat 64 auxOff + lcOffBv =
        certPtr + BitVec.ofNat 64 (auxOff + lcOffBv.toNat) → P) : P := by
  have hauxN : (BitVec.setWidth 64 auxBytesVal).toNat = auxBytesVal.toNat := bv32_setWidth64_toNat _
  have hlpOLe : lpOffBv.toNat ≤ auxBytesVal.toNat := by rwa [hauxN] at hlpOLeB
  have hlpLLe : lpLenBv.toNat ≤ auxBytesVal.toNat - lpOffBv.toNat := by
    rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlpOLeB), hauxN] at hlpLLeB
  have hlcOLe : lcOffBv.toNat ≤ auxBytesVal.toNat := by rwa [hauxN] at hlcOLeB
  have hlcLLe : lcLenBv.toNat ≤ auxBytesVal.toNat - lcOffBv.toNat := by
    rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlcOLeB), hauxN] at hlcLLeB
  have heqOfNat : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  exact hk hlpOLe hlpLLe hlcOLe hlcLLe (Common.toNat_mod8_of_and7 lpLenBv hlpL8B)
    (Common.toNat_mod8_of_and7 lcLenBv hlcL8B) hlpGe16 hlcGe24
    (by rw [← ptr_add_ofNat_assoc, ← heqOfNat lpOffBv])
    (by rw [← ptr_add_ofNat_assoc, ← heqOfNat lcOffBv])

section CsCtxHelpers
variable {P : Prop} {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
  {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
private theorem cs_dag_ctx_info
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hk : certPtr.toNat + cert.length < 2 ^ 64 →
      rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes →
      allNodes.size = (⟨p, c⟩ : DagView).nNodes →
      (∀ nid (hn : nid < allNodes.size),
        (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
        (allNodes[nid]'hn).sort = (⟨p, c⟩ : DagView).nodeSortExt nid ∧
        SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid)) →
      P) : P := by
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  have h1 := hctx.1.2.2; simp only [↓reduceIte] at h1
  have hnb : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes := by
    unfold rawNodeBound DagView.nNodes
    simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1, hinv.2.2.2.2.2.2.1,
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact hk h1.2.1 hnb hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem cs_nr_inline2_info
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hlt : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr)
    (har2B : (rawNodeRec in0 cert nid).op_ar >>> 16 = 2#32)
    (hneDtB : (rawNodeRec in0 cert nid).op_ar &&& 0xFFFF#32 ≠
      BitVec.ofNat 32 NodeOp.dtTester.toUInt16.toNat)
    (hk : nr.ar = .inline2 → nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes →
      nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes →
      (rawNodeRec in0 cert nid).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert nid).a1 = nr.a1.toBitVec →
      ((rawNodeRec in0 cert nid).op_ar &&& 65535).toNat = nr.op.toNat → P) : P := by
  have hb := nodeRec_bounds_of_rawDagCtx hctx hlt hnr; dsimp only at hb
  have har2 : nr.ar = .inline2 := by
    rw [hb.2.2.2.2.2.2.2.2.1] at har2B; have h2 := congrArg BitVec.toNat har2B
    cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h2 ⊢
  have hneDt : nr.op ≠ NodeOp.dtTester.toUInt16 := fun hdt =>
    hneDtB (by rw [hb.2.2.2.2.2.2.2.1, hdt])
  have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes := by
    rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
    · exact absurd hbad hneDt
    · exact ⟨Nat.lt_trans h0 hlt, Nat.lt_trans h1 hlt⟩
  have hopRaw : ((rawNodeRec in0 cert nid).op_ar &&& 65535).toNat = nr.op.toNat := by
    change ((rawNodeRec in0 cert nid).op_ar &&& 0xFFFF#32).toNat = _
    rw [hb.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans nr.op.toNat_lt (by decide))
  exact hk har2 ha0Lt ha1Lt hb.2.2.2.2.1 hb.2.2.2.2.2.1 hopRaw
private theorem cs_unwrap_inner_lt
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} {inner : UInt32} (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (hun : dagUnwrapNot? ⟨p, c⟩ tid = some inner) : inner.toNat < (⟨p, c⟩ : DagView).nNodes := by
  unfold dagUnwrapNot? at hun
  cases hnrA : (⟨p, c⟩ : DagView).nodeRec? tid with
  | none => simp [hnrA] at hun
  | some nrA =>
    simp only [hnrA, Bool.and_eq_true, beq_iff_eq] at hun
    split at hun
    · rename_i harOp
      have ha0Eq : nrA.a0 = inner := Option.some.inj hun
      have harA : nrA.ar = .inline1 := by
        have h1 := harOp.1; cases hca : nrA.ar <;> first | rfl | (rw [hca] at h1; cases h1)
      have ha0Lt := ((nodeRec_bounds_of_rawDagCtx hctx htid
        hnrA).2.2.2.2.2.2.2.2.2.2.2.1 harA).1
      rw [← ha0Eq]; exact Nat.lt_trans ha0Lt htid
    · cases hun
end CsCtxHelpers
private theorem cs_neg_bit01 (x : BitVec 64) : (x &&& 1#64) = 0#64 ∨ (x &&& 1#64) = 1#64 := by
  have hm1 : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hlt2 : x.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h0 : x.toNat % 2 = 0
  · exact Or.inl (BitVec.eq_of_toNat_eq (by change (x &&& 1#64).toNat = 0; rw [hm1]; exact h0))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by
      change (x &&& 1#64).toNat = 1; rw [hm1]
      exact cs_eq_of_lt_succ hlt2 (fun h => h0 (Nat.lt_one_iff.mp h))))

private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl
private c0_subexpr_slice! csMatchAtomSlice from cpc_match_lia_cutsat_atom_body at []
  cut [kCsPostZero at [after_call "cpc_unwrap_not", to_group, body 0, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, after_call "cpc_node_spack", to_jnz, jnzF,
         after_call "cpc_aux_rd64", after_call "cpc_aux_rd64", after_call "cpc_aux_rd64",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_group, body 0, to_group, body 0, to_loop, body 0, to_jnz, jnzF]]
public theorem cpc_match_lia_cutsat_atom_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hAcc : Γ.Has "cpc_lin_accum_expr" cpcLinAccumExprSpec) : ∀ xs m Q X,
    cpcMatchLiaCutsatAtomSpec xs m Q X → Func.wp Γ cpc_match_lia_cutsat_atom_body xs m Q X := by
  rintro ⟨workPtr, atomTid, negAndNv, vmapPtr, hypPtr, scratchPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
     allNodes, st, vmapOff, hypOff, hypWs, h, scrLen, F, hctx, hwFit, hstEq, hnvGe1, hnvLe,
     hatomLt, hauxLeVmap, hvmPtr, hvmBnd, hhypPtr, hhypLen3, hhypBnd, hhypBo, hparseH, hscrGe,
     hscrMin, hscrEnd, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  let neg := (negAndNv &&& 1#64) != 0#64; let nVars := (negAndNv >>> 32).toNat; let nv1 := nVars + 1
  have hnVarsLe : nVars ≤ 65536 := hnvLe
  have hnv1LeCap : nv1 ≤ 0x04000001 := Nat.le_trans (Nat.succ_le_succ hnVarsLe) (by decide)
  have hnv1Lt32 : nv1 < 2 ^ 32 := Nat.lt_of_le_of_lt hnv1LeCap (by decide)
  have hnv1Lt64 : nv1 < 2 ^ 64 := Nat.lt_trans hnv1Lt32 (by decide)
  let vmapTids := auxVmapTids (cert.drop vmapOff) 1 nVars
  have hvmapLen : vmapTids.length = nVars := by simp [vmapTids, auxVmapTids]
  have hscrFit : scratchPtr.toNat + scrLen < 2 ^ 64 := by rw [hscrEnd]; exact hwFit
  have hscr8Le : 8 * nv1 ≤ scrLen := Nat.le_trans (Nat.le_add_right _ 64) hscrMin
  have hnv1Mul8 : 8 * nv1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hscr8Le (Nat.le_add_left _ _)) hscrFit
  have hret0_reg : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        region scratchPtr scrLen ⋆ F) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hret0_m : Q (0#64, ()) m := hret0_reg m hm
  have hret0_acc : ∀ (accWs : List (BitVec 64)) (m' : Mem 64), accWs.length = nv1 →
      CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st nv1 scrLen accWs F m' →
      Q (0#64, ()) m' := fun _ m' haL hm' => hret0_reg m' (cs_mem_to_reg hscrMin hscrFit haL hm')
  refine cs_dag_ctx_info hctx fun hcertFit hnbEq haNodesSz hnodePack => ?_
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hstIn0 : st.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : st.cert_ptr = certPtr := by rw [hstEq]; rfl
  rcases parseHypsW_one_inv hparseH with ⟨hhypLenNt, hhStruct, hvarsLt⟩
  have hkindEq : h.kind = (hypWs.getD 0 0#64).toNat % 256 := by rw [hhStruct]
  have hconstEq : h.const = (hypWs.getD 1 0#64).toInt := by rw [hhStruct]
  have htermsEq : h.terms = Cutsat.parseTermsW hypWs 3 ((hypWs.getD 0 0#64).toNat / 256) := by
    rw [hhStruct]
  have htermsLen : h.terms.length = (hypWs.getD 0 0#64).toNat / 256 := by
    rw [htermsEq, parseTermsW_len]
  have hmSt : (bytes workPtr st.toBytes ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region scratchPtr scrLen ⋆ F)) m := by fperm hm
  have hmIn0Cert : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (bytes workPtr st.toBytes ⋆ region scratchPtr scrLen ⋆ F)) m := by fperm hm
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (bytes workPtr st.toBytes ⋆ region scratchPtr scrLen ⋆ F)) m := by
    unfold cpcBufs; simpa [sep_assoc] using hmIn0Cert
  have hmCert : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆ region scratchPtr scrLen ⋆ F)) m := by fperm hm
  fsplit_wp csMatchAtomSlice_eq
  refine wp_let_tail fun kCsPostZero hkCsPostZero => ?_
  unfold csMatchAtomSlice
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  fsteps_straight; rw [hstIn0, hstCert]; c0_hcall hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
    hctx, hatomLt, hmIn0Cert, ?_⟩
  refine wp_join_grp_mem
    (fun x =>
      x.2.1.toNat < d.nNodes ∧ (x.1 = 0#64 ∨ x.1 = 1#64) ∧
      ((x.2.1.toNat = atomTid.toNat ∧ (x.1 != 0#64) = neg) ∨
       (∃ inner, subUnwrapNot? d atomTid.toNat = some inner ∧ inner ≠ noneId ∧
         x.2.1.toNat = inner.toNat ∧ (x.1 != 0#64) = !neg)))
    (fun x hx => ?_)
    (fun _ hJunw => by
      have hneg01_init := cs_neg_bit01 negAndNv
      fsteps_straight; refine wp_jnz_split' (fun hinNeB => ?_) (fun _ => ?_)
      · fsteps_straight; dsimp only [Arg.val] at hinNeB
        cases hun : dagUnwrapNot? d atomTid.toNat with
        | none => rw [hun] at hinNeB; exact absurd rfl (bne_iff_ne.mp hinNeB)
        | some inner =>
          rw [hun] at hinNeB
          have hinNe : inner ≠ noneId := fun hEq => (bne_iff_ne.mp hinNeB) (by rw [hEq]; rfl)
          refine hJunw (_, _, ()) ⟨cs_unwrap_inner_lt hctx hatomLt hun, ?_,
            Or.inr ⟨inner, hun, hinNe, rfl, ?_⟩⟩
          · change (1#64 - (negAndNv &&& 1#64)) = 0#64 ∨ (1#64 - (negAndNv &&& 1#64)) = 1#64
            rcases hneg01_init with h0 | h1
            · right; rw [h0]; rfl
            · left; rw [h1]; rfl
          · dsimp only [neg]
            change ((1#64 - (negAndNv &&& 1#64)) != 0#64) = !((negAndNv &&& 1#64) != 0#64)
            rcases hneg01_init with h0 | h1
            · rw [h0]; rfl
            · rw [h1]; rfl
      · fsteps_straight; exact hJunw (_, _, ()) ⟨hatomLt, hneg01_init, Or.inl ⟨rfl, rfl⟩⟩)
  rcases x with ⟨negBv, curBv, ⟨⟩⟩; dsimp only at hx; rcases hx with ⟨hcurLt, hneg01, hunw⟩
  obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt hcurLt
  c0_hcall hAddr
  refine ⟨true, in0, cert, _, hdag, by rw [hnbEq]; exact hcurLt, hmBufs, ?_⟩
  obtain ⟨_, hmNr⟩ := focus_rawNodeRec hdag (by rw [hnbEq]; exact hcurLt) hmBufs
  let rawCur := rawNodeRec in0 cert curBv.toNat
  fsteps_straight; refine wp_ld_nr_opar hmNr (congrArg (_ + ·) rfl) ?_
  fguard_ok hret0_m => har2B
  fsteps_straight; refine wp_ld_nr_opar hmNr (congrArg (_ + ·) rfl) ?_
  fguard_ok hret0_m => hneDtB
  refine cs_nr_inline2_info hctx hcurLt hnr har2B hneDtB
    fun har2 ha0Lt ha1Lt ha0RawEq ha1RawEq hopRaw => ?_
  refine wp_ld_nr_a0 hmNr rfl ?_; fsteps_straight
  refine wp_ld_nr_a1 hmNr (congrArg (_ + ·) rfl) ?_
  have ha0Raw : rawCur.a0.toNat = nr.a0.toNat := by dsimp [rawCur]; rw [ha0RawEq]; rfl
  have hnp0 := hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)
  c0_hcall hSpack
  refine ⟨true, in0, cert, _, hdag, by rw [ha0Raw, hnbEq]; exact ha0Lt,
    by rw [ha0Raw]; exact hnp0.1, hmBufs, ?_⟩
  fguard_ok hret0_m => hspIntB
  have ha0S : d.nodeSortExt nr.a0.toNat = .int :=
    hnp0.2.2.2.1.mp (by rwa [← ha0Raw])
  have hhyp0 : 0 < hypWs.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hhypLen3
  have hhyp1 : 1 < hypWs.length := Nat.lt_of_lt_of_le (by decide : 1 < 3) hhypLen3
  have hhyp2 : 2 < hypWs.length := Nat.lt_of_lt_of_le (by decide : 2 < 3) hhypLen3
  fsteps_straight
  refine wp_call_aux_rd64_at hAux64 hypOff hmCert hhypPtr hcertFit (cs_mul8_add_lt hhypBnd hhyp0) ?_
  dsimp only [Arg.val]; rw [show hypOff + (0 : Val i64).toNat = hypOff + 8 * 0 from rfl,
    auxRd64_slice_i64_crp hhypBnd hhypBo hhyp0]
  refine wp_call_aux_rd64_at hAux64 hypOff hmCert hhypPtr hcertFit (cs_mul8_add_lt hhypBnd hhyp1) ?_
  dsimp only [Arg.val]; rw [show hypOff + (8 : Val i64).toNat = hypOff + 8 * 1 from rfl,
    auxRd64_slice_i64_crp hhypBnd hhypBo hhyp1]
  refine wp_call_aux_rd64_at hAux64 hypOff hmCert hhypPtr hcertFit (cs_mul8_add_lt hhypBnd hhyp2) ?_
  dsimp only [Arg.val]; rw [show hypOff + (16 : Val i64).toNat = hypOff + 8 * 2 from rfl,
    auxRd64_slice_i64_crp hhypBnd hhypBo hhyp2]
  fguard_ok hret0_m => hkindLe1; frecipe cs_ok_ hret0_m
  fguard_ok hret0_m => hcstLoB; fguard_ok hret0_m => hcstHiB
  have hgd : ∀ {i} (hi : i < hypWs.length), hypWs.getD i 0#64 = hypWs[i]'hi := fun hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hgd0 := hgd hhyp0; have hgd1 := hgd hhyp1
  let hkindBv : Val i64 := (hypWs[0]'hhyp0) &&& (255 : Val i64)
  have hkindNat : hkindBv.toNat = (hypWs.getD 0 0#64).toNat % 256 := by
    dsimp [hkindBv]; rw [hgd0]; change ((hypWs[0]'hhyp0) &&& 0xFF#64).toNat = _
    rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hhKindEq : h.kind = hkindBv.toNat := hkindEq.trans hkindNat.symm
  change hkindBv.toNat ≤ 1 at hkindLe1
  have hcstLo : -0x10000000000000 < (hypWs[1]'hhyp1).toInt := bv64_gt_neg52 hcstLoB
  have hcstHi : (hypWs[1]'hhyp1).toInt < 0x10000000000000 := bv64_lt_pos52 hcstHiB
  let effNeg : Bool := negBv != 0#64
  frecipe step_cs_rel_and_tight
  have hnv1Bv : ((negAndNv >>> (OfNat.ofNat 32 : Nat)) + (1 : Val i64)).toNat = nv1 := by
    change ((negAndNv >>> (32 : Nat)) + 1#64).toNat = nVars + 1
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hnv1Lt64]
  obtain ⟨accWs0, ha0L, hmAcc0⟩ := cs_mem_of_reg hscrMin hscrFit hm
  fsteps_straight; refine wp_loop_inv (ts := [i64])
    (fun z ml =>
      z.1.toNat ≤ nv1 ∧ ∃ accZ : List (BitVec 64), accZ.length = nv1 ∧
        CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st nv1 scrLen accZ F ml ∧
        ∀ i < z.1.toNat, accZ.getD i 0#64 = 0#64)
    (fun z _ => nv1 - z.1.toNat)
    (fun _ hJv0 => by
      fsteps_straight; exact hJv0 (0#64, ()) m
        ⟨Nat.zero_le _, accWs0, ha0L, hmAcc0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun _ z mlZ hz ihZ => ?_)
  rcases z with ⟨v, ⟨⟩⟩; rcases hz with ⟨hvLe, accZ, haZL, hmZ, hzZ⟩
  (try dsimp only [Blocks.get_here]); fsteps_straight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · have hvLt : v.toNat < nv1 := by
      dsimp only [Arg.val] at hvLtB
      rw [BitVec.ult, decide_eq_true_eq, hnv1Bv] at hvLtB; exact hvLtB
    fsteps_straight
    refine wp_store_acc64 scratchPtr v.toNat (haZL.symm ▸ hvLt) (cs_mem_focus_arr.mp hmZ)
      (by dsimp only [Arg.val]
          rw [cpc_bv64_mul8_eq_ofNat (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hvLt (by decide))
            hnv1Mul8)]) fun m1 hm1 => ?_
    dsimp only [Arg.val] at hm1
    change (array (t := i64) scratchPtr (accZ.set v.toNat 0#64) ⋆ _) m1 at hm1
    fsteps_straight; have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 :=
      cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hvLt) hnv1Lt64)
    refine ihZ (v + (1 : Val i64), ()) m1 (by dsimp only; rw [hv1]; exact cs_sub_lt_succ hvLt)
      ⟨hv1.symm ▸ Nat.succ_le_of_lt hvLt, accZ.set v.toNat 0#64, by simp [haZL],
       cs_mem_focus_arr.mpr hm1, fun i hi => ?_⟩
    rw [hv1] at hi
    by_cases hie : i = v.toNat
    · subst hie; exact cpc_list_getD_set_self _ _ _ (haZL.symm ▸ hvLt)
    · rw [cpc_list_getD_set_ne _ _ _ (Ne.symm hie)]
      exact hzZ i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hie)
  · rw [← hkCsPostZero]; have hvEq : v.toNat = nv1 := by
      dsimp only [Arg.val] at hvGeB; rw [BitVec.ult, decide_eq_false_iff_not, hnv1Bv] at hvGeB
      exact Nat.le_antisymm hvLe (Nat.le_of_not_lt hvGeB)
    rw [hvEq] at hzZ; have h0LtNv1 : 0 < nv1 := Nat.succ_pos _
    let acc1 := if tightBv = 1#32 then accZ.set 0 1#64 else accZ
    have ha1L : acc1.length = nv1 := by
      by_cases ht1 : tightBv = 1#32 <;> simp [acc1, ht1, haZL]
    have hacc1B : ∀ w ∈ acc1, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000 := by
      intro w hw; rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
      have hiN : i < nv1 := by rwa [ha1L] at hi
      have hget : acc1[i]'hi = acc1.getD i 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hget]; dsimp only [acc1]
      by_cases ht1 : tightBv = 1#32
      · simp only [ht1, ↓reduceIte]; by_cases hi0 : i = 0
        · subst hi0; rw [cpc_list_getD_set_self _ _ _ (haZL.symm ▸ h0LtNv1)]; decide
        · rw [cpc_list_getD_set_ne _ _ _ (Ne.symm hi0), hzZ i hiN]; decide
      · simp only [ht1, ↓reduceIte]; rw [hzZ i hiN]; decide
    have hacc1Ev : ∀ ival : Nat → Int,
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) =
          if tightBv.toNat = 1 then 1 else 0 := by
      intro ival
      have hzInt : ∀ i < (accZ.map BitVec.toInt).length, (accZ.map BitVec.toInt).getD i 0 = 0 := by
        intro i hi; simp only [List.length_map, haZL] at hi
        rw [show (0 : Int) = (0#64 : BitVec 64).toInt from rfl,
          cpc_list_getD_map BitVec.toInt accZ i 0#64, hzZ i hi]
      have hmapPos : 0 < (accZ.map BitVec.toInt).length := by
        rw [List.length_map, haZL]; exact h0LtNv1
      rcases ht01 with ht0 | ht1
      · dsimp only [acc1]; simp only [ht0, show (0#32 = 1#32) ↔ False by decide,
          show ((0#32 : BitVec 32).toNat = 1) ↔ False by decide, ↓reduceIte]
        exact laei_zero_cs _ hmapPos hzInt
      · dsimp only [acc1]; simp only [ht1, show (1#32 : BitVec 32).toNat = 1 from rfl, ↓reduceIte]
        have hmap1 : (accZ.set 0 1#64).map BitVec.toInt =
            (accZ.map BitVec.toInt).set 0 ((accZ.map BitVec.toInt).getD 0 0 + 1) := by
          rw [cpc_list_map_set, hzInt 0 hmapPos]; rfl
        rw [hmap1, laei_add0_cs _ hmapPos, laei_zero_cs _ hmapPos hzInt, Int.zero_add]
    refine wp_join0
      (fun m1 => CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st nv1 scrLen acc1 F m1)
      (fun _ m1 hm1 => ?_)
      (fun _ hJt1 => by
        fsteps_straight; refine wp_jnz_split' (fun ht1B => ?_) (fun htNe1B => ?_)
        · have ht1 : tightBv = 1#32 := of_decide_eq_true ht1B
          fsteps_straight
          refine wp_store_acc64 scratchPtr 0 (haZL.symm ▸ h0LtNv1) (cs_mem_focus_arr.mp hmZ)
            (by dsimp only [Arg.val]; simp) fun m1 hm1 => ?_
          dsimp only [Arg.val] at hm1
          change (array (t := i64) scratchPtr (accZ.set 0 1#64) ⋆ _) m1 at hm1
          fsteps_straight; exact hJt1 m1 (by
            dsimp only [acc1]; simp only [ht1, ↓reduceIte]; exact cs_mem_focus_arr.mpr hm1)
        · have htNe1 : tightBv ≠ 1#32 := of_decide_eq_false htNe1B
          fsteps_straight
          exact hJt1 mlZ (by dsimp only [acc1]; simp only [htNe1, ↓reduceIte]; exact hmZ))
    (try dsimp only [Blocks.get_here])
    let nv1Bv : Val i64 := (negAndNv >>> (OfNat.ofNat 32 : Nat)) + (1 : Val i64)
    have hnv1Lo : (nv1Bv &&& 0xFFFFFFFF#64).toNat = nv1 := by
      rw [BitVec.toNat_and, hnv1Bv, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hnv1Lt32]
    have hnv1Hi : ((nv1Bv >>> 32) &&& 1#64).toNat = 0 := by
      rw [BitVec.eq_of_toNat_eq (x := nv1Bv >>> 32) (y := 0#64) (by
        rw [BitVec.toNat_ushiftRight, hnv1Bv, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt hnv1Lt32]; rfl)]; rfl
    have hnv1Fm : ((nv1Bv >>> 33) &&& 1#64) = 0#64 := by
      rw [BitVec.eq_of_toNat_eq (x := nv1Bv >>> 33) (y := 0#64) (by
        rw [BitVec.toNat_ushiftRight, hnv1Bv, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.lt_trans hnv1Lt32 (by decide))]; rfl)]; rfl
    dsimp only [nv1Bv] at hnv1Lo hnv1Hi hnv1Fm
    have hvmDropEq : c.header.layout.auxOff + (vmapOff - auxOff) = vmapOff :=
      Nat.add_sub_of_le hauxLeVmap
    have hvmPtrSub : vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + (vmapOff - auxOff)) :=
      hvmDropEq.symm ▸ hvmPtr
    have hvmBndSub : c.header.layout.auxOff + (vmapOff - auxOff) + 4 * (1 + nv1) ≤ cert.length := by
      rw [hvmDropEq, show 1 + nv1 = 2 + nVars by
        dsimp [nv1]; rw [Nat.add_comm nVars 1, ← Nat.add_assoc]]
      exact hvmBnd
    have hscrSumEq : scratchPtr.toNat + 8 * nv1 + (scrLen - 8 * nv1) =
        workPtr.toNat + workLen.toNat := by rw [Nat.add_assoc, Nat.add_sub_of_le hscr8Le, hscrEnd]
    have haOr : ∀ {x : BitVec 32}, (UInt32.ofBitVec x = nr.a0 ∨ UInt32.ofBitVec x = nr.a1) →
        x.toNat < d.nNodes ∧ d.nodeSortExt x.toNat = .int := fun {x} hx => by
      rcases hx with h0 | h1
      · rw [show x.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]; exact ⟨ha0Lt, ha0S⟩
      · rw [show x.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]; exact ⟨ha1Lt, ha1S⟩
    have ⟨haLt, haSort⟩ := haOr haEq; have ⟨hbLt, hbSort⟩ := haOr hbEq
    have wpAcc : ∀ {accIn : List (BitVec 64)} {mIn : Mem 64} {tid : Val i32} {sc : Val i64}
        {k : Tup Val [i64] → Expr Val Cont [i64]},
        accIn.length = nv1 →
        (∀ w ∈ accIn, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) →
        CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st nv1 scrLen accIn F mIn →
        tid.toNat < d.nNodes → d.nodeSortExt tid.toNat = .int →
        (∀ (r : BitVec 64) (accOut : List (BitVec 64)) (mOut : Mem 64),
          (r = 0#64 ∨ r = 1#64) → accOut.length = nv1 →
          CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st nv1 scrLen accOut F mOut →
          (r = 1#64 →
            (∀ w ∈ accOut, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
            ∀ ival, IsIntHom d ival →
              linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                (accOut.map BitVec.toInt) =
              linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                (accIn.map BitVec.toInt) + sc.toInt * ival tid.toNat) →
          wp Γ Q X (k (r, ())) mOut) →
        wp Γ Q X (.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "cpc_lin_accum_expr"
          (.var workPtr, .var tid, .var sc, .var vmapPtr, .var nv1Bv, .var scratchPtr, ()) k)
          mIn := by
      intro accIn mIn tid sc k haL hB hmIn htidLt htidS hCont
      apply wp_call_of_spec; dsimp only [vals, Arg.val, nv1Bv]; apply hAcc
      unfold cpcLinAccumExprSpec; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hnv1Fm)]
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, st, vmapOff - auxOff, accIn, scrLen - 8 * nv1, F,
        hctx, hwFit, hstEq, hnv1Lo.symm ▸ Nat.le_add_left 1 _, hnv1Lo.symm ▸ hnv1LeCap,
        by rw [hnv1Hi]; decide, htidLt, by rw [hnv1Hi]; simp only [↓reduceIte]; exact htidS,
        hvmPtrSub, hnv1Lo.symm ▸ hvmBndSub, hnv1Lo.symm ▸ haL, hB, hscrGe,
        hnv1Lo.symm ▸ hscrSumEq, by simpa only [hnv1Lo] using hmIn,
        fun r accOut mOut hr01 haOutL hmOut hrOk => hCont r accOut mOut hr01 (hnv1Lo ▸ haOutL)
          (hnv1Lo ▸ hmOut) fun h1 => ?_⟩
      rcases hrOk h1 with ⟨hB', hEv⟩
      rw [hnv1Hi] at hEv
      simp only [↓reduceIte, hnv1Lo, hvmDropEq, show nv1 - 1 = nVars from rfl] at hEv
      exact ⟨hB', hEv⟩
    fsteps_straight
    refine wpAcc ha1L hacc1B hm1 haLt haSort fun ra acc2 m2 hra01 ha2L hm2 hraOk => ?_
    fguard_ok (hret0_acc acc2 m2 ha2L hm2) => hraNe
    rcases hraOk (hra01.resolve_left hraNe) with ⟨hacc2B, hacc2Ev⟩
    fsteps_straight
    refine wpAcc ha2L hacc2B hm2 hbLt hbSort fun rb acc3 m3 hrb01 ha3L hm3 hrbOk => ?_
    fguard_ok (hret0_acc acc3 m3 ha3L hm3) => hrbNe
    rcases hrbOk (hrb01.resolve_left hrbNe) with ⟨hacc3B, hacc3Ev⟩
    have hacc3B_idx : ∀ i < nv1,
        -0x10000000000000 < (acc3.getD i 0#64).toInt ∧
        (acc3.getD i 0#64).toInt < 0x10000000000000 := by
      intro i hi; have hiL : i < acc3.length := by rwa [ha3L]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
      exact hacc3B _ (List.getElem_mem hiL)
    fsteps_straight
    refine wp_load_acc64_cs scratchPtr 0 (ha3L.symm ▸ h0LtNv1) (cs_mem_focus_arr.mp hm3)
      (by dsimp only [Arg.val]; simp) ?_
    fguard_ok (hret0_acc acc3 m3 ha3L hm3) => hcdLoB
    fguard_ok (hret0_acc acc3 m3 ha3L hm3) => hcdHiB
    let cdiffBv := acc3.getD 0 0#64 - hypWs[1]'hhyp1
    have hcdLo : -0x10000000000000 < cdiffBv.toInt := bv64_gt_neg52 hcdLoB
    have hcdHi : cdiffBv.toInt < 0x10000000000000 := bv64_lt_pos52 hcdHiB
    have ha3_0B := hacc3B_idx 0 h0LtNv1
    have hcdSub : cdiffBv.toInt = (acc3.getD 0 0#64).toInt - h.const := by
      dsimp [cdiffBv]; rw [hconstEq, hgd1]; exact cs_sub_toInt_exact ha3_0B.1 ha3_0B.2 hcstLo hcstHi
    fsteps_straight
    refine wp_store_acc64 scratchPtr 0 (ha3L.symm ▸ h0LtNv1) (cs_mem_focus_arr.mp hm3)
      (by dsimp only [Arg.val]; simp) fun m4 hm4 => ?_
    dsimp only [Arg.val] at hm4; let acc4 := acc3.set 0 cdiffBv
    have ha4L : acc4.length = nv1 := by simp [acc4, ha3L]
    have hacc4B : ∀ i < nv1,
        -0x10000000000000 < (acc4.getD i 0#64).toInt ∧
        (acc4.getD i 0#64).toInt < 0x10000000000000 := by
      intro i hi; dsimp only [acc4]
      by_cases hi0 : i = 0
      · subst hi0; rw [cpc_list_getD_set_self _ _ _ (ha3L.symm ▸ h0LtNv1)]; exact ⟨hcdLo, hcdHi⟩
      · rw [cpc_list_getD_set_ne _ _ _ (Ne.symm hi0)]; exact hacc3B_idx i hi
    have hsum0 : ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
        IsIntHom d ival →
        (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
          (acc4.map BitVec.toInt) +
          Cutsat.evalTermsList ctx h.const (h.terms.take 0) =
          (if tightBv.toNat = 1 then (1 : Int) else 0) + ival aBv.toNat - ival bBv.toNat := by
      intro ival ctx hih _
      have hmap4 : acc4.map BitVec.toInt =
          (acc3.map BitVec.toInt).set 0 ((acc3.map BitVec.toInt).getD 0 0 + (-h.const)) := by
        dsimp only [acc4]
        rw [cpc_list_map_set, hcdSub, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl,
          cpc_list_getD_map BitVec.toInt acc3 0 0#64]; rfl
      dsimp only [vmapTids]
      rw [List.take_zero, Cutsat.evalTermsList, hmap4,
        laei_add0_cs _ (by rw [List.length_map, ha3L]; exact h0LtNv1),
        hacc3Ev ival hih, hacc2Ev ival hih, hacc1Ev ival]
      exact cs_int_sub_add_cancel ..
    have hntBv : ((hypWs[0]'hhyp0) >>> (OfNat.ofNat 8 : Nat)).toNat = h.terms.length := by
      change ((hypWs[0]'hhyp0) >>> (8 : Nat)).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hgd0, htermsLen]
    refine wp_cs_sub_and_zero hAux64 hvmapLen hntBv rfl hnv1Bv hhypLenNt htermsLen htermsEq
      hhypPtr hcertFit hhypBnd hhypBo hscrMin hscrFit ha4L (cs_mem_focus_arr.mpr hm4)
      hacc4B hsum0 hret0_acc
      fun accF mF haFL hmF hzF hsumAll =>
        hQ 1#64 mF (Or.inr rfl) (cs_mem_to_reg hscrMin hscrFit haFL hmF) fun _ =>
          cutsat_holds_of_acc_zero hvmapLen haFL hzF hvarsLt hunw hcurLt hnr har2
            ha0S ha1S hcmp htightOk hsumAll

/-! ## 3. `cpc_check_sub_lia_cutsat_wp` -/
private theorem cs_sub_active_ctx_info {P : Prop} {wfMode : WfMode}
    {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hk : let sh := stepHdrAt cert (c.header.layout.stepOff + 4 * pos)
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes →
      workPtr.toNat + workLen.toNat < 2 ^ 64 →
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
        ws.state.cur_depth → RawCertFramed cert → certPtr.toNat + cert.length < 2 ^ 64 →
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat →
      c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length →
      c.header = (certHdrAt cert).toWire → c.header.layout.stepOff + 4 * pos + 16 ≤ cert.length →
      4 * (c.header.layout.stepOff / 4 + pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat) ≤
        cert.length →
      stepPtr = certPtr + BitVec.ofNat 64 (4 * (c.header.layout.stepOff / 4 + pos)) →
      s.header.opc.toNat = (sh.opc_flags &&& 65535#32).toNat →
      s.header.flags.toNat = (sh.opc_flags >>> 16).toNat →
      sh.n_prem.toNat = s.header.nPrem.toNat → s.header.nArg = UInt32.ofBitVec sh.n_arg →
      (certHdrAt cert).aux_bytes.toNat = c.header.auxBytes.toNat → P) : P := by
  have hu := rawStepRuleActiveCtx_unpack hact; dsimp only at hu
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, _, _, _, _⟩
  have hinv := rawDagCtx_inv hctx; have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1] at hdagC; exact Nat.lt_trans hdagC.2.2.2.2 (by decide)
  have hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat :=
    Nat.le_trans (workLayout_props p.header.nNodes.toNat c.header htotN32).2.2.2.2.2.2.2.2.2.2.2.1
      hwlLe
  have hstepOff4 : c.header.layout.stepOff = 4 * (c.header.layout.stepOff / 4) := by
    have h := (Nat.div_add_mod c.header.layout.stepOff 4).symm
    rw [hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Nat.add_zero] at h; exact h
  have hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * (c.header.layout.stepOff / 4 + pos)) :=
    by rw [hstepPtr, Nat.mul_add, ← hstepOff4]
  have hhdrMatch := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hshF := stepHdr_fields_of_toWire hhdrMatch
  have hflagsNat : s.header.flags.toNat =
      ((stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).opc_flags >>> 16).toNat := by
    let sh := stepHdrAt cert (c.header.layout.stepOff + 4 * pos)
    rw [← hhdrMatch]; dsimp only [CpcStepHdr.toWire, StepHeader.ofRaw]
    change (sh.opc_flags >>> 16).toNat % 2 ^ 16 = (sh.opc_flags >>> 16).toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul sh.opc_flags.isLt)
  exact hk hctx hworkFit hstEq hu.1 hu.2.1 hscrOffLe hu.2.2.2.2.2.1 hinv.2.2.2.1
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hstepSub
    hshF.2.1 hflagsNat (by rw [hshF.2.2.2.2.1]; rfl) hshF.2.2.2.2.2 hu.2.2.2.2.2.2.1

private c0_subexpr_slice! csCheckSubSlice from cpc_check_sub_lia_cutsat_body at []
  cut [kCsPostVmap at [after_call "cpc_cert_aux_off", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_rd_u32", after_call "cpc_rd_u32", after_call "cpc_rd_u32",
         after_call "cpc_rd_u32", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_group, body 0, after_call "cpc_aux_rd64", after_call "cpc_aux_rd64", to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
         to_jnz, jnzF, after_call "cpc_aux_rd32", to_jnz, jnzF, after_call "cpc_validate_vmap",
         to_jnz, jnzF]]
public theorem cpc_check_sub_lia_cutsat_wp (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hValVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec)
    (hJust : Γ.Has "cpc_justify_lia_cutsat_hyp" cpcJustifyLiaCutsatHypSpec) : ∀ xs m Q X,
    cpcCheckSubLiaCutsatSpec xs m Q X → Func.wp Γ cpc_check_sub_lia_cutsat_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have hLia := has_lia_check_bytes hAgree
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let auxOff := c.header.layout.auxOff
  let auxBytes := c.header.auxBytes.toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm; have hactCopy := hact
  refine cs_sub_active_ctx_info hstepPtr hact fun hctx hworkFit hstEq hcf hcertFit hscrOffLe
    hauxFit hcHdr hshEnd hnextEnd hstepSub hopcW hflagsNat hnPremEq hnArgW hauxEq => ?_
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have hcertLe64 : cert.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  let ch := certHdrAt cert; obtain ⟨_, hmSt0⟩ := cpcWork_focus_state hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m := by fperm hm
  have hmCh := bytes_focus_certHdr hcf.1 hcertLe64 hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) hshEnd hcertLe64 hmCert0
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScr : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by rw [hstEq]; rfl
  fsplit_wp csCheckSubSlice_eq
  refine wp_let_tail fun kCsPostVmap hkCsPostVmap => ?_
  unfold csCheckSubSlice
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  fsteps_straight; rw [hstCert]; c0_hcall hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hcHdr]; fsteps_straight
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_; fsteps_straight
  refine cs_ld_sh0 hmSh hstepPtr ?_; fsteps_straight; refine cs_ld_sh0 hmSh hstepPtr ?_
  fsteps_straight; refine cs_ld_sh_off 8 hmSh (congrArg (· + 8#64) hstepPtr) (by decide)
    sh.slice_n_prem ?_
  fsteps_straight; refine cs_ld_sh_off 12 hmSh (congrArg (· + 12#64) hstepPtr) (by decide)
    sh.slice_n_arg ?_
  fguard_ok herr0M => hopcB; fguard_ok herr0M => hfl1B; fguard_ok herr0M => hna4B
  have hopcLia : s.header.opc = StepOp.subLia.toUInt16 := by
    have h1 := congrArg BitVec.toNat hopcB
    change (sh.opc_flags &&& 0xFFFF#32).toNat = _ at h1
    apply UInt16.toNat_inj.mp; rw [hopcW, h1]; rfl
  have hsFl1 : s.header.flags = 1 := by apply UInt16.toNat_inj.mp; rw [hflagsNat, hfl1B]; rfl
  have hsArg4 : s.header.nArg.toNat = 4 := by rw [hnArgW, UInt32.toNat_ofBitVec, hna4B]; rfl
  have haidxN : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      4 + s.header.nPrem.toNat := by
    change (4#64 + BitVec.setWidth 64 sh.n_prem).toNat = _
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, bv32_setWidth64_toNat,
      hnPremEq, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left (hnPremEq ▸ sh.n_prem.isLt) 4)
        (by decide))]
  have haidxK : ∀ (k : Nat) (kv : Val i64), kv.toNat = k → k < 4 →
      (((4 : Val i64) + BitVec.setWidth 64 sh.n_prem) + kv).toNat =
        4 + s.header.nPrem.toNat + k := fun k kv hkv hk => by
    have hsum : 4 + s.header.nPrem.toNat + k < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_left (hnPremEq ▸ sh.n_prem.isLt) 4) hk)
        (by decide)
    rw [BitVec.toNat_add, haidxN, hkv, Nat.mod_eq_of_lt hsum]
  have wpRdArg : ∀ {aIdx : Arg Val i64} {kOff : Nat} {cont : Tup Val [i32] → Expr Val Cont [i64]},
      kOff < 4 → aIdx.val.toNat = 4 + s.header.nPrem.toNat + kOff →
      (∀ v : Val i32, wp Γ Q X (cont (v, ())) m) →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepPtr, aIdx, ()) cont) m := by
    intro aIdx kOff cont hk ha hkCont
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    have hfitK : 4 * (stepOff / 4 + pos + aIdx.val.toNat) + 4 ≤ cert.length := by
      rw [ha, show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + kOff) =
        (stepOff / 4 + pos + 4 + s.header.nPrem.toNat) + kOff by simp only [Nat.add_assoc]]
      have h1 : (stepOff / 4 + pos + 4 + s.header.nPrem.toNat) + kOff + 1 ≤
          stepOff / 4 + pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat := by
        rw [Nat.add_assoc, hsArg4]; exact Nat.add_le_add_left (Nat.succ_le_of_lt hk) _
      have h2 : 4 * (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + kOff) + 4 =
          4 * (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + kOff + 1) := (Nat.mul_add 4 _ 1).symm
      rw [h2]; exact Nat.le_trans (Nat.mul_le_mul_left 4 h1) hnextEnd
    exact ⟨certPtr, cert, stepOff / 4 + pos, _, hstepSub, hcertFit, hfitK, hmCert0, hkCont _⟩
  fsteps_straight; refine wpRdArg (kOff := 0) (by decide)
    (by dsimp only [Arg.val]; rw [haidxN, Nat.add_zero]) fun lp0 => ?_
  fsteps_straight; refine wpRdArg (kOff := 1) (by decide) (haidxK 1 _ rfl (by decide)) fun lp1 => ?_
  fsteps_straight; refine wpRdArg (kOff := 2) (by decide) (haidxK 2 _ rfl (by decide)) fun lc0 => ?_
  fsteps_straight; refine wpRdArg (kOff := 3) (by decide) (haidxK 3 _ rfl (by decide)) fun lc1 => ?_
  fsteps_straight
  generalize BitVec.setWidth 64 lp0 = lpOffBv; generalize BitVec.setWidth 64 lp1 = lpLenBv
  generalize BitVec.setWidth 64 lc0 = lcOffBv; generalize BitVec.setWidth 64 lc1 = lcLenBv
  frecipe cs_ok_ herr0M; frecipe cs_ok_ herr0M
  fguard_ok herr0M => hlpOLeB; fguard_ok herr0M => hlpLLeB
  fguard_ok herr0M => hlcOLeB; fguard_ok herr0M => hlcLLeB
  fguard_ok herr0M => hlpL8B; fguard_ok herr0M => hlcL8B
  fguard_ok herr0M => hlpGe16B; fguard_ok herr0M => hlcGe24B
  refine cs_step_arg_bounds (certPtr := certPtr) (auxOff := auxOff)
    hlpOLeB hlpLLeB hlcOLeB hlcLLeB hlpL8B hlcL8B hlpGe16B hlcGe24B
    fun hlpOLe hlpLLe hlcOLe hlcLLe hlpL8 _hlcL8 hlpGe16 _hlcGe24 hlpPtrEq hlcPtrEq => ?_
  rw [hauxEq] at hlpOLe hlpLLe hlcOLe hlcLLe
  have hlpSumAux : lpOffBv.toNat + lpLenBv.toNat ≤ auxBytes :=
    Nat.add_comm lpLenBv.toNat lpOffBv.toNat ▸ Nat.add_le_of_le_sub hlpOLe hlpLLe
  have hlcSumAux : lcOffBv.toNat + lcLenBv.toNat ≤ auxBytes :=
    Nat.add_comm lcLenBv.toNat lcOffBv.toNat ▸ Nat.add_le_of_le_sub hlcOLe hlcLLe
  have hlpAddN : (lpOffBv + lpLenBv).toNat = lpOffBv.toNat + lpLenBv.toNat :=
    cpc_bv64_add_small (Nat.lt_of_le_of_lt hlpOLe (Nat.lt_trans haux32 (by decide)))
      (Nat.lt_of_le_of_lt (Nat.le_trans hlpLLe (Nat.sub_le _ _)) (Nat.lt_trans haux32 (by decide)))
  have hlcAddN : (lcOffBv + lcLenBv).toNat = lcOffBv.toNat + lcLenBv.toNat :=
    cpc_bv64_add_small (Nat.lt_of_le_of_lt hlcOLe (Nat.lt_trans haux32 (by decide)))
      (Nat.lt_of_le_of_lt (Nat.le_trans hlcLLe (Nat.sub_le _ _)) (Nat.lt_trans haux32 (by decide)))
  refine wp_join_grp_mem
    (fun _ => lpOffBv.toNat + lpLenBv.toNat ≤ lcOffBv.toNat ∨
      lcOffBv.toNat + lcLenBv.toNat ≤ lpOffBv.toNat)
    (fun _ hdisj => ?_)
    (fun _ hJdisj => by
      fsteps_straight; refine wp_jnz_split' (fun h1B => ?_) (fun _ => ?_)
      · fsteps_straight; apply hJdisj; left
        dsimp only [Arg.val] at h1B; simpa [BitVec.ule, hlpAddN] using h1B
      · fsteps_straight; refine wp_jnz_split' (fun h2B => ?_)
          (fun _ => by fsteps_straight; exact herr0M)
        fsteps_straight; apply hJdisj; right
        dsimp only [Arg.val] at h2B; simpa [BitVec.ule, hlcAddN] using h2B)
  have hlpEnd : auxOff + lpOffBv.toNat + lpLenBv.toNat ≤ cert.length :=
    Nat.add_assoc auxOff _ _ ▸ Nat.le_trans (Nat.add_le_add_left hlpSumAux auxOff) hauxFit
  have hlcEnd : auxOff + lcOffBv.toNat + lcLenBv.toNat ≤ cert.length :=
    Nat.add_assoc auxOff _ _ ▸ Nat.le_trans (Nat.add_le_add_left hlcSumAux auxOff) hauxFit
  let lpBytes := (cert.drop (auxOff + lpOffBv.toNat)).take lpLenBv.toNat
  have hlpMulDiv : 8 * (lpLenBv.toNat / 8) = lpLenBv.toNat := by
    have h := Nat.div_add_mod lpLenBv.toNat 8; rw [hlpL8, Nat.add_zero] at h; exact h
  have hlpBytesLen : lpBytes.length = 8 * (lpLenBv.toNat / 8) := by
    dsimp [lpBytes]; rw [hlpMulDiv, List.length_take_of_le (by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlpEnd)]
  obtain ⟨pwords, hpwordsLen, hpwordsBo⟩ := Common.exists_words (lpLenBv.toNat / 8) lpBytes
    hlpBytesLen
  have hpwords8 : 8 * pwords.length = lpLenBv.toNat := by rw [hpwordsLen, hlpMulDiv]
  have hpwords2 : 2 ≤ pwords.length := by
    rw [hpwordsLen]; exact Nat.le_div_iff_mul_le (by decide) |>.mpr hlpGe16
  have hpwordsBo' : bytesOf (t := i64) pwords =
      (cert.drop (auxOff + lpOffBv.toNat)).take (8 * pwords.length) := by
    rw [bytesOf_i64_eq_bytes64_cs, hpwords8]; exact hpwordsBo
  have hpwordsBnd : auxOff + lpOffBv.toNat + 8 * pwords.length ≤ cert.length :=
    hpwords8.symm ▸ hlpEnd
  have hp0Lt : 0 < pwords.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) hpwords2
  have hp1Lt : 1 < pwords.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) hpwords2
  fsteps_straight
  refine wp_call_aux_rd64_at hAux64 (auxOff + lpOffBv.toNat) hmCert0 hlpPtrEq hcertFit
    (cs_mul8_add_lt hpwordsBnd hp0Lt) ?_
  dsimp only [Arg.val]
  rw [show auxOff + lpOffBv.toNat + (0 : Val i64).toNat = auxOff + lpOffBv.toNat + 8 * 0 from rfl,
    auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' hp0Lt]
  refine wp_call_aux_rd64_at hAux64 (auxOff + lpOffBv.toNat) hmCert0 hlpPtrEq hcertFit
    (cs_mul8_add_lt hpwordsBnd hp1Lt) ?_
  dsimp only [Arg.val]
  rw [show auxOff + lpOffBv.toNat + (8 : Val i64).toNat = auxOff + lpOffBv.toNat + 8 * 1 from rfl,
    auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' hp1Lt]
  frecipe cs_ok_ herr0M; fsteps_straight
  generalize hnVarsDef : ((pwords[0]'hp0Lt) >>> (OfNat.ofNat 32 : Nat)) = nVarsBv
  let nHypsBv := pwords[1]'hp1Lt; fguard_ok herr0M => hnvNz; fguard_ok herr0M => hnvMax
  fguard_ok herr0M => hnhNz; fguard_ok herr0M => hnhMax
  have hnvPos : 1 ≤ nVarsBv.toNat :=
    Nat.pos_of_ne_zero fun h => hnvNz (BitVec.eq_of_toNat_eq h)
  have hnhPos : 1 ≤ nHypsBv.toNat :=
    Nat.pos_of_ne_zero fun h => hnhNz (BitVec.eq_of_toNat_eq h)
  refine wp_join_grp_mem (ts := [i64]) (fun x => x.1.toNat ≤ auxBytes)
    (fun x hendLe => ?_)
    (fun _ hJend => by
      fsteps_straight; refine wp_jnz_split'
        (fun _ => by
          fsteps_straight; exact hJend (lpOffBv + lpLenBv, ()) (hlpAddN.symm ▸ hlpSumAux))
        (fun _ => by
          fsteps_straight; exact hJend (lcOffBv + lcLenBv, ()) (hlcAddN.symm ▸ hlcSumAux)))
  rcases x with ⟨endAb, ⟨⟩⟩; fsteps_straight
  generalize hvmDef : ((endAb + (7 : Val i64)) &&& ~~~(7 : Val i64)) = vmapOffBv
  fguard_ok herr0M => hvmapOLeB; fguard_ok herr0M => hvmapBndB
  have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by
    rw [bv32_setWidth64_toNat, hauxEq] at hvmapOLeB; exact hvmapOLeB
  have hnv2Lt64 : 2 + nVarsBv.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hnvMax 2) (by decide)
  have hvmapBnd : auxOff + vmapOffBv.toNat + 4 * (2 + nVarsBv.toNat) ≤ cert.length := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hvmapOLeB), bv32_setWidth64_toNat, hauxEq]
      at hvmapBndB
    have hsh : (((2 : Val i64) + nVarsBv) <<< (2 : Nat)).toNat = 4 * (2 + nVarsBv.toNat) := by
      have ha : ((2 : Val i64) + nVarsBv).toNat = 2 + nVarsBv.toNat := by
        rw [cpc_bv64_add_small (by decide) (Nat.lt_of_le_of_lt hnvMax (by decide))]; rfl
      have hlt64 : (2 + nVarsBv.toNat) * 4 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.add_le_add_left hnvMax 2)) (by decide)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ha, Nat.mod_eq_of_lt hlt64, Nat.mul_comm]
    change (((2 : Val i64) + nVarsBv) <<< (2 : Nat)).toNat ≤ _ at hvmapBndB
    rw [hsh] at hvmapBndB
    have hsum := Nat.add_comm (4 * (2 + nVarsBv.toNat)) vmapOffBv.toNat ▸
      Nat.add_le_of_le_sub hvmapOLe hvmapBndB
    exact Nat.add_assoc auxOff _ _ ▸ Nat.le_trans (Nat.add_le_add_left hsum auxOff) hauxFit
  have hvmapPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + vmapOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
    dsimp only [auxOff]; rw [← ptr_add_ofNat_assoc, Common.bv64_ofNat_toNat]
  have hvmap4 : auxOff + vmapOffBv.toNat + 4 ≤ cert.length := by
    have h4 : 4 ≤ 4 * (2 + nVarsBv.toNat) :=
      Nat.le_trans (by decide : 4 ≤ 4 * 2) (Nat.mul_le_mul_left 4 (Nat.le_add_right 2 _))
    exact Nat.le_trans (Nat.add_le_add_left h4 _) hvmapBnd
  fsteps_straight; c0_hcall hAux32
  refine ⟨certPtr, cert, auxOff + vmapOffBv.toNat, _, hvmapPtrEq, hcertFit,
    by change _ + 0 + 4 ≤ _; rw [Nat.add_zero]; exact hvmap4, hmCert0, ?_⟩
  frecipe cs_ok_ herr0M
  have hnv1N : (nVarsBv + (1 : Val i64)).toNat = nVarsBv.toNat + 1 :=
    cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_succ hnvMax) (by decide))
  have hmValVm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆ F)) m := by
    have h1 := hm; rw [cpcWork_at_eq] at h1; fperm h1
  fsteps_straight; c0_hcall hValVmap
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws.state, vmapOffBv.toNat, _,
    hctx, hstEq, hnv1N.symm ▸ Nat.le_add_left 1 _,
    hnv1N.symm ▸ Nat.le_trans (Nat.succ_le_succ hnvMax) (by decide), by decide,
    hvmapPtrEq, by rw [hnv1N, show 1 + (nVarsBv.toNat + 1) = 2 + nVarsBv.toNat from by
      rw [Nat.add_comm nVarsBv.toNat 1, ← Nat.add_assoc]]; exact hvmapBnd,
    hmValVm, fun rvm hrvm01 hrvmOk => ?_⟩
  fguard_ok herr0M => hrvmNz; rw [← hkCsPostVmap]
  have hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 nVarsBv.toNat,
      vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .int := by
    have h1 := hrvmOk (hrvm01.resolve_left hrvmNz)
    simpa only [hnv1N, show (1 : Val i64).toNat = 1 from rfl, show (0 : Val i64) = 0#64 from rfl,
      Nat.add_sub_cancel, ↓reduceIte] using h1
  fsteps_straight
  refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  fsteps_straight
  refine wp_load_state_u64 40 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  fsteps_straight
  refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  fsteps_straight; rw [hstWLen, hstScr]
  let rawSw := ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)
  have hrawSw : rawSw.toNat = (remScr / 8) * 8 := by
    have hltScr : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrOffLe workLen.isLt
    have hsub : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = remScr := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltScr]; exact hscrOffLe)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltScr]
    have hrem64 : (remScr / 8) * 8 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_mul_le_self remScr 8) (Nat.sub_le _ _)) workLen.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hrem64]
  refine wp_join_grp_mem (ts := [i64]) (fun x => x.1.toNat ≤ remScr ∧ x.1.toNat ≤ 0x40000000)
    (fun x hx => ?_) (fun _ hJsw => by
      refine wp_jnz_split'
        (fun hgtB => by
          fsteps_straight; have h : 0x40000000 < rawSw.toNat := cpc_bv_ult_true hgtB
          exact hJsw (0x40000000#64, ())
            ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le (hrawSw ▸ h) (Nat.div_mul_le_self remScr 8)),
             Nat.le_refl _⟩)
        (fun hleB => by
          fsteps_straight; have h : rawSw.toNat ≤ 0x40000000 := cpc_bv_ult_false hleB
          exact hJsw (_, ()) ⟨hrawSw ▸ Nat.div_mul_le_self remScr 8, h⟩))
  rcases x with ⟨swBv, ⟨⟩⟩; rcases hx with ⟨hswLe, hswCap⟩
  fguard_ok herr0M => hswMinB
  have hscrMin : 8 * (nVarsBv.toNat + 1) + 64 ≤ remScr := by
    have hneed : (((nVarsBv + (1 : Val i64)) <<< (3 : Nat)) + (64 : Val i64)).toNat =
        8 * (nVarsBv.toNat + 1) + 64 := by
      have hs3 : ((nVarsBv + (1 : Val i64)) <<< (3 : Nat)).toNat = 8 * (nVarsBv.toNat + 1) := by
        rw [cpc_bv64_shl3_nat_toNat (by
          rw [hnv1N]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.succ_le_succ hnvMax))
            (by decide)), hnv1N]
      rw [cpc_bv64_add_small (by
        rw [hs3]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.succ_le_succ hnvMax))
          (by decide)) (by decide), hs3]; rfl
    change (((nVarsBv + (1 : Val i64)) <<< (3 : Nat)) + (64 : Val i64)).toNat ≤ swBv.toNat
      at hswMinB
    rw [hneed] at hswMinB; exact Nat.le_trans hswMinB hswLe
  have hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64 :=
    cs_work_scr_fit hworkFit hscrOffLe
  obtain ⟨Rlia, hpbL, hcbL, hmLia, hUnfLia⟩ :=
    lia_mem_pack hlpPtrEq hlcPtrEq hlpEnd hlcEnd hdisj hcertFit hscrFit hswLe hm
  fsteps_straight; c0_hcall hLia
  refine ⟨_, _, Rlia, hpbL.symm, hcbL.symm,
    hpbL.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans hlpLLe (Nat.sub_le _ _))
      (Nat.lt_trans haux32 (by decide)),
    hcbL.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans hlcLLe (Nat.sub_le _ _))
      (Nat.lt_trans haux32 (by decide)),
    Nat.lt_of_le_of_lt hswCap (by decide), hmLia, fun rLia m1 hrLia01 hm1 hrLiaOk => ?_⟩
  have hm1Inv : InvMem m1 := hUnfLia m1 hm1; fguard_ok (herr0 m1 hm1Inv) => hrLia1
  obtain ⟨wsP, nVars0, hyps, hwsPBo, hparseP, hunsat⟩ := hrLiaOk hrLia1
  have hwsPEq : wsP = pwords := by
    apply bytesOf64_inj
    rw [bytesOf_i64_eq_bytes64_cs, bytesOf_i64_eq_bytes64_cs, hwsPBo]; exact hpwordsBo.symm
  rw [hwsPEq] at hparseP
  have hprobUnp : nVars0 = nVarsBv.toNat ∧ hyps.length = nHypsBv.toNat ∧
      ∃ endOff, Cutsat.parseHypsW pwords nVarsBv.toNat 2 nHypsBv.toNat = some (hyps, endOff) := by
    unfold Cutsat.parseProbW at hparseP; simp only [hpwords2, ↓reduceIte] at hparseP
    split at hparseP
    · cases hph : Cutsat.parseHypsW pwords ((pwords.getD 0 0#64).toNat / 2 ^ 32)
          2 (pwords.getD 1 0#64).toNat with
      | none => rw [hph] at hparseP; cases hparseP
      | some pr =>
        rcases pr with ⟨hs, eo⟩
        rw [hph] at hparseP; simp only [Option.some.injEq, Prod.mk.injEq] at hparseP
        rcases hparseP with ⟨hnvEq, rfl⟩
        have hgd0 : (pwords.getD 0 0#64).toNat / 2 ^ 32 = nVarsBv.toNat := by
          rw [← hnVarsDef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp0Lt,
            Option.getD_some]
          change _ = ((pwords[0]'hp0Lt) >>> (32 : Nat)).toNat
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hgd1 : pwords.getD 1 0#64 = nHypsBv := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1Lt, Option.getD_some]
        rw [hgd0] at hnvEq hph; rw [hgd1] at hph
        exact ⟨hnvEq.symm, parseHypsW_len pwords nVarsBv.toNat 2 nHypsBv.toNat hs eo hph, eo, hph⟩
    · cases hparseP
  rcases hprobUnp with ⟨hnv0Eq, hhypsLen, endOff, hparseAll⟩; subst hnv0Eq
  have hpwordsBvN : (lpLenBv >>> (OfNat.ofNat 3 : Nat)).toNat = pwords.length := by
    change (lpLenBv >>> (3 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hpwordsLen]
  let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 nVarsBv.toNat
  frecipe step_cs_justify_hyps

/-! ## 4. Top-Level Entrypoints `cpc_check_phase1_core_bytes_wp` &
  `cpc_check_sundance_core_bytes_wp` -/
public theorem cpc_check_phase1_core_bytes_wp (Γ : Env) (R0 : RawStepRulePred)
    (hValDag : Γ.Has "cpc_validate_dag" cpcValidateDagSpec)
    (hReplay : Γ.Has "cpc_replay_loop" (cpcReplayLoopSpec R0)) : ∀ xs m Q X,
    cpcCheckPhase1CoreBytesSpec R0 xs m Q X →
      Func.wp Γ Entry.cpc_check_phase1_core_bytes_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, F, hin0Len, hcertLen, hm, hQ⟩
  dsimp only [Func.wp, Entry.cpc_check_phase1_core_bytes_body]
  fsteps_straight; c0_hcall hValDag
  refine ⟨in0, cert, F, hin0Len, hcertLen, hm, fun rD m1 hrD01 hrD0 hrD1 => ?_⟩
  fguard_split hz, hnz =>
    exact hQ 0#64 m1 (Or.inl rfl) (hrD0 hz) (fun h => absurd h (by decide))
  have h1 : rD = 1#64 := hrD01.resolve_left hnz
  rcases hrD1 h1 with ⟨p, rom, c, hsp, hdc, hpwf, hdwf, _, _, ⟨hdagT, hvCert⟩, hmReady⟩
  rcases (DagView.wf_iff_validateTables (d := ⟨p, c⟩)).mp hdwf with ⟨aS, aSy, aN, hvt, _⟩
  fsteps_straight; c0_hcall hReplay
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, aS, aSy, aN, F, hdagT,
    hvCert, hsp, hdc, hvt, hmReady, fun rR m2 hrR01 hm2 hok => ?_⟩
  fsteps_straight; exact hQ rR m2 hrR01 hm2 (fun h1R => ⟨p, rom, c, hsp, hdc, hpwf, hok h1R⟩)
public theorem cpc_check_sundance_core_bytes_wp (Γ : Env) (R : BitVec 64 → RawStepRulePred)
    (hValCert : Γ.Has "cpc_validate_cert_mode" cpcValidateCertModeSpec)
    (hCarve : Γ.Has "cpc_carve_work" cpcCarveWorkSpec)
    (hReplayExt : Γ.Has "cpc_replay_loop_ext" (cpcReplayLoopExtSpec R)) : ∀ xs m Q X,
    cpcCheckSundanceCoreBytesSpec (R 7#64) xs m Q X →
      Func.wp Γ Entry.cpc_check_sundance_core_bytes_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, F, hin0Len, hcertLen, hm, hQ⟩
  dsimp only [Func.wp, Entry.cpc_check_sundance_core_bytes_body]
  have hmVal : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (region workPtr workLen.toNat ⋆ F)) m :=
    by fperm hm
  fsteps_straight; c0_hcall hValCert
  refine ⟨in0, cert, region workPtr workLen.toNat ⋆ F, hin0Len, hcertLen, hmVal,
    fun rC m1 hrC01 hm1 hrC1 => ?_⟩
  have hm1' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m1 :=
    by fperm hm1
  fguard_ok (hQ 0#64 m1 (Or.inl rfl) hm1' (fun h => absurd h (by decide))) => hnzC
  have h1C : rC = 1#64 := hrC01.resolve_left hnzC
  rcases hrC1 h1C with ⟨hin0Fit, hcertFit, hvCertM, p, rom, c, hsp, hdc, _, hdtWf, _⟩
  have hdagT : RawDagFramed true in0Ptr in0 certPtr cert := by
    have hvU := hvCertM; unfold RawCertTablesValidMode at hvU
    rcases hvU with ⟨hvP, hcf, htotS, htotSy, htotN, _, _, _⟩
    unfold RawProbValidMode at hvP
    exact ⟨hvP.1.1, hin0Fit, by simp only [↓reduceIte]; exact ⟨hcf, hcertFit, htotS, htotSy, htotN⟩⟩
  rcases rawDagCtx_of_rawCertTablesValidMode hdagT hvCertM hsp hdc with
    ⟨allSorts, allSyms, allNodes, hctx⟩
  fsteps_straight; c0_hcall hCarve
  refine ⟨in0, cert, p, rom, c, F, hin0Len, hcertLen, hdagT, hsp, hdc, hm1',
    fun rW m2 hrW01 hm2_0 hm2_1 => ?_⟩
  fguard_split hz, hnzW =>
    rw [hm2_0 hz]; exact hQ 0#64 m1 (Or.inl rfl) hm1' (fun h => absurd h (by decide))
  have h1W : rW = 1#64 := hrW01.resolve_left hnzW
  fsteps_straight; c0_hcall hReplayExt
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, F, hctx, hm2_1 h1W, fun rR m3 hrR01 hm3 hok => ?_⟩
  fsteps_straight
  exact hQ rR m3 hrR01 hm3 (fun h1R => ⟨p, rom, c, hsp, hdc, hdtWf (by decide), hok h1R⟩)

#assert_std3 cpc_match_lia_cutsat_atom_wp
#assert_std3 cpc_check_sub_lia_cutsat_wp
#assert_std3 cpc_check_phase1_core_bytes_wp
#assert_std3 cpc_check_sundance_core_bytes_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
