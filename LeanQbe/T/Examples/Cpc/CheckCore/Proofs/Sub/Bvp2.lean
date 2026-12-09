/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Proofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega
/-!
# Shared BV Polynomial (`StepOp.subBvp` `0x0085`) WP Proofs Part 2 (`Cpc.CheckCore.Proofs.Sub.Bvp2`)
Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for the remaining 5 BvPoly C0 functions in `Cpc.CheckCore.Src.SubBvpLrat`:
`cpc_bv_lit_matches_hyp_wp`, `cpc_bv_justify_hyp_wp`, `cpc_bv_match_goal_lit_bdd_wp`,
`cpc_bv_justify_goal_wp`, `cpc_check_sub_bvp_wp`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
public section
private theorem wp_load_array_u32_loc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem
    64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load
    i32 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi) ?_ hk
  rw [ha]; exact loadVal_array (t := i32) (by decide) hi hm
private theorem cpcWorkAt_eq_bvp2 (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat) (ws :
    CpcWork) : CpcWork.At workPtr wl remScr ws = (bytes workPtr ws.state.toBytes ⋆ array (t := i32)
    (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
    wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ region
    (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm
private theorem bv_or_shl32_toNat {lo hi : BitVec 64} (hlo : lo.toNat < 2 ^ 32) (hhi : hi.toNat < 2
    ^ 32) : (lo ||| (hi <<< 32)).toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
  have hsh : (hi <<< 32).toNat = hi.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_or, hsh]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  by_cases hi32 : i < 32
  · have h1 : (hi.toNat * 2 ^ 32).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp; omega
    have h2 : (lo.toNat + 2 ^ 32 * hi.toNat).testBit i = lo.toNat.testBit i := by
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlo]; simp [hi32]
    rw [h1, h2, Bool.or_false]
  · have hge : 32 ≤ i := by omega
    have h1 : lo.toNat.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge))
    have h2 : (lo.toNat + 2 ^ 32 * hi.toNat).testBit i = (hi.toNat * 2 ^ 32).testBit i := by
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlo, Nat.mul_comm hi.toNat,
        Nat.testBit_two_pow_mul]; simp [hi32, hge]
    rw [h1, h2, Bool.false_or]
private theorem auxRd64_toBytes8 (w : BitVec 64) : auxRd64 (Int.toBytes 8 w.toInt) 0 = w := by
  have hlen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
  rcases hbs : Int.toBytes 8 w.toInt with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [hbs] at hlen; simp at hlen)
  have hof := _root_.ofBytes_toBytes 8 w.toInt; rw [hbs] at hof
  have htake : (w.toInt).take 64 = (w.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]; have := w.isLt; cases w.msb
    · simp; exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [↓reduceIte]
      rw [show ((2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl]; omega
  rw [show 8 * 8 = 64 from rfl, htake] at hof
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  have hnat : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
      2 ^ 32 * (b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat) = w.toNat := by
    simp only [Int.ofBytes, List.foldr] at hof; omega
  apply BitVec.eq_of_toNat_eq; unfold auxRd64
  rw [bv_or_shl32_toNat (auxRd32_lt _ _) (auxRd32_lt _ _)]; unfold auxRd32
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  rw [bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; exact hnat
private theorem auxRd64_bytesOf_getD : ∀ (ws : List (BitVec 64)) (k : Nat), k < ws.length →
      auxRd64 (bytesOf (t := i64) ws) (8 * k) = ws.getD k 0#64
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) 0 = w
    have htk : (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).take 8 = Int.toBytes 8 w.toInt :=
      List.take_left' (Int.toBytes_length 8 w.toInt)
    rw [← auxRd64_take (n := 8) (by omega), htk, auxRd64_toBytes8]
  | w :: rest, k + 1, hk => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) (8 * (k + 1)) =
      rest.getD k 0#64
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← auxRd64_drop,
      List.drop_left' (Int.toBytes_length 8 w.toInt)]
    exact auxRd64_bytesOf_getD rest k (Nat.lt_of_succ_lt_succ hk)
private theorem auxRd64_cert_of_bytesOf {cert : List UInt8} {off k : Nat} {ws : List (BitVec 64)}
    (hbo : bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length)) (hk : k < ws.length) :
    auxRd64 cert (off + 8 * k) = ws.getD k 0#64 := by
  rw [← auxRd64_drop, ← auxRd64_take (n := 8 * ws.length) (by omega), ← hbo]
  exact auxRd64_bytesOf_getD ws k hk
private theorem bytesOf64_length :
    ∀ (ws : List (BitVec 64)), (bytesOf (t := i64) ws).length = 8 * ws.length
  | [] => rfl
  | w :: rest => by
    change (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).length = 8 * (rest.length + 1)
    rw [List.length_append, Int.toBytes_length, bytesOf64_length rest]; omega
private theorem bytesOf64_inj {xs ys : List (BitVec 64)} (h : bytesOf (t := i64) xs = bytesOf (t :=
    i64) ys) : xs = ys := by
  have hlen : xs.length = ys.length := by
    have h1 := congrArg List.length h; rw [bytesOf64_length, bytesOf64_length] at h1; omega
  apply List.ext_getElem hlen; intro k hk1 hk2; have h1 := auxRd64_bytesOf_getD xs k hk1
  have h2 := auxRd64_bytesOf_getD ys k hk2; rw [h, h2] at h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
    List.getElem?_eq_getElem hk2] using h1.symm
private theorem bytesOf64_append : ∀ (xs ys : List (BitVec 64)),
      bytesOf (t := i64) (xs ++ ys) = bytesOf (t := i64) xs ++ bytesOf (t := i64) ys
  | [], _ => rfl
  | w :: rest, ys => by
    change Int.toBytes 8 w.toInt ++ bytesOf (t := i64) (rest ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) ++ bytesOf (t := i64) ys
    rw [bytesOf64_append rest ys, List.append_assoc]
private theorem bytesOf64_drop_take (ws : List (BitVec 64)) (lo cnt : Nat) (hle : lo + cnt ≤
    ws.length) : bytesOf (t := i64) ((ws.drop lo).take cnt) = ((bytesOf (t := i64) ws).drop (8 *
    lo)).take (8 * cnt) := by
  have hsp : ws = ws.take lo ++ ((ws.drop lo).take cnt ++ ws.drop (lo + cnt)) := by
    have h1 : ws = ws.take lo ++ ws.drop lo := (List.take_append_drop lo ws).symm
    have h2 : ws.drop lo = (ws.drop lo).take cnt ++ (ws.drop lo).drop cnt :=
      (List.take_append_drop cnt (ws.drop lo)).symm
    rw [List.drop_drop] at h2; rw [← h2]; exact h1
  conv => rhs; rw [hsp]
  rw [bytesOf64_append, bytesOf64_append]
  have hl1 : (bytesOf (t := i64) (ws.take lo)).length = 8 * lo := by
    rw [bytesOf64_length, List.length_take_of_le (by omega)]
  have hl2 : (bytesOf (t := i64) ((ws.drop lo).take cnt)).length = 8 * cnt := by
    rw [bytesOf64_length, List.length_take_of_le (by simp; omega)]
  rw [List.drop_left' hl1, List.take_left' hl2]
private theorem cert_bytesOf_subslice {cert : List UInt8} {off lo hi : Nat} {ws : List (BitVec 64)}
    (hbo : bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length)) (hlo : lo ≤ hi) (hhi : hi ≤
    ws.length) :
    let sub := (ws.drop lo).take (hi - lo)
    sub.length = hi - lo ∧ bytesOf (t := i64) sub = (cert.drop (off + 8 * lo)).take (8 * sub.length)
    := by
  have hsubL : ((ws.drop lo).take (hi - lo)).length = hi - lo := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨hsubL, ?_⟩
  rw [hsubL, bytesOf64_drop_take ws lo (hi - lo) (by omega), hbo, List.drop_take,
    List.take_take, List.drop_drop, show min (8 * (hi - lo)) (8 * ws.length - 8 * lo) =
      8 * (hi - lo) by omega]
private theorem bv_array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^
    64) : array (t := i64) p ws = bytes p (bytesOf (t := i64) ws) := by
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i64) p ws (by change 8 * ws.length ≤ _; omega) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i64) p ws (by change 8 * ws.length ≤ _; omega)
private theorem cert_split_bp_array {certPtr bpPtr : BitVec 64} {cert : List UInt8} {bpOff : Nat}
    {bpWs : List (BitVec 64)} (hfit : certPtr.toNat + cert.length < 2 ^ 64) (hptr : bpPtr = certPtr
    + BitVec.ofNat 64 bpOff) (hbnd : bpOff + 8 * bpWs.length ≤ cert.length) (hbo : bytesOf (t :=
    i64) bpWs = (cert.drop bpOff).take (8 * bpWs.length)) : ∃ Rcert : Mem 64 → Prop, bytes certPtr
    cert = (array (t := i64) bpPtr bpWs ⋆ Rcert) := by
  have hsp := bytes_slice certPtr cert bpOff (8 * bpWs.length) hbnd (by omega)
  rw [← hptr, ← hbo, ← bv_array64_eq_bytes bpPtr bpWs (by omega)] at hsp; exact ⟨_, hsp⟩
private theorem bytes_split_ordered_bvp2 (a : BitVec 64) (bs : List UInt8) (o1 l1 o2 l2 : Nat) (h12
    : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) : ∃ F : Mem 64 → Prop,
    bytes a bs = (bytes (a + BitVec.ofNat 64 o1) (sliceBytes bs o1 l1) ⋆ bytes (a + BitVec.ofNat 64
    o2) (sliceBytes bs o2 l2) ⋆ F) := by
  have hs1 := bytes_slice a bs o1 l1 (by omega) hfit
  have hs2 := bytes_slice (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1)) (o2 - (o1 + l1)) l2
    (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
  have hptr2 : a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      a + BitVec.ofNat 64 o2 := by rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hsl2 : ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = sliceBytes bs o2 l2 := by
    unfold sliceBytes; rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  rw [hptr2, hsl2] at hs2
  refine ⟨bytes a (bs.take o1) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1)) ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2))
      ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2)), ?_⟩
  rw [hs1, hs2]; unfold sliceBytes
  funext m; apply propext; constructor <;> intro hm <;> framecalc using hm
private theorem bytes_split_two_disjoint_bvp2 (a : BitVec 64) (bs : List UInt8) (o1 l1 o2 l2 : Nat)
    (h1 : o1 + l1 ≤ bs.length) (h2 : o2 + l2 ≤ bs.length) (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1)
    (hfit : bs.length ≤ 2 ^ 64) : ∃ F : Mem 64 → Prop, bytes a bs = (bytes (a + BitVec.ofNat 64 o1)
    (sliceBytes bs o1 l1) ⋆ bytes (a + BitVec.ofNat 64 o2) (sliceBytes bs o2 l2) ⋆ F) := by
  rcases hdisj with h12 | h21
  · exact bytes_split_ordered_bvp2 a bs o1 l1 o2 l2 h12 h2 hfit
  · rcases bytes_split_ordered_bvp2 a bs o2 l2 o1 l1 h21 h1 hfit with ⟨F, hF⟩
    refine ⟨F, ?_⟩; rw [hF]; funext m; apply propext
    constructor <;> intro hm <;> framecalc using hm
private theorem rawResolvePrems?_getElem_bvp2 {stepIdx : Nat} {factWs : List (BitVec 32)} {prems :
    List FactId} {premTerms : List TermId} (hres : rawResolvePrems? stepIdx (decodeRawFacts factWs
    stepIdx) prems = some premTerms) (hstepLe : stepIdx ≤ factWs.length) : ∀ (pIdx : Nat) (hp : pIdx
    < prems.length),
    let pid := prems[pIdx]'hp
    ∃ hpidLt : pid.toNat < factWs.length, pid.toNat < stepIdx ∧ factWs[pid.toNat]'hpidLt ≠
    0xFFFFFFFF#32 ∧ UInt32.ofBitVec (factWs[pid.toNat]'hpidLt) ∈ premTerms := by
  induction prems generalizing premTerms with
  | nil => intro _ hp; exact absurd hp (Nat.not_lt_zero _)
  | cons pf rest ih =>
    unfold rawResolvePrems? at hres; by_cases hpfLt : pf.toNat < stepIdx
    · simp only [hpfLt, ↓reduceIte] at hres
      have hdf := decodeRawFacts_getElem? factWs stepIdx pf.toNat hpfLt; rw [hdf] at hres
      have hpfFw : pf.toNat < factWs.length := Nat.lt_of_lt_of_le hpfLt hstepLe
      have hgdEq : factWs.getD pf.toNat 0xFFFFFFFF#32 = factWs[pf.toNat]'hpfFw := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpfFw, Option.getD_some]
      rw [hgdEq] at hres; by_cases hnone : factWs[pf.toNat]'hpfFw = 0xFFFFFFFF#32
      · simp [hnone] at hres
      · simp only [hnone, ↓reduceIte] at hres
        cases hrest : rawResolvePrems? stepIdx (decodeRawFacts factWs stepIdx) rest with
        | none => simp [hrest] at hres
        | some tids =>
          rw [hrest, Option.some.injEq] at hres; subst hres; intro pIdx hp; cases pIdx with
          | zero => exact ⟨hpfFw, hpfLt, hnone, List.mem_cons_self ..⟩
          | succ p' =>
            rcases ih hrest p' (Nat.lt_of_succ_lt_succ hp) with ⟨h1, h2, h3, h4⟩
            exact ⟨h1, h2, h3, List.mem_cons_of_mem _ h4⟩
    · simp [hpfLt] at hres
private theorem parsePolyAt_pos_elim {ws : List (BitVec 64)} {lo hi : Nat} {poly : List BvTerm} (h :
    parsePolyAt ws lo = some (poly, hi)) : lo < ws.length ∧ (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
    hi = lo + 1 + 3 * (ws.getD lo 0#64).toNat ∧ hi ≤ ws.length ∧ parsePolyAt ((ws.drop lo).take (hi
    - lo)) 0 = some (poly, ((ws.drop lo).take (hi - lo)).length) := by
  unfold parsePolyAt at h; by_cases hlt : lo < ws.length
  · simp only [hlt, ↓reduceIte] at h
    by_cases hok : (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
        3 * (ws.getD lo 0#64).toNat ≤ ws.length - lo - 1
    · simp only [hok, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hhi : hi = lo + 1 + 3 * (ws.getD lo 0#64).toNat := h.2.symm
      have hhiLe : hi ≤ ws.length := by omega
      have hsubL : ((ws.drop lo).take (hi - lo)).length = hi - lo := by
        rw [List.length_take, List.length_drop]; omega
      have hdtEq : ∀ (pos k m : Nat), pos + 3 * k ≤ m → lo + m ≤ ws.length →
          decodeTermsAt ((ws.drop lo).take m) pos k = decodeTermsAt ws (lo + pos) k := by
        intro pos k; induction k generalizing pos with
        | zero => intros; rfl
        | succ k ih =>
          intro m hm1 hm2; simp only [decodeTermsAt]
          have hg : ∀ o < m, ((ws.drop lo).take m).getD o 0#64 = ws.getD (lo + o) 0#64 := by
            intro o ho; simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ho]
          rw [hg pos (by omega), hg (pos + 1) (by omega), hg (pos + 2) (by omega),
            ih (pos + 3) m (by omega) hm2]; simp [Nat.add_assoc]
      refine ⟨hlt, hok.1, hhi, hhiLe, ?_⟩; unfold parsePolyAt
      have h0lt : 0 < ((ws.drop lo).take (hi - lo)).length := by omega
      have hg0 : ((ws.drop lo).take (hi - lo)).getD 0 0#64 = ws.getD lo 0#64 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 0 < hi - lo by omega)]
      have hok' : (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
          3 * (ws.getD lo 0#64).toNat ≤ ((ws.drop lo).take (hi - lo)).length - 0 - 1 := by omega
      simp only [h0lt, hg0, hok', and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      rw [hdtEq 1 (ws.getD lo 0#64).toNat (hi - lo) (by omega) (by omega), h.1, hsubL]
      exact ⟨rfl, by omega⟩
    · simp only [hok, ↓reduceIte] at h; cases h
  · simp only [hlt, ↓reduceIte] at h; cases h
private theorem bv_parsePairsAt_zero_elim {ws : List (BitVec 64)} {pos endW : Nat} {pairs : List
    (List BvTerm × List BvTerm)} (h : parsePairsAt ws 0 pos = some (pairs, endW)) : pairs = [] ∧
    endW = pos := by
  simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
private theorem bv_parsePairsAt_succ_elim {ws : List (BitVec 64)} {k pos endW : Nat} {pairs : List
    (List BvTerm × List BvTerm)} (h : parsePairsAt ws (k + 1) pos = some (pairs, endW)) : ∃ a b pos1
    pos2 rest, parsePolyAt ws pos = some (a, pos1) ∧ parsePolyAt ws pos1 = some (b, pos2) ∧
    parsePairsAt ws k pos2 = some (rest, endW) ∧ pairs = (a, b) :: rest := by
  simp only [parsePairsAt, Option.bind_eq_bind] at h
  cases ha : parsePolyAt ws pos with
  | none => rw [ha] at h; simp at h
  | some pa =>
    rcases pa with ⟨a, pos1⟩; rw [ha, Option.bind_some] at h
    cases hb : parsePolyAt ws pos1 with
    | none => rw [hb] at h; simp at h
    | some pb =>
      rcases pb with ⟨b, pos2⟩; rw [hb, Option.bind_some] at h
      cases hr : parsePairsAt ws k pos2 with
      | none => rw [hr] at h; simp at h
      | some pr =>
        rcases pr with ⟨rest, pe⟩; rw [hr, Option.bind_some] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ⟨a, b, pos1, pos2, rest, rfl, hb, hr, rfl⟩
private theorem bv_pack_nv_cap {lo hi : BitVec 64} (hlo : lo.toNat < 2 ^ 32) (hhi : hi.toNat < 2 ^
    32) : ((lo ||| (hi <<< (OfNat.ofNat 32 : Nat))) &&& 0xFFFFFFFF#64).toNat = lo.toNat ∧ ((lo |||
    (hi <<< (OfNat.ofNat 32 : Nat))) >>> 32).toNat = hi.toNat := by
  have hor : (lo ||| (hi <<< (OfNat.ofNat 32 : Nat))).toNat = lo.toNat + 2 ^ 32 * hi.toNat :=
    bv_or_shl32_toNat hlo hhi
  constructor
  · rw [BitVec.toNat_and, hor, show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow]; omega
private theorem bv_rawSw_toNat {workLen : BitVec 64} {scrOff : Nat} (hle : scrOff ≤ workLen.toNat) :
    (((workLen - BitVec.ofNat 64 scrOff) >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)).toNat
    = ((workLen.toNat - scrOff) / 8) * 8 := by
  have := workLen.isLt; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [bv64_ofNat_toNat_of_lt (by omega)]; exact hle)),
    bv64_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change ((workLen.toNat - scrOff) / 8) * 8 % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
private theorem u16_eq_of_bv32_bvp2 {u want : UInt16} {v : BitVec 32} (h : BitVec.ofNat 32 u.toNat =
    v) (hw : v.toNat = want.toNat) : u = want := by
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.toNat_lt (by decide)
  have hn := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, hw] at hn
  exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
private theorem arity_eq_of_bv32_bvp2 {ar want : ArityCode} {v : BitVec 32} (h : BitVec.ofNat 32
    ar.toUInt16.toNat = v) (hw : v.toNat = want.toUInt16.toNat) : ar = want := by
  have h1 := u16_eq_of_bv32_bvp2 h hw; cases ar <;> cases want <;> first | rfl | cases h1
private theorem nodeRec?_some_of_lt_bvp2 {p : Prob} {c : Cert} {nid : Nat} (hnid : nid < (⟨p, c⟩ :
    DagView).nNodes) : ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  unfold DagView.nodeRec?; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by dsimp [DagView.nNodes] at hnid; omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩
private theorem subUnwrapNot?_lt_of_rawDagCtx {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0
    cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms
    : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RawDagCtx wfMode in0Ptr
    certPtr in0 cert p rom c allSorts allSyms allNodes) {tid : Nat} {inner : UInt32} (htidLt : tid <
    (⟨p, c⟩ : DagView).nNodes) (hun : subUnwrapNot? ⟨p, c⟩ tid = some inner) : inner.toNat < (⟨p, c⟩
    : DagView).nNodes ∧ inner ≠ noneId := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _,
    _, _, _, _, _, _, _, _⟩
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨_, _, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  unfold subUnwrapNot? at hun
  cases hnr : (⟨p, c⟩ : DagView).nodeRec? tid with
  | none => simp [hnr] at hun
  | some nr =>
    simp only [hnr] at hun
    by_cases hcond : (nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hun; subst hun
      have har1 : nr.ar = .inline1 := by
        have h1 := (Bool.and_eq_true _ _).mp hcond
        cases h : nr.ar <;> first | rfl | (rw [h] at h1; exact absurd h1.1 (by decide))
      have hnb := nodeRec_bounds_of_rawDagCtx hctx htidLt hnr
      have ha0Lt : nr.a0.toNat < tid := (hnb.2.2.2.2.2.2.2.2.2.2.2.1 har1).1
      have hltD : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans ha0Lt htidLt
      refine ⟨hltD, fun hEq => ?_⟩
      rw [hEq] at hltD; dsimp [DagView.nNodes] at hltD; rw [hnP, hnC] at hltD; omega
    · simp [hcond] at hun
private theorem validateNodeTableMode?_nil_bvp2 (mode : WfMode) (pool : Array UInt32) (lits : Array
    UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) (acc
    : Array ValidNodeInfo) : validateNodeTableMode? mode pool lits sorts syms symRecs [] acc = some
    acc := by
  cases mode <;> rfl
private theorem validateNodeTableMode?_cons_bvp2 (mode : WfMode) (pool : Array UInt32)
    (lits : Array UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (symRecs : Array SymRec) (r : NodeRec) (rs : List NodeRec) (acc : Array ValidNodeInfo) :
    validateNodeTableMode? mode pool lits sorts syms symRecs (r :: rs) acc =
      match validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
      | none => none
      | some info =>
        validateNodeTableMode? mode pool lits sorts syms symRecs rs (acc.push info) := by
  cases mode
  · simp only [validateNodeTableMode?, validateNodeTable?, validateNodeRecMode?]; rfl
  · rfl
private theorem validateNodeTableMode?_inv_bvp2 (mode : WfMode) (pool : Array UInt32)
    (lits : Array UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (symRecs : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo),
      validateNodeTableMode? mode pool lits sorts syms symRecs rs acc = some out →
      ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧
      ∀ k (hk : k < rs.length), ∃ pref info, pref.size = acc.size + k ∧ ArrayPrefix pref out ∧
        out[acc.size + k]? = some info ∧
        validateNodeRecMode? mode pool lits sorts syms symRecs pref (rs[k]'hk) = some info
  | [], acc, out, h => by
    rw [validateNodeTableMode?_nil_bvp2] at h; cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    rw [validateNodeTableMode?_cons_bvp2] at h
    cases hr : validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
    | none => simp [hr] at h
    | some info =>
      simp only [hr] at h
      rcases validateNodeTableMode?_inv_bvp2 mode pool lits sorts syms symRecs rs
        (acc.push info) out h with ⟨hp1, hsz1, hitems⟩
      have hp0 : ArrayPrefix acc (acc.push info) :=
        ⟨by rw [Array.size_push]; omega, fun i hi => by
          rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; omega), Array.getElem_push_lt hi]⟩
      have hpfx := arrayPrefix_trans hp0 hp1
      refine ⟨hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
        rw [Array.getElem_push_eq] at h1; exact ⟨acc, info, by omega, hpfx, by simpa using h1, hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, info', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, info', by omega, hppfx, by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using
          hget', hres'⟩
private theorem validateDagTablesMode?_nodes_bvp2 {wfMode : WfMode} {p : Prob} {c : Cert} {allSorts
    : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hvt :
    validateDagTablesMode? wfMode ⟨p, c⟩ = some (allSorts, allSyms, allNodes)) {nid : Nat} {nr :
    NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some
    nr) : ∃ (pool : Array UInt32) (lits : Array UInt64) (sorts : Array SmtSort) (syms : Array
    (SymKind × FunSig)) (symRecs : Array SymRec) (pref : Array ValidNodeInfo) (info :
    ValidNodeInfo), pref.size = nid ∧ ArrayPrefix pref allNodes ∧ allNodes[nid]? = some info ∧
    validateNodeRecMode? wfMode pool lits sorts syms symRecs pref nr = some info := by
  have htables : ∃ pSorts pSyms pNodes,
      validateNodeTableMode? wfMode p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] =
        some pNodes ∧
      validateNodeTableMode? wfMode c.poolX c.litsX allSorts allSyms (p.syms ++ c.symsX)
        c.nodesX.toList pNodes = some allNodes := by
    cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with
        ⟨_, pSorts, pSyms, pNodes, hvp, _, _, hnC', _, _⟩
      rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, _, _, hnP', _, _⟩
      exact ⟨pSorts, pSyms, pNodes,
        by simpa [validateNodeTableMode?] using hnP',
        by simpa [validateNodeTableMode?] using hnC'⟩
    | fullDtQuant =>
      unfold validateDagTablesMode? at hvt; by_cases hcWfB : c.wellFramedB = true
      · simp only [hcWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
          at hvt
        cases hvp : validateProbTablesMode? .fullDtQuant p with
        | none => simp [hvp] at hvt
        | some pt =>
          rcases pt with ⟨pS, pSy, pN⟩; simp only [hvp] at hvt
          cases hsC : resolveSortTableMode? .fullDtQuant c.sortsX.toList pS with
          | none => simp [hsC] at hvt
          | some aS =>
            simp only [hsC] at hvt
            cases hsyC : resolveSymTableMode? .fullDtQuant c.poolX aS c.symsX.toList pSy with
            | none => simp [hsyC] at hvt
            | some aSy =>
              simp only [hsyC] at hvt
              cases hnC : validateNodeTableMode? .fullDtQuant c.poolX c.litsX aS aSy
                  (p.syms ++ c.symsX) c.nodesX.toList pN with
              | none => simp [hnC] at hvt
              | some aN =>
                simp only [hnC, Option.some.injEq, Prod.mk.injEq] at hvt
                rcases hvt with ⟨rfl, rfl, rfl⟩; unfold validateProbTablesMode? at hvp
                by_cases hpWfB : p.wellFramedB = true
                · simp only [hpWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Bind.bind, Option.bind] at hvp
                  cases hsP : resolveSortTableMode? .fullDtQuant p.sorts.toList #[] with
                  | none => simp [hsP] at hvp
                  | some pS' =>
                    simp only [hsP] at hvp
                    cases hsyP : resolveSymTableMode? .fullDtQuant p.pool pS' p.syms.toList #[] with
                    | none => simp [hsyP] at hvp
                    | some pSy' =>
                      simp only [hsyP] at hvp
                      by_cases hdtB : dtDeclsWfWithTablesB pS' pSy' p.dt = true
                      · simp only [hdtB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvp
                        cases hnP : validateNodeTableMode? .fullDtQuant p.pool p.lits pS' pSy'
                          p.syms p.nodes.toList #[] with
                        | none => simp [hnP] at hvp
                        | some pN' =>
                          simp only [hnP] at hvp
                          by_cases habB : (allBoolNodeIdsB pN' p.asserts.toList &&
                              allBoolNodeIdsB pN' p.lemmas.toList) = true
                          · simp only [habB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvp
                            rcases hvp with ⟨rfl, rfl, rfl⟩
                            exact ⟨pS', pSy', pN', by simp [hnP], by simp [hnC]⟩
                          · simp [habB] at hvp
                      · simp [hdtB] at hvp
                · simp [hpWfB] at hvp
      · simp [hcWfB] at hvt
  rcases htables with ⟨pSorts, pSyms, pNodes, hnP', hnC'⟩
  rcases validateNodeTableMode?_inv_bvp2 wfMode p.pool p.lits pSorts pSyms p.syms
    p.nodes.toList #[] pNodes hnP' with ⟨_, hpSz, hpItems⟩
  rcases validateNodeTableMode?_inv_bvp2 wfMode c.poolX c.litsX allSorts allSyms (p.syms ++ c.symsX)
    c.nodesX.toList pNodes allNodes hnC' with ⟨hpfxN, _, hcItems⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hpSz
  by_cases hlt : nid < p.nodes.size
  · rcases hpItems nid (by simpa using hlt) with ⟨pref, info, hpsz, hppfx, hgetP, hvn⟩
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hvn
    simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
    have hgetAll : allNodes[nid]? = some info := by
      have h1 := hpfxN.2 nid (by omega)
      have h2 : pNodes[nid]'(by omega) = info :=
        Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hgetP)
      rwa [h2] at h1
    exact ⟨p.pool, p.lits, pSorts, pSyms, p.syms, pref, info, hpsz,
      arrayPrefix_trans hppfx hpfxN, hgetAll, hvn⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by dsimp [DagView.nNodes] at hnid; omega
    rcases hcItems (nid - p.nodes.size) (by simpa using hltX) with
      ⟨pref, info, hpsz, hppfx, hgetAll, hvn⟩
    rw [hpSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hpsz hgetAll
    rw [Array.getElem_toList] at hvn
    simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
    exact ⟨c.poolX, c.litsX, allSorts, allSyms, p.syms ++ c.symsX, pref, info, hpsz,
      hppfx, hgetAll, hvn⟩
private theorem bv_children_sorts_bvp2 {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert :
    List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array
    (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RawDagCtx wfMode in0Ptr certPtr in0
    cert p rom c allSorts allSyms allNodes) {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ :
    DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har2 : nr.ar = .inline2)
    (hopCases : nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) : nr.a0.toNat < nid ∧
    nr.a1.toNat < nid ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = (⟨p, c⟩ : DagView).nodeSortExt
    nr.a0.toNat := by
  have hnodePack := (rawDagCtx_inv hctx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases validateDagTablesMode?_nodes_bvp2 hctx.2.2.2.1 hnid hnr with
    ⟨pool, lits, sorts, syms, _, pref, info, hpsz, hppfx, _, hvn⟩
  have hprefSort : ∀ k (hk : k < pref.size),
      (pref[k]'hk).sort = (⟨p, c⟩ : DagView).nodeSortExt k := fun k hk => by
    rw [← arrayPrefix_getElem hppfx hk]; exact (hnodePack k (Nat.lt_of_lt_of_le hk hppfx.1)).2.1
  have hne : nr.op ≠ NodeOp.dtTester.toUInt16 := by
    rcases hopCases with h | h <;> rw [h] <;> decide
  have hv0 : validateNodeRec? pool lits sorts syms pref nr = some info := by
    cases wfMode with
    | qfBasic => exact hvn
    | fullDtQuant =>
      unfold validateNodeRecMode? at hvn; by_cases hs : nr.sortId.toNat < sorts.size
      · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind] at hvn
        cases hop : NodeOp.ofUInt16? nr.op with
        | none => simp [hop] at hvn
        | some op =>
          have hopNe : (op == .dtTester) = false := by
            cases op <;> first | rfl | exact (hne (toUInt16_of_nodeOpOfUInt16? hop).symm).elim
          simpa only [hop, har2, hopNe, Bool.false_eq_true, ↓reduceIte] using hvn
      · simp [hs] at hvn
  unfold validateNodeRec? at hv0; by_cases hs : nr.sortId.toNat < sorts.size
  · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind, har2] at hv0
    have hchkEq : ∀ {op : NodeOp}, NodeOp.ofUInt16? nr.op = some op →
        (op = .eq ∨ op = .distinct) → nr.a0.toNat < nid ∧ nr.a1.toNat < nid ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat =
          (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat := by
      intro op hop1 hkind; simp only [hop1] at hv0; split at hv0 <;> try contradiction
      rename_i hb; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
      have h0P : nr.a0.toNat < pref.size := by omega
      have h1P : nr.a1.toNat < pref.size := by omega
      split at hv0 <;> try contradiction
      rename_i hchk; rcases hkind with rfl | rfl
      · unfold checkOpTypingB at hchk
        simp only [List.map, h0P, h1P, ↓reduceDIte, allEqSort, Bool.and_true, Bool.and_eq_true,
          beq_iff_eq] at hchk
        exact ⟨by omega, by omega, (hprefSort _ h1P).symm.trans (hchk.1.trans (hprefSort _ h0P))⟩
      · unfold checkOpTypingB at hchk
        simp only [List.map, h0P, h1P, ↓reduceDIte, allEqSort, Bool.and_true, Bool.and_eq_true,
          beq_iff_eq] at hchk
        exact ⟨by omega, by omega, (hprefSort _ h1P).symm.trans (hchk.1.trans (hprefSort _ h0P))⟩
    rcases hopCases with hopEq | hopEq
    · exact hchkEq (by rw [hopEq]; rfl) (Or.inl rfl)
    · exact hchkEq (by rw [hopEq]; rfl) (Or.inr rfl)
  · simp [hs] at hv0
private theorem bv_decode_op_ar_inline2 {nr : NodeRec} {opAr wantOpBv : BitVec 32} {wantOp : UInt16}
    (hopEq : (opAr &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat) (harEq : (opAr >>> 16) =
    BitVec.ofNat 32 nr.ar.toUInt16.toNat) (hwant : wantOpBv = BitVec.ofNat 32 wantOp.toNat) (h :
    opAr = (wantOpBv ||| 0x20000#32)) : nr.ar = .inline2 ∧ nr.op = wantOp := by
  subst hwant; have hwLt : wantOp.toNat < 2 ^ 16 := wantOp.toNat_lt
  have horNat : (BitVec.ofNat 32 wantOp.toNat ||| 0x20000#32).toNat =
      wantOp.toNat + 2 * 2 ^ 16 := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0x20000#32 : BitVec 32).toNat = 2 * 2 ^ 16 from rfl]
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]; by_cases hi16 : i < 16
    · have h1 : (2 * 2 ^ 16).testBit i = false := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp; omega
      have h2 : (wantOp.toNat + 2 * 2 ^ 16).testBit i = wantOp.toNat.testBit i := by
        rw [Nat.add_comm, Nat.mul_comm 2, Nat.testBit_two_pow_mul_add _ hwLt]; simp [hi16]
      rw [h1, h2, Bool.or_false]
    · have hge : 16 ≤ i := by omega
      have h1 : wantOp.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hwLt (Nat.pow_le_pow_right (by decide) hge))
      have h2 : (wantOp.toNat + 2 * 2 ^ 16).testBit i = (2 * 2 ^ 16).testBit i := by
        rw [Nat.add_comm, Nat.mul_comm 2, Nat.testBit_two_pow_mul_add _ hwLt,
          Nat.testBit_two_pow_mul]; simp [hi16, hge]
      rw [h1, h2, Bool.false_or]
  have harN : (opAr >>> 16).toNat = 2 := by
    rw [h, BitVec.toNat_ushiftRight, horNat, Nat.shiftRight_eq_div_pow]; omega
  have hopN : (opAr &&& 0xFFFF#32).toNat = wantOp.toNat := by
    rw [h, BitVec.toNat_and, horNat, show (0xFFFF#32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  exact ⟨arity_eq_of_bv32_bvp2 harEq.symm harN, u16_eq_of_bv32_bvp2 hopEq.symm hopN⟩
private theorem bv_spack_eq_want {w : Nat} {widthBv : BitVec 64} (hwEq : widthBv = BitVec.ofNat 64
    w) : ((3#64 <<< (OfNat.ofNat 32 : Nat)) ||| widthBv) = ((3#64 <<< 32) ||| BitVec.ofNat 64 w) :=
    by
  rw [hwEq]
private theorem bv_pack_pair32_parts (a b : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 a
    ||| (BitVec.setWidth 64 b <<< (OfNat.ofNat 32 : Nat))) = a ∧ BitVec.setWidth 32
    ((BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< (OfNat.ofNat 32 : Nat))) >>> 32) = b := by
  have ha := a.isLt; have hb := b.isLt
  have hor : (BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< 32)).toNat =
      a.toNat + 2 ^ 32 * b.toNat :=
    bv_or_shl32_toNat (by rw [bv32_setWidth64_toNat]; exact ha)
      (by rw [bv32_setWidth64_toNat]; exact hb)
  constructor
  · apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 32 (BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< 32))).toNat = _
    rw [BitVec.toNat_setWidth, hor]; omega
  · apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 32
      ((BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< 32)) >>> 32)).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow]; omega
private theorem wp_call_pool_elem_bvp2 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem
    64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RawDagCtx wfMode
    in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) {nid idx : Nat} (_hnid : nid < (⟨p,
    c⟩ : DagView).nNodes) (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size) {aBase aIdx : Arg
    Val i64} {k : Tup Val [i32] → Expr Val Cont rs} {R : Mem 64 → Prop} (hm : (bytes in0Ptr in0 ⋆
    bytes certPtr cert ⋆ R) m) (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt
    in0).toWire.nNodes.toNat ≤ nid)) in0Ptr certPtr in0 cert) (haIdx : aIdx.val.toNat = idx) (hk :
    wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec, ())) m) : wp Γ Q X
    (Expr.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hin0Fit : in0Ptr.toNat + in0.length < 2 ^ 64 := hdag.2.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  by_cases hltP : nid < p.nodes.size
  · have hnotGe : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = false := by
      rw [← hpHdr, ← hnP]; exact decide_eq_false (by omega)
    have hpoolEq : (⟨p, c⟩ : DagView).poolForNode nid = p.pool := by
      simp [DagView.poolForNode, hltP]
    have hidxP : idx < p.pool.size := by rwa [← hpoolEq]
    rcases prob_pool_eq_u32AtBytes hsp hidxP with ⟨hmod4, hbndP, hvalP⟩
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_cast hm (by ac_rfl)
    refine ⟨in0Ptr, in0, p.header.layout.poolOff / 4, _, ?_, hin0Fit, ?_, hmIn0, ?_⟩
    · rw [hbase, hnotGe]; unfold rawLocalPoolBase; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hpHdr]; congr 1; congr 1; omega
    · rw [haIdx]; omega
    · dsimp only
      have helem : BitVec.ofNat 32 (u32AtBytes in0 (p.header.layout.poolOff / 4 + aIdx.val.toNat)) =
          (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
        have h1 : (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx) = p.pool[idx]'hidxP := by
          simp [DagView.poolForNode, hltP]
        rw [h1, hvalP, haIdx]; rfl
      rwa [helem]
  · have hGe : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true := by
      rw [← hpHdr, ← hnP]; exact decide_eq_true (by omega)
    have hpoolEq : (⟨p, c⟩ : DagView).poolForNode nid = c.poolX := by
      simp [DagView.poolForNode, hltP]
    have hidxC : idx < c.poolX.size := by rwa [← hpoolEq]
    rcases cert_poolX_eq_u32AtBytes hdc hidxC with ⟨hmod4, hbndC, hvalC⟩
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := sep_cast hm (by ac_rfl)
    refine ⟨certPtr, cert, c.header.layout.poolXOff / 4, _, ?_, hcertFit, ?_, hmCert, ?_⟩
    · rw [hbase, hGe]; unfold rawLocalPoolBase; simp only [↓reduceIte]
      rw [← hcHdr]; congr 1; congr 1; omega
    · rw [haIdx]; omega
    · dsimp only
      have helem : BitVec.ofNat 32
          (u32AtBytes cert (c.header.layout.poolXOff / 4 + aIdx.val.toNat)) =
          (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
        have h1 : (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx) = c.poolX[idx]'hidxC := by
          simp [DagView.poolForNode, hltP]
        rw [h1, hvalC, haIdx]; rfl
      rwa [helem]
private def mkAtomExpr (p : Tup Val [i64, i32, i32, i64, i64, i64]) (tail : Val i32 → Val i32 → Expr
  Val Cont [i64]) : Expr Val Cont [i64] := .load i64 (Arg.var p.fst) fun ld => .let_ (Op.mk (.add
  i64) (Arg.var p.fst, Arg.imm 16, ())) fun p1 => .load i64 (Arg.var p1.fst) fun ld1 => .let_ (Op.mk
  (.lshr i64) (Arg.var p.snd.snd.snd.snd.fst, Arg.imm 8, ())) fun p2 => .let_ (Op.mk (.and i64)
  (Arg.var p2.fst, Arg.imm 255, ())) fun p3 => .group (sig := [[i32, i32]]) (fun Jhdr => Blocks.cons
  (fun p4 => .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr" (Arg.var ld, Arg.var ld1,
  Arg.var p4.fst, ()) fun p5 => .let_ (Op.mk (.add i64) (Arg.var p5.fst, Arg.imm 8, ())) fun p6 =>
  .load i32 (Arg.var p6.fst) fun ld2 => .let_ (Op.mk (.shl i32) (Arg.imm 2, Arg.imm 16, ())) fun p7
  => .let_ (Op.mk (.or i32) (Arg.var p4.snd.fst, Arg.var p7.fst, ())) fun p8 => .let_ (Op.mk (.cmp
  .ne i32 .bool (by decide) ) (Arg.var ld2, Arg.var p8.fst, ())) fun p9 => .jnz (Arg.var p9.fst)
  (.ret (Arg.imm 0, ())) (.load i32 (Arg.var p5.fst) fun ld3 => .let_ (Op.mk (.add i64) (Arg.var
  p5.fst, Arg.imm 4, ())) fun p10 => .load i32 (Arg.var p10.fst) fun ld4 => .let_ (Op.mk (.shl i64)
  (Arg.imm 3, Arg.imm 32, ())) fun p11 => .let_ (Op.mk (.or i64) (Arg.var p11.fst, Arg.var p3.fst,
  ())) fun p12 => .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (Arg.var ld, Arg.var
  ld1, Arg.var ld3, ()) fun p13 => .let_ (Op.mk (.cmp .ne i64 .bool (by decide) ) (Arg.var p13.fst,
  Arg.var p12.fst, ())) fun p14 => .jnz (Arg.var p14.fst) (.ret (Arg.imm 0, ())) (tail ld3 ld4)))
  Blocks.nil) (fun Jhdr => .let_ (Op.mk (.cmp .eq i32 .bool (by decide) ) (Arg.var p.snd.snd.fst,
  Arg.imm 1, ())) fun c1 => .jnz (Arg.var c1.fst) (.call (as := [i64, i64, i32]) (bs := [i32])
  "cpc_unwrap_not" (Arg.var ld, Arg.var ld1, Arg.var p.snd.fst, ()) fun un => .group (sig := [[i32,
  i32]]) (fun _ => Blocks.cons (fun q => .jump Jhdr.fst (Arg.var q.fst, Arg.var q.snd.fst, ()))
  Blocks.nil) fun J2 => .let_ (Op.mk (.cmp .ne i32 .bool (by decide) ) (Arg.var un.fst, Arg.imm
  4294967295, ())) fun c2 => .jnz (Arg.var c2.fst) (.jump J2.fst (Arg.var un.fst, Arg.imm 13, ()))
  (.jump J2.fst (Arg.var p.snd.fst, Arg.imm 14, ()))) (.jump Jhdr.fst (Arg.var p.snd.fst, Arg.imm
  13, ())))
private theorem wp_bv_atom_prefix (Γ : Env) (tail : Val i32 → Val i32 → Expr Val Cont [i64]) (hAddr
    : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec) {wfMode : WfMode} {in0Ptr in0Len certPtr
    certLen workPtr workLen : BitVec 64} {tid flagBv : BitVec 32} {vmapPtr nvAndW payPtr : BitVec
    64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {ws : CpcWork} {F : Mem 64
    → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} (hctx : RawDagCtx wfMode in0Ptr certPtr in0
    cert p rom c allSorts allSyms allNodes) (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len
    certPtr certLen workPtr workLen p c ws.state.cur_depth) (hw : ValidWidth ((nvAndW >>> 8) &&&
    0xFF#64).toNat) (htidLt : tid.toNat < (⟨p, c⟩ : DagView).nNodes) (hm : (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
    (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hret0M : Q (0#64, ()) m) (hTail : ∀ (eqTid : Nat) (wantOp : UInt16) (nr : NodeRec), (((flagBv
    == 1#32) = false ∧ eqTid = tid.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨ ((flagBv == 1#32) = true ∧
    ((∃ inner, subUnwrapNot? ⟨p, c⟩ tid.toNat = some inner ∧ inner ≠ noneId ∧ eqTid = inner.toNat ∧
    wantOp = NodeOp.eq.toUInt16) ∨ (subUnwrapNot? ⟨p, c⟩ tid.toNat = none ∧ eqTid = tid.toNat ∧
    wantOp = NodeOp.distinct.toUInt16)))) → eqTid < (⟨p, c⟩ : DagView).nNodes → (⟨p, c⟩ :
    DagView).nodeRec? eqTid = some nr → nr.ar = .inline2 → nr.op = wantOp → nr.a0.toNat < (⟨p, c⟩ :
    DagView).nNodes → nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes → (⟨p, c⟩ : DagView).nodeSortExt
    nr.a0.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat → (⟨p, c⟩ : DagView).nodeSortExt
    nr.a1.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat → certPtr.toNat + cert.length < 2 ^ 64 → wp
    Γ Q X (tail nr.a0.toBitVec nr.a1.toBitVec) m) : wp Γ Q X (mkAtomExpr (workPtr, tid, flagBv,
    vmapPtr, nvAndW, payPtr, ()) tail) m := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _,
    _, _, _, _, _, haNodesSz, _, hnodePack⟩
  change allNodes.size = d.nNodes at haNodesSz
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC; have hcertFit := hdagC.2.1
  have hnodeBoundEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp [d, DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC]
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
        bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    have h1 := hm; dsimp only [wl, remScr] at h1 ⊢; rw [cpcWorkAt_eq_bvp2] at h1
    exact sep_cast h1 (by ac_rfl)
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    sep_cast hm (by dsimp only [wl, remScr]; ac_rfl)
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    sep_cast hm (by unfold cpcBufs; simp only [↓reduceIte]; dsimp only [wl, remScr]; ac_rfl)
  unfold mkAtomExpr; (try c0_hstraight)
  refine wp_load_state_0 hmSt rfl ?_; (try c0_hstraight); rw [hstIn0]
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  (try c0_hstraight); rw [hstCert]; c0_hstraight
  refine wp_join_state (fun q : BitVec 32 × BitVec 32 => (q.1, q.2, ()))
    (fun (eqBv, wantBv) m' => m' = m ∧ eqBv.toNat < d.nNodes ∧
      ∃ wantOp : UInt16, wantBv = BitVec.ofNat 32 wantOp.toNat ∧
        (wantOp = NodeOp.eq.toUInt16 ∨ wantOp = NodeOp.distinct.toUInt16) ∧
        (((flagBv == 1#32) = false ∧ eqBv.toNat = tid.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
         ((flagBv == 1#32) = true ∧
           ((∃ inner, subUnwrapNot? d tid.toNat = some inner ∧ inner ≠ noneId ∧
               eqBv.toNat = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
            (subUnwrapNot? d tid.toNat = none ∧
               eqBv.toNat = tid.toNat ∧ wantOp = NodeOp.distinct.toUInt16)))))
    (fun _ (eqBv, wantBv) m' ⟨hm', heqLt, wantOp, hwantBv, hwantCases, hhdr⟩ => ?_)
    (fun Jhdr hJhdr => ?_)
  · subst m'; (try dsimp only [Blocks.get]); obtain ⟨nr, hnr⟩ := nodeRec?_some_of_lt_bvp2 heqLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx heqLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, _, _⟩
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact heqLt, hmBufs, ?_⟩
    obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact heqLt) hmBufs
    let raw := rawNodeRec in0 cert eqBv.toNat
    change (bytes (rawNodeAddr in0Ptr certPtr in0 cert eqBv.toNat) raw.toBytes ⋆ Rnode) m at hmNode
    dsimp only; (try c0_hstraight)
    refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hopArB => ?_)
    have hopArEq : raw.op_ar = (wantBv ||| 0x20000#32) :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopArB; exact hopArB)
    obtain ⟨har2, hopW⟩ := bv_decode_op_ar_inline2 hopEq harEq hwantBv hopArEq
    rcases bv_children_sorts_bvp2 hctx heqLt hnr har2 (by rw [hopW]; exact hwantCases) with
      ⟨ha0LtEq, ha1LtEq, hsort10⟩
    have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans ha0LtEq heqLt
    have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans ha1LtEq heqLt
    (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmNode rfl
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a0 ?_
    rw [ha0Eq]; (try c0_hstraight)
    refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a1 ?_
    rw [ha1Eq]; (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact ha0Lt,
      (hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)).1, hmBufs, ?_⟩
    dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hspEqB => ?_)
    have hspRaw : rawNodeSpack in0 cert nr.a0.toNat = ((3#64 <<< 32) ||| BitVec.ofNat 64 w) := by
      have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspEqB; exact hspEqB)
      refine h.trans (bv_spack_eq_want ?_); change ((nvAndW >>> 8) &&& 0xFF#64) = BitVec.ofNat 64 w
      dsimp only [w]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have ha0Sort : d.nodeSortExt nr.a0.toNat = .bv w :=
      (((hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)).2.2.2.2.2.1 w
        (Nat.lt_of_le_of_lt (validWidth_le64 hw) (by decide))).mp hspRaw).2.2
    exact hTail eqBv.toNat wantOp nr hhdr heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort
      (hsort10.trans ha0Sort) hcertFit
  · refine wp_jnz_split' (fun his1B => ?_) (fun hisNe1B => by
      c0_hfast_nogrp_nobound
      have his0 : (flagBv == 1#32) = false :=
        beq_eq_false_iff_ne.mpr (of_decide_eq_false (by dsimp [Arg.val] at hisNe1B; exact hisNe1B))
      exact hJhdr (tid, BitVec.ofNat 32 NodeOp.eq.toUInt16.toNat) m
        ⟨rfl, htidLt, NodeOp.eq.toUInt16, rfl, Or.inl rfl, Or.inl ⟨his0, rfl, rfl⟩⟩)
    have his1 : (flagBv == 1#32) = true :=
      beq_iff_eq.mpr (of_decide_eq_true (by dsimp [Arg.val] at his1B; exact his1B))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnwrap
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx, htidLt, hmDag, ?_⟩
    dsimp only; c0_hstep_nobound; c0_hstraight; refine wp_jnz_split'
      (fun hneNoneB => by
        cases hun : dagUnwrapNot? ⟨p, c⟩ tid.toNat with
        | none => dsimp [Arg.val] at hneNoneB; rw [hun] at hneNoneB; simp at hneNoneB
        | some inner =>
          have hunS : subUnwrapNot? d tid.toNat = some inner := hun
          obtain ⟨hinLt, hinNe⟩ := subUnwrapNot?_lt_of_rawDagCtx hctx htidLt hunS; c0_hfast_nobound
          exact hJhdr (inner.toBitVec, BitVec.ofNat 32 NodeOp.eq.toUInt16.toNat) m
            ⟨rfl, hinLt, NodeOp.eq.toUInt16, rfl, Or.inl rfl,
              Or.inr ⟨his1, Or.inl ⟨inner, hunS, hinNe, rfl, rfl⟩⟩⟩)
      (fun heqNoneB => by
        cases hun : dagUnwrapNot? ⟨p, c⟩ tid.toNat with
        | none =>
          have hunS : subUnwrapNot? d tid.toNat = none := hun; c0_hfast_nobound
          exact hJhdr (tid, BitVec.ofNat 32 NodeOp.distinct.toUInt16.toNat) m
            ⟨rfl, htidLt, NodeOp.distinct.toUInt16, rfl, Or.inr rfl,
              Or.inr ⟨his1, Or.inr ⟨hunS, rfl, rfl⟩⟩⟩
        | some inner =>
          have hunS : subUnwrapNot? d tid.toNat = some inner := hun
          obtain ⟨_, hinNe⟩ := subUnwrapNot?_lt_of_rawDagCtx hctx htidLt hunS
          have heq : inner.toBitVec = 0xFFFFFFFF#32 := bne_eq_false_iff_eq.mp
            (by dsimp [Arg.val] at heqNoneB; rw [hun] at heqNoneB; exact heqNoneB)
          exact absurd (UInt32.eq_of_toBitVec_eq heq) hinNe)
public theorem cpc_bv_lit_matches_hyp_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hUnwrap : Γ.Has "cpc_unwrap_not"
    cpcUnwrapNotSpec) (hDiff : Γ.Has "cpc_bv_check_diff_eq" cpcBvCheckDiffEqSpec) : ∀ xs m Q X,
    cpcBvLitMatchesHypSpec xs m Q X → Func.wp Γ cpc_bv_lit_matches_hyp_body xs m Q X := by
  rintro ⟨workPtr, tid, isNegBv, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
     hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk, htidLt, _his01,
     hpolyPtr, hpolyBnd, hbo, hparse, hm, hQ⟩
  unfold Func.wp cpc_bv_lit_matches_hyp_body
  refine wp_bv_atom_prefix Γ _ hAddr hSpack hUnwrap hctx hstEq hw htidLt hm
    (hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide)))
    fun eqTid wantOp nr hhdr heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort ha1Sort _ => ?_
  have hp12 := bv_pack_pair32_parts nr.a0.toBitVec nr.a1.toBitVec
  have hp21 := bv_pack_pair32_parts nr.a1.toBitVec nr.a0.toBitVec
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDiff
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
    hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk,
    by rw [hp12.1]; exact ha0Lt, by rw [hp12.2]; exact ha1Lt,
    by rw [hp12.1]; exact ha0Sort, by rw [hp12.2]; exact ha1Sort,
    hpolyPtr, hpolyBnd, hbo, hparse, hm, ?_⟩
  intro rc1 m1 _ hm1 hok1; dsimp only; c0_hstraight; refine wp_jnz_split'
    (fun hrc1B => by
      c0_hfast_nogrp_nobound
      have hrc1 : rc1 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc1B; exact hrc1B)
      refine hQ 1#64 m1 (Or.inr rfl) hm1 fun _ =>
        ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort,
          Or.inl fun val hHom => ?_⟩
      have h := hok1 hrc1 val hHom; rwa [hp12.1, hp12.2] at h)
    (fun _ => ?_)
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDiff
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
    hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk,
    by rw [hp21.1]; exact ha1Lt, by rw [hp21.2]; exact ha0Lt,
    by rw [hp21.1]; exact ha1Sort, by rw [hp21.2]; exact ha0Sort,
    hpolyPtr, hpolyBnd, hbo, hparse, hm1, ?_⟩
  intro rc2 m2 h01_2 hm2 hok2; dsimp only; c0_hfast_nogrp_nobound
  refine hQ rc2 m2 h01_2 hm2 fun hrc2 =>
    ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort, Or.inr fun val hHom => ?_⟩
  have h := hok2 hrc2 val hHom; rwa [hp21.1, hp21.2] at h
private theorem bv_step_active_props {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr
    workLen : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts
    : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {stepIdx
    pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId} (hact : RawStepRuleActiveCtx
    wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p rom c allSorts allSyms allNodes
    stepIdx pos ws s premTerms) :
    let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let sh := stepHdrAt cert (c.header.layout.stepOff + 4 * pos)
    RawDagFramed true in0Ptr in0 certPtr cert ∧ c.header = (certHdrAt cert).toWire ∧ RawCertFramed
    cert ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧ d.nNodes < 2 ^ 32 ∧ s.header.concl.toNat <
    d.nNodes ∧ stepIdx ≤ ws.fact.length ∧ wl.scratchOff ≤ workLen.toNat ∧ (workPtr + BitVec.ofNat 64
    wl.scratchOff).toNat + (workLen.toNat - wl.scratchOff) < 2 ^ 64 ∧ c.header.layout.auxOff +
    c.header.auxBytes.toNat ≤ cert.length ∧ s.prems.size = s.header.nPrem.toNat ∧ s.args.size =
    s.header.nArg.toNat ∧ c.header.layout.stepOff % 4 = 0 ∧ c.header.layout.stepOff + 4 *
    c.header.stepWords.toNat ≤ cert.length ∧ pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤
    c.header.stepWords.toNat ∧ (sh.opc_flags >>> 16 = 0#32 ↔ s.header.flags = stepFlagNone) ∧
    s.header.concl = UInt32.ofBitVec sh.concl ∧ s.header.nPrem = UInt32.ofBitVec sh.n_prem ∧
    s.header.nArg = UInt32.ofBitVec sh.n_arg ∧ (∀ j (hj : j < s.prems.size), s.prems[j]'hj =
    UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + pos + 4 + j))) ∧ (∀ k (hk : k <
    s.args.size), s.args[k]'hk = UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + pos +
    4 + s.header.nPrem.toNat + k))) ∧ rawNodeBound true in0 cert = d.nNodes ∧ (certHdrAt
    cert).aux_bytes = c.header.auxBytes.toBitVec ∧ ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr =
    certPtr ∧ ws.state.work_len = workLen ∧ ws.state.fact_off = BitVec.ofNat 64 wl.factOff ∧
    ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff ∧ ws.state.total_nodes = BitVec.ofNat 32
    d.nNodes := by
  dsimp only
  rcases hact with ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, _, _, _, hstepLt, hsAt, hposEnc,
    _, hconclLtTot, _⟩
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _,
    _, _, _, _, _, _, _, _⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdc : decodeCert cert = some c := hctx.2.2.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have htotND32 : (⟨p, c⟩ : DagView).nNodes < 2 ^ 32 := by
    dsimp [DagView.nNodes]; rw [hnP, hnC]; exact htotN32
  have hconclLt : s.header.concl.toNat < (⟨p, c⟩ : DagView).nNodes := by
    dsimp [DagView.nNodes]; rw [hnP, hnC]; exact hconclLtTot
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hnStepsLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hscrLeWl : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrFit : (workPtr + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat +
      (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  rcases cert_aux_eq_drop_take hdc with ⟨_, hauxEndBnd, _⟩
  have hstepLtA : stepIdx < c.steps.size := by
    have := (cert_all_section_drops hdc).1; unfold Cert.WellFramed Cert.wellFramedB at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this; omega
  have hdropSteps : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    have hsGet : c.steps[stepIdx]'hstepLtA = s :=
      Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
    simpa [hsGet, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  rw [hdropSteps] at hposEnc
  rcases cert_step_at_pos_of_decodeCert hdc hdropSteps hposEnc with
    ⟨_, _, hpremSz, hargSz, hstep4, hstepBnd, hposWords, hhdrMatch, hpremsAt, hargsAt, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, hflZeroIff, hconclEq, hnpEq, hnaEq⟩
  exact ⟨hdag, hcHdr, hcf, hcertFit, htotND32, hconclLt, hnStepsLeFact, hscrLeWl, hscrFit,
    hauxEndBnd, hpremSz, hargSz, hstep4, hstepBnd, hposWords, hflZeroIff, hconclEq, hnpEq, hnaEq,
    hpremsAt, hargsAt,
    by unfold rawNodeBound; dsimp [DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC],
    congrArg (UInt32.toBitVec ∘ CertHeader.auxBytes) hcHdr.symm,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    by rw [hstEq]; dsimp [mkExpectedCpcState, DagView.nNodes]; rw [hnP, hnC]⟩
private def mkJustifyFunc (fn : String) (pf cf : Val i32) : Func [i64, i64, i64, i64, i64] [i64] :=
  fun _ _ p0 => .load i64 (Arg.var p0.fst) fun in0Ld => .let_ (Op.mk (.add i64) (Arg.var p0.fst,
  Arg.imm 16, ())) fun p1 => .load i64 (Arg.var p1.fst) fun certLd => .let_ (Op.mk (.add i64)
  (Arg.var p0.snd.fst, Arg.imm 4, ())) fun p2 => .load i32 (Arg.var p2.fst) fun conclLd => .let_
  (Op.mk (.add i64) (Arg.var p0.snd.fst, Arg.imm 8, ())) fun p3 => .load i32 (Arg.var p3.fst) fun
  npLd => .let_ (Op.mk (.add i64) (Arg.var p0.fst, Arg.imm 48, ())) fun p4 => .load i64 (Arg.var
  p4.fst) fun foLd => .let_ (Op.mk (.add i64) (Arg.var p0.fst, Arg.var foLd, ())) fun p5 => .group
  (sig := [[i32]]) (fun Jp => Blocks.cons (fun p6 => .let_ (Op.mk (.cmp .ult i32 .bool (by decide) )
  (Arg.var p6.fst, Arg.var npLd, ())) fun p7 => .jnz (Arg.var p7.fst) (.let_ (Op.mk (.zext 32 64)
  (Arg.var p6.fst, ())) fun p8 => .let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var p8.fst, ())) fun p9 =>
  .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (Arg.var p0.snd.fst, Arg.var p9.fst, ()) fun
  p10 => .let_ (Op.mk (.zext 32 64) (Arg.var p10.fst, ())) fun p11 => .let_ (Op.mk (.mul i64)
  (Arg.var p11.fst, Arg.imm 4, ())) fun p12 => .let_ (Op.mk (.add i64) (Arg.var p5.fst, Arg.var
  p12.fst, ())) fun p13 => .load i32 (Arg.var p13.fst) fun ftLd => .group (sig := [[]]) (fun _ =>
  Blocks.cons (fun _ => .let_ (Op.mk (.add i32) (Arg.var p6.fst, Arg.imm 1, ())) fun pn => .jump
  Jp.fst (Arg.var pn.fst, ())) Blocks.nil) fun Jnext => .let_ (Op.mk (.add i64) (Arg.var p0.fst,
  Arg.imm 108, ())) fun p14 => .load i32 (Arg.var p14.fst) fun totLd => .let_ (Op.mk (.cmp .ult i32
  .bool (by decide) ) (Arg.var ftLd, Arg.var totLd, ())) fun p15 => .jnz (Arg.var p15.fst) (.call
  (as := [i64, i32, i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var ftLd, Arg.imm pf,
  Arg.var p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst, Arg.var p0.snd.snd.snd.snd.fst, ()) fun rP =>
  .let_ (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var rP.fst, Arg.imm 1, ())) fun cP => .jnz
  (Arg.var cP.fst) (.ret (Arg.imm 1, ())) (.jump Jnext.fst ())) (.jump Jnext.fst ())) (.let_ (Op.mk
  (.add i64) (Arg.var p0.fst, Arg.imm 108, ())) fun p8 => .load i32 (Arg.var p8.fst) fun totLd2 =>
  .let_ (Op.mk (.zext 32 64) (Arg.var totLd2, ())) fun p9 => .let_ (Op.mk (.add i64) (Arg.var
  p9.fst, Arg.imm 1, ())) fun p10 => .group (sig := [[i32, i64]]) (fun Jc => Blocks.cons (fun p11 =>
  .let_ (Op.mk (.cmp .ugt i64 .bool (by decide) ) (Arg.var p11.snd.fst, Arg.imm 0, ())) fun p12 =>
  .jnz (Arg.var p12.fst) (.let_ (Op.mk (.sub i64) (Arg.var p11.snd.fst, Arg.imm 1, ())) fun p13 =>
  .call (as := [i64, i32, i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var p11.fst,
  Arg.imm cf, Arg.var p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst, Arg.var p0.snd.snd.snd.snd.fst,
  ()) fun p14 => .let_ (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var p14.fst, Arg.imm 1, ()))
  fun p15 => .jnz (Arg.var p15.fst) (.ret (Arg.imm 1, ())) (.call (as := [i64, i64, i32]) (bs :=
  [i64]) "cpc_node_addr" (Arg.var in0Ld, Arg.var certLd, Arg.var p11.fst, ()) fun p16 => .let_
  (Op.mk (.add i64) (Arg.var p16.fst, Arg.imm 8, ())) fun p17 => .load i32 (Arg.var p17.fst) fun ld6
  => .let_ (Op.mk (.and i32) (Arg.var ld6, Arg.imm 65535, ())) fun p18 => .let_ (Op.mk (.add i64)
  (Arg.var p16.fst, Arg.imm 8, ())) fun p19 => .load i32 (Arg.var p19.fst) fun ld7 => .let_ (Op.mk
  (.lshr i32) (Arg.var ld7, Arg.imm 16, ())) fun p20 => .let_ (Op.mk (.cmp .ne i32 .bool (by decide)
  ) (Arg.var p18.fst, Arg.imm 10, ())) fun p21 => .jnz (Arg.var p21.fst) (.ret (Arg.imm 0, ()))
  (.let_ (Op.mk (.cmp .eq i32 .bool (by decide) ) (Arg.var p20.fst, Arg.imm 2, ())) fun p22 => .jnz
  (Arg.var p22.fst) (.load i32 (Arg.var p16.fst) fun a0Ld => .call (as := [i64, i32, i32, i64, i64,
  i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var a0Ld, Arg.imm cf, Arg.var p0.snd.snd.fst, Arg.var
  p0.snd.snd.snd.fst, Arg.var p0.snd.snd.snd.snd.fst, ()) fun rL => .let_ (Op.mk (.cmp .eq i64 .bool
  (by decide) ) (Arg.var rL.fst, Arg.imm 1, ())) fun cL => .jnz (Arg.var cL.fst) (.ret (Arg.imm 1,
  ())) (.let_ (Op.mk (.add i64) (Arg.var p16.fst, Arg.imm 4, ())) fun pa1 => .load i32 (Arg.var
  pa1.fst) fun a1Ld => .jump Jc.fst (Arg.var a1Ld, Arg.var p13.fst, ()))) (.let_ (Op.mk (.cmp .eq
  i32 .bool (by decide) ) (Arg.var p20.fst, Arg.imm 3, ())) fun p23 => .jnz (Arg.var p23.fst) (.call
  (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_pool_base" (Arg.var in0Ld, Arg.var certLd, Arg.var
  p11.fst, ()) fun p24 => .group (sig := [[i32]]) (fun Jk => Blocks.cons (fun p25 => .let_ (Op.mk
  (.add i64) (Arg.var p16.fst, Arg.imm 4, ())) fun p26 => .load i32 (Arg.var p26.fst) fun a1PLd =>
  .let_ (Op.mk (.cmp .ult i32 .bool (by decide) ) (Arg.var p25.fst, Arg.var a1PLd, ())) fun p27 =>
  .jnz (Arg.var p27.fst) (.load i32 (Arg.var p16.fst) fun a0PLd => .let_ (Op.mk (.zext 32 64)
  (Arg.var a0PLd, ())) fun p28 => .let_ (Op.mk (.zext 32 64) (Arg.var p25.fst, ())) fun p29 => .let_
  (Op.mk (.add i64) (Arg.var p28.fst, Arg.var p29.fst, ())) fun p30 => .call (as := [i64, i64]) (bs
  := [i32]) "cpc_rd_u32" (Arg.var p24.fst, Arg.var p30.fst, ()) fun p31 => .call (as := [i64, i32,
  i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var p31.fst, Arg.imm cf, Arg.var
  p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst, Arg.var p0.snd.snd.snd.snd.fst, ()) fun rK => .let_
  (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var rK.fst, Arg.imm 1, ())) fun cK => .jnz (Arg.var
  cK.fst) (.ret (Arg.imm 1, ())) (.let_ (Op.mk (.add i32) (Arg.var p25.fst, Arg.imm 1, ())) fun kn
  => .jump Jk.fst (Arg.var kn.fst, ()))) (.ret (Arg.imm 0, ()))) Blocks.nil) (fun Jk => .jump Jk.fst
  (Arg.imm 0, ()))) (.ret (Arg.imm 0, ())))))) (.ret (Arg.imm 0, ()))) Blocks.nil) (fun Jc => .jump
  Jc.fst (Arg.var conclLd, Arg.var p10.fst, ())))) Blocks.nil) (fun Jp => .jump Jp.fst (Arg.imm 0,
  ()))
private theorem wp_bv_justify_gen (Γ : Env) (fn : String) (pf cf : Val i32) (litSpec : Spec [i64,
    i32, i32, i64, i64, i64] [i64]) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has
    "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hLit
    : Γ.Has fn litSpec) {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr :
    BitVec 64} {vmapPtr nvAndW payPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List
    UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes :
    Array ValidNodeInfo} {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    {matchPrem matchConcl : Nat → Prop} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X :
    XPost} (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p rom
    c allSorts allSyms allNodes stepIdx pos ws s premTerms) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr
    cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header) (workLen.toNat -
    (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m) (hCallP : ∀ (tidBv :
    BitVec 32) (mx : Mem 64) (Q' : Post [i64]) (X' : XPost), tidBv.toNat < (⟨p, c⟩ : DagView).nNodes
    → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout
    p.header.nNodes.toNat c.header) (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat
    c.header).scratchOff) ws ⋆ F) mx → (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout
    p.header.nNodes.toNat c.header) (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat
    c.header).scratchOff) ws ⋆ F) m' → (r = 1#64 → matchPrem tidBv.toNat) → Q' (r, ()) m') → litSpec
    (workPtr, tidBv, pf, vmapPtr, nvAndW, payPtr, ()) mx Q' X') (hCallC : ∀ (tidBv : BitVec 32) (mx
    : Mem 64) (Q' : Post [i64]) (X' : XPost), tidBv.toNat < (⟨p, c⟩ : DagView).nNodes → (bytes
    in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat
    c.header) (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
    F) mx → (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) → (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
    (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m' → (r
    = 1#64 → matchConcl tidBv.toNat) → Q' (r, ()) m') → litSpec (workPtr, tidBv, cf, vmapPtr,
    nvAndW, payPtr, ()) mx Q' X') (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout
    p.header.nNodes.toNat c.header) (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat
    c.header).scratchOff) ws ⋆ F) m' → (r = 1#64 → DagClauseJustifies ⟨p, c⟩ premTerms
    s.header.concl matchPrem matchConcl) → Q (r, ()) m') : Func.wp Γ (mkJustifyFunc fn pf cf)
    (workPtr, stepPtr, vmapPtr, nvAndW, payPtr, ()) m Q X := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let stepOff := c.header.layout.stepOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases bv_step_active_props hact with ⟨hdag, _, _, hcertFit, htotND32, hconclLt, hnStepsLeFact,
    _, _, _, hpremSz, _, hstep4, hstepBnd, hposWords, _, hconclEq, hnpEq, _, hpremsAt, _,
    hnodeBoundEq, _, hstIn0, hstCert, _, hstFactOff, _, hstTotN⟩
  rcases hact with ⟨hctx, _, _, _, _, _, _, _, _, _, _, _, _, hresPrems⟩
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 2; omega
  have hmSt : ∀ {mx}, InvMem mx → (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
        bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mx := by
    intro mx hmx; dsimp only [InvMem] at hmx; rw [cpcWorkAt_eq_bvp2] at hmx
    exact sep_cast hmx (by ac_rfl)
  have hmCert : ∀ {mx}, InvMem mx →
      (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => sep_cast hmx (by dsimp only [InvMem]; ac_rfl)
  have hmDag : ∀ {mx}, InvMem mx →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => sep_cast hmx (by dsimp only [InvMem]; ac_rfl)
  have hmBufs : ∀ {mx}, InvMem mx →
      (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => sep_cast hmx (by unfold cpcBufs; simp only [↓reduceIte]; dsimp only [InvMem]; ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) (hmCert hm)
  unfold Func.wp mkJustifyFunc; (try c0_hstraight)
  refine wp_load_state_0 (hmSt hm) rfl ?_; (try c0_hstraight); rw [hstIn0]
  refine wp_load_state_u64 16 (hmSt hm) (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_cert_ptr ?_; (try c0_hstraight); rw [hstCert]
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  (try c0_hstraight); refine wp_load_state_u64 48 (hmSt hm) (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_fact_off ?_; rw [hstFactOff]; c0_hstraight
  let factPtr := workPtr + BitVec.ofNat 64 wl.factOff; refine wp_loop_inv (ts := [i32])
    (fun (pBv, ()) mp => pBv.toNat ≤ s.header.nPrem.toNat ∧ InvMem mp)
    (fun (pBv, ()) _ => s.header.nPrem.toNat - pBv.toNat)
    (fun Jp hJp => by c0_hfast_nogrp_nobound; exact hJp (0#32, ()) m ⟨Nat.zero_le _, hm⟩)
    (fun Jp (pBv, ()) mp ⟨hpLe, hmP⟩ ihP => ?_)
  c0_hstraight; refine wp_jnz_split' (fun hpLtB => ?_) (fun _ => ?_)
  · have hpLt : pBv.toNat < s.header.nPrem.toNat := by
      have h : pBv.ult sh.n_prem = true := by
        dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hpLtB; exact hpLtB
      rw [BitVec.ult, decide_eq_true_eq] at h; rw [hnpEq]; exact h
    have hpLtSz : pBv.toNat < s.prems.size := by rw [hpremSz]; exact hpLt
    have h4p : ((4 : Val i64) + BitVec.setWidth 64 pBv).toNat = 4 + pBv.toNat := by
      have hp32 := pBv.isLt; rw [bv64_add_toNat (by
          rw [show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]; omega),
        show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit,
      by rw [h4p]; omega, hmCert hmP, ?_⟩
    dsimp only
    have hpidEq : BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + pos + ((4 : Val i64) + BitVec.setWidth 64 pBv).toNat)) =
        (s.prems[pBv.toNat]'hpLtSz).toBitVec := by
      rw [h4p, show stepOff / 4 + pos + (4 + pBv.toNat) = stepOff / 4 + pos + 4 + pBv.toNat
        by omega, hpremsAt pBv.toNat hpLtSz]; rfl
    rw [hpidEq]; rcases rawResolvePrems?_getElem_bvp2 hresPrems hnStepsLeFact pBv.toNat
      (by simpa using hpLtSz) with ⟨hpidFw, _, _, hftidMem⟩
    simp only [Array.getElem_toList] at hpidFw hftidMem; let pid := s.prems[pBv.toNat]'hpLtSz
    have hmFactP : (array (t := i32) factPtr ws.fact ⋆ (bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
          region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
          bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mp := sep_cast (hmSt hmP) (by ac_rfl)
    have hpidMul4 : (BitVec.setWidth 64 pid.toBitVec) * 4#64 = BitVec.ofNat 64 (4 * pid.toNat) := by
      have hp32 := pid.toNat_lt; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv32_setWidth64_toNat, show (4#64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by change pid.toNat * 4 < 2 ^ 64; omega),
        bv64_ofNat_toNat_of_lt (by change 4 * pid.toNat < 2 ^ 64; omega)]
      change pid.toNat * 4 = _; omega
    (try c0_hstraight); refine wp_load_array_u32_loc factPtr pid.toNat hpidFw hmFactP
      (by dsimp [Arg.val, pid, factPtr]; rw [hpidMul4]) ?_
    let ftidBv := ws.fact[pid.toNat]'hpidFw
    have hp1 : (pBv + 1#32).toNat = pBv.toNat + 1 := by
      have := s.header.nPrem.toNat_lt
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    c0_hstep_nobound; (try c0_hstraight)
    refine wp_load_state_u32 108 (hmSt hmP) (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_; rw [hstTotN]; c0_hstraight
    refine wp_jnz_split' (fun hftLtB => ?_) (fun _ => by
      c0_hfast_nobound
      exact ihP (pBv + 1#32, ()) mp (by dsimp only; rw [hp1]; omega) ⟨by omega, hmP⟩)
    have hftLt : ftidBv.toNat < d.nNodes := by
      have h : ftidBv.toNat < (BitVec.ofNat 32 d.nNodes).toNat := by
        dsimp [Arg.val] at hftLtB; simpa [BitVec.ult] using hftLtB
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotND32] at h
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
    refine hCallP ftidBv mp _ X hftLt hmP ?_; intro rcP mp1 _ hmp1 hokP; dsimp only; c0_hstraight
    refine wp_jnz_split'
      (fun hrc1B => by
        c0_hfast_nobound
        have hrc1 : rcP = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc1B; exact hrc1B)
        exact hQ 1#64 mp1 (Or.inr rfl) hmp1 fun _ =>
          Or.inl ⟨UInt32.ofBitVec ftidBv, hftidMem, hftLt, hokP hrc1⟩)
      (fun _ => by
        c0_hfast_nobound
        exact ihP (pBv + 1#32, ()) mp1 (by dsimp only; rw [hp1]; omega) ⟨by omega, hmp1⟩)
  · (try c0_hstraight); refine wp_load_state_u32 108 (hmSt hmP) (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_; rw [hstTotN]; c0_hstraight
    have hconclBvEq : sh.concl = s.header.concl.toBitVec := by rw [hconclEq]
    refine wp_loop_inv (ts := [i32, i64]) (fun (curBv, _, ()) mc =>
        curBv.toNat < d.nNodes ∧ InvMem mc ∧
        (DagOrHasDisjunct d matchConcl curBv.toNat →
         DagOrHasDisjunct d matchConcl s.header.concl.toNat))
      (fun (_, budBv, ()) _ => budBv.toNat)
      (fun Jc hJc => by
        c0_hfast_nogrp_nobound; exact hJc (sh.concl, _, ()) mp
          ⟨by rw [hconclBvEq]; exact hconclLt, hmP, by rw [hconclBvEq]; exact id⟩)
      (fun Jc (curBv, budBv, ()) mc ⟨hcurLt, hmC, hcont⟩ ihC => ?_)
    c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mc hmC)
    have hbudPos : 0 < budBv.toNat := by
      dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbudPosB
      simpa [BitVec.ult] using hbudPosB
    have hbud1 : (budBv - 1#64).toNat < budBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (1#64).toNat = 1 from rfl]; omega)), show (1#64).toNat = 1 from rfl]; omega
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
    refine hCallC curBv mc _ X hcurLt hmC ?_; intro rc0 mc1 _ hmc1 hok0; dsimp only; c0_hstraight
    refine wp_jnz_split'
      (fun hrc0B => by
        c0_hfast_nogrp_nobound
        have hrc0 : rc0 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc0B; exact hrc0B)
        exact hQ 1#64 mc1 (Or.inr rfl) hmc1 fun _ =>
          Or.inr (hcont (.here hcurLt (hok0 hrc0))))
      (fun _ => ?_)
    obtain ⟨nr, hnr⟩ := nodeRec?_some_of_lt_bvp2 hcurLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx hcurLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hInl2B, hPoolB, _, _, _⟩
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact hcurLt, hmBufs hmc1, ?_⟩
    obtain ⟨Rnode, hmNode1⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt)
      (hmBufs hmc1)
    let raw := rawNodeRec in0 cert curBv.toNat
    change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) raw.toBytes ⋆ Rnode) mc1
      at hmNode1
    dsimp only; (try c0_hstraight)
    refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar ?_
    (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar ?_
    c0_hstraight; refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mc1 hmc1)
      (fun hopOrB => ?_)
    have hopOr : nr.op = NodeOp.or.toUInt16 := by
      have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopOrB; exact hopOrB)
      exact u16_eq_of_bv32_bvp2 (hopEq.symm.trans h) (by decide)
    c0_hstep_nobound; c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
    · have har2 : nr.ar = .inline2 := by
        have h := of_decide_eq_true (by
          dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
        exact arity_eq_of_bv32_bvp2 (harEq.symm.trans h) (by decide)
      have ⟨ha0LtCur, ha1LtCur⟩ : nr.a0.toNat < curBv.toNat ∧ nr.a1.toNat < curBv.toNat := by
        rcases hInl2B har2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
        · rw [hopOr] at hdt; exact absurd hdt (by decide)
        · exact ⟨h0, h1⟩
      have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans ha0LtCur hcurLt
      have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans ha1LtCur hcurLt
      (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmNode1 rfl
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a0 ?_
      rw [ha0Eq]; (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
      refine hCallC nr.a0.toBitVec mc1 _ X ha0Lt hmc1 ?_
      intro rcL mc2 _ hmc2 hokL; dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun hrcLB => by
          c0_hfast_nobound
          have hrcL : rcL = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrcLB; exact hrcLB)
          exact hQ 1#64 mc2 (Or.inr rfl) hmc2 fun _ =>
            Or.inr (hcont (.inline2Left hcurLt hnr hopOr har2 ha0Lt (hokL hrcL))))
        (fun _ => ?_)
      obtain ⟨_, hmNode2⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt)
        (hmBufs hmc2)
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) raw.toBytes ⋆ _) mc2
        at hmNode2
      (try c0_hstraight); refine wp_load_bytes_off 4 rfl (by decide) hmNode2 (congrArg (_ + ·) rfl)
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a1 ?_
      rw [ha1Eq]; c0_hfast_nobound; exact ihC (nr.a1.toBitVec, budBv - 1#64, ()) mc2 hbud1
        ⟨ha1Lt, hmc2, fun htail => hcont (.inline2Right hcurLt hnr hopOr har2 htail)⟩
    · c0_hstraight
      refine wp_jnz_split' (fun har3B => ?_) (fun _ => by c0_hfast_nobound; exact hret0 mc1 hmc1)
      have har3 : nr.ar = .pooled := by
        have h := of_decide_eq_true (by
          dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har3B; exact har3B)
        exact arity_eq_of_bv32_bvp2 (harEq.symm.trans h) (by decide)
      rcases hPoolB har3 with ⟨hpoolFit, hpoolCases⟩
      change nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode curBv.toNat).size at hpoolFit
      have hpoolCh : ∀ j (_hj : j < nr.a1.toNat)
          (h : nr.a0.toNat + j < (d.poolForNode curBv.toNat).size),
          ((d.poolForNode curBv.toNat)[nr.a0.toNat + j]'h).toNat < curBv.toNat := by
        rcases hpoolCases with ⟨hdt, _, _, _⟩ | ⟨_, _, hch⟩
        · rw [hopOr] at hdt; exact absurd hdt (by decide)
        · exact hch
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPool
      refine ⟨in0, cert, _, hdag, hmDag hmc1, ?_⟩; dsimp only; c0_hstraight
      refine wp_loop_inv (ts := [i32]) (fun (kBv, ()) mk => kBv.toNat ≤ nr.a1.toNat ∧ InvMem mk)
        (fun (kBv, ()) _ => nr.a1.toNat - kBv.toNat)
        (fun Jk hJk => by c0_hfast_nogrp_nobound; exact hJk (0#32, ()) mc1 ⟨Nat.zero_le _, hmc1⟩)
        (fun Jk (kBv, ()) mk ⟨hkLe, hmK⟩ ihK => ?_)
      obtain ⟨_, hmNodeK⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt) (hmBufs hmK)
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) raw.toBytes ⋆ _) mk at hmNodeK
      (try c0_hstraight); refine wp_load_bytes_off 4 rfl (by decide) hmNodeK (congrArg (_ + ·) rfl)
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a1 ?_
      rw [ha1Eq]; c0_hstraight
      refine wp_jnz_split' (fun hkLtB => ?_) (fun _ => by c0_hfast_nobound; exact hret0 mk hmK)
      have hkLt : kBv.toNat < nr.a1.toNat := by
        dsimp only [Arg.val] at hkLtB; simpa [BitVec.ult] using hkLtB
      (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmNodeK rfl
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a0 ?_
      rw [ha0Eq]; (try c0_hstraight)
      have hidxLt : nr.a0.toNat + kBv.toNat < (d.poolForNode curBv.toNat).size := by omega
      have hidxVal : (BitVec.setWidth 64 nr.a0.toBitVec + BitVec.setWidth 64 kBv).toNat =
          nr.a0.toNat + kBv.toNat := by
        have h1 := nr.a0.toNat_lt; have h2 := kBv.isLt
        rw [bv64_add_toNat (by
              rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]
              change nr.a0.toNat + kBv.toNat < 2 ^ 64; omega),
          bv32_setWidth64_toNat, bv32_setWidth64_toNat]; rfl
      refine wp_call_pool_elem_bvp2 hRd32 hctx hcurLt hidxLt (hmDag hmK) rfl hidxVal ?_
      let lk := (d.poolForNode curBv.toNat)[nr.a0.toNat + kBv.toNat]'hidxLt
      have hlkLt : lk.toNat < d.nNodes := Nat.lt_trans (hpoolCh kBv.toNat hkLt hidxLt) hcurLt
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
      refine hCallC lk.toBitVec mk _ X hlkLt hmK ?_
      intro rcK mk1 _ hmk1 hokK; dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun hrcKB => by
          c0_hfast_nobound
          have hrcK : rcK = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrcKB; exact hrcKB)
          exact hQ 1#64 mk1 (Or.inr rfl) hmk1 fun _ =>
            Or.inr (hcont (.pooled hcurLt hnr hopOr har3 hkLt
              (Array.getElem?_eq_getElem hidxLt) hlkLt (hokK hrcK))))
        (fun _ => by
          c0_hfast_nobound
          have hk1 : (kBv + 1#32).toNat = kBv.toNat + 1 := by
            have := nr.a1.toNat_lt
            rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          exact ihK (kBv + 1#32, ()) mk1 (by dsimp only; rw [hk1]; omega) ⟨by omega, hmk1⟩)
public theorem cpc_bv_justify_hyp_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLit : Γ.Has "cpc_bv_lit_matches_hyp" cpcBvLitMatchesHypSpec) : ∀ xs m Q X, cpcBvJustifyHypSpec
    xs m Q X → Func.wp Γ cpc_bv_justify_hyp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     vmapOff, polyOff, polyWs, poly, F,
     hstepPtr, hact, hw, hvmapPtr, hvmapOk, hpolyPtr, hpolyBnd, hbo, hparse, hm, hQ⟩
  rcases hact with ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, hscL, hmkL,
    hfB, hstepLt, hsAt, hposEnc, hwlk, hcLt, hresP⟩
  change Func.wp Γ (mkJustifyFunc "cpc_bv_lit_matches_hyp" 0 1) _ m Q X
  exact wp_bv_justify_gen Γ "cpc_bv_lit_matches_hyp" 0 1 cpcBvLitMatchesHypSpec
    hRd32 hAddr hPool hLit hstepPtr
    ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, hscL, hmkL, hfB, hstepLt, hsAt, hposEnc, hwlk, hcLt,
      hresP⟩ hm
    (fun tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
        hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk, htLt, Or.inl rfl,
        hpolyPtr, hpolyBnd, hbo, hparse, hmx, hk⟩)
    (fun tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
        hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk, htLt, Or.inr rfl,
        hpolyPtr, hpolyBnd, hbo, hparse, hmx, hk⟩) hQ
private theorem bv_shl3_toNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) : (x <<< (OfNat.ofNat 3 :
    Nat)).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; change x.toNat * 8 % 2 ^ 64 = 8 * x.toNat
  rw [Nat.mod_eq_of_lt (by omega)]; omega
private theorem bv_shl3_eq_ofNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 3 : Nat)) = BitVec.ofNat 64 (8 * x.toNat) :=
  BitVec.eq_of_toNat_eq ((bv_shl3_toNat hx).trans (bv64_ofNat_toNat_of_lt hx).symm)
private theorem bv_pos_step_toNat {pos n : BitVec 64} (h : pos.toNat + 1 + 3 * n.toNat < 2 ^ 64) :
    (pos + (1 : Val i64) + (3 : Val i64) * n).toNat = pos.toNat + 1 + 3 * n.toNat := by
  have h1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 :=
    bv64_add_toNat (by rw [show (1 : Val i64).toNat = 1 from rfl]; omega)
  have h3 : ((3 : Val i64) * n).toNat = 3 * n.toNat := by
    rw [BitVec.toNat_mul, show (3 : Val i64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [bv64_add_toNat (by rw [h1, h3]; omega), h1, h3]
private theorem bv_parsePairsAt_bounds {ws : List (BitVec 64)} :
    ∀ {k pos endW : Nat} {pairs : List (List BvTerm × List BvTerm)},
      parsePairsAt ws k pos = some (pairs, endW) →
      pos + 2 * k ≤ endW ∧ (0 < k → endW ≤ ws.length)
  | 0, _, _, _, h => by obtain ⟨_, rfl⟩ := bv_parsePairsAt_zero_elim h; exact ⟨by omega, by omega⟩
  | k + 1, _, _, _, h => by
    obtain ⟨_, _, p1, p2, _, ha, hb, hr, _⟩ := bv_parsePairsAt_succ_elim h
    obtain ⟨_, _, hp1, _, _⟩ := parsePolyAt_pos_elim ha
    obtain ⟨_, _, hp2, hp2Le, _⟩ := parsePolyAt_pos_elim hb; have hr' := bv_parsePairsAt_bounds hr
    cases k with
    | zero => obtain ⟨_, rfl⟩ := bv_parsePairsAt_zero_elim hr; exact ⟨by omega, fun _ => by omega⟩
    | succ _ => exact ⟨by omega, fun _ => hr'.2 (by omega)⟩
private theorem bv_parseProbWords_elim {ws : List (BitVec 64)} {bp : BvPolyProb} (h : parseProbWords
    ws = some bp) : 6 ≤ ws.length ∧ bp.width = (ws.getD 1 0#64).toNat ∧ ValidWidth bp.width ∧ ∃ pos1
    pos2, parsePairsAt ws (ws.getD 3 0#64).toNat 6 = some (bp.lhsProds, pos1) ∧ parsePairsAt ws
    (ws.getD 4 0#64).toNat pos1 = some (bp.rhsProds, pos2) ∧ parsePolysAt ws (ws.getD 5 0#64).toNat
    pos2 = some (bp.hyps, ws.length) := by
  unfold parseProbWords at h; by_cases h6 : ws.length < 6
  · simp [h6] at h
  · simp only [h6, ↓reduceIte] at h; by_cases hmag : (ws.getD 0 0#64 != bvPolyMagic) = true
    · rw [hmag] at h; simp at h
    · rw [Bool.eq_false_iff.mpr hmag] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hwBad : (!((ws.getD 1 0#64).toNat == 8 || (ws.getD 1 0#64).toNat == 16 ||
          (ws.getD 1 0#64).toNat == 32 || (ws.getD 1 0#64).toNat == 64)) = true
      · rw [hwBad] at h; simp at h
      · rw [Bool.eq_false_iff.mpr hwBad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hwV : ValidWidth (ws.getD 1 0#64).toNat := by
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hwBad
          unfold ValidWidth; by_cases h8 : (ws.getD 1 0#64).toNat = 8
          · exact Or.inl h8
          · by_cases h16 : (ws.getD 1 0#64).toNat = 16
            · exact Or.inr (Or.inl h16)
            · by_cases h32 : (ws.getD 1 0#64).toNat = 32
              · exact Or.inr (Or.inr (Or.inl h32))
              · exact Or.inr (Or.inr (Or.inr (Classical.byContradiction fun h64 =>
                  hwBad ⟨⟨⟨h8, h16⟩, h32⟩, h64⟩)))
        split at h
        · cases h
        · split at h
          · cases h
          · simp only [Option.bind_eq_bind] at h
            cases hl : parsePairsAt ws (ws.getD 3 0#64).toNat 6 with
            | none => rw [hl] at h; simp at h
            | some pl =>
              rcases pl with ⟨lhs, pos1⟩; rw [hl, Option.bind_some] at h
              cases hr : parsePairsAt ws (ws.getD 4 0#64).toNat pos1 with
              | none => rw [hr] at h; simp at h
              | some pr =>
                rcases pr with ⟨rhs, pos2⟩; rw [hr, Option.bind_some] at h
                cases hh : parsePolysAt ws (ws.getD 5 0#64).toNat pos2 with
                | none => rw [hh] at h; simp at h
                | some ph =>
                  rcases ph with ⟨hyps, pos3⟩; rw [hh, Option.bind_some] at h
                  split at h <;> try cases h
                  rename_i hp3; have hp3Eq := beq_iff_eq.mp hp3; subst hp3Eq
                  exact ⟨by omega, rfl, hwV, pos1, pos2, rfl, hr, hh⟩
public theorem cpc_bv_match_goal_lit_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr"
    cpcNodeAddrSpec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hUnwrap : Γ.Has
    "cpc_unwrap_not" cpcUnwrapNotSpec) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) (hSop : Γ.Has
    "cpc_bv_check_sop" cpcBvCheckSopSpec) : ∀ xs m Q X, cpcBvMatchGoalLitSpec xs m Q X → Func.wp
    Γ cpc_bv_match_goal_lit_body xs m Q X := by
  rintro ⟨workPtr, tid, isPremBv, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, vmapOff, bpOff, bpWs, bp, F,
     hctx, hwFit, hwlLe, hstEq, hw, _hbpW, hvmapPtr, hvmapOk, htidLt, _his01,
     hbpPtr, hbpBnd, hws32, hbo, hparse, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    sep_cast hm (by dsimp only [wl, remScr]; ac_rfl)
  unfold Func.wp cpc_bv_match_goal_lit_body
  refine wp_bv_atom_prefix Γ _ hAddr hSpack hUnwrap hctx hstEq hw htidLt hm (hret0 m hm)
    fun eqTid wantOp nr hhdr heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort ha1Sort hcertFit => ?_
  obtain ⟨hws6, _, _, pos1Nat, pos2Nat, hlhsP, hrhsP, _⟩ := bv_parseProbWords_elim hparse
  have hbL := bv_parsePairsAt_bounds hlhsP; have hbR := bv_parsePairsAt_bounds hrhsP
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
  refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit,
    by change bpOff + 24 + 8 ≤ cert.length; omega, hmCert, ?_⟩
  dsimp only; (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
  refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit,
    by change bpOff + 32 + 8 ≤ cert.length; omega, hmCert, ?_⟩
  dsimp only; let nlhsBv := auxRd64 cert (bpOff + 24); let nrhsBv := auxRd64 cert (bpOff + 32)
  have hnlhsE : nlhsBv = bpWs.getD 3 0#64 := auxRd64_cert_of_bytesOf (k := 3) hbo (by omega)
  have hnrhsE : nrhsBv = bpWs.getD 4 0#64 := auxRd64_cert_of_bytesOf (k := 4) hbo (by omega)
  have hpos1Le : pos1Nat ≤ bpWs.length := by
    cases Nat.eq_zero_or_pos (bpWs.getD 3 0#64).toNat with
    | inl hz => rw [hz] at hlhsP; obtain ⟨_, rfl⟩ := bv_parsePairsAt_zero_elim hlhsP; omega
    | inr hp => exact hbL.2 hp
  have hnlhs32 : nlhsBv.toNat < 2 ^ 32 := by rw [hnlhsE]; omega
  have hnrhs32 : nrhsBv.toNat < 2 ^ 32 := by
    rw [hnrhsE]
    cases Nat.eq_zero_or_pos (bpWs.getD 4 0#64).toNat with
    | inl hz => omega
    | inr hp => have := hbR.2 hp; omega
  c0_hstraight; refine wp_loop_inv (ts := [i64, i64])
    (fun (posBv, jBv, ()) ml => ml = m ∧ jBv.toNat ≤ nlhsBv.toNat ∧
      ∃ rest, parsePairsAt bpWs (nlhsBv.toNat - jBv.toNat) posBv.toNat = some (rest, pos1Nat))
    (fun (_, jBv, ()) _ => nlhsBv.toNat - jBv.toNat)
    (fun Jl hJl => by
      c0_hfast_nogrp_nobound; refine hJl (6#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, bp.lhsProds, ?_⟩
      change parsePairsAt bpWs (nlhsBv.toNat - 0) 6 = _
      rw [Nat.sub_zero, hnlhsE]; exact hlhsP)
    (fun Jl (posBv, jBv, ()) ml ⟨hmlEq, hjLe, rest, hremP⟩ ihL => ?_)
  subst ml; c0_hstraight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : jBv.toNat < nlhsBv.toNat := by
      dsimp [Arg.val] at hjLtB; simpa [BitVec.ult, nlhsBv] using hjLtB
    rw [show nlhsBv.toNat - jBv.toNat = (nlhsBv.toNat - jBv.toNat - 1) + 1 by omega] at hremP
    obtain ⟨_, _, p2Nat, p3Nat, rest', haP, hbP, hrP, _⟩ := bv_parsePairsAt_succ_elim hremP
    obtain ⟨hp1Lt, _, hp2Def, hp2Le, _⟩ := parsePolyAt_pos_elim haP
    obtain ⟨hp2Lt, _, hp3Def, hp3Le, _⟩ := parsePolyAt_pos_elim hbP
    have hsh1 := bv_shl3_toNat (x := posBv) (by omega)
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
    refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit, by rw [hsh1]; omega, hmCert, ?_⟩; dsimp only
    let n1Bv := auxRd64 cert (bpOff + (posBv <<< (OfNat.ofNat 3 : Nat)).toNat)
    have hn1Eq : n1Bv = bpWs.getD posBv.toNat 0#64 := by
      dsimp only [n1Bv]; rw [hsh1]; exact auxRd64_cert_of_bytesOf hbo hp1Lt
    let p2Bv := posBv + (1 : Val i64) + (3 : Val i64) * n1Bv
    have hp2Eq : p2Bv.toNat = p2Nat := by
      dsimp only [p2Bv]; rw [bv_pos_step_toNat (by rw [hn1Eq]; omega), hn1Eq]; omega
    have hsh2 : (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * p2Nat := by
      rw [bv_shl3_toNat (by rw [hp2Eq]; omega), hp2Eq]
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
    refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit, by rw [hsh2]; omega, hmCert, ?_⟩; dsimp only
    let n2Bv := auxRd64 cert (bpOff + (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat)
    have hn2Eq : n2Bv = bpWs.getD p2Nat 0#64 := by
      dsimp only [n2Bv]; rw [hsh2]; exact auxRd64_cert_of_bytesOf hbo hp2Lt
    c0_hfast_nogrp_nobound; let p3Bv := p2Bv + (1 : Val i64) + (3 : Val i64) * n2Bv
    have hp3Eq : p3Bv.toNat = p3Nat := by
      dsimp only [p3Bv]; rw [bv_pos_step_toNat (by rw [hp2Eq, hn2Eq]; omega), hp2Eq, hn2Eq]; omega
    have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 :=
      bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)
    exact ihL (p3Bv, jBv + 1#64, ()) m (by dsimp only; rw [hj1]; omega)
      ⟨rfl, by rw [hj1]; omega, rest', by
        rw [hj1, hp3Eq, show nlhsBv.toNat - (jBv.toNat + 1) = nlhsBv.toNat - jBv.toNat - 1
          by omega]; exact hrP⟩
  · have hjEq : nlhsBv.toNat = jBv.toNat := by
      have h : ¬ jBv.toNat < nlhsBv.toNat := by
        dsimp [Arg.val] at hjGeB; simpa [BitVec.ult, nlhsBv] using hjGeB
      omega
    rw [hjEq, Nat.sub_self] at hremP; obtain ⟨_, hpos1Eq⟩ := bv_parsePairsAt_zero_elim hremP
    have hpkL := bv_pack_nv_cap (lo := (6 : Val i64)) (hi := nlhsBv) (by decide) hnlhs32
    have hpkR := bv_pack_nv_cap (lo := posBv) (hi := nrhsBv) (by omega) hnrhs32
    have callSop : ∀ (tBv : BitVec 32) (pc : BitVec 64)
        (prods : List (List BvTerm × List BvTerm)) (ePos : Nat) {mx : Mem 64}
        {k : Tup Val [i64] → Expr Val Cont [i64]},
        tBv.toNat < d.nNodes → d.nodeSortExt tBv.toNat = .bv w →
        parsePairsAt bpWs (pc >>> 32).toNat (pc &&& 0xFFFFFFFF#64).toNat = some (prods, ePos) →
        InvMem mx →
        (∀ rc mx', (rc = 0#64 ∨ rc = 1#64) → InvMem mx' →
          (rc = 1#64 → ∀ val : Nat → BitVec w, IsBvHom d w val →
            val tBv.toNat = evalSop (fun v => val
              ((auxVmapTids (cert.drop vmapOff) 0 (nvAndW &&& 0xFF#64).toNat).getD v 0).toNat)
              prods) →
          wp Γ Q X (k (rc, ())) mx') →
        wp Γ Q X (.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_check_sop"
          (Arg.var workPtr, Arg.var tBv, Arg.var vmapPtr, Arg.var nvAndW, Arg.var bpPtr,
           Arg.var pc, ()) k) mx := by
      intro tBv pc prods ePos mx k htLt htSort hpP hmx hk
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSop
      exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, bpOff, ePos, bpWs, prods, F,
        hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk, htLt, htSort,
        hbpPtr, hbpBnd, hbo, hpP, hmx, hk⟩
    have hpL : parsePairsAt bpWs (((6 : Val i64) ||| (nlhsBv <<< (OfNat.ofNat 32 : Nat))) >>>
        32).toNat (((6 : Val i64) ||| (nlhsBv <<< (OfNat.ofNat 32 : Nat))) &&&
        0xFFFFFFFF#64).toNat = some (bp.lhsProds, pos1Nat) := by
      rw [hpkL.1, hpkL.2, hnlhsE]; exact hlhsP
    have hpR : parsePairsAt bpWs ((posBv ||| (nrhsBv <<< (OfNat.ofNat 32 : Nat))) >>> 32).toNat
        ((posBv ||| (nrhsBv <<< (OfNat.ofNat 32 : Nat))) &&& 0xFFFFFFFF#64).toNat =
        some (bp.rhsProds, pos2Nat) := by
      rw [hpkR.1, hpkR.2, ← hpos1Eq, hnrhsE]; exact hrhsP
    c0_hstraight
    refine wp_join_state (fun _ : Unit => ()) (fun _ mA => InvMem mA) (fun _ _ mA hmA => ?_)
      (fun Jtry2 hJtry2 => ?_)
    · (try dsimp only [Blocks.get]); c0_hstep_nobound; (try c0_hstraight)
      refine callSop nr.a1.toBitVec _ bp.lhsProds pos1Nat ha1Lt ha1Sort hpL hmA
        fun rc3 m3 _ hm3 hok3 => ?_
      dsimp only; c0_hstraight
      refine wp_jnz_split' (fun hrc3B => ?_) (fun _ => by c0_hfast_nobound; exact hret0 m3 hm3)
      have hrc3 : rc3 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc3B; exact hrc3B)
      (try c0_hstraight); refine callSop nr.a0.toBitVec _ bp.rhsProds pos2Nat ha0Lt ha0Sort hpR hm3
        fun rc4 m4 _ hm4 hok4 => ?_
      dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun hrc4B => by
          c0_hfast_nobound
          have hrc4 : rc4 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc4B; exact hrc4B)
          exact hQ 1#64 m4 (Or.inr rfl) hm4 fun _ =>
            ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort,
              Or.inr fun val hHom => ⟨hok3 hrc3 val hHom, hok4 hrc4 val hHom⟩⟩)
        (fun _ => by c0_hfast_nobound; exact hret0 m4 hm4)
    · (try c0_hstraight); refine callSop nr.a0.toBitVec _ bp.lhsProds pos1Nat ha0Lt ha0Sort hpL hm
        fun rc1 m1 _ hm1 hok1 => ?_
      dsimp only; c0_hstraight; refine wp_jnz_split' (fun hrc1B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJtry2 () m1 hm1)
      have hrc1 : rc1 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc1B; exact hrc1B)
      (try c0_hstraight); refine callSop nr.a1.toBitVec _ bp.rhsProds pos2Nat ha1Lt ha1Sort hpR hm1
        fun rc2 m2 _ hm2 hok2 => ?_
      dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun hrc2B => by
          c0_hfast_nogrp_nobound
          have hrc2 : rc2 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc2B; exact hrc2B)
          exact hQ 1#64 m2 (Or.inr rfl) hm2 fun _ =>
            ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort,
              Or.inl fun val hHom => ⟨hok1 hrc1 val hHom, hok2 hrc2 val hHom⟩⟩)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJtry2 () m2 hm2)
public theorem cpc_bv_justify_goal_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLit : Γ.Has "cpc_bv_match_goal_lit" cpcBvMatchGoalLitSpec) : ∀ xs m Q X, cpcBvJustifyGoalSpec
    xs m Q X → Func.wp Γ cpc_bv_justify_goal_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     vmapOff, bpOff, bpWs, bp, F,
     hstepPtr, hact, hw, hbpW, hvmapPtr, hvmapOk, hbpPtr, hbpBnd, hbpWs32, hbo, hparse, hm, hQ⟩
  rcases hact with ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, hscL, hmkL,
    hfB, hstepLt, hsAt, hposEnc, hwlk, hcLt, hresP⟩
  change Func.wp Γ (mkJustifyFunc "cpc_bv_match_goal_lit" 1 0) _ m Q X
  exact wp_bv_justify_gen Γ "cpc_bv_match_goal_lit" 1 0 cpcBvMatchGoalLitSpec
    hRd32 hAddr hPool hLit hstepPtr
    ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, hscL, hmkL, hfB, hstepLt, hsAt, hposEnc, hwlk, hcLt,
      hresP⟩ hm
    (fun tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, bpOff, bpWs, bp, F,
        hctx, hwFit, hwlLe, hstEq, hw, hbpW, hvmapPtr, hvmapOk, htLt, Or.inr rfl,
        hbpPtr, hbpBnd, hbpWs32, hbo, hparse, hmx, hk⟩)
    (fun tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, bpOff, bpWs, bp, F,
        hctx, hwFit, hwlLe, hstEq, hw, hbpW, hvmapPtr, hvmapOk, htLt, Or.inl rfl,
        hbpPtr, hbpBnd, hbpWs32, hbo, hparse, hmx, hk⟩) hQ
private theorem bv_toBytes8_ofInt64_eq (x : Int) : Int.toBytes 8 (BitVec.ofInt 64 x).toInt =
    Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]; cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]
private theorem bv_exists_words64 : ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs
  | 0, bs, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega); exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le (by omega)
    obtain ⟨ws, hws, hbw⟩ := bv_exists_words64 k (bs.drop 8) (by rw [List.length_drop, hlen]; omega)
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++
      bytesOf (t := i64) ws = bs
    rw [hbw, bv_toBytes8_ofInt64_eq]; have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb; rw [htb]; exact List.take_append_drop 8 bs
private theorem parsePairsAt_snoc {ws : List (BitVec 64)} {k p0 p1 p2 p3 : Nat} {xs : List (List
    BvTerm × List BvTerm)} {a b : List BvTerm} (hxs : parsePairsAt ws k p0 = some (xs, p1)) (ha :
    parsePolyAt ws p1 = some (a, p2)) (hb : parsePolyAt ws p2 = some (b, p3)) : parsePairsAt ws (k +
    1) p0 = some (xs ++ [(a, b)], p3) := by
  induction k generalizing p0 xs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := bv_parsePairsAt_zero_elim hxs
    simp [parsePairsAt, Option.bind_eq_bind, ha, hb]
  | succ k ih =>
    obtain ⟨u, v, q1, q2, rest, hu, hv, hr, rfl⟩ := bv_parsePairsAt_succ_elim hxs
    change (do
      let (a', pos1) ← parsePolyAt ws p0; let (b', pos2) ← parsePolyAt ws pos1
      let (rest', posEnd) ← parsePairsAt ws (k + 1) pos2
      some ((a', b') :: rest', posEnd)) = _
    simp only [Option.bind_eq_bind, hu, hv, ih hr, Option.bind_some, List.cons_append]
private theorem parsePolysAt_snoc {ws : List (BitVec 64)} {k p0 p1 p2 : Nat} {xs : List (List
    BvTerm)} {a : List BvTerm} (hxs : parsePolysAt ws k p0 = some (xs, p1)) (ha : parsePolyAt ws p1
    = some (a, p2)) : parsePolysAt ws (k + 1) p0 = some (xs ++ [a], p2) := by
  induction k generalizing p0 xs with
  | zero =>
    simp only [parsePolysAt, Option.some.injEq, Prod.mk.injEq] at hxs
    rcases hxs with ⟨rfl, rfl⟩; simp [parsePolysAt, Option.bind_eq_bind, ha]
  | succ k ih =>
    simp only [parsePolysAt, Option.bind_eq_bind] at hxs
    cases hu : parsePolyAt ws p0 with
    | none => rw [hu] at hxs; simp at hxs
    | some pu =>
      rcases pu with ⟨u, q1⟩; rw [hu, Option.bind_some] at hxs
      cases hr : parsePolysAt ws k q1 with
      | none => rw [hr] at hxs; simp at hxs
      | some pr =>
        rcases pr with ⟨rest, qe⟩; rw [hr, Option.bind_some] at hxs
        simp only [Option.some.injEq, Prod.mk.injEq] at hxs; rcases hxs with ⟨rfl, rfl⟩
        change (do
          let (p', pos1) ← parsePolyAt ws p0; let (rest', posEnd) ← parsePolysAt ws (k + 1) pos1
          some (p' :: rest', posEnd)) = _
        simp only [Option.bind_eq_bind, hu, ih hr, Option.bind_some, List.cons_append]
private theorem bv_parsePairsAt_split {ws : List (BitVec 64)} :
    ∀ (a b pos : Nat) {xs : List (List BvTerm × List BvTerm)} {endW : Nat},
      parsePairsAt ws (a + b) pos = some (xs, endW) →
      ∃ pos1 ys zs, parsePairsAt ws a pos = some (ys, pos1) ∧
        parsePairsAt ws b pos1 = some (zs, endW) ∧ xs = ys ++ zs
  | 0, b, pos, xs, _, h => by rw [Nat.zero_add] at h; exact ⟨pos, [], xs, rfl, h, rfl⟩
  | a + 1, b, pos, _, _, h => by
    rw [Nat.succ_add] at h
    obtain ⟨p, q, p1, p2, rest, hp, hq, hr, rfl⟩ := bv_parsePairsAt_succ_elim h
    obtain ⟨pos1, ys, zs, ha, hb, hEq⟩ := bv_parsePairsAt_split a b p2 hr
    refine ⟨pos1, (p, q) :: ys, zs, ?_, hb, by simp [hEq]⟩
    simp only [parsePairsAt, Option.bind_eq_bind, hp, hq, ha, Option.bind_some]
private theorem bv_parsePolysAt_zero_elim {ws : List (BitVec 64)} {pos endW : Nat} {polys : List
    (List BvTerm)} (h : parsePolysAt ws 0 pos = some (polys, endW)) : polys = [] ∧ endW = pos := by
  simp only [parsePolysAt, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
private theorem bv_parsePolysAt_succ_elim {ws : List (BitVec 64)} {k pos endW : Nat} {polys : List
    (List BvTerm)} (h : parsePolysAt ws (k + 1) pos = some (polys, endW)) : ∃ p pos1 rest,
    parsePolyAt ws pos = some (p, pos1) ∧ parsePolysAt ws k pos1 = some (rest, endW) ∧ polys = p ::
    rest := by
  simp only [parsePolysAt, Option.bind_eq_bind] at h
  cases hp : parsePolyAt ws pos with
  | none => rw [hp] at h; simp at h
  | some pp =>
    rcases pp with ⟨p, pos1⟩; rw [hp, Option.bind_some] at h
    cases hr : parsePolysAt ws k pos1 with
    | none => rw [hr] at h; simp at h
    | some pr =>
      rcases pr with ⟨rest, pe⟩; rw [hr, Option.bind_some] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨p, pos1, rest, rfl, hr, rfl⟩
private theorem bv_parseProbWords_of_parts {ws : List (BitVec 64)} {w mode pos1 pos2 : Nat} {lhs rhs
    : List (List BvTerm × List BvTerm)} {hyps : List (List BvTerm)} (h6 : 6 ≤ ws.length) (hmag :
    ws.getD 0 0#64 = bvPolyMagic) (hwEq : (ws.getD 1 0#64).toNat = w) (hw : ValidWidth w) (hmEq :
    (ws.getD 2 0#64).toNat = mode) (hmLe : mode ≤ 1) (hm1 : mode = 1 → (ws.getD 3 0#64).toNat = 0 ∧
    (ws.getD 4 0#64).toNat = 0) (hl : parsePairsAt ws (ws.getD 3 0#64).toNat 6 = some (lhs, pos1))
    (hr : parsePairsAt ws (ws.getD 4 0#64).toNat pos1 = some (rhs, pos2)) (hh : parsePolysAt ws
    (ws.getD 5 0#64).toNat pos2 = some (hyps, ws.length)) : parseProbWords ws = some ⟨w, mode, lhs,
    rhs, hyps⟩ := by
  unfold parseProbWords
  have h6' : ¬ ws.length < 6 := by omega
  have hmag' : (ws.getD 0 0#64 != bvPolyMagic) = false := by rw [hmag]; decide
  have hw' : (!(w == 8 || w == 16 || w == 32 || w == 64)) = false := by
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have hmGt : ¬ mode > 1 := by omega
  have hm1' : (mode == 1 && ((ws.getD 3 0#64).toNat != 0 ||
      (ws.getD 4 0#64).toNat != 0)) = false := by
    by_cases h : mode = 1
    · obtain ⟨h3, h4⟩ := hm1 h; rw [h, h3, h4]; decide
    · simp [h]
  simp only [h6', hmag', hwEq, hw', hmEq, hmGt, hm1', Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, hl, hr, hh, Option.bind_some, beq_self_eq_true]
private theorem bv_pack8_nv_w {lo hi : BitVec 64} (hlo : lo.toNat < 256) (hhi : hi.toNat < 256) :
    ((lo ||| (hi <<< (OfNat.ofNat 8 : Nat))) &&& 0xFF#64).toNat = lo.toNat ∧ (((lo ||| (hi <<<
    (OfNat.ofNat 8 : Nat))) >>> 8) &&& 0xFF#64).toNat = hi.toNat := by
  have hsh : (hi <<< (OfNat.ofNat 8 : Nat)).toNat = hi.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change hi.toNat * 256 % 2 ^ 64 = hi.toNat * 256; exact Nat.mod_eq_of_lt (by omega)
  have hor : (lo ||| (hi <<< (OfNat.ofNat 8 : Nat))).toNat = lo.toNat + hi.toNat * 256 := by
    rw [BitVec.toNat_or, hsh]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
    by_cases hi8 : i < 8
    · have h1 : (hi.toNat * 256).testBit i = false := by
        rw [Nat.mul_comm, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul]; simp; omega
      have h2 : (lo.toNat + hi.toNat * 256).testBit i = lo.toNat.testBit i := by
        rw [Nat.add_comm, Nat.mul_comm, show (256 : Nat) = 2 ^ 8 from rfl,
          Nat.testBit_two_pow_mul_add _ (show lo.toNat < 2 ^ 8 by omega)]; simp [hi8]
      rw [h1, h2, Bool.or_false]
    · have hge : 8 ≤ i := by omega
      have h1 : lo.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lo.toNat < 2 ^ 8 by omega)
          (Nat.pow_le_pow_right (by decide) hge))
      have h2 : (lo.toNat + hi.toNat * 256).testBit i = (hi.toNat * 256).testBit i := by
        rw [Nat.add_comm, Nat.mul_comm, show (256 : Nat) = 2 ^ 8 from rfl,
          Nat.testBit_two_pow_mul_add _ (show lo.toNat < 2 ^ 8 by omega),
          Nat.testBit_two_pow_mul]; simp [hi8, hge]
      rw [h1, h2, Bool.false_or]
  constructor
  · rw [BitVec.toNat_and, hor, show (0xFF#64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow,
      show (0xFF#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
private theorem bv_vmap_off4_bvp2 {vC : BitVec 64} (hv : vC.toNat < 16) : (((1 : Val i64) + vC) <<<
    (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + vC.toNat) := by
  have h1 : ((1 : Val i64) + vC).toNat = 1 + vC.toNat :=
    bv64_add_toNat (by rw [show (1 : Val i64).toNat = 1 from rfl]; omega)
  rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
  change (1 + vC.toNat) * 4 % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
private theorem bv32_zext64_eq_ofNat (u : BitVec 32) :
    BitVec.setWidth 64 u = BitVec.ofNat 64 u.toNat :=
  BitVec.eq_of_toNat_eq ((bv32_setWidth64_toNat u).trans
    (bv64_ofNat_toNat_of_lt (Nat.lt_trans u.isLt (by decide))).symm)
private theorem wp_bvp_loop4_mode0_final {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} (hPE :
    Γ.Has "bvpoly_poly_end" polyEndSpec) (hCB : Γ.Has "bvpoly_check_bytes" checkBytesSpec) (hJH :
    Γ.Has "cpc_bv_justify_hyp" cpcBvJustifyHypSpec) (hJG : Γ.Has "cpc_bv_justify_goal"
    cpcBvJustifyGoalSpec) {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr :
    BitVec 64} {bpPtrV pwordsV vmapPtrV nvAndWV bpLenV bcPtrV bcLenV nhypsV modeV hypsStartV :
    BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array
    SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {stepIdx pos
    vmapOffC : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {a0 a1 a2 a3 : UInt32}
    {bpWs : List (BitVec 64)} {bp : BvPolyProb} {RcertBp F : Mem 64 → Prop} (hstepPtr : stepPtr =
    certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos)) (hact : RawStepRuleActiveCtx
    wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p rom c allSorts allSyms allNodes
    stepIdx pos ws s premTerms) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64) (hauxEndBnd :
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length) (hbpLenLe : a0.toNat + a1.toNat
    ≤ c.header.auxBytes.toNat) (hbcLenLe : a2.toNat + a3.toNat ≤ c.header.auxBytes.toNat) (hdisjAb :
    a0.toNat + a1.toNat ≤ a2.toNat ∨ a2.toNat + a3.toNat ≤ a0.toNat) (hsubArgs : s.subBvpArgs? =
    some ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat⟩) (hbpPtr : bpPtrV = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + a0.toNat)) (hbcPtr : bcPtrV = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + a2.toNat)) (hbpLenV : bpLenV.toNat = a1.toNat) (hbcLenV : bcLenV.toNat
    = a3.toNat) (hbpWs30 : bpWs.length < 2 ^ 30) (hpwE : pwordsV.toNat = bpWs.length) (hbpBnd :
    (c.header.layout.auxOff + a0.toNat) + 8 * bpWs.length ≤ cert.length) (hbpBo : bytesOf (t := i64)
    bpWs = sliceBytes cert (c.header.layout.auxOff + a0.toNat) a1.toNat) (hbpBo' : bytesOf (t :=
    i64) bpWs = (cert.drop (c.header.layout.auxOff + a0.toNat)).take (8 * bpWs.length)) (hcertArr :
    bytes certPtr cert = (array (t := i64) bpPtrV bpWs ⋆ RcertBp)) (hparseBp : parseProbWords bpWs =
    some bp) (haccH : parsePolysAt bpWs nhypsV.toNat hypsStartV.toNat = some (bp.hyps, bpWs.length))
    (hbpW : bp.width = ((nvAndWV >>> 8) &&& 0xFF#64).toNat) (hbpM : bp.mode = modeV.toNat) (hmodeLe
    : modeV.toNat ≤ 1) (hwValid : ValidWidth ((nvAndWV >>> 8) &&& 0xFF#64).toNat) (hvmapPtr :
    vmapPtrV = certPtr + BitVec.ofNat 64 vmapOffC) (hvmapOk : RawBvpVmapOk ⟨p, c⟩ cert vmapOffC
    (nvAndWV &&& 0xFF#64).toNat ((nvAndWV >>> 8) &&& 0xFF#64).toNat) (hm : (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
    (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m) (hQ :
    ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) → (bytes in0Ptr in0 ⋆ bytes certPtr cert
    ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header) (workLen.toNat -
    (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m' → (r = 1#64 →
    RawSubBvpStepOk p c s premTerms) → Q (r, ()) m') : wp Γ Q X (.group (sig := [[i64, i64]]) (fun
    Js => Blocks.cons (fun p1 => .let_ (Op.mk (.cmp .ult i64 .bool (by decide) ) (Arg.var
    p1.snd.fst, Arg.var nhypsV, ())) fun p2 => .jnz (Arg.var p2.fst) (.let_ (Op.mk (.shl i64)
    (Arg.var p1.fst, Arg.imm 3, ())) fun p3 => .let_ (Op.mk (.add i64) (Arg.var bpPtrV, Arg.var
    p3.fst, ())) fun p4 => .call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    "cpc_bv_justify_hyp" (Arg.var workPtr, Arg.var stepPtr, Arg.var vmapPtrV, Arg.var nvAndWV,
    Arg.var p4.fst, ()) fun p5 => .let_ (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var p5.fst,
    Arg.imm 0, ())) fun p6 => .jnz (Arg.var p6.fst) (.ret (Arg.imm 0, ())) (.call (as := [i64, i64,
    i64]) (bs := [i64]) "bvpoly_poly_end" (Arg.var bpPtrV, Arg.var pwordsV, Arg.var p1.fst, ()) fun
    pe => .let_ (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var pe.fst, Arg.imm
    18446744073709551615, ())) fun p7 => .jnz (Arg.var p7.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk
    (.add i64) (Arg.var p1.snd.fst, Arg.imm 1, ())) fun p8 => .jump Js.fst (Arg.var pe.fst, Arg.var
    p8.fst, ())))) (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .let_ (Op.mk (.add i64)
    (Arg.var workPtr, Arg.imm 40, ())) fun q4 => .load i64 (Arg.var q4.fst) fun ld0 => .let_ (Op.mk
    (.add i64) (Arg.var workPtr, Arg.imm 72, ())) fun q5 => .load i64 (Arg.var q5.fst) fun ld1 =>
    .let_ (Op.mk (.sub i64) (Arg.var ld0, Arg.var ld1, ())) fun q6 => .let_ (Op.mk (.lshr i64)
    (Arg.var q6.fst, Arg.imm 3, ())) fun q7 => .let_ (Op.mk (.shl i64) (Arg.var q7.fst, Arg.imm 3,
    ())) fun q8 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun q9 => .let_ (Op.mk (.add i64)
    (Arg.var workPtr, Arg.imm 72, ())) fun q10 => .load i64 (Arg.var q10.fst) fun ld2 => .let_
    (Op.mk (.add i64) (Arg.var workPtr, Arg.var ld2, ())) fun q11 => .call (as := [i64, i64, i64,
    i64, i64, i64]) (bs := [i64]) "bvpoly_check_bytes" (Arg.var bpPtrV, Arg.var bpLenV, Arg.var
    bcPtrV, Arg.var bcLenV, Arg.var q11.fst, Arg.var q9.fst, ()) fun rT => .ret (Arg.var rT.fst,
    ())) Blocks.nil) fun Jsw => .let_ (Op.mk (.cmp .ugt i64 .bool (by decide) ) (Arg.var q8.fst,
    Arg.imm 1073741824, ())) fun cSw => .jnz (Arg.var cSw.fst) (.jump Jsw.fst (Arg.imm 1073741824,
    ())) (.jump Jsw.fst (Arg.var q8.fst, ()))) Blocks.nil) fun Jg => .let_ (Op.mk (.cmp .eq i64
    .bool (by decide) ) (Arg.var modeV, Arg.imm 0, ())) fun q3 => .jnz (Arg.var q3.fst) (.call (as
    := [i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_justify_goal" (Arg.var workPtr, Arg.var
    stepPtr, Arg.var vmapPtrV, Arg.var nvAndWV, Arg.var bpPtrV, ()) fun rG => .let_ (Op.mk (.cmp .eq
    i64 .bool (by decide) ) (Arg.var rG.fst, Arg.imm 0, ())) fun cG => .jnz (Arg.var cG.fst) (.ret
    (Arg.imm 0, ())) (.jump Jg.fst ())) (.jump Jg.fst ()))) Blocks.nil) (fun Js => .jump Js.fst
    (Arg.var hypsStartV, Arg.imm 0, ()))) m := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let scr := workPtr + BitVec.ofNat 64 wl.scratchOff
  let auxOff := c.header.layout.auxOff
  let nVars := (nvAndWV &&& 0xFF#64).toNat; let w := ((nvAndWV >>> 8) &&& 0xFF#64).toNat
  let vmapTids := auxVmapTids (cert.drop vmapOffC) 0 nVars
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hact' := hact; have hwFit := hact.2.1
  rcases bv_step_active_props hact with ⟨_, _, _, _, _, _, _, hscrLeWl, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hstWorkLen, _, hstScrOff, _⟩
  let Rws : Mem 64 → Prop := array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hmUnp : ∀ {mx}, InvMem mx → (bytes workPtr ws.state.toBytes ⋆ region scr remScr ⋆ Rws ⋆
      bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F) mx := by
    intro mx hmx; dsimp only [InvMem] at hmx; rw [cpcWorkAt_eq_bvp2] at hmx
    exact sep_cast hmx (by dsimp only [scr, Rws, wl, remScr]; ac_rfl)
  have hmSt : ∀ {mx}, InvMem mx → (bytes workPtr ws.state.toBytes ⋆ (region scr remScr ⋆ Rws ⋆
      bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mx :=
    fun hmx => sep_cast (hmUnp hmx) (by ac_rfl)
  have hmBpArr : ∀ {mx}, InvMem mx → (array (t := i64) bpPtrV bpWs ⋆
        (RcertBp ⋆ bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) mx := by
    intro mx hmx
    have h : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
      sep_cast hmx (by dsimp only [InvMem]; ac_rfl)
    rw [hcertArr] at h; exact sep_cast h (by ac_rfl)
  refine wp_loop_inv (ts := [i64, i64])
    (fun (pos3Bv, i3Bv, ()) ml => i3Bv.toNat ≤ nhypsV.toNat ∧ InvMem ml ∧
      ∃ doneH restH, bp.hyps = doneH ++ restH ∧
        parsePolysAt bpWs (nhypsV.toNat - i3Bv.toNat) pos3Bv.toNat = some (restH, bpWs.length) ∧
        ∀ poly ∈ doneH, DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomImpliesBvpHyp d w vmapTids false ft poly)
            (fun ct => DagAtomImpliesBvpHyp d w vmapTids true ct poly))
    (fun (_, i3Bv, ()) _ => nhypsV.toNat - i3Bv.toNat)
    (fun J4 hJ4 => by
      c0_hfast_nogrp_nobound
      exact hJ4 (hypsStartV, 0#64, ()) m ⟨Nat.zero_le _, hm, [], bp.hyps, rfl,
          by rw [show (0#64).toNat = 0 from rfl, Nat.sub_zero]; exact haccH,
          fun _ h => absurd h List.not_mem_nil⟩)
    (fun J4 (pos3Bv, i3Bv, ()) ml ⟨hi3Le, hmL4, doneH, restH, hhEq, hremH, hdoneOk⟩ ih4 => ?_)
  c0_hstraight; refine wp_jnz_split' (fun hi3LtB => ?_) (fun hi3GeB => ?_)
  · have hi3Lt : i3Bv.toNat < nhypsV.toNat := by
      dsimp [Arg.val] at hi3LtB; simpa [BitVec.ult] using hi3LtB
    rw [show nhypsV.toNat - i3Bv.toNat = (nhypsV.toNat - i3Bv.toNat - 1) + 1 by omega] at hremH
    obtain ⟨hPol, nextPos, restH', hhPol, hremH', hrestHEq⟩ := bv_parsePolysAt_succ_elim hremH
    obtain ⟨_, _, _, hnextLe, hhS⟩ := parsePolyAt_pos_elim hhPol
    obtain ⟨hsubL, hboSub⟩ := cert_bytesOf_subslice hbpBo' (lo := pos3Bv.toNat) (hi := nextPos)
      (by omega) hnextLe
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJH
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
      vmapOffC, (auxOff + a0.toNat) + 8 * pos3Bv.toNat,
      (bpWs.drop pos3Bv.toNat).take (nextPos - pos3Bv.toNat), hPol, F,
      hstepPtr, hact', hwValid, hvmapPtr, hvmapOk,
      by rw [hbpPtr, bv_shl3_eq_ofNat (by omega), BitVec.add_assoc, ← BitVec.ofNat_add],
      by rw [hsubL]; omega, hboSub, hhS, hmL4, ?_⟩
    intro rcH mH h01H hmH hokH; dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mH hmH)
      (fun hrcHNeB => ?_)
    have hrcH1 : rcH = 1#64 :=
      h01H.resolve_left (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hrcHNeB; exact hrcHNeB))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPE
    refine ⟨bpWs, _, hmBpArr hmH, hpwE, hbpWs30, fun nextBv hnextOk => ?_⟩
    dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mH hmH)
      (fun hnextNeB => ?_)
    obtain ⟨_, _, _, _, hhPol'⟩ :=
      hnextOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hnextNeB; exact hnextNeB))
    have hnextEq : nextBv.toNat = nextPos :=
      (Prod.mk.inj (Option.some.inj (hhPol.symm.trans hhPol'))).2.symm
    c0_hfast_nogrp_nobound
    have hi3_1 : (i3Bv + 1#64).toNat = i3Bv.toNat + 1 :=
      bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)
    refine ih4 (nextBv, i3Bv + 1#64, ()) mH (by dsimp only; rw [hi3_1]; omega)
      ⟨by rw [hi3_1]; omega, hmH, doneH ++ [hPol], restH',
        by rw [hhEq, hrestHEq, List.append_assoc]; rfl,
        by rw [hi3_1, hnextEq, show nhypsV.toNat - (i3Bv.toNat + 1) =
          nhypsV.toNat - i3Bv.toNat - 1 by omega]; exact hremH',
        fun poly hmem => ?_⟩
    rw [List.mem_append, List.mem_singleton] at hmem; rcases hmem with hp | rfl
    · exact hdoneOk poly hp
    · exact hokH hrcH1
  · have hi3Eq : nhypsV.toNat = i3Bv.toNat := by
      have h : ¬ i3Bv.toNat < nhypsV.toNat := by
        dsimp [Arg.val] at hi3GeB; simpa [BitVec.ult] using hi3GeB
      omega
    rw [hi3Eq, Nat.sub_self] at hremH; obtain ⟨rfl, _⟩ := bv_parsePolysAt_zero_elim hremH
    rw [List.append_nil] at hhEq; subst hhEq; c0_hstraight
    refine wp_join_state (fun _ : Unit => ()) (fun _ mG => InvMem mG ∧ (bp.mode = 1 ∨ (bp.mode = 0 ∧
            DagClauseJustifies d premTerms s.header.concl
              (fun ft => DagAtomMatchesBvpGoal d bp.width vmapTids true ft bp)
              (fun ct => DagAtomMatchesBvpGoal d bp.width vmapTids false ct bp))))
      (fun _ _ mG ⟨hmG, hgoalOk⟩ => ?_)
      (fun Jg hJg => ?_)
    · (try dsimp only [Blocks.get]); (try c0_hstraight)
      refine wp_load_state_u64 40 (hmSt hmG) (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_work_len ?_; rw [hstWorkLen]; (try c0_hstraight)
      refine wp_load_state_u64 72 (hmSt hmG) (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_scratch_off ?_; rw [hstScrOff]; c0_hstraight
      have hrawSw : (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (OfNat.ofNat 3 : Nat)) <<<
          (OfNat.ofNat 3 : Nat)).toNat = (remScr / 8) * 8 := bv_rawSw_toNat hscrLeWl
      refine wp_join_state (fun sw : BitVec 64 => (sw, ()))
        (fun sw m' => m' = mG ∧ sw.toNat ≤ remScr ∧ sw.toNat ≤ 0x40000000)
        (fun _ swBv m' ⟨hm', hswLeRem, hsw32⟩ => ?_)
        (fun Jsw hJsw => by
          refine wp_jnz_split'
            (fun hgtB => by
              c0_hfast_nogrp_nobound
              have h : (0x40000000#64 : BitVec 64).ult
                  (((workLen - BitVec.ofNat 64 wl.scratchOff) >>>
                    (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = true := by
                dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hgtB; exact hgtB
              rw [BitVec.ult, decide_eq_true_eq, hrawSw] at h
              exact hJsw 0x40000000#64 mG ⟨rfl, by dsimp [remScr] at h ⊢; omega, Nat.le_refl _⟩)
            (fun hleB => by
              c0_hfast_nogrp_nobound
              have h : (0x40000000#64 : BitVec 64).ult
                  (((workLen - BitVec.ofNat 64 wl.scratchOff) >>>
                    (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = false := by
                dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hleB; exact hleB
              rw [BitVec.ult, decide_eq_false_iff_not, hrawSw] at h
              exact hJsw _ mG ⟨rfl, by rw [hrawSw]; omega,
                by rw [hrawSw]; exact Nat.le_of_not_lt h⟩))
      subst m'; (try dsimp only [Blocks.get]); (try c0_hstraight)
      refine wp_load_state_u64 72 (hmSt hmG) (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_scratch_off ?_; rw [hstScrOff]
      let bpBytes := sliceBytes cert (auxOff + a0.toNat) a1.toNat
      let bcBytes := sliceBytes cert (auxOff + a2.toNat) a3.toNat
      have hbpBLen : bpBytes.length = a1.toNat := by
        dsimp only [bpBytes, sliceBytes]; rw [List.length_take, List.length_drop]; omega
      have hbcBLen : bcBytes.length = a3.toNat := by
        dsimp only [bcBytes, sliceBytes]; rw [List.length_take, List.length_drop]; omega
      have ha1Lt32 := a1.toNat_lt; have ha3Lt32 := a3.toNat_lt
      obtain ⟨Fbc, hsplitBc⟩ := bytes_split_two_disjoint_bvp2 certPtr cert
        (auxOff + a0.toNat) a1.toNat (auxOff + a2.toNat) a3.toNat
        (by omega) (by omega)
        (by rcases hdisjAb with h | h <;> first | (left; omega) | (right; omega)) (by omega)
      rw [← hbpPtr, ← hbcPtr] at hsplitBc
      have hspSw := region_split_eq (a := scr) (n1 := swBv.toNat) (n2 := remScr - swBv.toNat)
        (n := remScr) (by omega) (by omega)
      have hmRegSw : (region scr swBv.toNat ⋆ (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ Fbc ⋆
            region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆
            bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F)) mG := by
        have h1 := hmUnp hmG; rw [hspSw, hsplitBc] at h1
        dsimp only [bpBytes, bcBytes]; framecalc using h1
      obtain ⟨wb, hwbL, hmWb0⟩ := region_to_byteArr_frame (by omega) hmRegSw
      have hmWb := byteArr_to_bytes_frame (by omega) hmWb0
      have hmCB : (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ bytes scr wb ⋆
          (Fbc ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆
            bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F)) mG := by
        framecalc using hmWb
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCB
      refine ⟨bpBytes, bcBytes, wb, _, hmCB,
        by rw [hbpLenV, hbpBLen], by rw [hbcLenV, hbcBLen], hwbL.symm,
        by omega, by omega, by omega, ?_⟩
      intro rc wb' mF hwb'L h01F hmF hcbOk; dsimp only; c0_hfast_nogrp_nobound
      have hmFinal : InvMem mF := by
        let pTail := scr + BitVec.ofNat 64 swBv.toNat
        have hmF' : (bytes scr wb' ⋆ (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ Fbc ⋆
            region pTail (remScr - swBv.toNat) ⋆
            bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F)) mF := by
          dsimp only [pTail, scr] at hmF ⊢; framecalc using hmF
        have hreg := byteArr_to_region_frame (by omega) (bytes_to_byteArr_frame (by omega) hmF')
        rw [hwb'L, hwbL] at hreg
        have h1 : (bytes workPtr ws.state.toBytes ⋆
            ((region scr swBv.toNat ⋆ region pTail (remScr - swBv.toNat)) ⋆
             (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ Fbc) ⋆ Rws ⋆
             bytes in0Ptr in0 ⋆ F)) mF := sep_cast hreg (by ac_rfl)
        dsimp only [pTail] at h1; rw [← hspSw, ← hsplitBc] at h1
        dsimp only [InvMem, wl, remScr]; rw [cpcWorkAt_eq_bvp2]
        exact sep_cast h1 (by dsimp only [scr, Rws, wl, remScr]; ac_rfl)
      refine hQ rc mF h01F hmFinal fun hrc1 => ?_
      obtain ⟨ps, p', hpsBo, hpsParse, hpValid⟩ := hcbOk hrc1
      obtain rfl : ps = bpWs := bytesOf64_inj (hpsBo.trans hbpBo.symm)
      have hpEq : p' = bp := Option.some.inj (hpsParse.symm.trans hparseBp); subst p'
      rcases hvmapOk with ⟨hnv16, _, hvmapTidsOk⟩; rw [← hbpW] at hvmapTidsOk
      have hdoneOk' : ∀ poly ∈ bp.hyps, DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomImpliesBvpHyp d bp.width vmapTids false ft poly)
            (fun ct => DagAtomImpliesBvpHyp d bp.width vmapTids true ct poly) := by
        rw [hbpW]; exact hdoneOk
      exact ⟨⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat⟩, bp, vmapTids, hsubArgs, hpValid,
        by dsimp only [vmapTids, auxVmapTids, nVars];
           rw [List.length_map, List.length_range]; exact hnv16,
        hvmapTidsOk, hdoneOk', hgoalOk⟩
    · refine wp_jnz_split' (fun hm0B => ?_)
        (fun hmNe0B => by
          c0_hfast_nogrp_nobound
          have hne0 : modeV.toNat ≠ 0 := fun hz =>
            of_decide_eq_false (by dsimp [Arg.val] at hmNe0B; exact hmNe0B)
              (BitVec.eq_of_toNat_eq hz)
          exact hJg () ml ⟨hmL4, Or.inl (by omega)⟩)
      have hm0 : bp.mode = 0 := by
        have h : modeV = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hm0B; exact hm0B)
        rw [hbpM, h]; rfl
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJG
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
        vmapOffC, auxOff + a0.toNat, bpWs, bp, F,
        hstepPtr, hact', hwValid, hbpW, hvmapPtr, hvmapOk, hbpPtr, hbpBnd,
        Nat.lt_trans hbpWs30 (by decide), hbpBo', hparseBp,
        hmL4, ?_⟩
      intro rcG mG h01G hmG hokG; dsimp only; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mG hmG)
        (fun hrcGNeB => ?_)
      have hrcG1 : rcG = 1#64 :=
        h01G.resolve_left (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hrcGNeB; exact hrcGNeB))
      c0_hfast_nogrp_nobound; refine hJg () mG ⟨hmG, Or.inr ⟨hm0, ?_⟩⟩; rw [hbpW]; exact hokG hrcG1
private theorem bv_sub_bvp_arg_bounds {a0 a1 a2 a3 auxB : UInt32} (hbpOffB : (BitVec.setWidth 64
    auxB.toBitVec).ult (BitVec.setWidth 64 a0.toBitVec) = false) (hbpLenB : ((BitVec.setWidth 64
    auxB.toBitVec - BitVec.setWidth 64 a0.toBitVec).ult (BitVec.setWidth 64 a1.toBitVec)) = false)
    (hbcOffB : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a2.toBitVec) = false)
    (hbcLenB : ((BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a2.toBitVec).ult
    (BitVec.setWidth 64 a3.toBitVec)) = false) (hbpModB : ((BitVec.setWidth 64 a1.toBitVec &&& 7#64)
    != 0#64) = false) (hbpGe48B : (BitVec.setWidth 64 a1.toBitVec).ult 48#64 = false) : a0.toNat ≤
    auxB.toNat ∧ a2.toNat ≤ auxB.toNat ∧ a0.toNat + a1.toNat ≤ auxB.toNat ∧ a2.toNat + a3.toNat ≤
    auxB.toNat ∧ a1.toNat % 8 = 0 ∧ 48 ≤ a1.toNat := by
  have u32Le : ∀ {x y : UInt32},
      (BitVec.setWidth 64 y.toBitVec).ult (BitVec.setWidth 64 x.toBitVec) = false →
      x.toNat ≤ y.toNat := fun h => by
    rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h
    exact Nat.le_of_not_lt h
  have h0 := u32Le hbpOffB; have h2 := u32Le hbcOffB
  have hSub : ∀ {x l : UInt32}, x.toNat ≤ auxB.toNat →
      ((BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 x.toBitVec).ult
        (BitVec.setWidth 64 l.toBitVec)) = false → x.toNat + l.toNat ≤ auxB.toNat := by
    intro x l hle h
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact hle)),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h
    change ¬ auxB.toNat - x.toNat < l.toNat at h; omega
  have hmod : a1.toNat % 8 = 0 := by
    have hm := bv64_mod8_zero_of_and7 (bne_eq_false_iff_eq.mp hbpModB)
    rwa [bv32_setWidth64_toNat] at hm
  have h48 : 48 ≤ a1.toNat := by
    have h : ¬ a1.toNat < 48 := by simpa [BitVec.ult, bv32_setWidth64_toNat] using hbpGe48B
    omega
  exact ⟨h0, h2, hSub h0 hbpLenB, hSub h2 hbcLenB, hmod, h48⟩
private theorem bv_sub_bvp_vmap_hdr_bounds {auxB : UInt32} {vmapOffBv : BitVec 64} {auxOff certLen :
    Nat} (hauxEnd : auxOff + auxB.toNat ≤ certLen) (hvoLeB : (BitVec.setWidth 64 auxB.toBitVec).ult
    vmapOffBv = false) (h4LeB : ((BitVec.setWidth 64 auxB.toBitVec - vmapOffBv).ult 4#64) = false) :
    vmapOffBv.toNat ≤ auxB.toNat ∧ (auxOff + vmapOffBv.toNat) + 0 + 4 ≤ certLen := by
  have hvoLe : vmapOffBv.toNat ≤ auxB.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat] at hvoLeB
    exact Nat.le_of_not_lt hvoLeB
  have h4 := h4LeB
  rw [BitVec.ult, decide_eq_false_iff_not,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv32_setWidth64_toNat]; exact hvoLe)),
    bv32_setWidth64_toNat, show (4#64).toNat = 4 from rfl] at h4
  change ¬ auxB.toNat - vmapOffBv.toNat < 4 at h4; exact ⟨hvoLe, by omega⟩
private theorem bv_sub_bvp_vmap_rem_bounds {auxB : UInt32} {vmapOffBv nVarsBv : BitVec 64} {auxOff
    certLen : Nat} (hauxEnd : auxOff + auxB.toNat ≤ certLen) (hvoLe : vmapOffBv.toNat ≤ auxB.toNat)
    (hnv16B : (16#64 : BitVec 64).ult nVarsBv = false) (hvmRemB : ((BitVec.setWidth 64 auxB.toBitVec
    - vmapOffBv).ult (((1 : Val i64) + nVarsBv) <<< (OfNat.ofNat 2 : Nat))) = false) : nVarsBv.toNat
    ≤ 16 ∧ (auxOff + vmapOffBv.toNat) + 4 * (1 + nVarsBv.toNat) ≤ certLen := by
  have hnv16 : nVarsBv.toNat ≤ 16 := by
    have h := hnv16B
    rw [BitVec.ult, decide_eq_false_iff_not, show (16#64).toNat = 16 from rfl] at h; omega
  have hsh : (((1 : Val i64) + nVarsBv) <<< (OfNat.ofNat 2 : Nat)).toNat =
      4 * (1 + nVarsBv.toNat) := by
    have h1 : ((1 : Val i64) + nVarsBv).toNat = 1 + nVarsBv.toNat :=
      bv64_add_toNat (by rw [show (1 : Val i64).toNat = 1 from rfl]; omega)
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
    change (1 + nVarsBv.toNat) * 4 % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h := hvmRemB
  rw [BitVec.ult, decide_eq_false_iff_not, hsh,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv32_setWidth64_toNat]; exact hvoLe)),
    bv32_setWidth64_toNat] at h
  change ¬ auxB.toNat - vmapOffBv.toNat < 4 * (1 + nVarsBv.toNat) at h; exact ⟨hnv16, by omega⟩
public theorem cpc_check_sub_bvp_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hSpack :
    Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec) (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hCB : Γ.Has "bvpoly_check_bytes" checkBytesSpec) (hJH : Γ.Has "cpc_bv_justify_hyp"
    cpcBvJustifyHypSpec) (hJG : Γ.Has "cpc_bv_justify_goal" cpcBvJustifyGoalSpec) : ∀ xs m Q X,
    cpcCheckSubBvpSpec xs m Q X → Func.wp Γ cpc_check_sub_bvp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let scr := workPtr + BitVec.ofNat 64 wl.scratchOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hret0M := hret0 m hm
  have hact' := hact; let auxOff := c.header.layout.auxOff; let stepOff := c.header.layout.stepOff
  let ch := certHdrAt cert; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases bv_step_active_props hact with ⟨hdag, hcHdr, hcf, hcertFit, htotND32, _, _, _, _,
    hauxEndBnd, _, hargSz, hstep4, hstepBnd, hposWords, hflZeroIff, _, hnpEq, hnaEq, _, hargsAt,
    hnodeBoundEq, hchAuxB, hstIn0, hstCert, _, _, _, hstTotN⟩
  have hinv := rawDagCtx_inv hact.1
  have haNodesSz : allNodes.size = d.nNodes := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodePack := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let Rws : Mem 64 → Prop := array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hmUnp : ∀ {mx}, InvMem mx → (bytes workPtr ws.state.toBytes ⋆ region scr remScr ⋆ Rws ⋆
      bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F) mx := by
    intro mx hmx; dsimp only [InvMem] at hmx; rw [cpcWorkAt_eq_bvp2] at hmx
    exact sep_cast hmx (by dsimp only [scr, Rws, wl, remScr]; ac_rfl)
  have hmSt : ∀ {mx}, InvMem mx → (bytes workPtr ws.state.toBytes ⋆ (region scr remScr ⋆ Rws ⋆
      bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mx :=
    fun hmx => sep_cast (hmUnp hmx) (by ac_rfl)
  have hmCert : ∀ {mx}, InvMem mx →
      (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => sep_cast hmx (by dsimp only [InvMem]; ac_rfl)
  have hmBufs : ∀ {mx}, InvMem mx →
      (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => sep_cast hmx (by unfold cpcBufs; simp only [↓reduceIte]; dsimp only [InvMem]; ac_rfl)
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) (hmCert hm)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) (hmCert hm)
  unfold Func.wp cpc_check_sub_bvp_body; (try c0_hstraight)
  refine wp_load_state_0 (hmSt hm) rfl ?_; (try c0_hstraight); rw [hstIn0]
  refine wp_load_state_u64 16 (hmSt hm) (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_cert_ptr ?_; (try c0_hstraight); rw [hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert hm, ?_⟩; dsimp only; rw [← hcHdr]; (try c0_hstraight)
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl)
    (CpcCertHdr.toBytes_length ch) (by decide) (CpcCertHdr.slice_aux_bytes ch) ?_
  rw [hchAuxB]; (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  (try c0_hstraight); refine wp_load_bytes_off 12 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hflEqB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hnaEqB => ?_)
  have hsFlags0 : s.header.flags = stepFlagNone :=
    hflZeroIff.mp (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hflEqB; exact hflEqB))
  have hna4 : sh.n_arg = 4#32 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hnaEqB; exact hnaEqB)
  have hsNa4 : s.args.size = 4 := by rw [hargSz, hnaEq, hna4]; rfl
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 2; omega
  have haidxVal : ∀ k < 4, ((4#64 + BitVec.setWidth 64 sh.n_prem) + BitVec.ofNat 64 k).toNat =
      4 + s.header.nPrem.toNat + k := by
    intro k hk; have hnpLt := sh.n_prem.isLt
    have h1 : (4#64 + BitVec.setWidth 64 sh.n_prem).toNat = 4 + s.header.nPrem.toNat := by
      rw [bv64_add_toNat (by rw [show (4#64).toNat = 4 from rfl, bv32_setWidth64_toNat]; omega),
        show (4#64).toNat = 4 from rfl, bv32_setWidth64_toNat, hnpEq]; rfl
    rw [bv64_add_toNat (by rw [h1, bv64_ofNat_toNat_of_lt (by omega)]; omega),
      h1, bv64_ofNat_toNat_of_lt (by omega)]
  have readArg : ∀ (k : Nat) (_hk : k < 4) {aIdx : Arg Val i64}
      {cont : Tup Val [i32] → Expr Val Cont [i64]},
      aIdx.val.toNat = 4 + s.header.nPrem.toNat + k →
      wp Γ Q X (cont ((s.args[k]'(by omega)).toBitVec, ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepPtr, aIdx, ()) cont) m := by
    intro k hk aIdx cont haIdx hcont; apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit, ?_, hmCert hm, ?_⟩
    · have : s.header.nArg.toNat = 4 := by rw [hnaEq, hna4]; rfl
      rw [haIdx]; omega
    dsimp only
    have heq : BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + aIdx.val.toNat)) =
        (s.args[k]'(by omega)).toBitVec := by
      rw [hargsAt k (by omega), haIdx, show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + k) =
          stepOff / 4 + pos + 4 + s.header.nPrem.toNat + k by omega]; rfl
    rwa [heq]
  (try c0_hstraight)
  refine readArg 0 (by decide) (by simpa using haidxVal 0 (by decide)) ?_; (try c0_hstraight)
  refine readArg 1 (by decide) (haidxVal 1 (by decide)) ?_; (try c0_hstraight)
  refine readArg 2 (by decide) (haidxVal 2 (by decide)) ?_; (try c0_hstraight)
  refine readArg 3 (by decide) (haidxVal 3 (by decide)) ?_; c0_hstraight
  let a0 := s.args[0]'(by omega); let a1 := s.args[1]'(by omega)
  let a2 := s.args[2]'(by omega); let a3 := s.args[3]'(by omega)
  let args : SubBvpArgs := ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat⟩
  have hsubArgs : s.subBvpArgs? = some args := by
    unfold StepRec.subBvpArgs?; simp [hsNa4, hsFlags0, stepFlagNone, args, a0, a1, a2, a3]
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hbpOffB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hbpLenB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hbcOffB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hbcLenB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hbpModB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hbpGe48B => ?_)
  obtain ⟨hbpOffLe, hbcOffLe, hbpLenLe, hbcLenLe, hbpMod8, hbpGe48⟩ :=
    bv_sub_bvp_arg_bounds (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbpOffB; exact hbpOffB)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbpLenB; exact hbpLenB)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbcOffB; exact hbcOffB)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbcLenB; exact hbcLenB)
    (by dsimp [Arg.val] at hbpModB; exact hbpModB)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbpGe48B; exact hbpGe48B)
  have ha1Lt32 := a1.toNat_lt; have ha3Lt32 := a3.toNat_lt
  have hauxB32 := c.header.auxBytes.toNat_lt; c0_hstraight
  refine wp_join_state (fun _ : Unit => ())
    (fun _ m' => m' = m ∧ (a0.toNat + a1.toNat ≤ a2.toNat ∨ a2.toNat + a3.toNat ≤ a0.toNat))
    (fun _ _ m' ⟨hm', hdisjAb⟩ => ?_)
    (fun Jdisj hJdisj => by
      refine wp_jnz_split'
        (fun hd1B => by
          c0_hfast_nogrp_nobound; refine hJdisj () m ⟨rfl, Or.inl ?_⟩
          have h : ((BitVec.setWidth 64 a0.toBitVec + BitVec.setWidth 64 a1.toBitVec).ule
              (BitVec.setWidth 64 a2.toBitVec)) = true := by
            dsimp [Arg.val] at hd1B; exact hd1B
          rw [BitVec.ule, decide_eq_true_eq,
            bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
            bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h; exact h)
        (fun _ => by
          c0_hstraight; refine wp_jnz_split'
            (fun hd2B => by
              c0_hfast_nogrp_nobound; refine hJdisj () m ⟨rfl, Or.inr ?_⟩
              have h : ((BitVec.setWidth 64 a2.toBitVec + BitVec.setWidth 64 a3.toBitVec).ule
                  (BitVec.setWidth 64 a0.toBitVec)) = true := by
                dsimp [Arg.val] at hd2B; exact hd2B
              rw [BitVec.ule, decide_eq_true_eq,
                bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
                bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h; exact h)
            (fun _ => by c0_hfast_nogrp_nobound; exact hret0M)))
  subst m'; (try dsimp only [Blocks.get])
  let bpPtr := certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 a0.toBitVec
  let bcPtr := certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 a2.toBitVec
  have hbpPtr : bpPtr = certPtr + BitVec.ofNat 64 (auxOff + a0.toNat) := by
    dsimp only [bpPtr]; rw [bv32_zext64_eq_ofNat, ptr_add_ofNat_assoc]; rfl
  have hbcPtr : bcPtr = certPtr + BitVec.ofNat 64 (auxOff + a2.toNat) := by
    dsimp only [bcPtr]; rw [bv32_zext64_eq_ofNat, ptr_add_ofNat_assoc]; rfl
  let bpBytes := sliceBytes cert (auxOff + a0.toNat) a1.toNat
  let bcBytes := sliceBytes cert (auxOff + a2.toNat) a3.toNat
  have hauxEndBnd' : auxOff + c.header.auxBytes.toNat ≤ cert.length := hauxEndBnd
  have hbpBLen : bpBytes.length = a1.toNat := by
    dsimp only [bpBytes, sliceBytes]; rw [List.length_take, List.length_drop]; omega
  have hbcBLen : bcBytes.length = a3.toNat := by
    dsimp only [bcBytes, sliceBytes]; rw [List.length_take, List.length_drop]; omega
  obtain ⟨bpWs, hbpWsL, hbpBo⟩ := bv_exists_words64 (a1.toNat / 8) bpBytes (by omega)
  have hbpWs6 : 6 ≤ bpWs.length := by omega
  have hbpWs30 : bpWs.length < 2 ^ 30 := by omega
  have hbpBnd : (auxOff + a0.toNat) + 8 * bpWs.length ≤ cert.length := by omega
  have hbpBo' : bytesOf (t := i64) bpWs = (cert.drop (auxOff + a0.toNat)).take (8 * bpWs.length) :=
    by rw [hbpBo, show 8 * bpWs.length = a1.toNat by omega]; rfl
  obtain ⟨RcertBp, hcertArr⟩ := cert_split_bp_array hcertFit hbpPtr hbpBnd hbpBo'
  have rdBp64 : ∀ (k : Nat) (_hk : k < 6) {aOff : Arg Val i64}
      {cont : Tup Val [i64] → Expr Val Cont [i64]},
      aOff.val.toNat = 8 * k →
      wp Γ Q X (cont (bpWs.getD k 0#64, ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
        (Arg.var bpPtr, aOff, ()) cont) m := by
    intro k hk aOff cont haOff hcont; apply wp_call_of_spec; dsimp only [vals]; apply hAux64
    refine ⟨certPtr, cert, auxOff + a0.toNat, _, hbpPtr, hcertFit,
      by rw [haOff]; omega, hmCert hm, ?_⟩
    dsimp only; rw [haOff, auxRd64_cert_of_bytesOf hbpBo' (by omega)]; exact hcont
  (try c0_hstraight); refine rdBp64 0 (by decide) rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hmagB => ?_)
  have hmagWs : bpWs.getD 0 0#64 = bvPolyMagic :=
    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hmagB; exact hmagB)
  (try c0_hstraight); refine rdBp64 1 (by decide) rfl ?_; (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMask
  intro maskBv hmaskOk; dsimp only; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hmaskNeB => ?_)
  let wBv := bpWs.getD 1 0#64
  have hwValid : ValidWidth wBv.toNat :=
    (hmaskOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hmaskNeB; exact hmaskNeB))).1
  (try c0_hstraight); refine rdBp64 2 (by decide) rfl ?_
  (try c0_hstraight); refine rdBp64 3 (by decide) rfl ?_
  (try c0_hstraight); refine rdBp64 4 (by decide) rfl ?_
  (try c0_hstraight); refine rdBp64 5 (by decide) rfl ?_; c0_hstraight
  let modeBv := bpWs.getD 2 0#64; let nlhsBv := bpWs.getD 3 0#64
  let nrhsBv := bpWs.getD 4 0#64; let nhypsBv := bpWs.getD 5 0#64
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hmodeLeB => ?_)
  have hmodeLe : modeBv.toNat ≤ 1 := by
    have h : ((1#64 : BitVec 64).ult modeBv) = false := by
      dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hmodeLeB; exact hmodeLeB
    rw [BitVec.ult, decide_eq_false_iff_not, show (1#64).toNat = 1 from rfl] at h; omega
  c0_hstraight; refine wp_join_state (fun _ : Unit => ())
    (fun _ m' => m' = m ∧ (modeBv.toNat = 1 → nlhsBv.toNat = 0 ∧ nrhsBv.toNat = 0))
    (fun _ _ m' ⟨hm', hmode1⟩ => ?_)
    (fun Jm1 hJm1 => by
      refine wp_jnz_split'
        (fun hm1B => by
          c0_hstraight; refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M)
            (fun hnl0B => by
              c0_hstraight; refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M)
                (fun hnr0B => by
                  c0_hfast_nogrp_nobound
                  have h1 : nlhsBv = 0#64 :=
                    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hnl0B; exact hnl0B)
                  have h2 : nrhsBv = 0#64 :=
                    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hnr0B; exact hnr0B)
                  exact hJm1 () m ⟨rfl, fun _ => ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩⟩)))
        (fun hmNe1B => by
          c0_hfast_nogrp_nobound
          have hne : modeBv ≠ 1#64 :=
            of_decide_eq_false (by dsimp [Arg.val] at hmNe1B; exact hmNe1B)
          exact hJm1 () m ⟨rfl, fun h => absurd (BitVec.eq_of_toNat_eq h) hne⟩))
  subst m'; (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hnlLeB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hnrLeB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hnhLeB => ?_)
  let pwordsBv := (BitVec.setWidth 64 a1.toBitVec) >>> (OfNat.ofNat 3 : Nat)
  have hpwE : pwordsBv.toNat = bpWs.length := by
    dsimp only [pwordsBv]; rw [BitVec.toNat_ushiftRight, bv32_setWidth64_toNat,
      Nat.shiftRight_eq_div_pow]
    change a1.toNat / 8 = bpWs.length; exact hbpWsL.symm
  have hnlLe : nlhsBv.toNat ≤ bpWs.length := by
    have h : pwordsBv.ult nlhsBv = false := by
      dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hnlLeB; exact hnlLeB
    rw [BitVec.ult, decide_eq_false_iff_not, hpwE] at h; omega
  have hnrLe : nrhsBv.toNat ≤ bpWs.length := by
    have h : pwordsBv.ult nrhsBv = false := by
      dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hnrLeB; exact hnrLeB
    rw [BitVec.ult, decide_eq_false_iff_not, hpwE] at h; omega
  have hlrSum : (nlhsBv + nrhsBv).toNat = nlhsBv.toNat + nrhsBv.toNat := bv64_add_toNat (by omega)
  have hmBpArr : ∀ {mx}, InvMem mx → (array (t := i64) bpPtr bpWs ⋆
        (RcertBp ⋆ bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) mx := by
    intro mx hmx; have h := hmCert hmx; rw [hcertArr] at h; exact sep_cast h (by ac_rfl)
  c0_hstraight; refine wp_loop_inv (ts := [i64, i64])
    (fun (posBv, iBv, ()) ml => ml = m ∧ iBv.toNat ≤ nlhsBv.toNat + nrhsBv.toNat ∧
      posBv.toNat ≤ bpWs.length ∧
      ∃ pairs, parsePairsAt bpWs iBv.toNat 6 = some (pairs, posBv.toNat))
    (fun (_, iBv, ()) _ => nlhsBv.toNat + nrhsBv.toNat - iBv.toNat)
    (fun Jl hJl => by
      c0_hfast_nogrp_nobound; exact hJl (6#64, 0#64, ()) m
        ⟨rfl, Nat.zero_le _, by rw [show (6#64).toNat = 6 from rfl]; exact hbpWs6, [], rfl⟩)
    (fun Jl (posBv, iBv, ()) ml ⟨hml, hiLe, hposLe, accPairs, haccP⟩ ihL => ?_)
  subst ml; c0_hstraight; refine wp_jnz_split' (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : iBv.toNat < nlhsBv.toNat + nrhsBv.toNat := by
      have h : iBv.ult (nlhsBv + nrhsBv) = true := by dsimp [Arg.val] at hiLtB; exact hiLtB
      rw [BitVec.ult, decide_eq_true_eq, hlrSum] at h; exact h
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPE
    refine ⟨bpWs, _, hmBpArr hm, hpwE, by omega, fun p1Bv hp1Ok => ?_⟩
    dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hp1NeB => ?_)
    obtain ⟨_, hp1Le, _, poly1, hpoly1⟩ :=
      hp1Ok (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hp1NeB; exact hp1NeB))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPE
    refine ⟨bpWs, _, hmBpArr hm, hpwE, by omega, fun p2Bv hp2Ok => ?_⟩
    dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hp2NeB => ?_)
    obtain ⟨_, hp2Le, _, poly2, hpoly2⟩ :=
      hp2Ok (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hp2NeB; exact hp2NeB))
    c0_hfast_nogrp_nobound
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 :=
      bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)
    exact ihL (p2Bv, iBv + 1#64, ()) m (by dsimp only; rw [hi1]; omega)
      ⟨rfl, by rw [hi1]; omega, hp2Le, accPairs ++ [(poly1, poly2)],
       by rw [hi1]; exact parsePairsAt_snoc haccP hpoly1 hpoly2⟩
  · have hiEq : iBv.toNat = nlhsBv.toNat + nrhsBv.toNat := by
      have h : iBv.ult (nlhsBv + nrhsBv) = false := by dsimp [Arg.val] at hiGeB; exact hiGeB
      rw [BitVec.ult, decide_eq_false_iff_not, hlrSum] at h; omega
    rw [hiEq] at haccP
    obtain ⟨pos1Nat, lhsProds, rhsProds, hlhsP, hrhsP, _⟩ :=
      bv_parsePairsAt_split nlhsBv.toNat nrhsBv.toNat 6 haccP
    let hypsStartBv := posBv; c0_hstraight; refine wp_loop_inv (ts := [i64, i64])
      (fun (pos2Bv, i2Bv, ()) ml => ml = m ∧ i2Bv.toNat ≤ nhypsBv.toNat ∧
        pos2Bv.toNat ≤ bpWs.length ∧
        ∃ hyps, parsePolysAt bpWs i2Bv.toNat hypsStartBv.toNat = some (hyps, pos2Bv.toNat))
      (fun (_, i2Bv, ()) _ => nhypsBv.toNat - i2Bv.toNat)
      (fun Jh hJh => by
        c0_hfast_nogrp_nobound
        exact hJh (hypsStartBv, 0#64, ()) m ⟨rfl, Nat.zero_le _, hposLe, [], rfl⟩)
      (fun Jh (pos2Bv, i2Bv, ()) ml ⟨hml2, hi2Le, hpos2Le, accHyps, haccH⟩ ihH => ?_)
    subst ml; c0_hstraight; refine wp_jnz_split' (fun hi2LtB => ?_) (fun hi2GeB => ?_)
    · have hi2Lt : i2Bv.toNat < nhypsBv.toNat := by
        dsimp [Arg.val] at hi2LtB; simpa [BitVec.ult, nhypsBv] using hi2LtB
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPE
      refine ⟨bpWs, _, hmBpArr hm, hpwE, by omega, fun pNBv hpNOk => ?_⟩
      dsimp only; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hpNNeB => ?_)
      obtain ⟨_, hpNLe, _, polyH, hpolyH⟩ :=
        hpNOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hpNNeB; exact hpNNeB))
      c0_hfast_nogrp_nobound
      have hi2_1 : (i2Bv + 1#64).toNat = i2Bv.toNat + 1 :=
        bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)
      exact ihH (pNBv, i2Bv + 1#64, ()) m (by dsimp only; rw [hi2_1]; omega)
        ⟨rfl, by rw [hi2_1]; omega, hpNLe, accHyps ++ [polyH],
         by rw [hi2_1]; exact parsePolysAt_snoc haccH hpolyH⟩
    · have hi2Eq : i2Bv.toNat = nhypsBv.toNat := by
        have h : ¬ i2Bv.toNat < nhypsBv.toNat := by
          dsimp [Arg.val] at hi2GeB; simpa [BitVec.ult, nhypsBv] using hi2GeB
        omega
      rw [hi2Eq] at haccH; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hposEndB => ?_)
      have hpos2End : pos2Bv.toNat = bpWs.length := by
        have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hposEndB; exact hposEndB)
        rw [h]; exact hpwE
      rw [hpos2End] at haccH
      let bp : BvPolyProb := ⟨wBv.toNat, modeBv.toNat, lhsProds, rhsProds, accHyps⟩
      have hparseBp : parseProbWords bpWs = some bp :=
        bv_parseProbWords_of_parts (by omega) hmagWs rfl hwValid rfl hmodeLe hmode1 hlhsP hrhsP
          haccH
      c0_hstraight; refine wp_join_state (fun e : BitVec 64 => (e, ())) (fun _ m' => m' = m)
        (fun _ endAbBv m' hm' => ?_)
        (fun Je hJe => by
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJe _ m rfl)
            (fun _ => by c0_hfast_nogrp_nobound; exact hJe _ m rfl))
      subst m'; (try dsimp only [Blocks.get]); c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hvoLeB => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun h4LeB => ?_)
      let vmapOffBv := (endAbBv + (7 : Val i64)) &&& (18446744073709551608 : Val i64)
      obtain ⟨hvoLe, hvo4Bnd⟩ := bv_sub_bvp_vmap_hdr_bounds hauxEndBnd
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hvoLeB; exact hvoLeB)
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at h4LeB; exact h4LeB)
      let vmapPtr := certPtr + BitVec.ofNat 64 auxOff + vmapOffBv
      let vmapOffC := auxOff + vmapOffBv.toNat
      have hvmapPtr : vmapPtr = certPtr + BitVec.ofNat 64 vmapOffC := by
        dsimp only [vmapPtr, vmapOffC]
        have hvEqB : vmapOffBv = BitVec.ofNat 64 vmapOffBv.toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        conv => lhs; rhs; rw [hvEqB]
        exact ptr_add_ofNat_assoc certPtr auxOff vmapOffBv.toNat
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
      refine ⟨certPtr, cert, vmapOffC, _, hvmapPtr, hcertFit, hvo4Bnd, hmCert hm, ?_⟩
      dsimp only; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hnv16B => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hvmRemB => ?_)
      let nVarsBv := auxRd32 cert (vmapOffC + (0 : Val i64).toNat)
      obtain ⟨hnv16, hvmRem⟩ := bv_sub_bvp_vmap_rem_bounds (auxOff := auxOff)
        (vmapOffBv := vmapOffBv) (nVarsBv := nVarsBv) hauxEndBnd hvoLe
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hnv16B; exact hnv16B)
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hvmRemB; exact hvmRemB)
      change vmapOffC + 4 * (1 + nVarsBv.toNat) ≤ cert.length at hvmRem
      c0_hstraight
      refine wp_loop_inv (ts := [i64]) (fun (vBv, ()) ml => ml = m ∧ vBv.toNat ≤ nVarsBv.toNat ∧
          ∀ k < vBv.toNat, let vt := (auxRd32 (cert.drop vmapOffC) (4 * (1 + k))).toNat
            vt < d.nNodes ∧ d.nodeSortExt vt = .bv wBv.toNat)
        (fun (vBv, ()) _ => nVarsBv.toNat - vBv.toNat)
        (fun Jv hJv => by
          c0_hfast_nogrp_nobound
          exact hJv (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
        (fun Jv (vBv, ()) ml ⟨hmlV, hvLe, hvOk⟩ ihV => ?_)
      subst ml; c0_hstraight; refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
      · have hvLt : vBv.toNat < nVarsBv.toNat := by
          dsimp [Arg.val] at hvLtB; simpa [BitVec.ult, nVarsBv] using hvLtB
        have hvo := bv_vmap_off4_bvp2 (vC := vBv) (by omega)
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
        refine ⟨certPtr, cert, vmapOffC, _, hvmapPtr, hcertFit, by rw [hvo]; omega, hmCert hm, ?_⟩
        dsimp only; (try c0_hstraight)
        refine wp_load_state_u32 108 (hmSt hm) (congrArg (_ + ·) rfl) (by decide)
          ws.state.slice_total_nodes ?_; rw [hstTotN]; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hvtLtB => ?_)
        let vtid :=
          auxRd32 cert (vmapOffC + (((1 : Val i64) + vBv) <<< (OfNat.ofNat 2 : Nat)).toNat)
        have hvtLt : vtid.toNat < d.nNodes := by
          have h : (BitVec.setWidth 64 (BitVec.ofNat 32 d.nNodes)).ule vtid = false := by
            dsimp [Arg.val] at hvtLtB; exact hvtLtB
          rw [BitVec.ule, decide_eq_false_iff_not, bv32_setWidth64_toNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotND32] at h; omega
        have hvtSw : (BitVec.setWidth 32 vtid).toNat = vtid.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
        refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq, hvtSw]; exact hvtLt,
          by rw [hvtSw]; exact (hnodePack vtid.toNat (by rw [haNodesSz]; exact hvtLt)).1,
          hmBufs hm, ?_⟩
        dsimp only; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hspB => ?_)
        have hvtSort : d.nodeSortExt vtid.toNat = .bv wBv.toNat := by
          have h : rawNodeSpack in0 cert (BitVec.setWidth 32 vtid).toNat = _ :=
            bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspB; exact hspB)
          rw [hvtSw] at h
          have hspRaw := h.trans (bv_spack_eq_want (w := wBv.toNat)
            (by dsimp only [wBv]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
          exact (((hnodePack vtid.toNat (by rw [haNodesSz]; exact hvtLt)).2.2.2.2.2.1 wBv.toNat
            (Nat.lt_of_le_of_lt (validWidth_le64 hwValid) (by decide))).mp hspRaw).2.2
        c0_hfast_nogrp_nobound
        have hv1 : (vBv + 1#64).toNat = vBv.toNat + 1 :=
          bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)
        refine ihV (vBv + 1#64, ()) m (by dsimp only; rw [hv1]; omega)
          ⟨rfl, by rw [hv1]; omega, fun k hk => ?_⟩
        rw [hv1] at hk; by_cases hlt : k < vBv.toNat
        · exact hvOk k hlt
        · obtain rfl : k = vBv.toNat := by omega
          dsimp only; rw [auxRd32_drop]; dsimp only [vtid] at hvtLt hvtSort
          rw [hvo] at hvtLt hvtSort; exact ⟨hvtLt, hvtSort⟩
      · have hvEq : vBv.toNat = nVarsBv.toNat := by
          have h : ¬ vBv.toNat < nVarsBv.toNat := by
            dsimp [Arg.val] at hvGeB; simpa [BitVec.ult, nVarsBv] using hvGeB
          omega
        let vmapTids := auxVmapTids (cert.drop vmapOffC) 0 nVarsBv.toNat
        have hvmapTidsOk : ∀ vt ∈ vmapTids, vt.toNat < d.nNodes ∧
            d.nodeSortExt vt.toNat = .bv wBv.toNat := by
          intro vt hvt; dsimp only [vmapTids, auxVmapTids] at hvt
          rw [List.mem_map] at hvt; rcases hvt with ⟨k, hk, rfl⟩; rw [List.mem_range] at hk
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _), Nat.add_zero]
          exact hvOk k (by omega)
        have hvmapOk : RawBvpVmapOk d cert vmapOffC nVarsBv.toNat wBv.toNat :=
          ⟨hnv16, hvmRem, hvmapTidsOk⟩
        have hpk8 := bv_pack8_nv_w (lo := nVarsBv) (hi := wBv) (by omega)
          (by have := validWidth_le64 hwValid; omega)
        let nvAndW := nVarsBv ||| (wBv <<< (OfNat.ofNat 8 : Nat)); c0_hstraight
        exact wp_bvp_loop4_mode0_final hPE hCB hJH hJG hstepPtr hact' hcertFit hauxEndBnd
          hbpLenLe hbcLenLe hdisjAb hsubArgs hbpPtr hbcPtr
          (bv32_setWidth64_toNat _) (bv32_setWidth64_toNat _)
          hbpWs30 hpwE hbpBnd hbpBo hbpBo' hcertArr hparseBp haccH
          hpk8.2.symm rfl hmodeLe
          (by rw [hpk8.2]; exact hwValid) hvmapPtr
          (by rw [hpk8.1, hpk8.2]; exact hvmapOk) hm hQ
#assert_std3 cpc_bv_lit_matches_hyp_wp
#assert_std3 cpc_bv_justify_hyp_wp
#assert_std3 cpc_bv_match_goal_lit_wp
#assert_std3 cpc_bv_justify_goal_wp
#assert_std3 cpc_check_sub_bvp_wp
end
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
