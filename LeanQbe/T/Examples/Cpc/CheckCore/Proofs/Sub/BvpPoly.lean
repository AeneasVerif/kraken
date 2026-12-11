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
# Shared BV Polynomial (`StepOp.subBvp` `0x0085`) Poly-Match & SOP WP Proofs (`BvpPoly`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
for shared BvPoly/DAG helpers and `cpc_bv_check_poly_match_wp`,
`cpc_bv_check_diff_eq_wp`, and `cpc_bv_check_sop_wp` (re-exported via `Sub.Bvp1`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.FC.RegionBytes
  LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2
  LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.GrindCheckers
  LeanQbe.T.Examples.GrindCheckers.BvPoly LeanQbe.T.Examples.Cpc.CheckCore.Src
  LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat LeanQbe.T.Examples.Cpc.CheckCore.Spec
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
  LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

local macro "rlen" : term => `(by rw [CpcNodeRec.toBytes_length]; decide)
local macro "c0s" : tactic => `(tactic| (try c0_hstraight))
local macro "c0f" : tactic => `(tactic| c0_hfast_nobound)
local macro "c0fg" : tactic => `(tactic| c0_hfast_nogrp_nobound)
local macro "c0call " h:ident : tactic =>
  `(tactic| ((try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $h))
local macro "wjz0 " e:term:max k:term:max : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) $k)
local macro "wjz0f " e:term:max k:term:max : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact $e) $k)
/-! ## 1. Shared BitVec, `bytesOf`, `CpcWork`, & Memory Helpers -/

public theorem bvp_wp_st64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
    BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {v a : Arg Val i64} {cont :
    Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m) (ha : a.val =
    base + BitVec.ofNat 64 (8 * i)) (hcont : ∀ m', (array (t := i64) base (xs.set i v.val) ⋆ R) m' →
    wp Γ Q X cont m') : wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont
public theorem bvp_arr64_eq :
    ∀ (a : BitVec 64) (xs : List (BitVec 64)), array64 a xs = array (t := i64) a xs
  | _, [] => rfl
  | a, _ :: xs => by simp only [array64, bvp_arr64_eq _ xs]; rfl
public theorem bvp_wp_load_array_u32_loc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem
    64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load
    i32 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi) ?_ hk
  rw [ha]; exact loadVal_array (t := i32) (by decide) hi hm
public theorem bvp_workAt_eq (wP : BitVec 64) (wl : WorkLayout) (rS : Nat) (ws : CpcWork) :
    CpcWork.At
    wP wl rS ws = (bytes wP ws.state.toBytes ⋆ array (t := i32) (wP + BitVec.ofNat 64 wl.factOff)
    ws.fact ⋆ array (t := i32) (wP + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆ array (t := i32) (wP +
    BitVec.ofNat 64 wl.markOff) ws.mark ⋆ region (wP + BitVec.ofNat 64 wl.scratchOff) rS) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact, CpcWork.scope,
    CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm
private theorem bvp_or_shl_nat {lo hi : BitVec 64} {k : Nat} (hk : k < 64)
    (hlo : lo.toNat < 2 ^ k) (hhi : hi.toNat < 2 ^ (64 - k)) :
    (lo ||| (hi <<< k)).toNat = lo.toNat + 2 ^ k * hi.toNat := by
  have hpow : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hsh : (hi <<< k).toNat = hi.toNat * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))) hpow)
  rw [BitVec.toNat_or, hsh]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  by_cases hiK : i < k
  · have h1 : (hi.toNat * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp; omega
    have h2 : (lo.toNat + 2 ^ k * hi.toNat).testBit i = lo.toNat.testBit i := by
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlo]; simp [hiK]
    rw [h1, h2, Bool.or_false]
  · have hge : k ≤ i := by omega
    have h1 : lo.toNat.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge))
    have h2 : (lo.toNat + 2 ^ k * hi.toNat).testBit i = (hi.toNat * 2 ^ k).testBit i := by
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlo, Nat.mul_comm hi.toNat,
        Nat.testBit_two_pow_mul]; simp [hiK, hge]
    rw [h1, h2, Bool.false_or]
private theorem bvp_or_shl32 {lo hi : BitVec 64} (hlo : lo.toNat < 2 ^ 32) (hhi : hi.toNat < 2 ^ 32)
    : (lo ||| (hi <<< 32)).toNat = lo.toNat + 2 ^ 32 * hi.toNat :=
  bvp_or_shl_nat (by decide) hlo hhi
public theorem bvp_pack8_nv_w {lo hi : BitVec 64} (hlo : lo.toNat < 256) (hhi : hi.toNat < 256) :
    ((lo ||| (hi <<< (OfNat.ofNat 8 : Nat))) &&& 0xFF#64).toNat = lo.toNat ∧ (((lo ||| (hi <<<
    (OfNat.ofNat 8 : Nat))) >>> 8) &&& 0xFF#64).toNat = hi.toNat := by
  have hor := bvp_or_shl_nat (lo := lo) (hi := hi) (k := 8) (by decide) (by omega) (by omega)
  change (lo ||| (hi <<< (OfNat.ofNat 8 : Nat))).toNat = lo.toNat + 256 * hi.toNat at hor
  constructor
  · rw [BitVec.toNat_and, hor, show (0xFF#64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow,
      show (0xFF#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
private theorem bvp_rd64_tb8 (w : BitVec 64) : auxRd64 (Int.toBytes 8 w.toInt) 0 = w := by
  have hlen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
  rcases hbs : Int.toBytes 8 w.toInt with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ |
    ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (rw [hbs] at hlen; simp at hlen)
  have hof := _root_.ofBytes_toBytes 8 w.toInt; rw [hbs] at hof
  have htake : (w.toInt).take 64 = (w.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]; have := w.isLt; cases w.msb
    · simp; exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [↓reduceIte]
      rw [show ((2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl]; omega
  rw [show 8 * 8 = 64 from rfl, htake] at hof
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  have hnat : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 2 ^ 32 *
    (b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat) = w.toNat := by
    simp only [Int.ofBytes, List.foldr] at hof; omega
  apply BitVec.eq_of_toNat_eq; unfold auxRd64
  rw [bvp_or_shl32 (auxRd32_lt _ _) (auxRd32_lt _ _)]; unfold auxRd32
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  rw [bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; exact hnat
private theorem bvp_rd64_bo_getD :
    ∀ (ws : List (BitVec 64)) (k : Nat), k < ws.length → auxRd64 (bytesOf (t := i64) ws) (8 * k) =
      ws.getD k 0#64
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) 0 = w
    have htk : (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).take 8 = Int.toBytes 8 w.toInt :=
      List.take_left' (Int.toBytes_length 8 w.toInt)
    rw [← auxRd64_take (n := 8) (by omega), htk, bvp_rd64_tb8]
  | w :: rest, k + 1, hk => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) (8 * (k + 1)) = rest.getD k
      0#64
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← auxRd64_drop,
      List.drop_left' (Int.toBytes_length 8 w.toInt)]
    exact bvp_rd64_bo_getD rest k (Nat.lt_of_succ_lt_succ hk)
public theorem bvp_rd64_cert_bo {cert : List UInt8} {off k : Nat} {ws : List (BitVec 64)} (hbo :
    bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length)) (hk : k < ws.length) : auxRd64
    cert (off + 8 * k) = ws.getD k 0#64 := by
  rw [← auxRd64_drop, ← auxRd64_take (n := 8 * ws.length) (by omega), ← hbo]
  exact bvp_rd64_bo_getD ws k hk
private theorem bvp_bo64_len :
    ∀ (ws : List (BitVec 64)), (bytesOf (t := i64) ws).length = 8 * ws.length
  | [] => rfl
  | w :: rest => by
    change (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).length = 8 * (rest.length + 1)
    rw [List.length_append, Int.toBytes_length, bvp_bo64_len rest]; omega
private theorem bvp_bo64_app :
    ∀ (xs ys : List (BitVec 64)), bytesOf (t := i64) (xs ++ ys) = bytesOf (t := i64) xs ++ bytesOf
      (t := i64) ys
  | [], _ => rfl
  | w :: rest, ys => by
    change Int.toBytes 8 w.toInt ++ bytesOf (t := i64) (rest ++ ys) = (Int.toBytes 8 w.toInt ++
      bytesOf (t := i64) rest) ++ bytesOf (t := i64) ys
    rw [bvp_bo64_app rest ys, List.append_assoc]
private theorem bvp_bo64_dt (ws : List (BitVec 64)) (lo cnt : Nat) (hle : lo + cnt ≤ ws.length) :
    bytesOf (t := i64) ((ws.drop lo).take cnt) = ((bytesOf (t := i64) ws).drop (8 * lo)).take (8 *
    cnt) := by
  have hsp : ws = ws.take lo ++ ((ws.drop lo).take cnt ++ ws.drop (lo + cnt)) := by
    have h1 : ws = ws.take lo ++ ws.drop lo := (List.take_append_drop lo ws).symm
    have h2 : ws.drop lo = (ws.drop lo).take cnt ++ (ws.drop lo).drop cnt := (List.take_append_drop
      cnt (ws.drop lo)).symm
    rw [List.drop_drop] at h2; rw [← h2]; exact h1
  conv => rhs; rw [hsp]
  rw [bvp_bo64_app, bvp_bo64_app]
  have hl1 : (bytesOf (t := i64) (ws.take lo)).length = 8 * lo := by
    rw [bvp_bo64_len, List.length_take_of_le (by omega)]
  have hl2 : (bytesOf (t := i64) ((ws.drop lo).take cnt)).length = 8 * cnt := by
    rw [bvp_bo64_len, List.length_take_of_le (by simp; omega)]
  rw [List.drop_left' hl1, List.take_left' hl2]
public theorem bvp_cert_bo_sub {cert : List UInt8} {off lo hi : Nat} {ws : List (BitVec 64)} (hbo :
    bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length)) (hlo : lo ≤ hi) (hhi : hi ≤
    ws.length) :
    let sub := (ws.drop lo).take (hi - lo)
sub.length = hi - lo ∧ bytesOf (t := i64) sub = (cert.drop (off + 8 * lo)).take (8 * sub.length) :=
    by
  have hsubL : ((ws.drop lo).take (hi - lo)).length = hi - lo := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨hsubL, ?_⟩
  rw [hsubL, bvp_bo64_dt ws lo (hi - lo) (by omega), hbo, List.drop_take, List.take_take,
    List.drop_drop, show min (8 * (hi - lo)) (8 * ws.length - 8 * lo) =
      8 * (hi - lo) by omega]
private theorem bvp_arr64_bytes (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) p ws = bytes p (bytesOf (t := i64) ws) := by
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i64) p ws (by change 8 * ws.length ≤ _; omega) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i64) p ws (by change 8 * ws.length ≤ _; omega)
public theorem bvp_cert_bp_arr {cP bpPtr : BitVec 64} {cert : List UInt8} {bpOff : Nat} {bpWs : List
    (BitVec 64)} (hfit : cP.toNat + cert.length < 2 ^ 64) (hptr : bpPtr = cP + BitVec.ofNat 64
    bpOff) (hbnd : bpOff + 8 * bpWs.length ≤ cert.length) (hbo : bytesOf (t := i64) bpWs =
    (cert.drop bpOff).take (8 * bpWs.length)) : ∃ Rcert : Mem 64 → Prop, bytes cP cert = (array (t
    := i64) bpPtr bpWs ⋆ Rcert) := by
  have hsp := bytes_slice cP cert bpOff (8 * bpWs.length) hbnd (by omega)
  rw [← hptr, ← hbo, ← bvp_arr64_bytes bpPtr bpWs (by omega)] at hsp; exact ⟨_, hsp⟩
public theorem bvp_bytesOf64_inj {xs ys : List (BitVec 64)}
    (h : bytesOf (t := i64) xs = bytesOf (t := i64) ys) : xs = ys := by
  have hlen : xs.length = ys.length := by
    have h1 := congrArg List.length h; rw [bvp_bo64_len, bvp_bo64_len] at h1; omega
  apply List.ext_getElem hlen; intro k hk1 hk2; have h1 := bvp_rd64_bo_getD xs k hk1
  have h2 := bvp_rd64_bo_getD ys k hk2; rw [h, h2] at h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
    List.getElem?_eq_getElem hk2] using h1.symm
private theorem bvp_bytes_split_ordered (a : BitVec 64) (bs : List UInt8) (o1 l1 o2 l2 : Nat) (h12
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
public theorem bvp_bytes_split_two_disjoint (a : BitVec 64) (bs : List UInt8) (o1 l1 o2 l2 : Nat)
    (h1 : o1 + l1 ≤ bs.length) (h2 : o2 + l2 ≤ bs.length) (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1)
    (hfit : bs.length ≤ 2 ^ 64) : ∃ F : Mem 64 → Prop, bytes a bs = (bytes (a + BitVec.ofNat 64 o1)
    (sliceBytes bs o1 l1) ⋆ bytes (a + BitVec.ofNat 64 o2) (sliceBytes bs o2 l2) ⋆ F) := by
  rcases hdisj with h12 | h21
  · exact bvp_bytes_split_ordered a bs o1 l1 o2 l2 h12 h2 hfit
  · rcases bvp_bytes_split_ordered a bs o2 l2 o1 l1 h21 h1 hfit with ⟨F, hF⟩
    refine ⟨F, ?_⟩; rw [hF]; funext m; apply propext
    constructor <;> intro hm <;> framecalc using hm
public theorem bvp_rawResolvePrems?_getElem {stepIdx : Nat} {factWs : List (BitVec 32)} {prems :
    List FactId} {premTerms : List TermId} (hres : rawResolvePrems? stepIdx (decodeRawFacts factWs
    stepIdx) prems = some premTerms) (hstepLe : stepIdx ≤ factWs.length) : ∀ (pIdx : Nat) (hp : pIdx
    < prems.length),
    let pid := prems[pIdx]'hp
    ∃ hpidLt : pid.toNat < factWs.length, pid.toNat < stepIdx ∧ factWs[pid.toNat]'hpidLt ≠
    0xFFFFFFFF#32 ∧ UInt32.ofBitVec (factWs[pid.toNat]'hpidLt) ∈ premTerms := by
  induction prems generalizing premTerms with
  | nil => intro _ hp; exact absurd hp (Nat.not_lt_zero _)
  | cons pf rest ih =>
    unfold rawResolvePrems? at hres
    by_cases hpfLt : pf.toNat < stepIdx <;> first | (simp [hpfLt] at hres; done) | skip
    simp only [hpfLt, ↓reduceIte] at hres
    have hdf := decodeRawFacts_getElem? factWs stepIdx pf.toNat hpfLt; rw [hdf] at hres
    have hpfFw : pf.toNat < factWs.length := Nat.lt_of_lt_of_le hpfLt hstepLe
    have hgdEq : factWs.getD pf.toNat 0xFFFFFFFF#32 = factWs[pf.toNat]'hpfFw := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpfFw, Option.getD_some]
    rw [hgdEq] at hres; by_cases hnone : factWs[pf.toNat]'hpfFw = 0xFFFFFFFF#32
    · simp [hnone] at hres
    · simp only [hnone, ↓reduceIte] at hres
      rcases hrest : rawResolvePrems? stepIdx (decodeRawFacts factWs stepIdx) rest with _ | tids <;>
        simp [hrest] at hres
      subst hres; intro pIdx hp; cases pIdx with
      | zero => exact ⟨hpfFw, hpfLt, hnone, List.mem_cons_self ..⟩
      | succ p' =>
        rcases ih hrest p' (Nat.lt_of_succ_lt_succ hp) with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, List.mem_cons_of_mem _ h4⟩
private theorem bvp_toBytes8_ofInt64_eq (x : Int) : Int.toBytes 8 (BitVec.ofInt 64 x).toInt =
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
public theorem bvp_exists_words64 : ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs
  | 0, bs, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega); exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le (by omega)
    obtain ⟨ws, hws, hbw⟩ :=
      bvp_exists_words64 k (bs.drop 8) (by rw [List.length_drop, hlen]; omega)
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++
      bytesOf (t := i64) ws = bs
    rw [hbw, bvp_toBytes8_ofInt64_eq]; have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb; rw [htb]; exact List.take_append_drop 8 bs
public theorem bvp_pk_nv_cap {lo hi : BitVec 64} (hlo : lo.toNat < 2 ^ 32)
    (hhi : hi.toNat < 2 ^ 32) :
    ((lo ||| (hi <<< (OfNat.ofNat 32 : Nat))) &&& 0xFFFFFFFF#64).toNat = lo.toNat ∧ ((lo ||| (hi <<<
    (OfNat.ofNat 32 : Nat))) >>> 32).toNat = hi.toNat := by
  have hor : (lo ||| (hi <<< (OfNat.ofNat 32 : Nat))).toNat = lo.toNat + 2 ^ 32 * hi.toNat :=
    bvp_or_shl32 hlo hhi
  constructor
  · rw [BitVec.toNat_and, hor, show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow]; omega
public theorem bvp_rawSw_nat {wL : BitVec 64} {scrOff : Nat} (hle : scrOff ≤ wL.toNat) : (((wL -
    BitVec.ofNat 64 scrOff) >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)).toNat = ((wL.toNat
    - scrOff) / 8) * 8 := by
  have := wL.isLt; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [bv64_ofNat_toNat_of_lt (by omega)]; exact hle)),
    bv64_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change ((wL.toNat - scrOff) / 8) * 8 % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
private theorem bvp_cap_sw {swB : BitVec 64} (hge : 1088 ≤ swB.toNat) :
    ((swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)).toNat = (swB.toNat - 1024) / 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show (1024 : Val i64).toNat = 1024 from rfl]; omega)),
    show (1024 : Val i64).toNat = 1024 from rfl]
public theorem bvp_shl3_nat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; change x.toNat * 8 % 2 ^ 64 = 8 * x.toNat
  rw [Nat.mod_eq_of_lt (by omega)]; omega
public theorem bvp_shl3_ofNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 3 : Nat)) = BitVec.ofNat 64 (8 * x.toNat) :=
  BitVec.eq_of_toNat_eq ((bvp_shl3_nat hx).trans (bv64_ofNat_toNat_of_lt hx).symm)
private theorem mul8_ofNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) : (x * (8 : Val i64)) =
    BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : Val i64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
    bv64_ofNat_toNat_of_lt hx]; omega
public theorem bvp_pos_step {pos n : BitVec 64} (h : pos.toNat + 1 + 3 * n.toNat < 2 ^ 64) :
    (pos + (1 : Val i64) + (3 : Val i64) * n).toNat = pos.toNat + 1 + 3 * n.toNat := by
  have h1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add_toNat
    (by rw [show (1 : Val i64).toNat = 1 from rfl]; omega)
  have h3 : ((3 : Val i64) * n).toNat = 3 * n.toNat := by
    rw [BitVec.toNat_mul, show (3 : Val i64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [bv64_add_toNat (by rw [h1, h3]; omega), h1, h3]
public theorem bvp_vm_off4 {vC : BitVec 64} (hv : vC.toNat < 16) : (((1 : Val i64) + vC) <<<
    (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + vC.toNat) := by
  have h1 : ((1 : Val i64) + vC).toNat = 1 + vC.toNat := bv64_add_toNat
    (by rw [show (1 : Val i64).toNat = 1 from rfl]; omega)
  rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
  change (1 + vC.toNat) * 4 % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
public theorem bvp_bv32_zext64_eq_ofNat (u : BitVec 32) :
    BitVec.setWidth 64 u = BitVec.ofNat 64 u.toNat :=
  BitVec.eq_of_toNat_eq ((bv32_setWidth64_toNat u).trans
    (bv64_ofNat_toNat_of_lt (Nat.lt_trans u.isLt (by decide))).symm)

/-! ## 2. Shared DAG, Node-Typing, & `DagView` Helpers -/

public theorem bvp_u16_of_bv32 {u want : UInt16} {v : BitVec 32}
    (h : BitVec.ofNat 32 u.toNat = v) (hw : v.toNat = want.toNat) : u = want := by
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.toNat_lt (by decide)
  have hn := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, hw] at hn
  exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
public theorem bvp_ar_of_bv32 {ar want : ArityCode} {v : BitVec 32} (h : BitVec.ofNat 32
    ar.toUInt16.toNat = v) (hw : v.toNat = want.toUInt16.toNat) : ar = want := by
  have h1 := bvp_u16_of_bv32 h hw; cases ar <;> cases want <;> first | rfl | cases h1
public theorem bvp_nodeRec?_of_lt {p : Prob} {c : Cert} {nid : Nat} (hnid : nid < (⟨p, c⟩ :
    DagView).nNodes) : ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  unfold DagView.nodeRec?; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by dsimp [DagView.nNodes] at hnid; omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩
public theorem bvp_dec_ar_op {nr : NodeRec} {rawAr rawOp : BitVec 32}
    (wantAr : ArityCode) (wantOp : UInt16)
    (harEq : rawAr = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    (hopEq : rawOp = BitVec.ofNat 32 nr.op.toNat)
    (harD : decide (rawAr = BitVec.ofNat 32 wantAr.toUInt16.toNat) = true)
    (hopD : decide (rawOp = BitVec.ofNat 32 wantOp.toNat) = true) :
    nr.ar = wantAr ∧ nr.op = wantOp :=
  ⟨bvp_ar_of_bv32 (harEq.symm.trans (of_decide_eq_true harD))
     (by rw [BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (Nat.lt_trans wantAr.toUInt16.toNat_lt (by decide))]),
   bvp_u16_of_bv32 (hopEq.symm.trans (of_decide_eq_true hopD))
     (by rw [BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (Nat.lt_trans wantOp.toNat_lt (by decide))])⟩
public theorem bvp_decode_op_ar_inline2 {nr : NodeRec} {opAr wantOpBv : BitVec 32}
    {wantOp : UInt16} (hopEq : (opAr &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat) (harEq :
    (opAr >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) (hwant : wantOpBv = BitVec.ofNat 32
    wantOp.toNat) (h : opAr = (wantOpBv ||| 0x20000#32)) : nr.ar = .inline2 ∧ nr.op = wantOp := by
  subst hwant; have hwLt : wantOp.toNat < 2 ^ 16 := wantOp.toNat_lt
  have horNat : (BitVec.ofNat 32 wantOp.toNat ||| 0x20000#32).toNat = wantOp.toNat + 2 * 2 ^ 16 :=
    by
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
  exact ⟨bvp_ar_of_bv32 harEq.symm harN, bvp_u16_of_bv32 hopEq.symm hopN⟩
public theorem bvp_pack_pair32_parts (a b : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 a
    ||| (BitVec.setWidth 64 b <<< (OfNat.ofNat 32 : Nat))) = a ∧ BitVec.setWidth 32
    ((BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< (OfNat.ofNat 32 : Nat))) >>> 32) = b := by
  have ha := a.isLt; have hb := b.isLt
  have hor : (BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< 32)).toNat =
      a.toNat + 2 ^ 32 * b.toNat :=
    bvp_or_shl32 (by rw [bv32_setWidth64_toNat]; exact ha)
      (by rw [bv32_setWidth64_toNat]; exact hb)
  constructor
  · apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 32 (BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< 32))).toNat = _
    rw [BitVec.toNat_setWidth, hor]; omega
  · apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 32
      ((BitVec.setWidth 64 a ||| (BitVec.setWidth 64 b <<< 32)) >>> 32)).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow]; omega
public theorem bvp_wp_call_pool_elem {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem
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
public theorem bvp_subUnwrapNot?_lt_of_rawDagCtx {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0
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
private theorem vnt_nil (mode : WfMode) (pool : Array UInt32) (lits : Array UInt64) (sorts : Array
    SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) (acc : Array ValidNodeInfo)
    : validateNodeTableMode? mode pool lits sorts syms symRecs [] acc = some acc := by
  cases mode <;> rfl
private theorem vnt_cons (mode : WfMode) (pool : Array UInt32)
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
private theorem vnt_inv (mode : WfMode) (pool : Array UInt32)
    (lits : Array UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (symRecs : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo), validateNodeTableMode? mode pool lits
      sorts syms symRecs rs acc = some out → ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧
      ∀ k (hk : k < rs.length), ∃ pref info, pref.size = acc.size + k ∧ ArrayPrefix pref out ∧
      out[acc.size + k]? = some info ∧ validateNodeRecMode? mode pool lits sorts syms symRecs pref
      (rs[k]'hk) = some info
  | [], acc, out, h => by
    rw [vnt_nil] at h; cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    rw [vnt_cons] at h
    cases hr : validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
    | none => simp [hr] at h
    | some info =>
      simp only [hr] at h
      rcases vnt_inv mode pool lits sorts syms symRecs rs (acc.push info) out h with ⟨hp1, hsz1,
        hitems⟩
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
private theorem vdag_nodes {wfMode : WfMode} {p : Prob} {c : Cert} {aS : Array SmtSort} {aSy : Array
    (SymKind × FunSig)} {aN : Array ValidNodeInfo} (hvt : validateDagTablesMode? wfMode ⟨p, c⟩ =
    some (aS, aSy, aN)) {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes) (hnr :
    (⟨p, c⟩ : DagView).nodeRec? nid = some nr) : ∃ (pool : Array UInt32) (lits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) (pref : Array
    ValidNodeInfo) (info : ValidNodeInfo), pref.size = nid ∧ ArrayPrefix pref aN ∧ aN[nid]? = some
    info ∧ validateNodeRecMode? wfMode pool lits sorts syms symRecs pref nr = some info := by
  have htables : ∃ pSorts pSyms pNodes, validateNodeTableMode? wfMode p.pool p.lits pSorts pSyms
    p.syms p.nodes.toList #[] = some pNodes ∧ validateNodeTableMode? wfMode c.poolX c.litsX aS aSy
    (p.syms ++ c.symsX) c.nodesX.toList pNodes = some aN := by cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with ⟨_, pSorts, pSyms, pNodes, hvp, _, _,
        hnC', _, _⟩
      rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, _, _, hnP', _, _⟩
      exact ⟨pSorts, pSyms, pNodes,
        by simpa [validateNodeTableMode?] using hnP',
        by simpa [validateNodeTableMode?] using hnC'⟩
    | fullDtQuant =>
      unfold validateDagTablesMode? at hvt
      by_cases hcWf : c.wellFramedB = true <;> first | (simp [hcWf] at hvt; done) | skip
      simp only [hcWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind,
        Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hvt
      rcases hvt with ⟨⟨pS, pSy, pN⟩, hvp, aS, _, aSy, _, aN, hnC, rfl, rfl, rfl⟩
      unfold validateProbTablesMode? at hvp
      by_cases hpWf : p.wellFramedB = true <;> first | (simp [hpWf] at hvp; done) | skip
      simp only [hpWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind,
        Option.bind_eq_some_iff] at hvp
      rcases hvp with ⟨pS', _, pSy', _, hrest⟩
      by_cases hdt : dtDeclsWfWithTablesB pS' pSy' p.dt = true <;>
        first | (simp [hdt] at hrest; done) | skip
      simp only [hdt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_some_iff] at hrest
      rcases hrest with ⟨pN', hnP, hrest2⟩
      by_cases hab : (allBoolNodeIdsB pN' p.asserts.toList &&
          allBoolNodeIdsB pN' p.lemmas.toList) = true <;>
        first | (simp [hab] at hrest2; done) | skip
      simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrest2
      rcases hrest2 with ⟨rfl, rfl, rfl⟩; exact ⟨pS', pSy', pN', hnP, hnC⟩
  rcases htables with ⟨pSorts, pSyms, pNodes, hnP', hnC'⟩
  rcases vnt_inv wfMode p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] pNodes hnP' with ⟨_,
    hpSz, hpItems⟩
  rcases vnt_inv wfMode c.poolX c.litsX aS aSy (p.syms ++ c.symsX) c.nodesX.toList pNodes aN hnC'
    with ⟨hpfxN, _, hcItems⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hpSz
  by_cases hlt : nid < p.nodes.size
  · rcases hpItems nid (by simpa using hlt) with ⟨pref, info, hpsz, hppfx, hgetP, hvn⟩
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hvn
    simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
    have hgetAll : aN[nid]? = some info := by
      have h1 := hpfxN.2 nid (by omega)
      have h2 : pNodes[nid]'(by omega) = info := Option.some.inj ((Array.getElem?_eq_getElem
        (by omega)).symm.trans hgetP)
      rwa [h2] at h1
    exact ⟨p.pool, p.lits, pSorts, pSyms, p.syms, pref, info, hpsz, arrayPrefix_trans hppfx hpfxN,
      hgetAll, hvn⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by dsimp [DagView.nNodes] at hnid; omega
    rcases hcItems (nid - p.nodes.size) (by simpa using hltX) with ⟨pref, info, hpsz, hppfx,
      hgetAll, hvn⟩
    rw [hpSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hpsz hgetAll
    rw [Array.getElem_toList] at hvn
    simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
    exact ⟨c.poolX, c.litsX, aS, aSy, p.syms ++ c.symsX, pref, info, hpsz, hppfx, hgetAll, hvn⟩
private instance : LawfulBEq NodeOp where
  eq_of_beq {a b} h :=
    have hidx : a.ctorIdx = b.ctorIdx := _root_.of_decide_eq_true h
    (NodeOp.ofNat_ctorIdx a).symm.trans
      ((congrArg NodeOp.ofNat hidx).trans (NodeOp.ofNat_ctorIdx b))
  rfl {a} := by change decide (a.ctorIdx = a.ctorIdx) = true; simp
private theorem validateNodeRec?_of_not_dtTester {wfMode : WfMode} {pool : Array UInt32}
    {lits : Array UInt64} {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {symRecs : Array SymRec} {pref : Array ValidNodeInfo} {nr : NodeRec} {info : ValidNodeInfo}
    (hvn : validateNodeRecMode? wfMode pool lits sorts syms symRecs pref nr = some info)
    (hcase : nr.ar = .inline1 ∨ (nr.ar = .inline2 ∧ nr.op ≠ NodeOp.dtTester.toUInt16)) :
    validateNodeRec? pool lits sorts syms pref nr = some info := by
  cases wfMode with
  | qfBasic => exact hvn
  | fullDtQuant =>
    dsimp only [validateNodeRecMode?] at hvn; by_cases hs : nr.sortId.toNat < sorts.size
    · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind] at hvn
      cases hop : NodeOp.ofUInt16? nr.op with
      | none => simp [hop] at hvn
      | some op =>
        simp only [hop] at hvn; rcases hcase with har1 | ⟨har2, hneDt⟩
        · simpa only [har1] using hvn
        · have hopNe : (op == .dtTester) = false :=
            beq_false_of_ne fun h => hneDt (by rw [← toUInt16_of_nodeOpOfUInt16? hop, h])
          simpa only [har2, hopNe, Bool.false_eq_true, ↓reduceIte] using hvn
    · simp [hs] at hvn
private theorem bvp_ch_sorts_priv {wfMode : WfMode} {iP cP : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)}
    {aN : Array ValidNodeInfo} (hctx : RawDagCtx wfMode iP cP in0 cert p rom c aS aSy aN)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) :
    let d : DagView := ⟨p, c⟩
    (∀ w, d.nodeSortExt nid = .bv w → nr.ar = .inline1 → nr.op = NodeOp.bvneg.toUInt16 →
      nr.a0.toNat < nid ∧ d.nodeSortExt nr.a0.toNat = .bv w) ∧
    (∀ w, d.nodeSortExt nid = .bv w → nr.ar = .inline2 →
      (nr.op = NodeOp.bvadd.toUInt16 ∨ nr.op = NodeOp.bvsub.toUInt16 ∨
        nr.op = NodeOp.bvmul.toUInt16) →
      nr.a0.toNat < nid ∧ nr.a1.toNat < nid ∧ d.nodeSortExt nr.a0.toNat = .bv w ∧
        d.nodeSortExt nr.a1.toNat = .bv w) := by
  dsimp only; have hinv := rawDagCtx_inv hctx
  have haNodesSz : aN.size = (⟨p, c⟩ : DagView).nNodes :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodePack := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases vdag_nodes hctx.2.2.2.1 hnid hnr with ⟨pool, lits, sorts, syms, _, pref, info, hpsz, hppfx,
    hgetNid, hvn⟩
  have hnidSz : nid < aN.size := by rw [haNodesSz]; exact hnid
  have hinfoEq : info.sort = (⟨p, c⟩ : DagView).nodeSortExt nid := by
    have h1 : aN[nid]'hnidSz = info := Option.some.inj ((Array.getElem?_eq_getElem
      hnidSz).symm.trans hgetNid)
    rw [← h1]; exact (hnodePack nid hnidSz).2.1
  have hprefSort : ∀ k (hk : k < pref.size),
      (pref[k]'hk).sort = (⟨p, c⟩ : DagView).nodeSortExt k := fun k hk => by
    rw [← arrayPrefix_getElem hppfx hk]; exact (hnodePack k (Nat.lt_of_lt_of_le hk hppfx.1)).2.1
  refine ⟨?_, ?_⟩
  · intro w hns har1 hopNeg
    have hv0 := validateNodeRec?_of_not_dtTester hvn (Or.inl har1); unfold validateNodeRec? at hv0
    by_cases hs : nr.sortId.toNat < sorts.size
    · have hop1 : NodeOp.ofUInt16? nr.op = some .bvneg := by rw [hopNeg]; rfl
      simp only [hs, ↓reduceDIte, Bind.bind, Option.bind, hop1, har1] at hv0
      split at hv0 <;> try contradiction
      rename_i hb; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
      have h0P : nr.a0.toNat < pref.size := by omega
      split at hv0 <;> try contradiction
      rename_i hchk; cases Option.some.inj hv0
      have hdecl : sorts[nr.sortId.toNat] = .bv w := hinfoEq.trans hns
      dsimp only [checkOpTypingB] at hchk; simp only [List.map, h0P, ↓reduceDIte, hdecl] at hchk
      cases hc0 : pref[nr.a0.toNat].sort <;> simp [hc0] at hchk
      subst hchk; exact ⟨by omega, (hprefSort _ h0P).symm.trans hc0⟩
    · simp [hs] at hv0
  · intro w hns har2 hop2
    have hneDt : nr.op ≠ NodeOp.dtTester.toUInt16 := by
      rcases hop2 with h | h | h <;> (rw [h]; decide)
    have hv0 := validateNodeRec?_of_not_dtTester hvn (Or.inr ⟨har2, hneDt⟩)
    unfold validateNodeRec? at hv0
    by_cases hs : nr.sortId.toNat < sorts.size <;> first | (simp [hs] at hv0; done) | skip
    simp only [hs, ↓reduceDIte, Bind.bind, Option.bind, har2] at hv0
    have hbin : ∀ {op : NodeOp}, NodeOp.ofUInt16? nr.op = some op → (op = .bvadd ∨ op = .bvsub ∨
        op = .bvmul) → nr.a0.toNat < nid ∧ nr.a1.toNat < nid ∧ (⟨p, c⟩ : DagView).nodeSortExt
        nr.a0.toNat = .bv w ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .bv w := by
      intro op hop1 hkind; simp only [hop1] at hv0; split at hv0 <;> try contradiction
      rename_i hb; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
      have ⟨h0P, h1P⟩ : nr.a0.toNat < pref.size ∧ nr.a1.toNat < pref.size := by omega
      split at hv0 <;> try contradiction
      rename_i hchk; cases Option.some.inj hv0
      have hdecl : sorts[nr.sortId.toNat] = .bv w := hinfoEq.trans hns
      have hmk : ∀ {w0 w1 : Nat}, pref[nr.a0.toNat].sort = .bv w0 →
          pref[nr.a1.toNat].sort = .bv w1 → w0 = w ∧ w1 = w →
          nr.a0.toNat < nid ∧ nr.a1.toNat < nid ∧
          (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .bv w ∧
          (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .bv w := by
        intro w0 w1 h0 h1 ⟨e0, e1⟩; subst e0 e1
        exact ⟨by omega, by omega,
          (hprefSort _ h0P).symm.trans h0, (hprefSort _ h1P).symm.trans h1⟩
      rcases hkind with rfl | rfl | rfl
      · dsimp only [checkOpTypingB] at hchk
        simp only [List.map, h0P, h1P, ↓reduceDIte, hdecl] at hchk
        cases hc0 : pref[nr.a0.toNat].sort <;> simp [hc0, allEqSort] at hchk
        exact hmk hc0 hchk.1 ⟨hchk.2.symm, hchk.2.symm⟩
      · dsimp only [checkOpTypingB] at hchk
        simp only [List.map, h0P, h1P, ↓reduceDIte, hdecl] at hchk
        cases hc0 : pref[nr.a0.toNat].sort <;> cases hc1 : pref[nr.a1.toNat].sort <;>
          simp [hc0, hc1] at hchk
        exact hmk hc0 hc1 ⟨hchk.2.symm, (hchk.2.trans hchk.1).symm⟩
      · dsimp only [checkOpTypingB] at hchk
        simp only [List.map, h0P, h1P, ↓reduceDIte, hdecl] at hchk
        cases hc0 : pref[nr.a0.toNat].sort <;> simp [hc0, allEqSort] at hchk
        exact hmk hc0 hchk.1 ⟨hchk.2.symm, hchk.2.symm⟩
    rcases hop2 with h | h | h <;> first | exact hbin (by rw [h]; rfl) (Or.inl rfl) |
      exact hbin (by rw [h]; rfl) (Or.inr (Or.inl rfl)) |
      exact hbin (by rw [h]; rfl) (Or.inr (Or.inr rfl))
public theorem bvp_ch_sorts {wfMode : WfMode} {iP cP : BitVec 64} {in0 cert : List UInt8} {p : Prob}
    {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array
    ValidNodeInfo} (hctx : RawDagCtx wfMode iP cP in0 cert p rom c aS aSy aN) {nid : Nat} {nr :
    NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some
    nr) :
    let d : DagView := ⟨p, c⟩
    (∀ w, d.nodeSortExt nid = .bv w → nr.ar = .inline1 → nr.op = NodeOp.bvneg.toUInt16 →
      nr.a0.toNat < nid ∧ d.nodeSortExt nr.a0.toNat = .bv w) ∧
    (∀ w, d.nodeSortExt nid = .bv w → nr.ar = .inline2 → (nr.op = NodeOp.bvadd.toUInt16 ∨
      nr.op = NodeOp.bvsub.toUInt16 ∨ nr.op = NodeOp.bvmul.toUInt16) → nr.a0.toNat < nid ∧
      nr.a1.toNat < nid ∧ d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w)
    := bvp_ch_sorts_priv hctx hnid hnr
private theorem bvp_children_sorts_eq_priv {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har2 : nr.ar = .inline2)
    (hopCases : nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) :
    nr.a0.toNat < nid ∧ nr.a1.toNat < nid ∧
    (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat := by
  have hnodePack := (rawDagCtx_inv hctx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases vdag_nodes hctx.2.2.2.1 hnid hnr with
    ⟨pool, lits, sorts, syms, _, pref, info, hpsz, hppfx, _, hvn⟩
  have hprefSort : ∀ k (hk : k < pref.size),
      (pref[k]'hk).sort = (⟨p, c⟩ : DagView).nodeSortExt k := fun k hk => by
    rw [← arrayPrefix_getElem hppfx hk]; exact (hnodePack k (Nat.lt_of_lt_of_le hk hppfx.1)).2.1
  have hne : nr.op ≠ NodeOp.dtTester.toUInt16 := by
    rcases hopCases with h | h <;> rw [h] <;> decide
  have hv0 := validateNodeRec?_of_not_dtTester hvn (Or.inr ⟨har2, hne⟩)
  unfold validateNodeRec? at hv0
  by_cases hs : nr.sortId.toNat < sorts.size <;> first | (simp [hs] at hv0; done) | skip
  simp only [hs, ↓reduceDIte, Bind.bind, Option.bind, har2] at hv0
  have hchkEq : ∀ {op : NodeOp}, NodeOp.ofUInt16? nr.op = some op → (op = .eq ∨ op = .distinct) →
      nr.a0.toNat < nid ∧ nr.a1.toNat < nid ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat =
        (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat := by
    intro op hop1 hkind; simp only [hop1] at hv0; split at hv0 <;> try contradiction
    rename_i hb; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
    have h0P : nr.a0.toNat < pref.size := by omega
    have h1P : nr.a1.toNat < pref.size := by omega
    split at hv0 <;> try contradiction
    rename_i hchk
    rcases hkind with rfl | rfl <;> (
      dsimp only [checkOpTypingB] at hchk
      simp only [List.map, h0P, h1P, ↓reduceDIte, allEqSort, Bool.and_true, Bool.and_eq_true,
        beq_iff_eq] at hchk
      exact ⟨by omega, by omega, (hprefSort _ h1P).symm.trans (hchk.1.trans (hprefSort _ h0P))⟩)
  rcases hopCases with hopEq | hopEq <;>
    first | exact hchkEq (by rw [hopEq]; rfl) (Or.inl rfl) |
      exact hchkEq (by rw [hopEq]; rfl) (Or.inr rfl)
public theorem bvp_children_sorts_eq {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert :
    List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array
    (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RawDagCtx wfMode in0Ptr certPtr in0
    cert p rom c allSorts allSyms allNodes) {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ :
    DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har2 : nr.ar = .inline2)
    (hopCases : nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) : nr.a0.toNat < nid ∧
    nr.a1.toNat < nid ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = (⟨p, c⟩ : DagView).nodeSortExt
    nr.a0.toNat :=
  bvp_children_sorts_eq_priv hctx hnid hnr har2 hopCases

/-! ## 3. Shared `BvPoly` Word & Parsing Helpers -/

public theorem bvp_poly_pos_el {ws : List (BitVec 64)} {lo hi : Nat} {poly : List BvTerm} (h :
    parsePolyAt ws lo = some (poly, hi)) : lo < ws.length ∧ (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
    hi = lo + 1 + 3 * (ws.getD lo 0#64).toNat ∧ hi ≤ ws.length ∧ parsePolyAt ((ws.drop lo).take (hi
    - lo)) 0 = some (poly, ((ws.drop lo).take (hi - lo)).length) := by
  unfold parsePolyAt at h
  by_cases hlt : lo < ws.length <;> first | (simp [hlt] at h; done) | skip
  simp only [hlt, ↓reduceIte] at h
  by_cases hok : (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
      3 * (ws.getD lo 0#64).toNat ≤ ws.length - lo - 1 <;>
    first | (simp only [hok, ↓reduceIte] at h; cases h; done) | skip
  simp only [hok, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  have hhi : hi = lo + 1 + 3 * (ws.getD lo 0#64).toNat := h.2.symm
  have hhiLe : hi ≤ ws.length := by omega
  have hsubL : ((ws.drop lo).take (hi - lo)).length = hi - lo := by
    rw [List.length_take, List.length_drop]; omega
  have hdtEq : ∀ (pos k m : Nat), pos + 3 * k ≤ m → lo + m ≤ ws.length → decodeTermsAt ((ws.drop
    lo).take m) pos k = decodeTermsAt ws (lo + pos) k := by
    intro pos k; induction k generalizing pos with
    | zero => intros; rfl
    | succ k ih =>
      intro m hm1 hm2; simp only [decodeTermsAt]
      have hg : ∀ o < m, ((ws.drop lo).take m).getD o 0#64 = ws.getD (lo + o) 0#64 := by
        intro o ho; simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ho]
      rw [hg pos (by omega), hg (pos + 1) (by omega), hg (pos + 2) (by omega), ih (pos + 3) m
        (by omega) hm2]; simp [Nat.add_assoc]
  refine ⟨hlt, hok.1, hhi, hhiLe, ?_⟩; unfold parsePolyAt
  have h0lt : 0 < ((ws.drop lo).take (hi - lo)).length := by omega
  have hg0 : ((ws.drop lo).take (hi - lo)).getD 0 0#64 = ws.getD lo 0#64 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 0 < hi - lo by omega)]
  have hok' : (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
      3 * (ws.getD lo 0#64).toNat ≤ ((ws.drop lo).take (hi - lo)).length - 0 - 1 := by omega
  simp only [h0lt, hg0, hok', and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
  rw [hdtEq 1 (ws.getD lo 0#64).toNat (hi - lo) (by omega) (by omega), h.1, hsubL]
  exact ⟨rfl, by omega⟩
public theorem bvp_pairs0_el {ws : List (BitVec 64)} {pos endW : Nat}
    {pairs : List (List BvTerm × List
    BvTerm)} (h : parsePairsAt ws 0 pos = some (pairs, endW)) : pairs = [] ∧ endW = pos := by
  simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
public theorem bvp_pairsS_el {ws : List (BitVec 64)} {k pos endW : Nat} {pairs : List (List BvTerm ×
    List BvTerm)} (h : parsePairsAt ws (k + 1) pos = some (pairs, endW)) : ∃ a b pos1 pos2 rest,
    parsePolyAt ws pos = some (a, pos1) ∧ parsePolyAt ws pos1 = some (b, pos2) ∧ parsePairsAt ws k
    pos2 = some (rest, endW) ∧ pairs = (a, b) :: rest := by
  simp only [parsePairsAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  rcases h with ⟨⟨a, p1⟩, ha, ⟨b, p2⟩, hb, ⟨rest, pe⟩, hr, rfl, rfl⟩
  exact ⟨a, b, p1, p2, rest, ha, hb, hr, rfl⟩
public theorem bvp_parsePairsAt_bounds {ws : List (BitVec 64)} :
    ∀ {k pos endW : Nat} {pairs : List (List BvTerm × List BvTerm)},
      parsePairsAt ws k pos = some (pairs, endW) →
      pos + 2 * k ≤ endW ∧ (0 < k → endW ≤ ws.length)
  | 0, _, _, _, h => by obtain ⟨_, rfl⟩ := bvp_pairs0_el h; exact ⟨by omega, by omega⟩
  | k + 1, _, _, _, h => by
    obtain ⟨_, _, p1, p2, _, ha, hb, hr, _⟩ := bvp_pairsS_el h
    obtain ⟨_, _, hp1, _, _⟩ := bvp_poly_pos_el ha
    obtain ⟨_, _, hp2, hp2Le, _⟩ := bvp_poly_pos_el hb; have hr' := bvp_parsePairsAt_bounds hr
    cases k with
    | zero => obtain ⟨_, rfl⟩ := bvp_pairs0_el hr; exact ⟨by omega, fun _ => by omega⟩
    | succ _ => exact ⟨by omega, fun _ => hr'.2 (by omega)⟩
public theorem bvp_parseProbWords_elim {ws : List (BitVec 64)} {bp : BvPolyProb} (h : parseProbWords
    ws = some bp) : 6 ≤ ws.length ∧ bp.width = (ws.getD 1 0#64).toNat ∧ ValidWidth bp.width ∧ ∃ pos1
    pos2, parsePairsAt ws (ws.getD 3 0#64).toNat 6 = some (bp.lhsProds, pos1) ∧ parsePairsAt ws
    (ws.getD 4 0#64).toNat pos1 = some (bp.rhsProds, pos2) ∧ parsePolysAt ws (ws.getD 5 0#64).toNat
    pos2 = some (bp.hyps, ws.length) := by
  unfold parseProbWords at h
  by_cases h6 : ws.length < 6 <;> first | (simp [h6] at h; done) | skip
  simp only [h6, ↓reduceIte] at h
  by_cases hmag : (ws.getD 0 0#64 != bvPolyMagic) = true <;>
    first | (rw [hmag] at h; simp at h; done) | skip
  rw [Bool.eq_false_iff.mpr hmag] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hwBad : (!((ws.getD 1 0#64).toNat == 8 || (ws.getD 1 0#64).toNat == 16 ||
      (ws.getD 1 0#64).toNat == 32 || (ws.getD 1 0#64).toNat == 64)) = true <;>
    first | (rw [hwBad] at h; simp at h; done) | skip
  rw [Bool.eq_false_iff.mpr hwBad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hwV : ValidWidth (ws.getD 1 0#64).toNat := by
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hwBad
    unfold ValidWidth; omega
  split at h <;> try cases h
  split at h <;> try cases h
  simp only [Option.bind_eq_bind] at h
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
public theorem bvp_parsePairsAt_snoc {ws : List (BitVec 64)} {k p0 p1 p2 p3 : Nat} {xs : List (List
    BvTerm × List BvTerm)} {a b : List BvTerm} (hxs : parsePairsAt ws k p0 = some (xs, p1)) (ha :
    parsePolyAt ws p1 = some (a, p2)) (hb : parsePolyAt ws p2 = some (b, p3)) : parsePairsAt ws (k +
    1) p0 = some (xs ++ [(a, b)], p3) := by
  induction k generalizing p0 xs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := bvp_pairs0_el hxs
    simp [parsePairsAt, Option.bind_eq_bind, ha, hb]
  | succ k ih =>
    obtain ⟨u, v, q1, q2, rest, hu, hv, hr, rfl⟩ := bvp_pairsS_el hxs
    change (do
      let (a', pos1) ← parsePolyAt ws p0; let (b', pos2) ← parsePolyAt ws pos1
      let (rest', posEnd) ← parsePairsAt ws (k + 1) pos2
      some ((a', b') :: rest', posEnd)) = _
    simp only [Option.bind_eq_bind, hu, hv, ih hr, Option.bind_some, List.cons_append]
public theorem bvp_parsePolysAt_snoc {ws : List (BitVec 64)} {k p0 p1 p2 : Nat} {xs : List (List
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
public theorem bvp_parsePairsAt_split {ws : List (BitVec 64)} :
    ∀ (a b pos : Nat) {xs : List (List BvTerm × List BvTerm)} {endW : Nat},
      parsePairsAt ws (a + b) pos = some (xs, endW) →
      ∃ pos1 ys zs, parsePairsAt ws a pos = some (ys, pos1) ∧
        parsePairsAt ws b pos1 = some (zs, endW) ∧ xs = ys ++ zs
  | 0, b, pos, xs, _, h => by rw [Nat.zero_add] at h; exact ⟨pos, [], xs, rfl, h, rfl⟩
  | a + 1, b, pos, _, _, h => by
    rw [Nat.succ_add] at h
    obtain ⟨p, q, p1, p2, rest, hp, hq, hr, rfl⟩ := bvp_pairsS_el h
    obtain ⟨pos1, ys, zs, ha, hb, hEq⟩ := bvp_parsePairsAt_split a b p2 hr
    refine ⟨pos1, (p, q) :: ys, zs, ?_, hb, by simp [hEq]⟩
    simp only [parsePairsAt, Option.bind_eq_bind, hp, hq, ha, Option.bind_some]
public theorem bvp_parsePolysAt_zero_elim {ws : List (BitVec 64)} {pos endW : Nat} {polys : List
    (List BvTerm)} (h : parsePolysAt ws 0 pos = some (polys, endW)) : polys = [] ∧ endW = pos := by
  simp only [parsePolysAt, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
public theorem bvp_parsePolysAt_succ_elim {ws : List (BitVec 64)} {k pos endW : Nat} {polys : List
    (List BvTerm)} (h : parsePolysAt ws (k + 1) pos = some (polys, endW)) : ∃ p pos1 rest,
    parsePolyAt ws pos = some (p, pos1) ∧ parsePolysAt ws k pos1 = some (rest, endW) ∧ polys = p ::
    rest := by
  simp only [parsePolysAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  rcases h with ⟨⟨p, pos1⟩, hp, ⟨rest, pe⟩, hr, rfl, rfl⟩
  exact ⟨p, pos1, rest, hp, hr, rfl⟩
public theorem bvp_parseProbWords_of_parts {ws : List (BitVec 64)} {w mode pos1 pos2 : Nat} {lhs rhs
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

/-! ## 4. SOA Scratch Helpers & `cpc_bv_check_{poly_match,diff_eq,sop}_wp` -/

private theorem eq_of_sub0 {w : Nat} {a b : BitVec w} (h : a - b = 0#w) : a = b := by
  have h1 := congrArg (· + b) h; rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h1
private theorem inc_nat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; exact hx)
private theorem ts_app_l (ws1 ws2 : List (BitVec 64)) (cap n : Nat) (h1 : ws1.length = 3 * cap) (hn
    : n ≤ cap) : termsSlice (ws1 ++ ws2) cap 0 n = termsSlice ws1 cap 0 n := by
  unfold termsSlice; apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk; unfold termAt
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show k < ws1.length by omega),
    List.getElem?_append_left (show cap + k < ws1.length by omega),
    List.getElem?_append_left (show 2 * cap + k < ws1.length by omega)]
private theorem bv_merge_soa {p : BitVec 64} {cap : Nat} {soa1 soa2 : List (BitVec 64)} {R : Mem 64
    → Prop} {m : Mem 64} (h1 : soa1.length = 3 * cap) (hm : (array (t := i64) p soa1 ⋆ array (t :=
    i64) (p + BitVec.ofNat 64 (24 * cap)) soa2 ⋆ R) m) : (array (t := i64) p (soa1 ++ soa2) ⋆ R) m
    := by
  have happ := array_append (t := i64) p soa1 soa2
  rw [show i64.bytes * soa1.length = 24 * cap by change 8 * _ = _; omega] at happ
  rw [happ]; framecalc using hm
private def SPairM (scr : BitVec 64) (cap : Nat) (t0 t1 t2 t3 : BitVec 64) (s1 s2 : List (BitVec
  64)) (Rem R : Mem 64 → Prop) : Mem 64 → Prop := region scr 768 ⋆ array (t := i64) (scr + 768#64)
  [t0, t1, t2, t3] ⋆ region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) s1 ⋆ array (t :=
  i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cap)) s2 ⋆ Rem ⋆ R
private def SAllM (scr : BitVec 64) (t0 t1 t2 t3 : BitVec 64) (sAll : List (BitVec 64)) (Rem R : Mem
  64 → Prop) : Mem 64 → Prop := region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆
  region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) sAll ⋆ Rem ⋆ R
private def SUnPair (scr : BitVec 64) (cap : Nat) (Rem R Inv : Mem 64 → Prop) : Prop := ∀ (a b c0 d0
  : BitVec 64) (s1 s2 : List (BitVec 64)) (mx : Mem 64), s1.length = 3 * cap → s2.length = 3 * cap →
  SPairM scr cap a b c0 d0 s1 s2 Rem R mx → Inv mx
private def SUnAll (scr : BitVec 64) (cap : Nat) (Rem R Inv : Mem 64 → Prop) : Prop := ∀ (a b c0 d0
  : BitVec 64) (sAll : List (BitVec 64)) (mx : Mem 64), sAll.length = 6 * cap → SAllM scr a b c0 d0
  sAll Rem R mx → Inv mx
private theorem bv_carve_soa {scr : BitVec 64} {rS swLen cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsF : scr.toNat + rS < 2 ^ 64) (hswR : swLen ≤ rS) (hge : 1088 ≤ swLen) (hsw32 : swLen ≤
    0x40000000) (hcap : cap = (swLen - 1024) / 64) (hm : (region scr rS ⋆ R) m) : scr.toNat + 1024 +
    24 * cap < 2 ^ 64 ∧ (scr + 1024#64).toNat + 24 * cap < 2 ^ 64 ∧ ∃ (t0 t1 t2 t3 : BitVec 64)
    (soa1 soa2 : List (BitVec 64)) (Rem : Mem 64 → Prop), soa1.length = 3 * cap ∧ soa2.length = 3 *
    cap ∧ SPairM scr cap t0 t1 t2 t3 soa1 soa2 Rem R m ∧ SUnPair scr cap Rem R (region scr rS ⋆ R) ∧
    SUnAll scr cap Rem R (region scr rS ⋆ R) := by
  have h48 : 48 * cap ≤ swLen - 1024 := by omega
  have hfit1 : scr.toNat + 1024 + 24 * cap < 2 ^ 64 := by omega
  have hfit2 : (scr + 1024#64).toNat + 24 * cap < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (1024#64).toNat = 1024 from rfl]; omega), show (1024#64).toNat =
      1024 from rfl]; omega
  have hsp0 := region_split_eq (a := scr) (n1 := swLen) (n2 := rS - swLen) (n := rS) (by omega)
    (by omega)
  let TailReg : Mem 64 → Prop := region (scr + BitVec.ofNat 64 swLen) (rS - swLen)
  have hm0 : (region scr swLen ⋆ (TailReg ⋆ R)) m := by
    rw [hsp0] at hm; dsimp only [TailReg]; framecalc using hm
  have hsp1 := region_split_eq (a := scr) (n1 := 768) (n2 := swLen - 768) (n := swLen) (by omega)
    (by omega)
  have hm1 : (region (scr + 768#64) (swLen - 768) ⋆ (region scr 768 ⋆ TailReg ⋆ R)) m := by
    rw [hsp1] at hm0; change (region scr 768 ⋆ region (scr + 768#64) _ ⋆ _) m at hm0
    framecalc using hm0
  obtain ⟨tmpWs, htmpL, hm2⟩ := region_carve_array64_frame (cnt := 4) (by omega) (by omega) hm1
  rcases tmpWs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩⟩ <;> try (simp at htmpL)
  rw [bvp_arr64_eq, show scr + 768#64 + BitVec.ofNat 64 (8 * 4) = scr + 800#64 by
    change scr + BitVec.ofNat 64 768 + BitVec.ofNat 64 32 = scr + BitVec.ofNat 64 800
    exact ptr_add_ofNat_assoc scr 768 32] at hm2
  have hsp2 := region_split_eq (a := scr + 800#64) (n1 := 224) (n2 := swLen - 1024) (n := swLen -
    768 - 8 * 4) (by omega) (by omega)
  rw [show scr + 800#64 + BitVec.ofNat 64 224 = scr + 1024#64 by
    change scr + BitVec.ofNat 64 800 + BitVec.ofNat 64 224 = scr + BitVec.ofNat 64 1024
    exact ptr_add_ofNat_assoc scr 800 224] at hsp2
  have hm3 : (region (scr + 1024#64) (swLen - 1024) ⋆ (region scr 768 ⋆ array (t := i64) (scr +
    768#64) [t0, t1, t2, t3] ⋆
        region (scr + 800#64) 224 ⋆ TailReg ⋆ R)) m := by rw [hsp2] at hm2; framecalc using hm2
  obtain ⟨soa1, hsoa1L, hm4⟩ := region_carve_array64_frame (cnt := 3 * cap) (by omega) (by omega)
    hm3
  rw [bvp_arr64_eq, show 8 * (3 * cap) = 24 * cap by omega] at hm4
  have hm4' : (region (scr + 1024#64 + BitVec.ofNat 64 (24 * cap)) (swLen - 1024 - 24 * cap) ⋆
    (array (t := i64) (scr + 1024#64) soa1 ⋆ region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0,
    t1, t2, t3] ⋆ region (scr + 800#64) 224 ⋆
        TailReg ⋆ R)) m := by framecalc using hm4
  obtain ⟨soa2, hsoa2L, hm5⟩ := region_carve_array64_frame (cnt := 3 * cap) (by omega) (by omega)
    hm4'
  rw [bvp_arr64_eq, show 8 * (3 * cap) = 24 * cap by omega, ptr_add_ofNat_assoc,
    show 24 * cap + 24 * cap = 48 * cap by omega,
    show swLen - 1024 - 24 * cap - 24 * cap = swLen - 1024 - 48 * cap by omega] at hm5
  let Rem : Mem 64 → Prop :=
    region (scr + 1024#64 + BitVec.ofNat 64 (48 * cap)) (swLen - 1024 - 48 * cap) ⋆ TailReg
  have hmergeAll : SUnAll scr cap Rem R (region scr rS ⋆ R) := by
    intro t0' t1' t2' t3' soaAll m' hallL hm'
    have hA : (array64 (scr + 768#64) [t0', t1', t2', t3'] ⋆ (array64 (scr + 1024#64) soaAll ⋆
        (region scr 768 ⋆ region (scr + 800#64) 224 ⋆ Rem ⋆ R))) m' := by
      unfold SAllM at hm'; simp only [bvp_arr64_eq]; framecalc using hm'
    have hB := sep_mono (fun _ h => array64_to_region_len (n := 4) rfl (by decide) h) hA
    change (region (scr + 768#64) 32 ⋆ _) m' at hB
    have hC : (array64 (scr + 1024#64) soaAll ⋆ (region scr 768 ⋆ region (scr + 768#64) 32 ⋆
        region (scr + 800#64) 224 ⋆ Rem ⋆ R)) m' := by framecalc using hB
    have hD := sep_mono (fun _ h => array64_to_region_len hallL (by omega) h) hC
    change (region (scr + 1024#64) (8 * (6 * cap)) ⋆ _) m' at hD
    rw [show 8 * (6 * cap) = 48 * cap by omega] at hD; dsimp only [Rem] at hD
    have hE : (((region scr 768 ⋆ region (scr + 768#64) 32) ⋆ region (scr + 800#64) 224) ⋆ (region
      (scr + 1024#64) (48 * cap) ⋆ region (scr + 1024#64 + BitVec.ofNat 64 (48 * cap)) (swLen - 1024
      - 48 * cap)) ⋆
        TailReg ⋆ R) m' := by framecalc using hD
    rw [region_merge_of_sum rfl (show 768 + 32 = 800 from rfl) (by decide),
      region_merge_of_sum rfl (show 800 + 224 = 1024 from rfl) (by decide), region_merge_of_sum rfl
        (show 48 * cap + (swLen - 1024 - 48 * cap) = swLen - 1024 by omega) (by omega)] at hE
    have hF : (((region scr 1024 ⋆ region (scr + 1024#64) (swLen - 1024)) ⋆ TailReg) ⋆ R) m' :=
      by framecalc using hE
    rw [region_merge_of_sum rfl (show 1024 + (swLen - 1024) = swLen by omega) (by omega)] at hF
    dsimp only [TailReg] at hF
    rwa [region_merge_of_sum rfl (show swLen + (rS - swLen) = rS by omega) (by omega)] at hF
  refine ⟨hfit1, hfit2, t0, t1, t2, t3, soa1, soa2, Rem, hsoa1L, hsoa2L,
    by unfold SPairM; dsimp only [Rem]; framecalc using hm5, ?_, hmergeAll⟩
  intro t0' t1' t2' t3' soa1' soa2' m' hs1' hs2' hm'
  refine hmergeAll t0' t1' t2' t3' (soa1' ++ soa2') m' (by simp [hs1', hs2']; omega) ?_
  have h1 := bv_merge_soa hs1' (m := m') (R := region scr 768 ⋆ array (t := i64) (scr + 768#64)
    [t0', t1', t2', t3'] ⋆ region (scr + 800#64) 224 ⋆ Rem ⋆ R)
    (by unfold SPairM at hm'; framecalc using hm')
  unfold SAllM; framecalc using h1
private theorem and_ff32 (x : BitVec 64) : (x &&& (255 : Val i64)).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_and, show (255 : Val i64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]; omega
private theorem arr64_sp2 (p : BitVec 64) (ws : List (BitVec 64)) (a b c : Nat) (hab : a ≤ b) (hbc :
    b ≤ c) (hc : c ≤ ws.length) (_hfit : 8 * ws.length < 2 ^ 64) : array (t := i64) p ws = (array (t
    := i64) (p + BitVec.ofNat 64 (8 * a)) ((ws.drop a).take (b - a)) ⋆ array (t := i64) (p +
    BitVec.ofNat 64 (8 * b)) ((ws.drop b).take (c - b)) ⋆ (array (t := i64) p (ws.take a) ⋆ array (t
    := i64) (p + BitVec.ofNat 64 (8 * c)) (ws.drop c))) := by
  have hsplit : ws = ws.take a ++ (((ws.drop a).take (b - a) ++
      (ws.drop b).take (c - b)) ++ ws.drop c) := by
    conv => lhs; rw [← List.take_append_drop a ws]
    congr 1; conv => lhs; rw [← List.take_append_drop (b - a) (ws.drop a)]
    rw [List.drop_drop, show a + (b - a) = b by omega]
    conv => lhs; rhs; rw [← List.take_append_drop (c - b) (ws.drop b)]
    rw [List.drop_drop, show b + (c - b) = c by omega, List.append_assoc]
  have hl1 : (ws.take a).length = a := List.length_take_of_le (by omega)
  have hl2 : ((ws.drop a).take (b - a)).length = b - a := by
    rw [List.length_take, List.length_drop]; omega
  have hl3 : ((ws.drop b).take (c - b)).length = c - b := by
    rw [List.length_take, List.length_drop]; omega
  conv => lhs; rw [hsplit]
  rw [array_append, array_append, array_append, List.length_append, hl1, hl2, hl3]
  have hadd : ∀ x y z, x + y = z → p + BitVec.ofNat 64 (8 * x) +
      BitVec.ofNat 64 ((Ty.bytes i64) * y) = p + BitVec.ofNat 64 (8 * z) := fun x y z hxyz => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (p + BitVec.ofNat 64 ·) (by change 8 * x + 8 * y = 8 * z; omega)
  rw [show (Ty.bytes i64) * a = 8 * a from rfl, hadd a (b - a) b (by omega),
    hadd a (b - a + (c - b)) c (by omega)]
  funext m; exact propext ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
private theorem evSop_app {w : Nat} (env : Nat → BitVec w) (xs ys : List (List BvTerm × List
    BvTerm)) : evalSop env (xs ++ ys) = evalSop env xs + evalSop env ys := by induction xs with
  | nil => simp [evalSop]
  | cons p rest ih => rcases p with ⟨a, b⟩; simp [evalSop, ih, BitVec.add_assoc]
private def WMem (iPtr cPtr wPtr wLen : BitVec 64) (in0 cert : List UInt8) (p : Prob) (c : Cert) (ws
  : CpcWork) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
bytes iPtr in0 ⋆ bytes cPtr cert ⋆ CpcWork.At wPtr wl (wLen.toNat - wl.scratchOff) ws ⋆ F
private def CpcRws (wPtr : BitVec 64) (wl : WorkLayout) (ws : CpcWork) : Mem 64 → Prop := array (t
  := i32) (wPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (wPtr + BitVec.ofNat 64
  wl.scopeOff) ws.scope ⋆ array (t := i32) (wPtr + BitVec.ofNat 64 wl.markOff) ws.mark
private theorem soa_ctx {wfMode : WfMode} {iPtr iL cPtr cL wPtr wLen : BitVec 64} {in0 cert : List
    UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aSy : Array (SymKind ×
    FunSig)} {aN : Array ValidNodeInfo} {ws : CpcWork} (hctx : RawDagCtx wfMode iPtr cPtr in0 cert p
    rom c aS aSy aN) (hwFit : wPtr.toNat + wLen.toNat < 2 ^ 64) (hwL : (computeWorkLayout
    p.header.nNodes.toNat c.header).totalBytes ≤ wLen.toNat) (hstEq : ws.state = mkExpectedCpcState
    iPtr iL cPtr cL wPtr wLen p c ws.state.cur_depth) :
    let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
RawDagFramed true iPtr in0 cPtr cert ∧ cPtr.toNat + cert.length < 2 ^ 64 ∧ rawNodeBound true in0
    cert = d.nNodes ∧ wl.scratchOff ≤ wLen.toNat ∧ (wPtr + BitVec.ofNat 64 wl.scratchOff).toNat +
    (wLen.toNat - wl.scratchOff) < 2 ^ 64 ∧ ws.state.in0_ptr = iPtr ∧ ws.state.cert_ptr = cPtr ∧
    ws.state.work_len = wLen ∧ ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by
  dsimp only
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _, _, _,
    _, _, _, _, _⟩
  have hdag : RawDagFramed true iPtr in0 cPtr cert := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨_, hcF, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  have hwp := workLayout_props p.header.nNodes.toNat c.header (Nat.lt_trans htotNBnd (by decide))
  have hsLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ wLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwL
  exact ⟨hdag, hcF,
    by unfold rawNodeBound; dsimp [DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC],
    hsLe, by rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl⟩
private def mkPre (wp0 : Val i64) (tail : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64]
  := .let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 40, ())) fun p1 => .load i64 (Arg.var p1.fst) fun
  ld0 => .let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 72, ())) fun p2 => .load i64 (Arg.var p2.fst)
  fun ld1 => .let_ (Op.mk (.sub i64) (Arg.var ld0, Arg.var ld1, ())) fun p3 => .let_ (Op.mk (.lshr
  i64) (Arg.var p3.fst, Arg.imm 3, ())) fun p4 => .let_ (Op.mk (.shl i64) (Arg.var p4.fst, Arg.imm
  3, ())) fun p5 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun q => .let_ (Op.mk (.cmp .ult
  i64 .bool (by decide)) (Arg.var q.fst, Arg.imm 1088, ())) fun c1 => .jnz (Arg.var c1.fst) (.ret
  (Arg.imm 0, ())) (tail q)) Blocks.nil) (fun Jsw => .let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
  (Arg.var p5.fst, Arg.imm 1073741824, ())) fun c0 => .jnz (Arg.var c0.fst) (.jump Jsw.fst (Arg.imm
  1073741824, ())) (.jump Jsw.fst (Arg.var p5.fst, ())))
private theorem wp_soa_pre {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {wfMode : WfMode}
    {iPtr iL cPtr cL wPtr wLen : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c
    : Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} {ws :
    CpcWork} {F : Mem 64 → Prop} {tail : Tup Val [i64] → Expr Val Cont [i64]} (hctx : RawDagCtx
    wfMode iPtr cPtr in0 cert p rom c aS aSy aN) (hwFit : wPtr.toNat + wLen.toNat < 2 ^ 64) (hwL :
    (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ wLen.toNat) (hstEq : ws.state =
    mkExpectedCpcState iPtr iL cPtr cL wPtr wLen p c ws.state.cur_depth) (hm : WMem iPtr cPtr wPtr
    wLen in0 cert p c ws F m) (hr0M : Q (0#64, ()) m) (hTail : ∀ (swB : BitVec 64), swB.toNat ≤
    wLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff → swB.toNat ≤
    0x40000000 → 1088 ≤ swB.toNat → wp Γ Q X (tail (swB, ())) m) : wp Γ Q X (mkPre wPtr tail) m :=
    by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header; let rS := wLen.toNat - wl.scratchOff
  obtain ⟨_, _, _, hsLe, _, _, _, hsWL, hsSO⟩ := soa_ctx hctx hwFit hwL hstEq
  have hmSt : (bytes wPtr ws.state.toBytes ⋆ (region (wPtr + BitVec.ofNat 64 wl.scratchOff) rS ⋆
      CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F)) m := by
    have h1 := hm; unfold WMem at h1; rw [bvp_workAt_eq] at h1
    exact sep_cast h1 (by unfold CpcRws; dsimp only [wl, rS]; ac_rfl)
  unfold mkPre; c0s
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  rw [hsWL]; c0s
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  rw [hsSO]; c0_hstraight
  have hrawSw : (((wLen - BitVec.ofNat 64 wl.scratchOff) >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat
    3 : Nat)).toNat = (rS / 8) * 8 := bvp_rawSw_nat hsLe
  refine wp_join_state (fun sw : BitVec 64 => (sw, ())) (fun sw m' => m' = m ∧ sw.toNat ≤ rS ∧
    sw.toNat ≤ 0x40000000) (fun _ swB m' ⟨hm', hswR, hsw32⟩ => ?_)
    (fun Jsw hJsw => by
      refine wp_jnz_split'
        (fun hgtB => by
          c0fg
          have h : (0x40000000#64 : BitVec 64).ult (((wLen - BitVec.ofNat 64 wl.scratchOff) >>>
              (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = true := by
            dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hgtB; exact hgtB
          rw [BitVec.ult, decide_eq_true_eq, hrawSw] at h
          exact hJsw 0x40000000#64 m ⟨rfl, by dsimp [rS] at h ⊢; omega, Nat.le_refl _⟩)
        (fun hleB => by
          c0fg
          have h : (0x40000000#64 : BitVec 64).ult (((wLen - BitVec.ofNat 64 wl.scratchOff) >>>
              (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = false := by
            dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hleB; exact hleB
          rw [BitVec.ult, decide_eq_false_iff_not, hrawSw] at h
          exact hJsw _ m ⟨rfl, by rw [hrawSw]; omega, by rw [hrawSw]; exact Nat.le_of_not_lt h⟩))
  subst m'; (try dsimp only [Blocks.get]); c0_hstraight; wjz0 hr0M (fun hswGeB => ?_)
  have hswGe : 1088 ≤ swB.toNat := by
    have h : ¬ swB.toNat < 1088 := by dsimp [Arg.val] at hswGeB; simpa [BitVec.ult] using hswGeB
    omega
  exact hTail swB hswR hsw32 hswGe
private def mkAcc1 (wp0 swB nvVar vmPtr : Val i64) (t1 : Val i32) (tail : Tup Val [i64] → Tup Val
  [i64] → Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] := .let_ (Op.mk (.add i64)
  (Arg.var wp0, Arg.imm 72, ())) fun p0 => .load i64 (Arg.var p0.fst) fun ld => .let_ (Op.mk (.add
  i64) (Arg.var wp0, Arg.var ld, ())) fun pScr => .let_ (Op.mk (.sub i64) (Arg.var swB, Arg.imm
  1024, ())) fun p1 => .let_ (Op.mk (.lshr i64) (Arg.var p1.fst, Arg.imm 6, ())) fun pCap => .let_
  (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var pCap.fst, Arg.imm 0, ())) fun p3 => .jnz (Arg.var
  p3.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var pCap.fst,
  Arg.imm 1073741824, ())) fun p4 => .jnz (Arg.var p4.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk
  (.add i64) (Arg.var pScr.fst, Arg.imm 768, ())) fun p5 => .let_ (Op.mk (.sext 32 64) (Arg.imm 3,
  ())) fun p6 => .let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 8, ())) fun p7 => .let_ (Op.mk
  (.add i64) (Arg.var p5.fst, Arg.var p7.fst, ())) fun p8 => .store (t := i64) (Arg.imm 0) (Arg.var
  p8.fst) (.let_ (Op.mk (.shl i64) (Arg.var pCap.fst, Arg.imm 32, ())) fun p9 => .let_ (Op.mk (.or
  i64) (Arg.var nvVar, Arg.var p9.fst, ())) fun p10 => .call (as := [i64, i32, i64, i64, i64, i64])
  (bs := [i64]) "cpc_bv_accum_expr" (Arg.var wp0, Arg.var t1, Arg.imm 1, Arg.var vmPtr, Arg.var
  p10.fst, Arg.var pScr.fst, ()) fun p11 => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var
  p11.fst, Arg.imm 18446744073709551615, ())) fun p12 => .jnz (Arg.var p12.fst) (.ret (Arg.imm 0,
  ())) (tail pScr pCap p11))))
private theorem wp_soa_acc1 {Γ : Env} {Q : Post [i64]} {X : XPost} {mA : Mem 64} (hAcc : Γ.Has
    "cpc_bv_accum_expr" cpcBvAccumExprSpec) {wfMode : WfMode} {iPtr iL cPtr cL wPtr wLen swB vmPtr
    nvAndW : BitVec 64} {t1 : BitVec 32} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c :
    Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} {ws :
    CpcWork} {vmO : Nat} {F : Mem 64 → Prop} {tail : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
    Expr Val Cont [i64]} (hctx : RawDagCtx wfMode iPtr cPtr in0 cert p rom c aS aSy aN) (hwFit :
    wPtr.toNat + wLen.toNat < 2 ^ 64) (hwL : (computeWorkLayout p.header.nNodes.toNat
    c.header).totalBytes ≤ wLen.toNat) (hstEq : ws.state = mkExpectedCpcState iPtr iL cPtr cL wPtr
    wLen p c ws.state.cur_depth) (hw : ValidWidth ((nvAndW >>> 8) &&& 0xFF#64).toNat) (hvmP : vmPtr
    = cPtr + BitVec.ofNat 64 vmO) (hvmO : RawBvpVmapOk ⟨p, c⟩ cert vmO (nvAndW &&& 0xFF#64).toNat
    ((nvAndW >>> 8) &&& 0xFF#64).toNat) (ht1Lt : t1.toNat < (⟨p, c⟩ : DagView).nNodes) (ht1Sort :
    (⟨p, c⟩ : DagView).nodeSortExt t1.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat) (hswR :
    swB.toNat ≤ wLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) (hsw32 :
    swB.toNat ≤ 0x40000000) (hswGe : 1088 ≤ swB.toNat) (hmA : WMem iPtr cPtr wPtr wLen in0 cert p c
    ws F mA) (hr0 : ∀ m', WMem iPtr cPtr wPtr wLen in0 cert p c ws F m' → Q (0#64, ()) m') (hTail :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let scr := wPtr + BitVec.ofNat 64 wl.scratchOff
    let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
    let Rrest := bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert
      ⋆ F
    let Inv := WMem iPtr cPtr wPtr wLen in0 cert p c ws F
0 < cB.toNat → cB.toNat < 2 ^ 30 → scr.toNat + 1024 + 24 * cB.toNat < 2 ^ 64 → (scr + 1024#64).toNat
    + 24 * cB.toNat < 2 ^ 64 → ∀ (r1 t0' t1' t2' al' : BitVec 64) (soa1' soa2 : List (BitVec 64))
    (Rem : Mem 64 → Prop) (m1 : Mem 64), r1 = al' → r1.toNat ≤ cB.toNat → soa1'.length = 3 *
    cB.toNat → soa2.length = 3 * cB.toNat → SUnPair scr cB.toNat Rem Rrest Inv → SUnAll scr cB.toNat
    Rem Rrest Inv → SPairM scr cB.toNat t0' t1' t2' al' soa1' soa2 Rem Rrest m1 → (∀ val : Nat →
    BitVec ((nvAndW >>> 8) &&& 0xFF#64).toNat, IsBvHom ⟨p, c⟩ ((nvAndW >>> 8) &&& 0xFF#64).toNat val
    → evalPoly (fun v => val ((auxVmapTids (cert.drop vmO) 0 (nvAndW &&& 0xFF#64).toNat).getD v
    0).toNat) (termsSlice soa1' cB.toNat 0 r1.toNat) = val t1.toNat) → wp Γ Q X (tail (scr, ()) (cB,
    ()) (r1, ())) m1) : wp Γ Q X (mkAcc1 wPtr swB (nvAndW &&& (255 : Val i64)) vmPtr t1 tail) mA :=
    by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let rS := wLen.toNat - wl.scratchOff; let scr := wPtr + BitVec.ofNat 64 wl.scratchOff
  let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  let Rrest : Mem 64 → Prop :=
    bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F
  obtain ⟨_, _, _, _, hsF, _, _, _, hsSO⟩ := soa_ctx hctx hwFit hwL hstEq
  have hmUnp : (bytes wPtr ws.state.toBytes ⋆ region scr rS ⋆ CpcRws wPtr wl ws ⋆
      bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F) mA := by
    have h1 := hmA; unfold WMem at h1; rw [bvp_workAt_eq] at h1
    exact sep_cast h1 (by unfold CpcRws; dsimp only [scr, wl, rS]; ac_rfl)
  have hmSt : (bytes wPtr ws.state.toBytes ⋆ (region scr rS ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆
    bytes cPtr cert ⋆ F)) mA := sep_cast hmUnp (by ac_rfl)
  have repW : ∀ {m' : Mem 64}, (region scr rS ⋆ Rrest) m' → WMem iPtr cPtr wPtr wLen in0 cert p c ws
    F m' := by
    intro m' hm'; unfold WMem; rw [bvp_workAt_eq]
    exact sep_cast hm' (by dsimp only [scr, Rrest, wl, rS]; unfold CpcRws; ac_rfl)
  unfold mkAcc1; c0s
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  rw [hsSO]; c0_hstraight; wjz0 (hr0 mA hmA) (fun hcapNe0B => ?_)
  c0_hstraight; wjz0 (hr0 mA hmA) (fun hcapLt30B => ?_)
  let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
  have hcapEq : cB.toNat = (swB.toNat - 1024) / 64 := bvp_cap_sw hswGe
  have hcP : 0 < cB.toNat := Nat.pos_of_ne_zero fun hz =>
    beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hcapNe0B; exact hcapNe0B) (BitVec.eq_of_toNat_eq
      (show cB.toNat = (0#64).toNat from hz))
  have hc30 : cB.toNat < 2 ^ 30 := by
    have h : ¬ 0x40000000 ≤ cB.toNat := by
      dsimp [Arg.val] at hcapLt30B; simpa [BitVec.ule, cB] using hcapLt30B
    omega
  obtain ⟨hfit1, hfit2, t0, t1v, t2v, t3v, soa1, soa2, Rem, hs1L, hs2L, hmCarv, hUP, hUA⟩ :=
    bv_carve_soa hsF hswR hswGe hsw32 hcapEq (m := mA) (R := Rrest) (sep_cast hmUnp
    (by dsimp only [Rrest]; ac_rfl))
  have hmTmpM : (array (t := i64) (scr + 768#64) [t0, t1v, t2v, t3v] ⋆ (region scr 768 ⋆
      region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soa1 ⋆ array (t := i64)
        (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆ Rem ⋆ Rrest)) mA :=
    by unfold SPairM at hmCarv; framecalc using hmCarv
  c0s; refine bvp_wp_st64 (scr + 768#64) 3 (by simp) hmTmpM (by dsimp [Arg.val, scr]; rfl)
    fun m0 hm0 => ?_
  change (array (t := i64) (scr + 768#64) [t0, t1v, t2v, 0#64] ⋆ _) m0 at hm0
  let nvB := nvAndW &&& (255 : Val i64)
  have hpk := bvp_pk_nv_cap (lo := nvB) (hi := cB) (and_ff32 _) (by omega)
  have hmAcc : (bytes iPtr in0 ⋆ bytes cPtr cert ⋆ bytes wPtr ws.state.toBytes ⋆ region scr 768 ⋆
    array (t := i64) (scr + 768#64) [t0, t1v, t2v, 0#64] ⋆ region (scr + 800#64) 224 ⋆
    array (t := i64) (scr + 1024#64) soa1 ⋆ (array (t := i64)
      (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆ Rem ⋆ CpcRws wPtr wl ws ⋆ F)) m0 :=
    by dsimp only [Rrest] at hm0; framecalc using hm0
  c0call hAcc
  refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws.state, vmO, w,
    t0, t1v, t2v, 0#64, soa1, _, hctx, hstEq, hw, hvmP, by rw [hpk.1]; exact hvmO, ht1Lt, ht1Sort,
    by rw [hpk.2]; exact hcP, by rw [hpk.2]; exact hc30, by rw [hpk.2]; exact hs1L,
    Nat.zero_le _, by rw [hpk.2]; exact hfit1, hmAcc, ?_⟩
  intro r1 t0' t1' t2' al' soa1' m1 hs1' hm1 haOk; rw [hpk.2] at hs1'; dsimp only; c0_hstraight
  have hm1Pair : SPairM scr cB.toNat t0' t1' t2' al' soa1' soa2 Rem Rrest m1 :=
    by unfold SPairM; dsimp only [Rrest, scr]; framecalc using hm1
  refine wp_jnz_split'
    (fun _ => by c0f; exact hr0 m1 (repW (hUP t0' t1' t2' al' soa1' soa2 m1 hs1' hs2L hm1Pair)))
    (fun hr1NeB => ?_)
  obtain ⟨hr1Al, _, hr1Le, hev1⟩ :=
    haOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hr1NeB; exact hr1NeB))
  rw [hpk.2] at hr1Le
  refine hTail hcP hc30 hfit1 hfit2 r1 t0' t1' t2' al' soa1' soa2 Rem m1 hr1Al hr1Le hs1' hs2L (fun
    a b c0 d0 s1 s2 mx h1 h2 hmx => repW (hUP a b c0 d0 s1 s2 mx h1 h2 hmx)) (fun a b c0 d0 sAll mx
    hAll hmx => repW (hUA a b c0 d0 sAll mx hAll hmx)) hm1Pair fun val hHom => ?_
  have h1 := hev1 val hHom; rw [hpk.1, hpk.2] at h1
  dsimp only [nvB] at h1; rw [show (255 : Val i64) = 0xFF#64 from rfl] at h1
  change evalPoly _ (termsSlice soa1' cB.toNat 0 r1.toNat) = evalPoly _ (termsSlice soa1 cB.toNat 0
    0) + (1#64).truncate w * val t1.toNat at h1
  rwa [show termsSlice soa1 cB.toNat 0 0 = [] from rfl, evalPoly_nil, BitVec.zero_add, truncate_one
    (validWidth_pos hw), BitVec.one_mul] at h1
private theorem wp_soa_sz {Γ : Env} {Q : Post [i64]} {X : XPost} {mCur : Mem 64} (hSort : Γ.Has
    "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec) {scr soaPtr cB aB mBv
    : BitVec 64} {w : Nat} {t0' t1' t2' al' : BitVec 64} {sC soa2 : List (BitVec 64)} {Rem Rrest
    InvMem : Mem 64 → Prop} (hw : ValidWidth w) (hmE : mBv = widthMask w) (hsoaPtr : soaPtr = scr +
    1024#64) (hc30 : cB.toNat < 2 ^ 30) (haccLe : aB.toNat ≤ cB.toNat) (hsoa1L : sC.length = 3 *
    cB.toNat) (hs2L : soa2.length = 3 * cB.toNat) (hUA : SUnAll scr cB.toNat Rem Rrest InvMem)
    (hmCur : SPairM scr cB.toNat t0' t1' t2' al' sC soa2 Rem Rrest mCur) (hDone : ∀ (rc : BitVec 64)
    (m3 : Mem 64), (rc = 0#64 ∨ rc = 1#64) → InvMem m3 → (rc = 1#64 → ∀ env : Nat → BitVec w,
    evalPoly env (termsSlice sC cB.toNat 0 aB.toNat) = 0#w) → Q (rc, ()) m3) : wp Γ Q X (.call (as
    := [i64, i64, i64]) (bs := [i64]) "bvpoly_sort" (Arg.var soaPtr, Arg.var cB, Arg.var aB, ()) fun
    _ => .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bvpoly_check_zero" (Arg.var soaPtr,
    Arg.var cB, Arg.var aB, Arg.var mBv, ()) fun r => .ret (Arg.var r.fst, ())) mCur := by
  subst hsoaPtr; unfold SPairM at hmCur
  have hmSort : (array (t := i64) (scr + 1024#64) (sC ++ soa2) ⋆ (region scr 768 ⋆ array (t := i64)
    (scr + 768#64) [t0', t1', t2', al'] ⋆ region (scr + 800#64) 224 ⋆ Rem ⋆ Rrest)) mCur :=
    bv_merge_soa hsoa1L (by framecalc using hmCur)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSort
  refine ⟨sC ++ soa2, _, hmSort, by simp [hsoa1L, hs2L]; omega, haccLe, hc30, ?_⟩
  intro soaS m3 hsoaSL hperm hm3
  have hsoaSL' : soaS.length = 6 * cB.toNat := by rw [List.length_append] at hsoaSL; omega
  c0call hZero; refine ⟨soaS, w, _, hm3, by omega, haccLe, hc30, hw, hmE, ?_⟩
  intro rc h01 hzeroOk; dsimp only; c0f
  refine hDone rc m3 h01 (hUA t0' t1' t2' al' soaS m3 hsoaSL'
    (by unfold SAllM; framecalc using hm3)) fun hrc1 env => ?_
  have h0 := hzeroOk hrc1 env
  rwa [evalPoly_perm _ hperm, ts_app_l sC soa2 cB.toNat aB.toNat hsoa1L haccLe] at h0
private def mkNSZ (scrV capV accV pPtr maskV : Val i64) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (Arg.var scrV, Arg.imm 1024, ())) fun p13 =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_neg_poly_acc"
    (Arg.var pPtr, Arg.var p13.fst, Arg.var capV, Arg.var accV, ()) fun p14 =>
  .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
    (Arg.var p14.fst, Arg.imm 18446744073709551615, ())) fun p15 =>
  .jnz (Arg.var p15.fst) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var scrV, Arg.imm 1024, ())) fun p16 =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_sort"
        (Arg.var p16.fst, Arg.var capV, Arg.var p14.fst, ()) fun _ =>
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bvpoly_check_zero"
        (Arg.var p16.fst, Arg.var capV, Arg.var p14.fst, Arg.var maskV, ()) fun r =>
      .ret (Arg.var r.fst, ()))
private theorem wp_soa_nsz {Γ : Env} {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    (hNeg : Γ.Has "cpc_bv_neg_poly_acc" cpcBvNegPolyAccSpec)
    (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec)
    {cPtr pPtr scr cB aB mBv : BitVec 64} {cert : List UInt8} {pO w : Nat} {pWs soa1' soa2 : List
    (BitVec 64)} {poly : List BvTerm} {t0' t1' t2' al' : BitVec 64} {Rem RnoC Rrest InvMem : Mem
    64 → Prop} (hR : Rrest = (bytes cPtr cert ⋆ RnoC)) (hcF : cPtr.toNat + cert.length < 2 ^ 64)
    (hpP : pPtr = cPtr + BitVec.ofNat 64 pO) (hpB : pO + 8 * pWs.length ≤ cert.length) (hbo :
    bytesOf (t := i64) pWs = (cert.drop pO).take (8 * pWs.length))
    (hparse : parsePolyAt pWs 0 = some (poly, pWs.length)) (hw : ValidWidth w)
    (hmE : mBv = widthMask w) (hcP : 0 < cB.toNat) (hc30 : cB.toNat < 2 ^ 30)
    (hfit2 : (scr + 1024#64).toNat + 24 * cB.toNat < 2 ^ 64) (haccLe : aB.toNat ≤
    cB.toNat) (hs1' : soa1'.length = 3 * cB.toNat) (hs2L : soa2.length = 3 * cB.toNat) (hr0 : ∀ m',
    InvMem m' → Q (0#64, ()) m') (hUP : SUnPair scr cB.toNat Rem Rrest InvMem) (hUA : SUnAll scr
    cB.toNat Rem Rrest InvMem) (hm1 : SPairM scr cB.toNat t0' t1' t2' al' soa1' soa2 Rem Rrest m1)
    (hDone : ∀ (rc : BitVec 64) (m3 : Mem 64), (rc = 0#64 ∨ rc = 1#64) → InvMem m3 → (rc = 1#64 → ∀
    env : Nat → BitVec w, evalPoly env (termsSlice soa1' cB.toNat 0 aB.toNat) = evalPoly env poly) →
    Q (rc, ()) m3) : wp Γ Q X (mkNSZ scr cB aB pPtr mBv) m1 := by
  unfold mkNSZ; unfold SPairM at hm1; rw [hR] at hm1
  have hmNeg : (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) soa1' ⋆ (region scr 768 ⋆ array
    (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆ region (scr + 800#64) 224 ⋆ array (t := i64)
    (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆ Rem ⋆ RnoC)) m1 :=
    by framecalc using hm1
  c0call hNeg
  refine ⟨cPtr, cert, pO, pWs, soa1', poly, _, hcF, hpP, hpB, hbo, hparse, hcP, hc30, hs1',
    haccLe, hfit2, hmNeg, ?_⟩
  intro r2 soa1'' m2 hs1'' hm2 hnOk; dsimp only; c0_hstraight
  have hm2P : SPairM scr cB.toNat t0' t1' t2' al' soa1'' soa2 Rem Rrest m2 :=
    by unfold SPairM; rw [hR]; framecalc using hm2
  refine wp_jnz_split'
    (fun _ => by c0f; exact hr0 m2 (hUP t0' t1' t2' al' soa1'' soa2 m2 hs1'' hs2L hm2P))
    (fun hr2NeB => ?_)
  obtain ⟨_, hr2Le, hev2⟩ :=
    hnOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hr2NeB; exact hr2NeB))
  c0_hstraight; refine wp_soa_sz hSort hZero hw hmE rfl hc30 hr2Le hs1'' hs2L hUA hm2P fun rc m3
    h01 hm3 hzero => hDone rc m3 h01 hm3 fun hrc1 env => ?_
  have h0 := hzero hrc1 env; rw [hev2 w (validWidth_le64 hw)] at h0; exact eq_of_sub0 h0
public theorem cpc_bv_check_poly_match_wp (Γ : Env) (hMask : Γ.Has "bvpoly_width_mask"
    widthMaskSpec) (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero"
    checkZeroSpec) (hAcc : Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec) (hNeg : Γ.Has
    "cpc_bv_neg_poly_acc" cpcBvNegPolyAccSpec) : ∀ xs m Q X, cpcBvCheckPolyMatchSpec xs m Q X →
    Func.wp Γ cpc_bv_check_poly_match_body xs m Q X := by
  rintro ⟨wPtr, tid, vmPtr, nvAndW, pPtr, ⟨⟩⟩ m Q X ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert,
    p, rom, c, aS, aSy, aN, ws, vmO, pO, pWs, poly, F, hctx, hwFit, hwL, hstEq, hw, hvmP, hvmO,
    htLt, htS, hpP, hpB, hbo, hparse, hm, hQ⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  have hr0 : ∀ m', WMem iPtr cPtr wPtr wLen in0 cert p c ws F m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  obtain ⟨_, hcF, _, _, _, _, _, _, _⟩ := soa_ctx hctx hwFit hwL hstEq
  unfold Func.wp cpc_bv_check_poly_match_body
  refine wp_soa_pre hctx hwFit hwL hstEq hm (hr0 m hm) fun swB hswR hsw32 hswGe => ?_
  c0call hMask; intro mBv hmaskOk; dsimp only; c0_hstraight; wjz0 (hr0 m hm) (fun hmNB => ?_)
  have hmE : mBv = widthMask w :=
    (hmaskOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hmNB; exact hmNB))).2
  refine wp_soa_acc1 hAcc hctx hwFit hwL hstEq hw hvmP hvmO htLt htS hswR hsw32 hswGe hm hr0 fun
    hcP hc30 _ hfit2 r1 t0' t1' t2' al' soa1' soa2 Rem m1 _ hr1Le hs1' hs2L hUP hUA hm1 hev1 => ?_
  refine wp_soa_nsz hNeg hSort hZero (RnoC := bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆
    bytes iPtr in0 ⋆ F) (by ac_rfl) hcF hpP hpB hbo hparse hw hmE hcP hc30 hfit2 hr1Le hs1' hs2L
    hr0 hUP hUA hm1 fun rc m3 h01 hm3 hok => hQ rc m3 h01 hm3 fun hrc1 val hHom => ?_
  rw [← hev1 val hHom]; exact hok hrc1 _
public theorem cpc_bv_check_diff_eq_wp (Γ : Env) (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec) (hAcc :
    Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec) (hNeg : Γ.Has "cpc_bv_neg_poly_acc"
    cpcBvNegPolyAccSpec) : ∀ xs m Q X, cpcBvCheckDiffEqSpec xs m Q X → Func.wp Γ
    cpc_bv_check_diff_eq_body xs m Q X := by
  rintro ⟨wPtr, t1t2, vmPtr, nvAndW, pPtr, ⟨⟩⟩ m Q X ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert,
    p, rom, c, aS, aSy, aN, ws, vmO, pO, pWs, poly, F, hctx, hwFit, hwL, hstEq, hw, hvmP, hvmO,
    ht1Lt, ht2Lt, ht1Sort, ht2Sort, hpP, hpB, hbo, hparse, hm, hQ⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let scr := wPtr + BitVec.ofNat 64 wl.scratchOff; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  have hr0 : ∀ m', WMem iPtr cPtr wPtr wLen in0 cert p c ws F m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  obtain ⟨_, hcF, _, _, _, _, _, _, _⟩ := soa_ctx hctx hwFit hwL hstEq
  unfold Func.wp cpc_bv_check_diff_eq_body
  refine wp_soa_pre hctx hwFit hwL hstEq hm (hr0 m hm) fun swB hswR hsw32 hswGe => ?_
  c0call hMask; intro mBv hmaskOk; dsimp only; c0_hstraight; wjz0 (hr0 m hm) (fun hmNB => ?_)
  have hmE : mBv = widthMask w :=
    (hmaskOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hmNB; exact hmNB))).2
  refine wp_soa_acc1 hAcc hctx hwFit hwL hstEq hw hvmP hvmO ht1Lt ht1Sort hswR hsw32 hswGe hm hr0
    fun hcP hc30 hfit1 hfit2 r1 t0' t1' t2' al1 soa1' soa2 Rem m1 hr1Al hr1Le hs1' hs2L hUP hUA hm1
    hev1 => ?_
  let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
  have hpk := bvp_pk_nv_cap (lo := nvAndW &&& (255 : Val i64)) (hi := cB) (and_ff32 _)
    (Nat.lt_trans hc30 (by decide))
  have hm1Acc : (bytes iPtr in0 ⋆ bytes cPtr cert ⋆ bytes wPtr ws.state.toBytes ⋆ region scr 768 ⋆
    array (t := i64) (scr + 768#64) [t0', t1', t2', al1] ⋆ region (scr + 800#64) 224 ⋆
    array (t := i64) (scr + 1024#64) soa1' ⋆ (array (t := i64)
      (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆ Rem ⋆ CpcRws wPtr wl ws ⋆ F)) m1 :=
    by unfold SPairM at hm1; framecalc using hm1
  c0call hAcc
  refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws.state, vmO, w,
    t0', t1', t2', al1, soa1', _, hctx, hstEq, hw, hvmP, by rw [hpk.1]; exact hvmO, ht2Lt,
    ht2Sort, by rw [hpk.2]; exact hcP, by rw [hpk.2]; exact hc30, by rw [hpk.2]; exact hs1',
    by rw [hpk.2, ← hr1Al]; exact hr1Le, by rw [hpk.2]; exact hfit1, hm1Acc, ?_⟩
  intro r2 t0'' t1'' t2'' al2 soa1'' m2 hs1'' hm2 hacc2Ok; rw [hpk.2] at hs1''
  dsimp only; c0_hstraight
  have hm2P : SPairM scr cB.toNat t0'' t1'' t2'' al2 soa1'' soa2 Rem (bytes wPtr ws.state.toBytes ⋆
      CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F) m2 :=
    by unfold SPairM; framecalc using hm2
  refine wp_jnz_split'
    (fun _ => by c0f; exact hr0 m2 (hUP t0'' t1'' t2'' al2 soa1'' soa2 m2 hs1'' hs2L hm2P))
    (fun hr2NeB => ?_)
  obtain ⟨_, _, hr2Le, hev2⟩ :=
    hacc2Ok (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hr2NeB; exact hr2NeB))
  rw [hpk.2] at hr2Le
  refine wp_soa_nsz hNeg hSort hZero (RnoC := bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆
    bytes iPtr in0 ⋆ F) (by ac_rfl) hcF hpP hpB hbo hparse hw hmE hcP hc30 hfit2 hr2Le hs1'' hs2L
    hr0 hUP hUA hm2P fun rc m4 h01 hm4 hok => hQ rc m4 h01 hm4 fun hrc1 val hHom => ?_
  have h2 := hev2 val hHom; rw [hpk.1, hpk.2, ← hr1Al] at h2
  rw [show (255 : Val i64) = 0xFF#64 from rfl] at h2
  change evalPoly _ (termsSlice soa1'' cB.toNat 0 r2.toNat) = evalPoly _ (termsSlice soa1' cB.toNat
    0 r1.toNat) + (0xFFFFFFFFFFFFFFFF#64).truncate w *
    val (BitVec.setWidth 32 (t1t2 >>> 32)).toNat at h2
  rw [hev1 val hHom, truncate_neg_one (validWidth_le64 hw), BitVec.neg_mul, BitVec.one_mul, ←
    BitVec.sub_eq_add_neg] at h2
  rw [← h2]; exact hok hrc1 _
public theorem cpc_bv_check_sop_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hAux64
    : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hMulAcc : Γ.Has "bvpoly_mul_acc" mulAccSpec) (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero :
    Γ.Has "bvpoly_check_zero" checkZeroSpec) (hAcc : Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec)
    (hMatch : Γ.Has "cpc_bv_check_poly_match" cpcBvCheckPolyMatchSpec) : ∀ xs m Q X,
    cpcBvCheckSopSpec xs m Q X → Func.wp Γ cpc_bv_check_sop_body xs m Q X := by
  rintro ⟨wPtr, tid, vmPtr, nvAndW, bpPtr, pCnt, ⟨⟩⟩ m Q X ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0,
    cert, p, rom, c, aS, aSy, aN, ws, vmO, bpOff, endPos, bpWs, prods, F, hctx, hwFit, hwL, hstEq,
    hw, hvmP, hvmO, htLt, htS, hbpPtr, hbpBnd, hbo, hpairs, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let rS := wLen.toNat - wl.scratchOff; let scr := wPtr + BitVec.ofNat 64 wl.scratchOff
  let nVars := (nvAndW &&& 0xFF#64).toNat; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  let stW0 := pCnt &&& 0xFFFFFFFF#64; let cntB := pCnt >>> 32
  let InvMem := WMem iPtr cPtr wPtr wLen in0 cert p c ws F
  have hr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  obtain ⟨hdag, hcF, hnbE, _, _, hstIn0, hstCert, _, _⟩ := soa_ctx hctx hwFit hwL hstEq
  have hmSt : (bytes wPtr ws.state.toBytes ⋆
      (region scr rS ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F)) m := by
    have h1 := hm; rw [bvp_workAt_eq] at h1; exact sep_cast h1 (by unfold CpcRws; ac_rfl)
  have hmC : (bytes cPtr cert ⋆ (bytes iPtr in0 ⋆ CpcWork.At wPtr wl rS ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmBufs : ∀ {mx}, InvMem mx → (cpcBufs true iPtr in0 cPtr cert ⋆
      (CpcWork.At wPtr wl rS ws ⋆ F)) mx := fun hmx => sep_cast hmx
    (by unfold cpcBufs; simp only [↓reduceIte]; dsimp only [InvMem]; unfold WMem; ac_rfl)
  unfold Func.wp cpc_bv_check_sop_body
  refine wp_soa_pre hctx hwFit hwL hstEq hm (hr0 m hm) fun swB hswR hsw32 hswGe => ?_
  c0call hMask; intro mBv hmaskOk; dsimp only; c0_hstraight; wjz0 (hr0 m hm) (fun hmNB => ?_)
  have hmE : mBv = widthMask w := (hmaskOk (beq_eq_false_iff_ne.mp
    (by dsimp [Arg.val] at hmNB; exact hmNB))).2
  c0_hstraight
  refine wp_join_state (fun _ : Unit => ()) (fun _ mA => InvMem mA) (fun _ _ mA hmA => ?_) (fun Jgen
    hJgen => ?_)
  · (try dsimp only [Blocks.get])
    refine wp_soa_acc1 hAcc hctx hwFit hwL hstEq hw hvmP hvmO htLt htS hswR hsw32 hswGe hmA hr0 fun
      _ hc30 _ _ r0 t0' t1' t2' al' soa1_0 soa2 Rem m1 _ hr0Le hs1_0 hs2L hUP hUA hm1 hev0 => ?_
    let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
    let Rloop : Mem 64 → Prop :=
      array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆
      region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
      region (scr + 800#64) 224 ⋆ Rem ⋆ bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆
      bytes iPtr in0 ⋆ F
    obtain ⟨Rcert, hcertArr⟩ := bvp_cert_bp_arr hcF hbpPtr hbpBnd hbo
    let vmT := auxVmapTids (cert.drop vmO) 0 nVars; c0_hstraight
    refine wp_loop_inv (ts := [i64, i64, i64]) (fun (aB, posBv, jBv, ()) ml =>
        jBv.toNat ≤ cntB.toNat ∧ aB.toNat ≤ cB.toNat ∧
        ∃ (done rest : List (List BvTerm × List BvTerm)) (sC : List (BitVec 64)), prods = done ++
          rest ∧ parsePairsAt bpWs (cntB.toNat - jBv.toNat) posBv.toNat = some (rest, endPos) ∧
          sC.length = 3 * cB.toNat ∧ (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) sC ⋆ Rloop)
          ml ∧ ∀ val : Nat → BitVec w, IsBvHom d w val →
            let env := fun v => val (vmT.getD v 0).toNat
            evalPoly env (termsSlice sC cB.toNat 0 aB.toNat) = val tid.toNat - evalSop env done)
      (fun (_, _, jBv, ()) _ => cntB.toNat - jBv.toNat)
      (fun Jl hJl => by
        c0fg
        refine hJl (r0, _, 0#64, ()) m1 ⟨Nat.zero_le _, hr0Le, [], prods, soa1_0, rfl, ?_,
          hs1_0, by unfold SPairM at hm1; dsimp only [Rloop]; framecalc using hm1,
            fun val hHom => ?_⟩
        · change parsePairsAt bpWs (cntB.toNat - 0) (pCnt &&& (4294967295 : Val i64)).toNat = _
          rw [Nat.sub_zero, show (4294967295 : Val i64) = 0xFFFFFFFF#64 from rfl]; exact hpairs
        · dsimp only [evalSop]; rw [BitVec.sub_zero]; exact hev0 val hHom)
      (fun Jl (aB, posBv, jBv, ()) ml ⟨hjLe, haccLe, done, rest, sC, hpEq, hremP, hsoaL, hmL, hevL⟩
        ihL => ?_)
    c0_hstraight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : jBv.toNat < cntB.toNat := by
        dsimp [Arg.val] at hjLtB; simpa [BitVec.ult, cntB] using hjLtB
      rw [show cntB.toNat - jBv.toNat = (cntB.toNat - jBv.toNat - 1) + 1 by omega] at hremP
      obtain ⟨a, b, p2N, p3N, rest', haP, hbP, hrP, hrestEq⟩ := bvp_pairsS_el hremP
      obtain ⟨hp1Lt, _, hp2Def, hp2Le, haS⟩ := bvp_poly_pos_el haP
      obtain ⟨hp2Lt, _, hp3Def, hp3Le, hbS⟩ := bvp_poly_pos_el hbP
      have hsh1 := bvp_shl3_nat (x := posBv) (by omega)
      have hmCL : (bytes cPtr cert ⋆ (array (t := i64) (scr + 1024#64) sC ⋆ Rloop)) ml := sep_cast
        hmL (by ac_rfl)
      c0call hAux64; refine ⟨cPtr, cert, bpOff, _, hbpPtr, hcF, by rw [hsh1]; omega, hmCL, ?_⟩
      dsimp only; let n1Bv := auxRd64 cert (bpOff + (posBv <<< (OfNat.ofNat 3 : Nat)).toNat)
      have hn1Eq : n1Bv = bpWs.getD posBv.toNat 0#64 := by
        dsimp only [n1Bv]; rw [hsh1]; exact bvp_rd64_cert_bo hbo hp1Lt
      let p2Bv := posBv + (1 : Val i64) + (3 : Val i64) * n1Bv
      have hp2Eq : p2Bv.toNat = p2N := by
        dsimp only [p2Bv]; rw [bvp_pos_step (by rw [hn1Eq]; omega), hn1Eq]; omega
      have hsh2 : (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * p2N := by
        rw [bvp_shl3_nat (by rw [hp2Eq]; omega), hp2Eq]
      c0call hAux64; refine ⟨cPtr, cert, bpOff, _, hbpPtr, hcF, by rw [hsh2]; omega, hmCL, ?_⟩
      dsimp only; let n2Bv := auxRd64 cert (bpOff + (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat)
      have hn2Eq : n2Bv = bpWs.getD p2N 0#64 := by
        dsimp only [n2Bv]; rw [hsh2]; exact bvp_rd64_cert_bo hbo hp2Lt
      have hspArr := arr64_sp2 bpPtr bpWs posBv.toNat p2N p3N (by omega) (by omega) hp3Le (by omega)
      have ho1 : bpPtr + posBv * (8 : Val i64) = bpPtr + BitVec.ofNat 64 (8 * posBv.toNat) :=
        by rw [mul8_ofNat (by omega)]
      have ho2 : bpPtr + p2Bv * (8 : Val i64) = bpPtr + BitVec.ofNat 64 (8 * p2N) :=
        by rw [mul8_ofNat (by rw [hp2Eq]; omega), hp2Eq]
      let ws1 := (bpWs.drop posBv.toNat).take (p2N - posBv.toNat)
      let ws2 := (bpWs.drop p2N).take (p3N - p2N)
      have hmMul : (array (t := i64) (bpPtr + posBv * (8 : Val i64)) ws1 ⋆ array (t := i64)
        (bpPtr + p2Bv * (8 : Val i64)) ws2 ⋆ array (t := i64) (scr + 1024#64) sC ⋆
        (array (t := i64) bpPtr (bpWs.take posBv.toNat) ⋆ array (t := i64)
          (bpPtr + BitVec.ofNat 64 (8 * p3N)) (bpWs.drop p3N) ⋆ Rcert ⋆ Rloop)) ml := by
        have h1 := hmL; rw [hcertArr, hspArr] at h1; rw [ho1, ho2]
        dsimp only [ws1, ws2]; framecalc using h1
      c0call hMulAcc
      refine ⟨ws1, ws2, sC, a, b, _, hmMul, haS, hbS,
        by dsimp only [ws1]; rw [List.length_take, List.length_drop]; omega,
        by dsimp only [ws2]; rw [List.length_take, List.length_drop]; omega,
        by dsimp only [cB] at hsoaL ⊢; omega, haccLe, hc30, ?_⟩
      intro rN soaN mN hsoaNL hmN hmOk
      have hmJ : (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) soaN ⋆ Rloop) mN := by
        rw [ho1, ho2] at hmN; rw [hcertArr, hspArr]
        dsimp only [ws1, ws2] at hmN; framecalc using hmN
      dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun _ => by c0f; exact hr0 mN (hUP t0' t1' t2' al' soaN soa2 mN
          (by rw [hsoaNL]; exact hsoaL) hs2L
          (by unfold SPairM; dsimp only [Rloop] at hmJ; framecalc using hmJ)))
        (fun hrNNeB => ?_)
      obtain ⟨_, hrNLe, hevN⟩ :=
        hmOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hrNNeB; exact hrNNeB))
      c0f; let p3Bv := p2Bv + (1 : Val i64) + (3 : Val i64) * n2Bv
      have hp3Eq : p3Bv.toNat = p3N := by
        dsimp only [p3Bv]; rw [bvp_pos_step (by rw [hp2Eq, hn2Eq]; omega), hp2Eq, hn2Eq]; omega
      have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := inc_nat (by omega)
      refine ihL (rN, p3Bv, jBv + 1#64, ()) mN (by dsimp only; rw [hj1]; omega)
        ⟨by rw [hj1]; omega, hrNLe, done ++ [(a, b)], rest', soaN,
          by rw [hpEq, hrestEq, List.append_assoc]; rfl,
          by rw [hj1, hp3Eq, show cntB.toNat - (jBv.toNat + 1) =
            cntB.toNat - jBv.toNat - 1 by omega]; exact hrP,
          by rw [hsoaNL]; exact hsoaL, hmJ, fun val hHom => ?_⟩
      dsimp only; let env := fun v => val (vmT.getD v 0).toNat
      have hne := hevN w (validWidth_le64 hw) env
      change evalPoly env (termsSlice soaN cB.toNat 0 rN.toNat) = evalPoly env (termsSlice sC
        cB.toNat 0 aB.toNat) + (0xFFFFFFFFFFFFFFFF#64).truncate w *
        (evalPoly env a * evalPoly env b) at hne
      rw [hevL val hHom, truncate_neg_one (validWidth_le64 hw), BitVec.neg_mul, BitVec.one_mul, ←
        BitVec.sub_eq_add_neg] at hne
      rw [hne, evSop_app]; dsimp only [evalSop]
      simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    · have hjEq : cntB.toNat = jBv.toNat := by
        have h : ¬ jBv.toNat < cntB.toNat := by
          dsimp [Arg.val] at hjGeB; simpa [BitVec.ult, cntB] using hjGeB
        omega
      rw [hjEq, Nat.sub_self] at hremP
      obtain ⟨rfl, _⟩ := bvp_pairs0_el hremP; rw [List.append_nil] at hpEq; subst hpEq; c0s
      refine wp_soa_sz hSort hZero hw hmE rfl hc30 haccLe hsoaL hs2L hUA
        (by unfold SPairM; dsimp only [Rloop] at hmL; framecalc using hmL) fun rc m3 h01 hm3 hzero
        => hQ rc m3 h01 hm3 fun hrc1 val hHom => ?_
      have h0 := hzero hrc1 (fun v => val (vmT.getD v 0).toNat)
      rw [hevL val hHom] at h0; exact eq_of_sub0 h0
  · refine wp_jnz_split' (fun hcnt1B => ?_) (fun _ => by c0fg; exact hJgen () m hm)
    have hcnt1 : cntB.toNat = 1 := by
      have h : cntB = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hcnt1B; exact hcnt1B)
      rw [h]; rfl
    c0s; refine wp_load_state_0 hmSt rfl ?_; c0s; rw [hstIn0]
    refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_;
      c0s; rw [hstCert]
    obtain ⟨nr, hnr⟩ := bvp_nodeRec?_of_lt htLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx htLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, _, _⟩
    have hchSorts := bvp_ch_sorts hctx htLt hnr; c0call hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact htLt, hmBufs hm, ?_⟩
    obtain ⟨Rnode, hmN⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) (hmBufs hm)
    let raw := rawNodeRec in0 cert tid.toNat
    change (bytes (rawNodeAddr iPtr cPtr in0 cert tid.toNat) raw.toBytes ⋆ Rnode) m at hmN
    dsimp only; c0_hstep_nobound; c0s
    refine wp_load_bytes_off 8 rfl (by decide) hmN (congrArg (_ + ·) rfl) rlen rlen raw.slice_op_ar
      ?_
    c0_hstraight; refine wp_jnz_split' (fun hopMulB => ?_) (fun _ => by c0f; exact hJgen () m hm)
    have hopArEq : raw.op_ar = (BitVec.ofNat 32 NodeOp.bvmul.toUInt16.toNat ||| 0x20000#32) :=
      of_decide_eq_true (by dsimp [Arg.val] at hopMulB; exact hopMulB)
    obtain ⟨har2, hopMul⟩ := bvp_dec_ar_op .inline2 NodeOp.bvmul.toUInt16 harEq hopEq
      (by rw [hopArEq]; decide) (by rw [hopArEq]; decide)
    rcases hchSorts.2 w htS har2 (Or.inr (Or.inr hopMul)) with ⟨h0T, h1T, h0S, h1S⟩
    have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans h0T htLt
    have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans h1T htLt
    have hpairs1 : parsePairsAt bpWs 1 stW0.toNat = some (prods, endPos) := by rwa [← hcnt1]
    obtain ⟨a, b, p2N, p3N, rest0, haP, hbP, hr0P, hpE⟩ := bvp_pairsS_el hpairs1
    obtain ⟨rfl, _⟩ := bvp_pairs0_el hr0P
    obtain ⟨hp1Lt, _, hp2Def, hp2Le, haS⟩ := bvp_poly_pos_el haP
    obtain ⟨_, _, _, hp3Le, hbS⟩ := bvp_poly_pos_el hbP; let stW := pCnt &&& (4294967295 : Val i64)
    have hstWEq : stW = stW0 := rfl
    have hsh1 : (stW <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * stW0.toNat :=
      by rw [hstWEq]; exact bvp_shl3_nat (by omega)
    c0call hAux64; refine ⟨cPtr, cert, bpOff, _, hbpPtr, hcF, by rw [hsh1]; omega, hmC, ?_⟩
    dsimp only; let n1Bv := auxRd64 cert (bpOff + (stW <<< (OfNat.ofNat 3 : Nat)).toNat)
    have hn1Eq : n1Bv = bpWs.getD stW0.toNat 0#64 :=
      by dsimp only [n1Bv]; rw [hsh1]; exact bvp_rd64_cert_bo hbo hp1Lt
    let p2Bv := stW + (1 : Val i64) + (3 : Val i64) * n1Bv
    have hp2Eq : p2Bv.toNat = p2N :=
      by dsimp only [p2Bv]; rw [bvp_pos_step (by rw [hstWEq, hn1Eq]; omega), hstWEq, hn1Eq]; omega
    obtain ⟨hsub1L, hbo1⟩ := bvp_cert_bo_sub hbo (lo := stW0.toNat) (hi := p2N) (by omega) hp2Le
    obtain ⟨hsub2L, hbo2⟩ := bvp_cert_bo_sub hbo (lo := p2N) (hi := p3N) (by omega) hp3Le
    c0_hstep_nobound; c0s
    refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
    rw [ha0Eq]; c0call hMatch
    refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws, vmO, bpOff +
      8 * stW0.toNat, (bpWs.drop stW0.toNat).take (p2N - stW0.toNat), a, F, hctx, hwFit, hwL, hstEq,
      hw, hvmP, hvmO, ha0Lt, h0S,
      by rw [hbpPtr]; change cPtr + _ + (stW0 <<< (OfNat.ofNat 3 : Nat)) = _
         rw [bvp_shl3_ofNat (by omega), BitVec.add_assoc, ← BitVec.ofNat_add],
      by rw [hsub1L]; omega, hbo1, haS, hm, ?_⟩
    intro rc1 m1 _ hm1 hok1; dsimp only; c0_hstraight
    refine wp_jnz_split' (fun hrc1B => ?_) (fun _ => by c0f; exact hJgen () m1 hm1)
    have hrc1 : rc1 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc1B; exact hrc1B)
    obtain ⟨_, hmNode1⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) (hmBufs hm1)
    change (bytes (rawNodeAddr iPtr cPtr in0 cert tid.toNat) raw.toBytes ⋆ _) m1 at hmNode1
    c0s; refine wp_load_bytes_off 4 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl) rlen rlen
      raw.slice_a1 ?_
    rw [ha1Eq]; c0call hMatch
    refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws, vmO, bpOff +
      8 * p2N, (bpWs.drop p2N).take (p3N - p2N), b, F, hctx, hwFit, hwL, hstEq, hw, hvmP, hvmO,
      ha1Lt, h1S, by rw [hbpPtr, bvp_shl3_ofNat (by rw [hp2Eq]; omega), hp2Eq, BitVec.add_assoc,
        ← BitVec.ofNat_add], by rw [hsub2L]; omega, hbo2, hbS, hm1, ?_⟩
    intro rc2 m2 _ hm2 hok2; dsimp only; c0_hstraight; refine wp_jnz_split' (fun hrc2B => by
      c0f; have hrc2 : rc2 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc2B; exact hrc2B)
      refine hQ 1#64 m2 (Or.inr rfl) hm2 fun _ val hHom => ?_
      have hmul := (hHom.2 tid.toNat htLt nr hnr htS).2.2.2.1 har2 hopMul
      have hk1 : val nr.a0.toNat = evalPoly _ a := hok1 hrc1 val hHom
      have hk2 : val nr.a1.toNat = evalPoly _ b := hok2 hrc2 val hHom
      rw [hpE, hmul, hk1, hk2]; simp [evalSop]) (fun _ => by c0f; exact hJgen () m2 hm2)

#assert_std3 cpc_bv_check_poly_match_wp
#assert_std3 cpc_bv_check_diff_eq_wp
#assert_std3 cpc_bv_check_sop_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
