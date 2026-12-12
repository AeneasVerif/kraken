/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Read-Only `Kernel.Environment` Lookup `WP` Proofs (`Accel/Hook/ProofsEnvLookup`)

Proves all `6` `lkHookEnvLookup` functions against their `SpecEnv` contracts
(`0` `sorry`/`admit`/`native_decide`, `<= std3`, preserving `Eq m_ro` identically):
- `lk_ro_phashmap_find_wp` (sound AND complete against `RoPHashMap`, including collision scan)
- `lk_ro_trie_elem_key_wp`
- `lk_ro_trie_find_child_wp` (binary search + hash-run scan)
- `lk_ro_ctrie_find_wp`
- `lk_ro_itree_find_wp` (strict fail-closed on unforced `LkHookThunk`)
- `lk_ro_env_find_wp` (`localMap` override before imported `ImportedTree`!)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvLookup

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore

/-! ## 1. Pure Helpers -/

private theorem wp_cmp_uge_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont rs} {ok}
    (hT : b.toNat ≤ a.toNat → wp Γ Q X eT m) (hF : a.toNat < b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok,
        args := (Arg.var (t := i64) a, Arg.var (t := i64) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change (b.ule a = true → wp Γ Q X eT m) ∧ (b.ule a = false → wp Γ Q X eF m)
  refine ⟨fun h => hT (by simpa [BitVec.ule] using h), fun h => hF ?_⟩
  have h' : ¬(b.toNat ≤ a.toNat) := by simpa [BitVec.ule] using h
  omega

private theorem roCell64_f1 {m_ro : Mem 64} {o v : BitVec 64}
    (h : RoCell64 m_ro (o + 16#64) v) : RoCell64 m_ro (o + 8#64 + 8#64) v := by
  rw [BitVec.add_assoc]; exact h

private theorem roCell64_f2 {m_ro : Mem 64} {o v : BitVec 64}
    (h : RoCell64 m_ro (o + 24#64) v) : RoCell64 m_ro (o + 8#64 + 16#64) v := by
  rw [BitVec.add_assoc]; exact h

private theorem roConstInfo_ne_zero {m_ro : Mem 64} {p : BitVec 64} {ci : RoConstInfoVal}
    (h : RoConstInfo m_ro p ci) : p ≠ 0#64 := by
  cases ci with
  | axInfo _ _ => rcases h with ⟨_, _, _, hne, _⟩; exact hne
  | defnInfo _ _ _ _ _ => rcases h with ⟨_, _, _, _, _, _, hne, _⟩; exact hne
  | thmInfo _ => rcases h with ⟨_, _, _, hne, _⟩; exact hne
  | opaqueInfo _ => rcases h with ⟨_, _, _, hne, _⟩; exact hne
  | quotInfo _ => rcases h with ⟨_, _, _, hne, _⟩; exact hne
  | inductInfo _ _ _ _ _ _ _ _ _ => rcases h with ⟨_, _, _, _, _, _, _, _, hne, _⟩; exact hne
  | ctorInfo _ _ _ _ _ _ => rcases h with ⟨_, _, _, _, _, _, _, hne, _⟩; exact hne
  | recInfo _ _ _ _ _ _ _ _ _ => rcases h with ⟨_, _, _, _, _, _, _, _, _, hne, _⟩; exact hne

private theorem bv64_mul8_ofNat {i : BitVec 64} (hi : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem bv64_mul8_div8 {i : BitVec 64} (hi : i.toNat * 8 < 2 ^ 64) :
    (i * 8#64).toNat / 8 = i.toNat := by
  rw [bv64_mul8_ofNat hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mul_div_right _ (by decide)]

private theorem bv64_pos_of_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat := by
  cases hx : x.toNat with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hx)) h
  | succ _ => exact Nat.succ_pos _

private theorem bv64_shr_shift5 (h : BitVec 64) (d : Nat) (hd : d < 13) :
    (h >>> BitVec.ofNat 64 (5 * d)) >>> (5 : BitVec 64) =
      h >>> BitVec.ofNat 64 (5 * (d + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.ushiftRight_eq', BitVec.ushiftRight_eq',
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (5 : BitVec 64).toNat = 5 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← Nat.shiftRight_add,
    show 5 * d + 5 = 5 * (d + 1) by omega]

private theorem zip_findSome?_none_of_forall_ne {α β : Type} [BEq α] [LawfulBEq α]
    (ks : List α) (vs : List β) (key : α)
    (h : ∀ i (hi : i < ks.length), ks[i] ≠ key) :
    (ks.zip vs).findSome? (fun p => if p.1 == key then some p.2 else none) = none := by
  induction ks generalizing vs with
  | nil => rfl
  | cons k ks' ih =>
    cases vs with
    | nil => rfl
    | cons v vs' =>
      have hk0 : k ≠ key := h 0 (by simp)
      simp only [List.zip_cons_cons, List.findSome?_cons, beq_false_of_ne hk0,
        Bool.false_eq_true, ↓reduceIte]
      exact ih vs' (fun i hi => h (i + 1) (by simp; omega))

private theorem zip_findSome?_eq_some_at {α β : Type} [BEq α] [LawfulBEq α]
    (ks : List α) (vs : List β) (key : α) (idx : Nat)
    (hk : idx < ks.length) (hv : idx < vs.length)
    (heq : ks[idx] = key) (hpre : ∀ j (hj : j < idx), ks[j]'(by omega) ≠ key) :
    (ks.zip vs).findSome? (fun p => if p.1 == key then some p.2 else none) = some vs[idx] := by
  induction ks generalizing vs idx with
  | nil => simp at hk
  | cons k ks' ih =>
    cases vs with
    | nil => simp at hv
    | cons v vs' =>
      cases idx with
      | zero => simp only [List.getElem_cons_zero] at heq ⊢; simp [heq]
      | succ j =>
        have hk0 : k ≠ key := hpre 0 (Nat.zero_lt_succ j)
        simp only [List.zip_cons_cons, List.findSome?_cons, beq_false_of_ne hk0,
          Bool.false_eq_true, ↓reduceIte]
        exact ih vs' j (by simp at hk; omega) (by simp at hv; omega)
          (by simpa using heq) (fun t ht => hpre (t + 1) (by omega))

private theorem bv64_shr1_div2 (x : BitVec 64) : (x >>> (1 : BitVec 64)).toNat = x.toNat / 2 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem roTrieElemKey_name {m_ro : Mem 64} {b : Bool} {elem kPtr : BitVec 64}
    {knm : RoNameVal} (h : RoTrieElemKey m_ro b elem kPtr knm) : RoName m_ro kPtr knm := by
  rcases h with ⟨hdr, _, _, _, hbr⟩
  by_cases hcond : (b && hdrTag hdr == 0#32) = true
  · simp only [hcond, ↓reduceIte] at hbr; rcases hbr with ⟨_, _, _, _, _, hnm⟩; exact hnm
  · simp only [hcond] at hbr; exact hbr.2

private theorem roTrieElemKey_det {m_ro : Mem 64} {b : Bool} {ch k1 k2 : BitVec 64}
    {n1 n2 : RoNameVal}
    (h1 : RoTrieElemKey m_ro b ch k1 n1) (h2 : RoTrieElemKey m_ro b ch k2 n2) : n1 = n2 := by
  rcases h1 with ⟨hdr1, _, _, hc1, b1⟩
  rcases h2 with ⟨hdr2, _, _, hc2, b2⟩
  have hhd := roCell64_det hc1 hc2; subst hhd
  by_cases hcond : (b && hdrTag hdr1 == 0#32) = true
  · simp only [hcond] at b1 b2
    rcases b1 with ⟨tr1, _, _, htr1, hk1, hn1⟩
    rcases b2 with ⟨tr2, _, _, htr2, hk2, hn2⟩
    have hte := roCell64_det htr1 htr2; subst hte
    have hke := roCell64_det hk1 hk2; subst hke
    exact roName_det hn1 hn2
  · simp only [hcond] at b1 b2
    have hke := roCell64_det b1.1 b2.1; subst hke
    exact roName_det b1.2 b2.2

private theorem path_step_target {pathNms : List RoNameVal} {cur nextCur : RoNameVal} {n : Nat}
    (hlen : pathNms.length = n + 1) (hnext : pathNms[n]'(by omega) = nextCur) :
    (pathNms.take n)[0]?.getD nextCur = pathNms[0]?.getD cur := by
  cases n with
  | zero =>
    simp only [List.take_zero, List.getElem?_nil, Option.getD_none]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hnext]
  | succ m =>
    rw [List.getElem?_take_of_lt (Nat.zero_lt_succ m),
      List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]

private theorem path_step_inv {m_ro : Mem 64} {pathWs : List (BitVec 64)}
    {pathNms : List RoNameVal} {cur nextCur : RoNameVal} {n : Nat}
    (hlen : pathNms.length = n + 1) (hnext : pathNms[n]'(by omega) = nextCur)
    (hinv : ∀ k p nm, k < n + 1 → pathWs[k]? = some p → pathNms[k]? = some nm →
      RoName m_ro p nm ∧ nm.parent = (pathNms[k + 1]?.getD cur)) :
    ∀ k p nm, k < n → pathWs[k]? = some p → (pathNms.take n)[k]? = some nm →
      RoName m_ro p nm ∧ nm.parent = ((pathNms.take n)[k + 1]?.getD nextCur) := by
  intro k p nm hk hp hnm
  rw [List.getElem?_take_of_lt hk] at hnm
  obtain ⟨hro, hpar⟩ := hinv k p nm (by omega) hp hnm
  refine ⟨hro, ?_⟩
  by_cases hlt : k + 1 < n
  · rw [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hpar
    exact hpar
  · have hkeq : k + 1 = n := by omega
    rw [hkeq, List.getElem?_eq_none (by simp [List.length_take]; omega), Option.getD_none]
    rw [hkeq, List.getElem?_eq_getElem (by omega), Option.getD_some, hnext] at hpar
    exact hpar

/-! ## 2. `lk_ro_phashmap_find` (Sound & Complete Against `RoPHashMap`) -/

public section

theorem lk_ro_phashmap_find_wp (Γ : Env)
    (hIsScalar : Γ.Has "lk_ro_is_scalar" lkRoIsScalarSpec)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec) :
    ∀ xs m Q X, lkRoPhashmapFindSpec xs m Q X → Func.wp Γ lk_ro_phashmap_find.body xs m Q X := by
  dsimp [lk_ro_phashmap_find]
  rintro ⟨node0, key, h0, ⟨⟩⟩ m Q X ⟨m_ro, knm, mp0, R, hkey, hkeyD, hh0, hphm0, hm, hQ⟩
  unfold Func.wp lk_ro_phashmap_find_body
  have hQNone : mp0 knm = none → Q (0#64, ()) m := by intro h; rw [h] at hQ; exact hQ
  have hQSome : ∀ ci r, mp0 knm = some ci → r ≠ 0#64 → RoConstInfo m_ro r ci → Q (r, ()) m := by
    intro ci r h hne hci; rw [h] at hQ; exact hQ r hne hci
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (node, h, depth, ()) m' =>
        depth.toNat ≤ 13 ∧ m' = m ∧
        h = knm.hash >>> BitVec.ofNat 64 (5 * depth.toNat) ∧
        ∃ mpCur, RoPHashMapAux m_ro (13 - depth.toNat) depth.toNat node mpCur ∧
          mpCur knm = mp0 knm
      refine wp_loop_inv Inv (fun (_, _, depth, ()) _ => 13 - depth.toNat)
        (fun J hJ => ?_) (fun J (node, h, depth, ()) m' hInv ih => ?_)
      · exact hJ (node0, h0, 0#32, ()) m ⟨Nat.zero_le _, rfl, by simpa using hh0, mp0, hphm0, rfl⟩
      rcases hInv with ⟨hdLe, hmEq, hhEq, mpCur, hphm, hmpEq⟩
      subst hmEq
      clear hh0 hphm0 hQ
      by_cases hdGe : 13 ≤ depth.toNat
      · have hult : depth.ult 13#32 = false := by unfold BitVec.ult; simp; omega
        have hd13 : 13 - depth.toNat = 0 := by omega
        rw [hd13] at hphm
        sym => fsteps; tactic => exact hQNone (hmpEq.symm.trans (hphm knm))
      have hdLt : depth.toNat < 13 := by omega
      have hult : depth.ult 13#32 = true := by unfold BitVec.ult; simpa using hdLt
      have hremSucc : 13 - depth.toNat = (12 - depth.toNat) + 1 := by omega
      rw [hremSucc] at hphm
      rcases hphm with ⟨hnull, hnone⟩ |
        ⟨hdr, arrPtr, entries, hne, hev, htag0, hchdr, hcarr, harr, hOob, hEnt⟩ |
        ⟨hdr, ksPtr, vsPtr, ks, vs, knms, cis, hne, hev, htag1, hchdr, hcks, hcvs, hksA, hvsA,
          hkvL, hknmL, hciL, hentries, hcolMp⟩
      · rcases hnull with rfl | hodd
        · sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            fsteps; tactic => exact hQNone (hmpEq.symm.trans (hnone knm))
        · sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, hodd, show (1#64 == 0#64) = false by decide, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte]
            fsteps; tactic => exact hQNone (hmpEq.symm.trans (hnone knm))
      · rcases harr with ⟨ahdr, ahne, ahev, ahtag, ahfit, ahchdr, ahcsz, ahcells⟩
        let j := h &&& 31#64
        have hjEq : j.toNat =
            ((knm.hash >>> BitVec.ofNat 64 (5 * depth.toNat)) &&& 31#64).toNat := by
          simp [j, hhEq]
        have hjLt32 : j.toNat < 32 := by
          change (h &&& 31#64).toNat < 32
          rw [BitVec.toNat_and, show (31#64 : BitVec 64).toNat = 2 ^ 5 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)
        have hszMod : (BitVec.ofNat 64 entries.length).toNat = entries.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hchdr hm ?_; rw [htag0]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcarr) hm ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr ahne, ahev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag ahne ahev ahchdr hm ?_; rw [ahtag]
          fsteps_nogrp
          ftactic => refine wp_load_ro64 ahcsz hm ?_
          ftactic =>
            dsimp only
            refine wp_cmp_uge_jnz (fun hge => ?_) (fun hlt => ?_)
            · rw [hszMod] at hge
              have hgeJ : entries.length ≤ j.toNat := hge
              exact hQNone (hmpEq.symm.trans (hOob knm (by omega)))
            · rw [hszMod] at hlt
              have hjLt : j.toNat < entries.length := hlt
              let entry := entries[j.toNat]'hjLt
              have hentCell : RoCell64 m_ro (arrPtr + 24#64 + j * 8#64) entry := by
                rw [bv64_mul8_ofNat (by omega), Nat.mul_comm 8 j.toNat]
                exact roArray64_cell64 ahcells hjLt
              sym =>
                fsteps_nogrp
                ftactic => refine wp_load_ro64 hentCell hm ?_
                fsteps_nogrp
                ftactic =>
                  apply wp_call_ro_is_scalar hIsScalar
                  rcases hEnt j.toNat hjLt with ⟨hnull, hnone⟩ |
                    ⟨ehdr, kPtr, vPtr, eknm, ci, hene, heev, hetag, hech, heck, hecv, heknm, hekD,
                      heci, hvalMp⟩ |
                    ⟨ehdr, child, hene, heev, hetag, hech, hecs, hsubPhm⟩
                  · rcases hnull with h0 | hodd
                    · simp only [Arg.val, entry, h0, show (0#64 &&& 1#64 == 1#64) = false by decide,
                        Bool.false_eq_true, ↓reduceIte]
                      sym =>
                        fsteps_nogrp
                        tactic => exact hQNone (hmpEq.symm.trans (hnone knm hjEq.symm))
                    · simp only [Arg.val, entry, hodd, beq_self_eq_true, ↓reduceIte]
                      sym =>
                        fsteps_nogrp
                        tactic => exact hQNone (hmpEq.symm.trans (hnone knm hjEq.symm))
                  · simp only [Arg.val, entry, heev, show (0#64 == 1#64) = false by decide,
                      Bool.false_eq_true, ↓reduceIte]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_ro_obj_tag_ptr hTag hene heev hech hm ?_; rw [hetag]
                      fsteps_nogrp
                      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using heck) hm ?_
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_ro_name_eq hNameEq heknm hkey hm ?_
                        intro r hrSound hrIff hr01
                        have hiff := hrIff hekD hkeyD
                        have hval := hvalMp knm hjEq.symm
                        rcases hr01 with rfl | rfl
                        · have hneNm : knm ≠ eknm := fun h => by have := hiff.mpr h.symm; cases this
                          have hnone : mpCur knm = none := by
                            simpa [beq_false_of_ne hneNm] using hval
                          sym => fsteps_nogrp; tactic => exact hQNone (hmpEq.symm.trans hnone)
                        · have heqNm : eknm = knm := hrSound rfl
                          have hsome : mpCur knm = some ci := by simpa [heqNm] using hval
                          sym =>
                            fsteps_nogrp
                            ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hecv) hm ?_
                            fsteps_nogrp
                            tactic =>
                              exact hQSome ci vPtr (hmpEq.symm.trans hsome)
                                (roConstInfo_ne_zero heci) heci
                  · simp only [Arg.val, entry, heev, show (0#64 == 1#64) = false by decide,
                      Bool.false_eq_true, ↓reduceIte]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_ro_obj_tag_ptr hTag hene heev hech hm ?_; rw [hetag]
                      fsteps_nogrp
                      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hecs) hm ?_
                      tactic =>
                        have hnextD : (depth + 1).toNat = depth.toNat + 1 := by bv_omega
                        have hrem12 : 13 - (depth + 1).toNat = 12 - depth.toNat := by omega
                        refine ih (child, h >>> (5 : BitVec 64), depth + 1, ()) m'
                          (by dsimp only; omega)
                          ⟨by omega, rfl,
                            by rw [hnextD, hhEq]; exact bv64_shr_shift5 knm.hash depth.toNat hdLt,
                            fun nm =>
                              if ((nm.hash >>> BitVec.ofNat 64 (5 * depth.toNat) &&& 31#64).toNat ==
                                  j.toNat) = true
                              then mpCur nm else none,
                            by rw [hrem12, hnextD]; exact hsubPhm,
                            by dsimp only; rw [← hjEq, beq_self_eq_true]
                               simp only [↓reduceIte]; exact hmpEq⟩
      · rcases hksA with ⟨khdr, khne, khev, khtag, khfit, khchdr, khcsz, khcells⟩
        rcases hvsA with ⟨vhdr, vhne, vhev, vhtag, vhfit, vhchdr, vhcsz, vhcells⟩
        have hszMod : (BitVec.ofNat 64 ks.length).toNat = ks.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hchdr hm ?_; rw [htag1]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcks) hm ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hcvs) hm ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr khne, khev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr vhne, vhev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag khne khev khchdr hm ?_; rw [khtag]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag vhne vhev vhchdr hm ?_; rw [vhtag]
          fsteps_nogrp
          ftactic => refine wp_load_ro64 khcsz hm ?_
          fsteps_nogrp
          ftactic => refine wp_load_ro64 vhcsz hm ?_; rw [hkvL]
          fsteps_nogrp
          ftactic =>
            let InvC : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) mC =>
              i.toNat ≤ ks.length ∧ mC = m' ∧
              ∀ (t : Nat), t < i.toNat → (ht : t < knms.length) → knms[t]'ht ≠ knm
            refine wp_loop_inv InvC (fun (i, ()) _ => ks.length - i.toNat)
              (fun Jc hJc => ?_) (fun Jc (i, ()) mC hInvC ihC => ?_)
            · exact hJc (0#64, ()) m' ⟨Nat.zero_le _, rfl, fun _ ht _ => absurd ht (by simp)⟩
            rcases hInvC with ⟨hiLe, hmCEq, hpreNe⟩
            subst hmCEq
            by_cases hiGe : ks.length ≤ i.toNat
            · have hultI : i.ult (BitVec.ofNat 64 ks.length) = false := by
                unfold BitVec.ult; rw [hszMod]; simp; omega
              have hnone : mpCur knm = none := by
                rw [hcolMp knm]
                exact zip_findSome?_none_of_forall_ne knms cis knm
                  (fun t ht => hpreNe t (by omega) ht)
              sym =>
                fsteps_nogrp
                ftactic => refine wp_load_ro64 khcsz hm ?_
                fsteps_nogrp; tactic => exact hQNone (hmpEq.symm.trans hnone)
            have hiLt : i.toNat < ks.length := by omega
            have hultI : i.ult (BitVec.ofNat 64 ks.length) = true := by
              unfold BitVec.ult; rw [hszMod]; simpa using hiLt
            have hkCell : RoCell64 m_ro (ksPtr + 24#64 + i * 8#64) (ks[i.toNat]'hiLt) := by
              rw [bv64_mul8_ofNat (by omega), Nat.mul_comm 8 i.toNat]
              exact roArray64_cell64 khcells hiLt
            have hvCell : RoCell64 m_ro (vsPtr + 24#64 + i * 8#64) (vs[i.toNat]'(by omega)) := by
              rw [bv64_mul8_ofNat (by omega), Nat.mul_comm 8 i.toNat]
              exact roArray64_cell64 vhcells (by omega)
            obtain ⟨hkiNm, hkiD, hviCi⟩ := hentries i.toNat (ks[i.toNat]'hiLt)
              (vs[i.toNat]'(by omega)) (knms[i.toNat]'(by omega)) (cis[i.toNat]'(by omega))
              (List.getElem?_eq_getElem hiLt) (List.getElem?_eq_getElem (by omega))
              (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
            sym =>
              fsteps_nogrp
              ftactic => refine wp_load_ro64 khcsz hm ?_
              fsteps_nogrp
              ftactic => refine wp_load_ro64 hkCell hm ?_
              fsteps_nogrp
              ftactic =>
                refine wp_call_ro_name_eq hNameEq hkiNm hkey hm ?_
                intro r hrSound hrIff hr01
                have hiff := hrIff hkiD hkeyD
                rcases hr01 with rfl | rfl
                · have hneI : knms[i.toNat]'(by omega) ≠ knm :=
                    fun h => by have := hiff.mpr h; cases this
                  have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
                  sym =>
                    fsteps_nogrp
                    · tactic => bv_omega
                    · tactic =>
                        refine ⟨by omega, rfl, fun t ht htl => ?_⟩
                        by_cases hti : t = i.toNat
                        · subst t; exact hneI
                        · exact hpreNe t (by omega) htl
                · have heqI : knms[i.toNat]'(by omega) = knm := hrSound rfl
                  have hsome : mpCur knm = some (cis[i.toNat]'(by omega)) := by
                    rw [hcolMp knm]
                    exact zip_findSome?_eq_some_at knms cis knm i.toNat (by omega) (by omega)
                      heqI (fun j hj => hpreNe j hj (by omega))
                  sym =>
                    fsteps_nogrp
                    ftactic => refine wp_load_ro64 hvCell hm ?_
                    fsteps
                    tactic =>
                      exact hQSome (cis[i.toNat]'(by omega)) (vs[i.toNat]'(by omega))
                        (hmpEq.symm.trans hsome) (roConstInfo_ne_zero hviCi) hviCi

/-! ## 3. `lk_ro_trie_elem_key` & `lk_ro_trie_find_child` -/

theorem lk_ro_trie_elem_key_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, lkRoTrieElemKeySpec xs m Q X → Func.wp Γ lk_ro_trie_elem_key.body xs m Q X := by
  dsimp [lk_ro_trie_elem_key]
  rintro ⟨elem, isItree, ⟨⟩⟩ m Q X ⟨m_ro, kPtr, knm, R, htek, hm, hQ⟩
  unfold Func.wp lk_ro_trie_elem_key_body
  rcases htek with ⟨ehdr, hne, hev, hceh, hbr⟩
  by_cases hit : isItree = 0#32
  · subst hit
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (fun _ mE => mE = m) (fun _ _ mE hmE => ?_) (fun _ _ => ?_)
        · subst mE
          sym =>
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hbr.1) hm ?_
            fsteps
        · sym => fsteps_nogrp; tactic => rfl
  · have hitT : (isItree != 0#32) = true := bne_iff_ne.mpr hit
    simp only [hitT, Bool.true_and] at hbr
    by_cases ht0 : hdrTag ehdr = 0#32
    · simp only [ht0, beq_self_eq_true, ↓reduceIte] at hbr
      rcases hbr with ⟨tr, htrne, htrev, hctr, hck, _⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ => ?_)
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hceh hm ?_; rw [ht0]
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hctr) hm ?_
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr htrne, htrev, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hck) hm ?_
        fsteps
    · simp only [beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte] at hbr
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun _ mE => mE = m) (fun _ _ mE hmE => ?_) (fun _ _ => ?_)
          · subst mE
            sym =>
              fsteps_nogrp
              ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hbr.1) hm ?_
              fsteps
          · sym =>
              fsteps_nogrp
              ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hceh hm ?_
              fsteps_nogrp
              tactic => rfl

theorem wp_call_ro_trie_elem_key {Γ : Env}
    (h : Γ.Has "lk_ro_trie_elem_key" lkRoTrieElemKeySpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {elem : Arg Val i64} {isItree : Arg Val i32} {kPtr : BitVec 64} {knm : RoNameVal}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (htek : RoTrieElemKey m_ro (isItree.val != 0#32) elem.val kPtr knm) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (kPtr, ())) m) :
    wp Γ Q X (.call "lk_ro_trie_elem_key" (as := [i64, i32]) (bs := [i64])
      (elem, isItree, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, kPtr, knm, F, htek, hm, hk⟩

theorem lk_ro_trie_find_child_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hHash : Γ.Has "lk_ro_name_hash" lkRoNameHashSpec)
    (hLast : Γ.Has "lk_ro_name_last_part_eq" lkRoNameLastPartEqSpec)
    (hElemKey : Γ.Has "lk_ro_trie_elem_key" lkRoTrieElemKeySpec) :
    ∀ xs m Q X, lkRoTrieFindChildSpec xs m Q X → Func.wp Γ lk_ro_trie_find_child.body xs m Q X := by
  dsimp [lk_ro_trie_find_child]
  rintro ⟨arrPtr, target, isItree, ⟨⟩⟩ m Q X ⟨m_ro, elems, tnm, R, harr, htarget, hallE, hm, hQ⟩
  unfold Func.wp lk_ro_trie_find_child_body
  rcases harr with ⟨ahdr, ahne, ahev, ahtag, ahfit, ahchdr, ahcsz, ahcells⟩
  have hszMod : (BitVec.ofNat 64 elems.length).toNat = elems.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr ahne, ahev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_obj_tag_ptr hTag ahne ahev ahchdr hm ?_; rw [ahtag]
    fsteps_nogrp
    ftactic => refine wp_load_ro64 ahcsz hm ?_
    ftactic => by_cases hsz0 : elems.length = 0
    · ftactic =>
        have hbv0 : BitVec.ofNat 64 elems.length = 0#64 := by rw [hsz0]
        rw [hbv0]
      fsteps_nogrp; tactic => exact fun h => absurd rfl h
    ftactic =>
      have hbvNe0 : BitVec.ofNat 64 elems.length ≠ 0#64 := by
        intro h; apply hsz0; have := congrArg BitVec.toNat h; rw [hszMod] at this; exact this
    fsteps_nogrp
    ftactic => refine wp_call_ro_name_hash hHash htarget hm ?_
    fsteps_nogrp
    ftactic =>
      let InvB : Tup Val [i64, i64] → Mem 64 → Prop := fun (lo, hi, ()) mB =>
        lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ elems.length ∧ mB = m
      refine wp_loop_inv InvB (fun (lo, hi, ()) _ => hi.toNat - lo.toNat)
        (fun Jb hJb => ?_) (fun Jb (lo, hi, ()) mB hInvB ihB => ?_)
      · exact hJb (0#64, BitVec.ofNat 64 elems.length, ()) m
          ⟨Nat.zero_le _, by rw [hszMod]; exact Nat.le_refl _, rfl⟩
      rcases hInvB with ⟨hloHi, hhiLe, hmBEq⟩
      subst hmBEq
      by_cases hlt : lo.toNat < hi.toNat
      · have hult : lo.ult hi = true := by unfold BitVec.ult; simpa using hlt
        let mid := lo + ((hi - lo) >>> (1 : BitVec 64))
        have hdiffNat : (hi - lo).toNat = hi.toNat - lo.toNat := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hloHi)]
        have hmidNat : mid.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
          change (lo + ((hi - lo) >>> (1 : BitVec 64))).toNat = _
          rw [BitVec.toNat_add, bv64_shr1_div2, hdiffNat, Nat.mod_eq_of_lt (by omega)]
        have hmidLt : mid.toNat < elems.length := by omega
        let elemM := elems[mid.toNat]'hmidLt
        have hcellM : RoCell64 m_ro (arrPtr + 24#64 + mid * 8#64) elemM := by
          rw [bv64_mul8_ofNat (by omega), Nat.mul_comm 8 mid.toNat]
          exact roArray64_cell64 ahcells hmidLt
        obtain ⟨kPtrM, knmM, htekM⟩ := hallE elemM (List.getElem_mem hmidLt)
        sym =>
          fsteps_nogrp
          ftactic => refine wp_load_ro64 hcellM hm ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_trie_elem_key hElemKey htekM hm ?_
          fsteps_nogrp
          ftactic =>
            refine wp_join_group
              (fun (lo', hi', ()) mJ => InvB (lo', hi', ()) mJ ∧
                hi'.toNat - lo'.toNat < hi.toNat - lo.toNat)
              (fun _ p mJ ⟨hI', hDec⟩ => ihB p mJ hDec hI') (fun _ _ => ?_)
          fsteps_nogrp
          ftactic => refine wp_call_ro_name_hash hHash (roTrieElemKey_name htekM) hm ?_
          ftactic => by_cases hhLt : knmM.hash.toNat < tnm.hash.toNat
          · ftactic =>
              have hultH : knmM.hash.ult tnm.hash = true := by unfold BitVec.ult; simpa using hhLt
              have hmid1 : (mid + 1).toNat = mid.toNat + 1 := by bv_omega
            fsteps_nogrp
            tactic =>
              rw [show lo + (hi - lo) >>> OfNat.ofNat 1 = mid from rfl]
              exact ⟨⟨by omega, hhiLe, rfl⟩, by omega⟩
          · ftactic =>
              have hultH : knmM.hash.ult tnm.hash = false := by unfold BitVec.ult; simp [hhLt]
            fsteps_nogrp
            tactic =>
              rw [show lo + (hi - lo) >>> OfNat.ofNat 1 = mid from rfl]
              exact ⟨⟨by omega, by omega, rfl⟩, by omega⟩
      · have hult : lo.ult hi = false := by unfold BitVec.ult; simp [hlt]
        sym =>
          fsteps_nogrp
          ftactic =>
            let InvS : Tup Val [i64] → Mem 64 → Prop := fun (j, ()) mS =>
              j.toNat ≤ elems.length ∧ mS = mB
            refine wp_loop_inv InvS (fun (j, ()) _ => elems.length - j.toNat)
              (fun Js hJs => ?_) (fun Js (j, ()) mS hInvS ihS => ?_)
            · exact hJs (lo, ()) mB ⟨by omega, rfl⟩
            rcases hInvS with ⟨hjLe, hmSEq⟩
            subst hmSEq
            by_cases hjGe : elems.length ≤ j.toNat
            · have hultJ : j.ult (BitVec.ofNat 64 elems.length) = false := by
                unfold BitVec.ult; rw [hszMod]; simp; omega
              sym => fsteps_nogrp; tactic => exact fun h => absurd rfl h
            have hjLt : j.toNat < elems.length := by omega
            have hultJ : j.ult (BitVec.ofNat 64 elems.length) = true := by
              unfold BitVec.ult; rw [hszMod]; simpa using hjLt
            let elemJ := elems[j.toNat]'hjLt
            have hcellJ : RoCell64 m_ro (arrPtr + 24#64 + j * 8#64) elemJ := by
              rw [bv64_mul8_ofNat (by omega), Nat.mul_comm 8 j.toNat]
              exact roArray64_cell64 ahcells hjLt
            obtain ⟨kPtrJ, knmJ, htekJ⟩ := hallE elemJ (List.getElem_mem hjLt)
            sym =>
              fsteps_nogrp
              ftactic => refine wp_load_ro64 hcellJ hm ?_
              fsteps_nogrp
              ftactic => refine wp_call_ro_trie_elem_key hElemKey htekJ hm ?_
              fsteps_nogrp
              ftactic => refine wp_call_ro_name_hash hHash (roTrieElemKey_name htekJ) hm ?_
              ftactic => by_cases hNeH : knmJ.hash ≠ tnm.hash
              · fsteps_nogrp; tactic => exact fun h => absurd rfl h
              ftactic =>
                have hEqH : knmJ.hash = tnm.hash := Classical.not_not.mp hNeH
                rw [hEqH]
              fsteps_nogrp
              ftactic =>
                refine wp_call_ro_name_last_part_eq hLast (roTrieElemKey_name htekJ) htarget hm ?_
              ftactic => by_cases hlp : knmJ.lastPartEq tnm = true
              · ftactic => rw [hlp]; dsimp only
                fsteps_nogrp
                tactic =>
                  exact fun _ => ⟨List.getElem_mem hjLt, kPtrJ, knmJ, htekJ, hEqH, hlp⟩
              · ftactic =>
                  have hlpF : knmJ.lastPartEq tnm = false := Bool.eq_false_iff.mpr hlp
                  rw [hlpF]; dsimp only
                  have hnextJ : (j + 1).toNat = j.toNat + 1 := by bv_omega
                fsteps_nogrp
                · tactic => bv_omega
                · tactic => exact ⟨by omega, rfl⟩

theorem wp_call_ro_trie_find_child {Γ : Env}
    (h : Γ.Has "lk_ro_trie_find_child" lkRoTrieFindChildSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {arrPtr target : Arg Val i64} {isItree : Arg Val i32}
    {elems : List (BitVec 64)} {tnm : RoNameVal} {k : Tup Val [i64] → Expr Val Cont rs}
    (harr : RoArray m_ro arrPtr.val elems) (htarget : RoName m_ro target.val tnm)
    (hallE : ∀ ch ∈ elems, ∃ kPtr knm, RoTrieElemKey m_ro (isItree.val != 0#32) ch kPtr knm)
    (hm : (Eq m_ro ⋆ F) m)
    (hk : ∀ r : BitVec 64,
      (r ≠ 0#64 → r ∈ elems ∧ ∃ kPtr knm,
        RoTrieElemKey m_ro (isItree.val != 0#32) r kPtr knm ∧
        knm.hash = tnm.hash ∧ knm.lastPartEq tnm = true) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call "lk_ro_trie_find_child" (as := [i64, i64, i32]) (bs := [i64])
      (arrPtr, target, isItree, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, elems, tnm, F, harr, htarget, hallE, hm, hk⟩

/-! ## 4. `lk_ro_ctrie_find`, `lk_ro_itree_find`, `lk_ro_env_find` -/

theorem lk_ro_ctrie_find_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hFindCh : Γ.Has "lk_ro_trie_find_child" lkRoTrieFindChildSpec) :
    ∀ xs m Q X, lkRoCtrieFindSpec xs m Q X → Func.wp Γ lk_ro_ctrie_find.body xs m Q X := by
  dsimp [lk_ro_ctrie_find]
  rintro ⟨tr0, pathPtr, idx0, ⟨⟩⟩ m Q X
    ⟨m_ro, cur0, mp, pathWs, pathNms0, rem0, R, hidxRem0, hidxWs0, hwsFit, hpnL0,
      htr0, hpath0, hm, hQ⟩
  unfold Func.wp lk_ro_ctrie_find_body
  let target := pathNms0[0]?.getD cur0
  have hmR : (Eq m_ro ⋆ (array64 pathPtr pathWs ⋆ R)) m := by sep_ac hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (tr, idx, ()) m' =>
        m' = m ∧
        ∃ (cur : RoNameVal) (rem : Nat) (pathNms : List RoNameVal),
          idx.toNat ≤ rem ∧ idx.toNat ≤ pathWs.length ∧ pathNms.length = idx.toNat ∧
          pathNms[0]?.getD cur = target ∧ RoCTrie m_ro rem tr cur mp ∧
          ∀ k p nm, k < idx.toNat → pathWs[k]? = some p → pathNms[k]? = some nm →
            RoName m_ro p nm ∧ nm.parent = (pathNms[k + 1]?.getD cur)
      refine wp_loop_inv Inv (fun (_, idx, ()) _ => idx.toNat)
        (fun J hJ => ?_) (fun J (tr, idx, ()) m' hInv ih => ?_)
      · exact hJ (tr0, idx0, ()) m
          ⟨rfl, cur0, rem0, pathNms0, hidxRem0, hidxWs0, hpnL0, rfl, htr0, hpath0⟩
      rcases hInv with ⟨hmEq, cur, rem, pathNms, hidxRem, hidxWs, hpnL, htgt, htr, hpath⟩
      subst hmEq
      clear hidxRem0 hidxWs0 hpnL0 htr0 hpath0
      have htrHdr : ∃ hdr, tr ≠ 0#64 ∧ (tr &&& 1#64) = 0#64 ∧ RoCell64 m_ro tr hdr := by
        cases rem with
        | zero => rcases htr with ⟨hdr, hne, hev, hc, _⟩; exact ⟨hdr, hne, hev, hc⟩
        | succ _ => rcases htr with ⟨hdr, hne, hev, hc, _⟩; exact ⟨hdr, hne, hev, hc⟩
      obtain ⟨hdr, hne, hev, hchdr⟩ := htrHdr
      by_cases hidx0 : idx = 0#64
      · subst hidx0
        have htgtCur : cur = pathNms0[0]?.getD cur0 := by
          cases pathNms with | nil => simpa [target] using htgt | cons _ _ => simp at hpnL
        have hbr0 : (hdrTag hdr = 0#32 ∧ ∃ vPtr ci, RoCell64 m_ro (tr + 16#64) vPtr ∧
              RoConstInfo m_ro vPtr ci ∧ mp cur = some ci) ∨
            hdrTag hdr = 1#32 ∨
            (hdrTag hdr = 2#32 ∧ ∃ vPtr ci, RoCell64 m_ro (tr + 16#64) vPtr ∧
              RoConstInfo m_ro vPtr ci ∧ mp cur = some ci) := by
          cases rem with
          | zero =>
            rcases htr with ⟨hdr', _, _, hc', h⟩; rw [roCell64_det hchdr hc']; exact h
          | succ _ =>
            rcases htr with ⟨hdr', _, _, hc', h⟩; rw [roCell64_det hchdr hc']
            rcases h with h0 | ⟨ht1, _⟩ | ⟨ht2, v, _, ci, _, hcv, hci, hmp, _⟩
            · exact Or.inl h0
            · exact Or.inr (Or.inl ht1)
            · exact Or.inr (Or.inr ⟨ht2, v, ci, hcv, hci, hmp⟩)
        rcases hbr0 with ⟨ht0, vPtr, ci, hcv, hci, hmp⟩ | ht1 |
          ⟨ht2, vPtr, ci, hcv, hci, hmp⟩
        · sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hchdr hmR ?_; rw [ht0]
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hcv) hmR ?_
            fsteps_nogrp; tactic => exact fun _ => ⟨ci, htgtCur ▸ hmp, hci⟩
        · sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hchdr hmR ?_; rw [ht1]
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ => ?_)
            fsteps_nogrp; tactic => exact fun h => absurd rfl h
        · sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hchdr hmR ?_; rw [ht2]
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ => ?_)
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hcv) hmR ?_
            fsteps_nogrp; tactic => exact fun _ => ⟨ci, htgtCur ▸ hmp, hci⟩
      · have hidxPos : 0 < idx.toNat := bv64_pos_of_ne_zero hidx0
        cases rem with
        | zero => omega
        | succ rem' =>
          rcases htr with ⟨hdr', _, _, hchdr', hbr⟩
          have hsubNat : (idx - 1#64).toNat = idx.toNat - 1 := by bv_omega
          have hsubLt : (idx - 1#64).toNat < pathWs.length := by omega
          have hsubIdx : ((idx - 1#64) * 8#64).toNat / 8 = (idx - 1#64).toNat :=
            bv64_mul8_div8 (by omega)
          let stepPtr := pathWs[(idx - 1#64).toNat]'hsubLt
          let stepNm := pathNms[(idx - 1#64).toNat]'(by omega)
          obtain ⟨hstepRo, hstepPar⟩ := hpath (idx - 1#64).toNat stepPtr stepNm
            (by omega) (List.getElem?_eq_getElem hsubLt) (List.getElem?_eq_getElem (by omega))
          have hstepParCur : stepNm.parent = cur := by
            rw [show (idx - 1#64).toNat + 1 = pathNms.length by omega,
              List.getElem?_eq_none (Nat.le_refl _), Option.getD_none] at hstepPar
            exact hstepPar
          have hhdEq := roCell64_det hchdr hchdr'
          rcases hbr with ⟨ht0, _⟩ | ⟨ht1, csPtr, cs, hccs, hcsA, hcsCh⟩ |
              ⟨ht2, _, csPtr, _, cs, _, _, _, hccs, hcsA, hcsCh⟩
          · sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_ro_is_ptr hIsPtr
                simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
                  ↓reduceIte]
              fsteps_nogrp
              ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hchdr hmR ?_; rw [hhdEq, ht0]
              fsteps_nogrp; tactic => exact fun h => absurd rfl h
          · sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_ro_is_ptr hIsPtr
                simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
                  ↓reduceIte]
              fsteps_nogrp
              ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hchdr hmR ?_; rw [hhdEq, ht1]
              fsteps_nogrp
              ftactic =>
                refine wp_join_group
                  (fun (tr', idx', ()) mJ => Inv (tr', idx', ()) mJ ∧ idx'.toNat < idx.toNat)
                  (fun _ p mJ ⟨hI', hDec⟩ => ih p mJ hDec hI') (fun _ _ => ?_)
              fsteps_nogrp
              ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hccs) hmR ?_
              fsteps_nogrp
              ftactic =>
                simp only [hsubIdx]
                refine wp_call_ro_trie_find_child hFindCh hcsA hstepRo
                  (fun ch hch => by
                    obtain ⟨kp, kn, _, htek, _⟩ := hcsCh ch hch; exact ⟨kp, kn, htek⟩)
                  hmR ?_
                intro nextTr hnext
                by_cases hnt0 : nextTr = 0#64
                · subst hnt0; sym => fsteps_nogrp; tactic => exact fun h => absurd rfl h
                obtain ⟨hmem, kPtr, knm, htek, hH, hLP⟩ := hnext hnt0
                obtain ⟨kPtr', knm', hpar', htek', hct'⟩ := hcsCh nextTr hmem
                have hknEq := roTrieElemKey_det htek htek'; subst hknEq
                have hnmEq : knm = stepNm :=
                  roName_eq_of_parent_hash_lastPart (hpar'.trans hstepParCur.symm) hH hLP
                subst hnmEq
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine ⟨⟨rfl, stepNm, rem', pathNms.take (idx - 1).toNat, by bv_omega,
                      by bv_omega, by rw [List.length_take_of_le (by bv_omega)], ?_, hct', ?_⟩,
                      by bv_omega⟩
                    · rw [← htgt]
                      exact path_step_target (n := (idx - 1).toNat) (by bv_omega) rfl
                    · exact path_step_inv (n := (idx - 1).toNat) (by bv_omega) rfl
                        (fun k p nm hk => hpath k p nm (by bv_omega))
          · sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_ro_is_ptr hIsPtr
                simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
                  ↓reduceIte]
              fsteps_nogrp
              ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hchdr hmR ?_; rw [hhdEq, ht2]
              fsteps_nogrp
              ftactic =>
                refine wp_join_group
                  (fun (tr', idx', ()) mJ => Inv (tr', idx', ()) mJ ∧ idx'.toNat < idx.toNat)
                  (fun _ p mJ ⟨hI', hDec⟩ => ih p mJ hDec hI') (fun _ _ => ?_)
              fsteps_nogrp
              ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f2 hccs) hmR ?_
              fsteps_nogrp
              ftactic =>
                simp only [hsubIdx]
                refine wp_call_ro_trie_find_child hFindCh hcsA hstepRo
                  (fun ch hch => by
                    obtain ⟨kp, kn, _, htek, _⟩ := hcsCh ch hch; exact ⟨kp, kn, htek⟩)
                  hmR ?_
                intro nextTr hnext
                by_cases hnt0 : nextTr = 0#64
                · subst hnt0; sym => fsteps_nogrp; tactic => exact fun h => absurd rfl h
                obtain ⟨hmem, kPtr, knm, htek, hH, hLP⟩ := hnext hnt0
                obtain ⟨kPtr', knm', hpar', htek', hct'⟩ := hcsCh nextTr hmem
                have hknEq := roTrieElemKey_det htek htek'; subst hknEq
                have hnmEq : knm = stepNm :=
                  roName_eq_of_parent_hash_lastPart (hpar'.trans hstepParCur.symm) hH hLP
                subst hnmEq
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine ⟨⟨rfl, stepNm, rem', pathNms.take (idx - 1).toNat, by bv_omega,
                      by bv_omega, by rw [List.length_take_of_le (by bv_omega)], ?_, hct', ?_⟩,
                      by bv_omega⟩
                    · rw [← htgt]
                      exact path_step_target (n := (idx - 1).toNat) (by bv_omega) rfl
                    · exact path_step_inv (n := (idx - 1).toNat) (by bv_omega) rfl
                        (fun k p nm hk => hpath k p nm (by bv_omega))

theorem lk_ro_itree_find_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hFindCh : Γ.Has "lk_ro_trie_find_child" lkRoTrieFindChildSpec)
    (hCTrie : Γ.Has "lk_ro_ctrie_find" lkRoCtrieFindSpec) :
    ∀ xs m Q X, lkRoItreeFindSpec xs m Q X → Func.wp Γ lk_ro_itree_find.body xs m Q X := by
  dsimp [lk_ro_itree_find]
  rintro ⟨tree0, pathPtr, idx0, ⟨⟩⟩ m Q X
    ⟨m_ro, cur0, imp, pathWs, pathNms0, rem0, R, hidxRem0, hidxWs0, hwsFit, hpnL0,
      htr0, hpath0, hm, hQ⟩
  unfold Func.wp lk_ro_itree_find_body
  let target := pathNms0[0]?.getD cur0
  have hmR : (Eq m_ro ⋆ (array64 pathPtr pathWs ⋆ R)) m := by sep_ac hm
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (tree, idx, ()) m' =>
        m' = m ∧
        ∃ (cur : RoNameVal) (rem : Nat) (pathNms : List RoNameVal),
          idx.toNat ≤ rem ∧ idx.toNat ≤ pathWs.length ∧ pathNms.length = idx.toNat ∧
          pathNms[0]?.getD cur = target ∧ RoITree m_ro rem tree cur imp ∧
          ∀ k p nm, k < idx.toNat → pathWs[k]? = some p → pathNms[k]? = some nm →
            RoName m_ro p nm ∧ nm.parent = (pathNms[k + 1]?.getD cur)
      refine wp_loop_inv Inv (fun (_, idx, ()) _ => idx.toNat)
        (fun J hJ => ?_) (fun J (tree, idx, ()) m' hInv ih => ?_)
      · exact hJ (tree0, idx0, ()) m
          ⟨rfl, cur0, rem0, pathNms0, hidxRem0, hidxWs0, hpnL0, rfl, htr0, hpath0⟩
      rcases hInv with ⟨hmEq, cur, rem, pathNms, hidxRem, hidxWs, hpnL, htgt, htr, hpath⟩
      subst hmEq
      clear hidxRem0 hidxWs0 hpnL0 htr0 hpath0
      have htrHdr : ∃ hdr, tree ≠ 0#64 ∧ (tree &&& 1#64) = 0#64 ∧ RoCell64 m_ro tree hdr := by
        cases rem with
        | zero => rcases htr with ⟨hdr, hne, hev, hc, _⟩; exact ⟨hdr, hne, hev, hc⟩
        | succ _ => rcases htr with ⟨hdr, hne, hev, hc, _⟩; exact ⟨hdr, hne, hev, hc⟩
      obtain ⟨hdr, hne, hev, hchdr⟩ := htrHdr
      have hT : (hdrTag hdr = 0#32 ∧ ∃ tr mp, RoCell64 m_ro (tree + 16#64) tr ∧
            RoCTrie m_ro rem tr cur mp ∧ ∀ nm ci, mp nm = some ci → imp nm = .found ci) ∨
          ((hdrTag hdr = 1#32 ∨ hdrTag hdr = 2#32) ∧ ∃ optPtr,
            RoCell64 m_ro (tree + 16#64) optPtr ∧ RoOptCInfoPair m_ro optPtr (imp cur) ∧
            (idx ≠ 0#64 → ∃ rem' csPtr, rem = rem' + 1 ∧ RoCell64 m_ro (tree + 24#64) csPtr ∧
              ((hdrTag hdr = 1#32 ∧ ∃ cs, RoArray m_ro csPtr cs ∧
                  ∀ ch ∈ cs, ∃ kp kn, kn.parent = cur ∧ RoTrieElemKey m_ro true ch kp kn ∧
                    RoITree m_ro rem' ch kn imp) ∨
               (hdrTag hdr = 2#32 ∧ ∃ thHdr forced, csPtr ≠ 0#64 ∧ (csPtr &&& 1#64) = 0#64 ∧
                  hdrTag thHdr = 251#32 ∧ RoCell64 m_ro csPtr thHdr ∧
                  RoCell64 m_ro (csPtr + 8#64) forced ∧
                  (forced = 0#64 ∨ ∃ cs, RoArray m_ro forced cs ∧
                    ∀ ch ∈ cs, ∃ kp kn, kn.parent = cur ∧ RoTrieElemKey m_ro true ch kp kn ∧
                      RoITree m_ro rem' ch kn imp))))) := by
        cases rem with
        | zero =>
          rcases htr with ⟨hdr', _, _, hc', hbr⟩; rw [roCell64_det hchdr hc']
          rcases hbr with h0 | ⟨h12, opt, hco, hopt⟩
          · exact Or.inl h0
          · refine Or.inr ⟨h12, opt, hco, hopt, fun hne0 => ?_⟩
            have := bv64_pos_of_ne_zero hne0; omega
        | succ rem' =>
          rcases htr with ⟨hdr', _, _, hc', hbr⟩; rw [roCell64_det hchdr hc']
          rcases hbr with h0 | ⟨ht1, opt, csPtr, cs, hco, hopt, hccs, hcsA, hcsCh⟩ |
              ⟨ht2, opt, thPtr, thHdr, forced, hco, hopt, hcth, thne, thev, thtag, hcthh, hcthf,
                hforced⟩
          · exact Or.inl h0
          · exact Or.inr ⟨Or.inl ht1, opt, hco, hopt,
              fun _ => ⟨rem', csPtr, rfl, hccs, Or.inl ⟨ht1, cs, hcsA, hcsCh⟩⟩⟩
          · exact Or.inr ⟨Or.inr ht2, opt, hco, hopt,
              fun _ => ⟨rem', thPtr, rfl, hcth,
                Or.inr ⟨ht2, thHdr, forced, thne, thev, thtag, hcthh, hcthf, hforced⟩⟩⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hchdr hmR ?_
        ftactic =>
          rcases hT with ⟨ht0, tr, mp, hctr, hct, hlift⟩ | ⟨h12, optPtr, hco, hopt, hStep⟩
          · rw [ht0]
            sym =>
              fsteps_nogrp
              ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hctr) hmR ?_
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hCTrie
                refine ⟨m_ro, cur, mp, pathWs, pathNms, rem, R, hidxRem, hidxWs, hwsFit, hpnL,
                  hct, hpath, hm, fun r hr => ?_⟩
                sym =>
                  fsteps_nogrp
                  tactic =>
                    intro hne0
                    obtain ⟨ci, hmp, hci⟩ := hr hne0
                    dsimp only [target] at htgt
                    exact ⟨ci, hlift _ _ (htgt ▸ hmp), hci⟩
          · have hne0 : hdrTag hdr ≠ 0#32 := by rcases h12 with h | h <;> rw [h] <;> decide
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (fun _ mB => mB = m') (fun _ _ mB hmB => ?_) (fun _ _ => ?_)
                · subst mB
                  by_cases hidx0 : idx = 0#64
                  · subst hidx0
                    have htgtCur : cur = pathNms0[0]?.getD cur0 := by
                      cases pathNms with
                      | nil => simpa [target] using htgt
                      | cons _ _ => simp at hpnL
                    sym =>
                      fsteps_nogrp
                      ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hco) hmR ?_
                      ftactic =>
                        rcases hopt with rfl | ⟨ohdr, pairPtr, vPtr, ci, ohne, ohev, ohtag, pne,
                          pev, hcoh, hcop, hcpv, hci, himp⟩
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_ro_is_ptr hIsPtr
                              simp only [Arg.val, show (1#64 != 0#64 &&
                                (1#64 &&& 1#64) == 0#64) = false by decide,
                                Bool.false_eq_true, ↓reduceIte]
                            fsteps_nogrp; tactic => exact fun h => absurd rfl h
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_ro_is_ptr hIsPtr
                              simp only [Arg.val, bne_iff_ne.mpr ohne, ohev, beq_self_eq_true,
                                Bool.and_self, ↓reduceIte]
                            fsteps_nogrp
                            ftactic =>
                              refine wp_call_ro_obj_tag_ptr hTag ohne ohev hcoh hmR ?_; rw [ohtag]
                            fsteps_nogrp
                            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcop) hmR ?_
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_ro_is_ptr hIsPtr
                              simp only [Arg.val, bne_iff_ne.mpr pne, pev, beq_self_eq_true,
                                Bool.and_self, ↓reduceIte]
                            fsteps_nogrp
                            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcpv) hmR ?_
                            fsteps_nogrp
                            tactic => exact fun _ => ⟨ci, htgtCur ▸ himp, hci⟩
                  · have hidxPos : 0 < idx.toNat := bv64_pos_of_ne_zero hidx0
                    obtain ⟨rem', csPtr, rfl, hccs, hcsBr⟩ := hStep hidx0
                    have hsubNat : (idx - 1#64).toNat = idx.toNat - 1 := by bv_omega
                    have hsubLt : (idx - 1#64).toNat < pathWs.length := by omega
                    have hsubIdx : ((idx - 1#64) * 8#64).toNat / 8 = (idx - 1#64).toNat :=
                      bv64_mul8_div8 (by omega)
                    let stepPtr := pathWs[(idx - 1#64).toNat]'hsubLt
                    let stepNm := pathNms[(idx - 1#64).toNat]'(by omega)
                    obtain ⟨hstepRo, hstepPar⟩ := hpath (idx - 1#64).toNat stepPtr stepNm
                      (by omega) (List.getElem?_eq_getElem hsubLt)
                      (List.getElem?_eq_getElem (by omega))
                    have hstepParCur : stepNm.parent = cur := by
                      rw [show (idx - 1#64).toNat + 1 = pathNms.length by omega,
                        List.getElem?_eq_none (Nat.le_refl _), Option.getD_none] at hstepPar
                      exact hstepPar
                    have hFindCont : ∀ (csArr : BitVec 64) (cs : List (BitVec 64)),
                        RoArray m_ro csArr cs →
                        (∀ ch ∈ cs, ∃ kp kn, kn.parent = cur ∧ RoTrieElemKey m_ro true ch kp kn ∧
                          RoITree m_ro rem' ch kn imp) →
                        ∀ (nextT : BitVec 64),
                          (nextT ≠ 0#64 → nextT ∈ cs ∧ ∃ kPtr knm,
                            RoTrieElemKey m_ro true nextT kPtr knm ∧
                            knm.hash = stepNm.hash ∧ knm.lastPartEq stepNm = true) →
                          nextT ≠ 0#64 →
                          Inv (nextT, idx - 1#64, ()) m' := by
                      intro csArr cs _ hcsCh nextT hnext hnt0
                      obtain ⟨hmem, kPtr, knm, htek, hH, hLP⟩ := hnext hnt0
                      obtain ⟨kPtr', knm', hpar', htek', hit'⟩ := hcsCh nextT hmem
                      have hknEq := roTrieElemKey_det htek htek'; subst hknEq
                      have hnmEq : knm = stepNm :=
                        roName_eq_of_parent_hash_lastPart (hpar'.trans hstepParCur.symm) hH hLP
                      subst hnmEq
                      refine ⟨rfl, stepNm, rem', pathNms.take (idx - 1).toNat, by bv_omega,
                        by bv_omega,
                        by rw [List.length_take_of_le (by bv_omega)]; rfl, ?_, hit', ?_⟩
                      · rw [← htgt]
                        exact path_step_target (n := (idx - 1).toNat) (by bv_omega) rfl
                      · exact path_step_inv (n := (idx - 1).toNat) (by bv_omega) rfl
                          (fun k p nm hk => hpath k p nm (by bv_omega))
                    sym =>
                      fsteps_nogrp
                      ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f2 hccs) hmR ?_
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group
                          (fun (csArr, ()) mJ => mJ = m' ∧ ∃ cs, RoArray m_ro csArr cs ∧
                            ∀ ch ∈ cs, ∃ kp kn, kn.parent = cur ∧
                              RoTrieElemKey m_ro true ch kp kn ∧ RoITree m_ro rem' ch kn imp)
                          (fun _ (csArr, ()) mJ ⟨hmJ, cs, hcsA, hcsCh⟩ => ?_) (fun _ _ => ?_)
                        · subst hmJ
                          have hld : loadVal mJ i64 (pathPtr + (idx - 1) * 8) = some stepPtr := by
                            have h1 := loadVal_array64 (i := (idx - 1#64).toNat) hsubLt
                              (by sep_ac hmR : (array64 pathPtr pathWs ⋆ (Eq m_ro ⋆ R)) mJ)
                            rw [show (idx - 1) * 8 = (idx - 1#64) * 8#64 from rfl,
                              bv64_mul8_ofNat (by omega)]
                            exact h1
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              dsimp only
                              refine ⟨stepPtr, hld, ?_⟩
                              refine wp_call_ro_trie_find_child hFindCh hcsA hstepRo
                                (fun ch hch => by
                                  obtain ⟨kp, kn, _, htek, _⟩ := hcsCh ch hch
                                  exact ⟨kp, kn, htek⟩) hmR ?_
                              intro nextT hnext
                              by_cases hnt0 : nextT = 0#64
                              · subst hnt0
                                sym => fsteps_nogrp; tactic => exact fun h => absurd rfl h
                              sym =>
                                fsteps_nogrp
                                · tactic => bv_omega
                                · tactic => exact hFindCont csArr cs hcsA hcsCh nextT hnext hnt0
                        · rcases hcsBr with ⟨ht1, cs, hcsA, hcsCh⟩ |
                            ⟨ht2, thHdr, forced, thne, thev, thtag, hcthh, hcthf, hforced⟩
                          · rw [ht1]
                            sym => fsteps_nogrp; tactic => exact ⟨rfl, cs, hcsA, hcsCh⟩
                          · rw [ht2]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_ro_is_ptr hIsPtr
                                simp only [Arg.val, bne_iff_ne.mpr thne, thev, beq_self_eq_true,
                                  Bool.and_self, ↓reduceIte]
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_ro_obj_tag_ptr hTag thne thev hcthh hmR ?_
                                rw [thtag]
                              fsteps_nogrp
                              ftactic => refine wp_load_ro64 hcthf hmR ?_
                              ftactic =>
                                rcases hforced with rfl | ⟨cs, hcsA, hcsCh⟩
                                · sym => fsteps_nogrp; tactic => exact fun h => absurd rfl h
                                have hneF : forced ≠ 0#64 := by
                                  rcases hcsA with ⟨_, hne, _⟩; exact hne
                                sym => fsteps_nogrp; tactic => exact ⟨rfl, cs, hcsA, hcsCh⟩
                · rcases h12 with h | h <;> (rw [h]; sym => fsteps_nogrp; tactic => rfl)

theorem lk_ro_env_find_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hHash : Γ.Has "lk_ro_name_hash" lkRoNameHashSpec)
    (hPhm : Γ.Has "lk_ro_phashmap_find" lkRoPhashmapFindSpec)
    (hITree : Γ.Has "lk_ro_itree_find" lkRoItreeFindSpec) :
    ∀ xs m Q X, lkRoEnvFindSpec xs m Q X → Func.wp Γ lk_ro_env_find.body xs m Q X := by
  dsimp [lk_ro_env_find]
  rintro ⟨env, namePtr, pathPtr, pathCap, ⟨⟩⟩ m Q X
    ⟨m_ro, em, nm, pathWs, R, henv, hnm, hnmD, hwsL, hwsFit, hm, hQ⟩
  unfold Func.wp lk_ro_env_find_body
  rcases henv with ⟨cmap, localRoot, iconsts, tree, envNe, envEv, cmapNe, cmapEv,
    icNe, icEv, trNe, trEv, hcCmap, hcIc, hcLoc, hcTree, hphm, hitree⟩
  have hmR : (Eq m_ro ⋆ (array64 pathPtr pathWs ⋆ R)) m := by sep_ac hm
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr envNe, envEv, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcCmap) hmR ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr cmapNe, cmapEv, beq_self_eq_true, Bool.and_self,
        ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hcLoc) hmR ?_
    fsteps_nogrp
    ftactic => refine wp_call_ro_name_hash hHash hnm hmR ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hPhm
      refine ⟨m_ro, nm, em.localMap, (array64 pathPtr pathWs ⋆ R), hnm, hnmD, rfl, hphm, hmR, ?_⟩
      cases hloc : em.localMap nm with
      | some ci =>
        dsimp only; intro r hrNe hci
        sym =>
          fsteps
          tactic => exact hQ r pathWs m rfl (fun _ => ⟨ci, by simp [roEnvFindPure, hloc], hci⟩) hm
      | none =>
        dsimp only
        sym =>
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcIc) hmR ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr icNe, icEv, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_f1 hcTree) hmR ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr trNe, trEv, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          ftactic => by_cases hpb0 : pathPtr = 0#64
          · ftactic => rw [hpb0]
            fsteps_nogrp; tactic => exact hQ 0#64 pathWs m rfl (fun h => absurd rfl h) hm
          fsteps_nogrp
          ftactic =>
            let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (depth, cur, ()) m' =>
              depth.toNat ≤ 64 ∧ depth.toNat ≤ pathCap.toNat ∧
              ∃ (curNm : RoNameVal) (pathWs' : List (BitVec 64)) (pathNms : List RoNameVal),
                pathWs'.length = pathWs.length ∧ pathNms.length = depth.toNat ∧
                depth.toNat + curNm.depth = nm.depth ∧ pathNms[0]?.getD curNm = nm ∧
                RoName m_ro cur curNm ∧ (Eq m_ro ⋆ (array64 pathPtr pathWs' ⋆ R)) m' ∧
                ∀ k p kn, k < depth.toNat → pathWs'[k]? = some p → pathNms[k]? = some kn →
                  RoName m_ro p kn ∧ kn.parent = (pathNms[k + 1]?.getD curNm)
            refine wp_loop_inv Inv (fun (depth, _, ()) _ => nm.depth - depth.toNat)
              (fun J hJ => ?_) (fun J (depth, cur, ()) m' hInv ih => ?_)
            · exact hJ (0#64, namePtr, ()) m ⟨Nat.zero_le _, Nat.zero_le _, nm, pathWs, [],
                rfl, rfl, by simp, rfl, hnm, hmR, fun _ _ _ hk => absurd hk (by simp)⟩
            rcases hInv with ⟨hd64, hdCap, curNm, pathWs', pathNms, hws'L, hpnL, hsumD, htgtNm,
              hcurRo, hm', hpathInv⟩
            clear hm hmR envNe envEv cmapNe cmapEv icNe icEv trNe trEv hcCmap hcIc hcLoc hcTree hphm
            by_cases hcur1 : cur = 1#64
            · subst hcur1
              have hcurAnon : curNm = .anon := by
                cases curNm with
                | anon => rfl
                | str _ _ _ => rcases hcurRo with ⟨_, _, _, _, hev, _⟩; cases hev
                | num _ _ _ => rcases hcurRo with ⟨_, _, _, _, hev, _⟩; cases hev
              subst hcurAnon
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hITree
                  refine ⟨m_ro, .anon, em.importedLookup, pathWs', pathNms, 64, R, hd64,
                    by rw [hws'L, hwsL]; exact hdCap, by rw [hws'L]; exact hwsFit,
                    hpnL, hitree, hpathInv, by sep_ac hm', fun r hr => ?_⟩
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine hQ r pathWs' m' hws'L (fun hne0 => ?_) (by sep_ac hm')
                      obtain ⟨ci, himp, hci⟩ := hr hne0
                      rw [htgtNm] at himp
                      exact ⟨ci, by simp [roEnvFindPure, hloc, himp], hci⟩
            · have hcurPtr : cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64 ∧
                  ∃ prePtr, RoCell64 m_ro (cur + 8#64) prePtr ∧
                    RoName m_ro prePtr curNm.parent ∧ curNm.parent.depth + 1 = curNm.depth := by
                cases curNm with
                | anon => exact absurd hcurRo hcur1
                | str _ _ _ =>
                  rcases hcurRo with ⟨_, pP, _, h0, hev, _, _, hcP, _, _, hroP, _⟩
                  exact ⟨h0, hev, pP, hcP, hroP, rfl⟩
                | num _ _ _ =>
                  rcases hcurRo with ⟨_, pP, _, h0, hev, _, _, hcP, _, _, hroP, _⟩
                  exact ⟨h0, hev, pP, hcP, hroP, rfl⟩
              obtain ⟨hcne, hcev, prePtr, hcPre, hroPre, hparD⟩ := hcurPtr
              by_cases hcapBad : ¬ (depth.toNat < pathCap.toNat ∧ depth.toNat < 64)
              · have hultC : depth.ult pathCap = false := by unfold BitVec.ult; simp; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_ro_is_ptr hIsPtr
                    simp only [Arg.val, bne_iff_ne.mpr hcne, hcev, beq_self_eq_true,
                      Bool.and_self, ↓reduceIte]
                  fsteps_nogrp
                  tactic =>
                    exact hQ 0#64 pathWs' m' hws'L (fun h => absurd rfl h) (by sep_ac hm')
              · have hcapOk : depth.toNat < pathCap.toNat ∧ depth.toNat < 64 :=
                  Classical.not_not.mp hcapBad
                have hultC : depth.ult pathCap = true := by unfold BitVec.ult; simp [hcapOk.1]
                have hult64 : depth.ult 64#64 = true := by unfold BitVec.ult; simp [hcapOk.2]
                have hdIdx : (depth * 8#64).toNat / 8 = depth.toNat := bv64_mul8_div8 (by omega)
                have hnextD : (depth + 1).toNat = depth.toNat + 1 := by bv_omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_ro_is_ptr hIsPtr
                    simp only [Arg.val, bne_iff_ne.mpr hcne, hcev, beq_self_eq_true, Bool.and_self,
                      ↓reduceIte]
                  fsteps_nogrp
                  ftactic =>
                    rename_i m1 pk1 hpk1 _ hm1
                    refine wp_call_ro_ctor_get hGet (by simpa using hcPre) hm1 ?_
                  fsteps_nogrp
                  · tactic => omega
                  · tactic =>
                      have hpk : pk1 = pathWs'.set depth.toNat cur := by rw [hpk1, hdIdx]
                      rw [hpk] at hm1
                      refine ⟨by omega, by omega, curNm.parent, pathWs'.set depth.toNat cur,
                        pathNms ++ [curNm], by simp [hws'L], by simp [hpnL]; omega, by omega, ?_,
                        hroPre, hm1, ?_⟩
                      · cases pathNms with
                        | nil => simpa using htgtNm
                        | cons _ _ => simpa using htgtNm
                      · intro k p kn hk hp hkn
                        by_cases hkl : k < depth.toNat
                        · rw [List.getElem?_set_ne (by omega)] at hp
                          rw [List.getElem?_append_left (by omega)] at hkn
                          obtain ⟨hroK, hparK⟩ := hpathInv k p kn hkl hp hkn
                          refine ⟨hroK, ?_⟩
                          by_cases hkl1 : k + 1 < depth.toNat
                          · rw [List.getElem?_append_left (by omega),
                              List.getElem?_eq_getElem (by omega), Option.getD_some]
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hparK
                            exact hparK
                          · have hke : k + 1 = depth.toNat := by omega
                            rw [hke, ← hpnL, List.getElem?_append_right (Nat.le_refl _),
                              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                            rw [hke, ← hpnL, List.getElem?_eq_none (Nat.le_refl _),
                              Option.getD_none] at hparK
                            exact hparK
                        · have hke : k = depth.toNat := by omega
                          subst hke
                          rw [List.getElem?_set_self (by omega), Option.some.injEq] at hp
                          rw [← hpnL, List.getElem?_append_right (Nat.le_refl _),
                            Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hkn
                          subst hp; subst hkn
                          refine ⟨hcurRo, ?_⟩
                          rw [List.getElem?_eq_none (by simp [hpnL]), Option.getD_none]

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvLookup
