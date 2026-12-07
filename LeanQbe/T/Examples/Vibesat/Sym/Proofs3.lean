/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Proofs2
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Vibesat.Sym.Proofs3`: FrameCalc WP Proofs for `vsb1_verify_and_emit`, `vsb1_symbreak_bytes`
& `ModuleOk vsb1HostEnv vsb1HostMod`

Completes the FrameCalc WP verification (`set_option framecalc.check true`, `<= std3`, `0` sorry)
of all 14 C0 functions of `vsb1HostMod`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.FC
open LeanQbe.T.C0Step
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Vibesat.Xor
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 1. Pure & Spatial Workspace Carving Helpers -/

public theorem cnf1Decoded_of_copy {cs outWs : List (BitVec 32)} {nv0 : Nat}
    {F0 : List (List Nat)} (hdec : Cnf1Decoded cs nv0 F0)
    (houtL : outWs.length = 16384) (hcsL : cs.length ≤ 16384)
    (htk : outWs.take (cs.getD 3 0#32).toNat = cs.take (cs.getD 3 0#32).toNat) :
    Cnf1Decoded outWs nv0 F0 := by
  rcases hdec with ⟨hcs4, hmagic, hnv, hnv28, htot4, htotLe, offs, hoffsL, hscan⟩
  have hget : ∀ i < 4, outWs.getD i 0#32 = cs.getD i 0#32 := by
    intro i hi
    have h1 : (outWs.take (cs.getD 3 0#32).toNat)[i]? =
        (cs.take (cs.getD 3 0#32).toNat)[i]? := congrArg (·[i]?) htk
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at h1
    simp only [List.getD_eq_getElem?_getD, h1]
  refine ⟨by omega, ?_, ?_, hnv28, ?_, ?_, offs, ?_, ?_⟩
  · rw [hget 0 (by decide)]; exact hmagic
  · rw [hget 1 (by decide)]; exact hnv
  · rw [hget 3 (by decide)]; exact htot4
  · rw [hget 3 (by decide)]; omega
  · rw [hget 2 (by decide)]; exact hoffsL
  · rw [hget 3 (by decide), htk]; exact hscan

private theorem toBytes4_ofInt32_eq_s (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 x).toInt = Int.toBytes 4 x := by
  rw [← Int.toBytes_emod 4, ← Int.toBytes_emod 4 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 32 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 32 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 32 = ((2 ^ 32 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

public theorem exists_words32_s :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 4 * k → ∃ ws : List (BitVec 32), ws.length = k ∧ bytesOf (t := i32) ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h4 : 4 ≤ bs.length := by omega
    have hlen1 : (bs.take 4).length = 4 := List.length_take_of_le h4
    have hlen2 : (bs.drop 4).length = 4 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words32_s k (bs.drop 4) hlen2
    refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.take 4)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes (bs.take 4))).toInt ++
      bytesOf (t := i32) ws = bs
    rw [hbw, toBytes4_ofInt32_eq_s]
    have htb := Int.toBytes_ofBytes_all (bs.take 4)
    rw [hlen1] at htb
    rw [htb]; exact List.take_append_drop 4 bs

public theorem array32_eq_bytes_s (p : BitVec 64) (ws : List (BitVec 32))
    (h : 4 * ws.length ≤ 2 ^ 64) : array (t := i32) p ws = bytes p (bytesOf (t := i32) ws) := by
  funext m; apply propext
  exact ⟨fun hm => (array_eq_bytesOf (t := i32) p ws h hm).symm,
    fun hm => by rw [← hm]; exact array_bytes (t := i32) p ws h⟩

public theorem toNat_mod4_of_and3_s (n : BitVec 64) (h : n &&& 3#64 = 0#64) :
    n.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1
  exact h1

public theorem toNat_shr2_s (n : BitVec 64) : (n >>> (2 : BitVec 64)).toNat = n.toNat / 4 := by
  change (n >>> (2 : BitVec 64).toNat).toNat = n.toNat / 4
  rw [BitVec.toNat_ushiftRight, show (2 : BitVec 64).toNat = 2 from rfl,
    Nat.shiftRight_eq_div_pow]

public theorem toNat_mod4_of_and3_u32_s (w : BitVec 32) (h : w &&& 3#32 = 0#32) :
    w.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1
  exact h1

public theorem toNat_shr2_u32_s (w : BitVec 32) :
    (w >>> (2 : BitVec 32)).toNat = w.toNat / 4 := by
  change (w >>> (2 : BitVec 32).toNat).toNat = w.toNat / 4
  rw [BitVec.toNat_ushiftRight, show (2 : BitVec 32).toNat = 2 from rfl,
    Nat.shiftRight_eq_div_pow]

private theorem bv64_add_p3 (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_sub_p3 (a b : BitVec 64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le h

private theorem bv64_mul2_p3 (a : BitVec 64) (h : 2 * a.toNat < 2 ^ 64) :
    (a * 2#64).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_mul, show (2#64).toNat = 2 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem region_split_at {a b : BitVec 64} {n m1 m2 : Nat}
    (hn : n = m1 + m2) (hb : a + BitVec.ofNat 64 m1 = b) (hfit : m1 + m2 ≤ 2 ^ 64) :
    region a n = (region a m1 ⋆ region b m2) := by
  subst hn hb; exact region_split hfit

private theorem region_pop_slice16384 {a : BitVec 64} {rem : Nat}
    (hle : 65536 ≤ rem) (hfit : rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a rem ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = 16384 ∧
      (array (t := i32) a ws ⋆ region (a + 65536#64) (rem - 65536) ⋆ R) m := by
  have hsum : 65536 + (rem - 65536) = rem := by omega
  rw [← hsum, region_split (by omega)] at hm
  have hm1 : (region a (4 * 16384) ⋆ (region (a + 65536#64) (rem - 65536) ⋆ R)) m := by
    change (region a 65536 ⋆ (region (a + BitVec.ofNat 64 65536) (rem - 65536) ⋆ R)) m
    framecalc using hm
  have hm2 := sep_mono (fun _ hr => region_to_array_bits (b := 4) a 16384 (by decide) hr) hm1
  rw [sep_ex_l] at hm2
  obtain ⟨ws, hm2⟩ := hm2
  rw [sep_pure_l] at hm2
  obtain ⟨hwlen, hm3⟩ := hm2
  exact ⟨ws, hwlen, by framecalc using hm3⟩

public theorem carve_vsb1_work {work : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region work n ⋆ R) m) :
    ∃ out0 offs0 ord0 supp0 perm0 mark0 seen0 : List (BitVec 32),
      Vsb1SliceLens out0 offs0 ord0 supp0 perm0 mark0 seen0 ∧
      (Vsb1WorkSlices work out0 offs0 ord0 supp0 perm0 mark0 seen0 ⋆
        region (work + 458752#64) (n - 458752) ⋆ R) m := by
  obtain ⟨out0, hl0, hm⟩ := region_pop_slice16384 (by omega) hfit hm
  have hm : (region (work + 65536#64) (n - 65536) ⋆ (array (t := i32) work out0 ⋆ R)) m := by
    framecalc using hm
  obtain ⟨offs0, hl1, hm⟩ := region_pop_slice16384 (by omega) (by omega) hm
  have ha1 : work + 65536#64 + 65536#64 = work + 131072#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, show n - 65536 - 65536 = n - 131072 by omega] at hm
  have hm : (region (work + 131072#64) (n - 131072) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆ R)) m := by
    framecalc using hm
  obtain ⟨ord0, hl2, hm⟩ := region_pop_slice16384 (by omega) (by omega) hm
  have ha2 : work + 131072#64 + 65536#64 = work + 196608#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha2, show n - 131072 - 65536 = n - 196608 by omega] at hm
  have hm : (region (work + 196608#64) (n - 196608) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆
        array (t := i32) (work + 131072#64) ord0 ⋆ R)) m := by framecalc using hm
  obtain ⟨supp0, hl3, hm⟩ := region_pop_slice16384 (by omega) (by omega) hm
  have ha3 : work + 196608#64 + 65536#64 = work + 262144#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha3, show n - 196608 - 65536 = n - 262144 by omega] at hm
  have hm : (region (work + 262144#64) (n - 262144) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆
        array (t := i32) (work + 131072#64) ord0 ⋆
        array (t := i32) (work + 196608#64) supp0 ⋆ R)) m := by framecalc using hm
  obtain ⟨perm0, hl4, hm⟩ := region_pop_slice16384 (by omega) (by omega) hm
  have ha4 : work + 262144#64 + 65536#64 = work + 327680#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha4, show n - 262144 - 65536 = n - 327680 by omega] at hm
  have hm : (region (work + 327680#64) (n - 327680) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆
        array (t := i32) (work + 131072#64) ord0 ⋆
        array (t := i32) (work + 196608#64) supp0 ⋆
        array (t := i32) (work + 262144#64) perm0 ⋆ R)) m := by framecalc using hm
  obtain ⟨mark0, hl5, hm⟩ := region_pop_slice16384 (by omega) (by omega) hm
  have ha5 : work + 327680#64 + 65536#64 = work + 393216#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha5, show n - 327680 - 65536 = n - 393216 by omega] at hm
  have hm : (region (work + 393216#64) (n - 393216) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆
        array (t := i32) (work + 131072#64) ord0 ⋆
        array (t := i32) (work + 196608#64) supp0 ⋆
        array (t := i32) (work + 262144#64) perm0 ⋆
        array (t := i32) (work + 327680#64) mark0 ⋆ R)) m := by framecalc using hm
  obtain ⟨seen0, hl6, hm⟩ := region_pop_slice16384 (by omega) (by omega) hm
  have ha6 : work + 393216#64 + 65536#64 = work + 458752#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha6, show n - 393216 - 65536 = n - 458752 by omega] at hm
  exact ⟨out0, offs0, ord0, supp0, perm0, mark0, seen0,
    ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6⟩, by framecalc using hm⟩

private theorem array16384_to_region {a : BitVec 64} {ws : List (BitVec 32)}
    (hl : ws.length = 16384) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) a ws ⋆ R) m) :
    (region a 65536 ⋆ R) m := by
  refine sep_mono (fun _ ha => ?_) hm
  have hr := array_to_region (t := i32) (by rw [hl]; decide) ha
  simpa [Ty.bytes, Ty.size, i32, hl] using hr

private theorem merge_slice_region {a : BitVec 64} {ws : List (BitVec 32)} {rem : Nat}
    (hl : ws.length = 16384) (hfit : 65536 + rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) a ws ⋆ region (a + 65536#64) rem ⋆ R) m) :
    (region a (65536 + rem) ⋆ R) m := by
  have hm' : (array (t := i32) a ws ⋆ (region (a + 65536#64) rem ⋆ R)) m := by framecalc
  have h1 := array16384_to_region hl hm'
  have h2 : ((region a 65536 ⋆ region (a + BitVec.ofNat 64 65536) rem) ⋆ R) m := by
    change ((region a 65536 ⋆ region (a + 65536#64) rem) ⋆ R) m
    framecalc using h1
  rwa [region_merge_eq rfl hfit] at h2

public theorem collapse_vsb1_work_tail {work : BitVec 64} {n : Nat}
    {outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) :
    (array (t := i32) work outWs ⋆ region (work + 65536#64) (n - 65536) ⋆ R) m := by
  rcases hlens with ⟨_, hl1, hl2, hl3, hl4, hl5, hl6⟩
  have hm6 : (array (t := i32) (work + 393216#64) seenWs ⋆
      region ((work + 393216#64) + 65536#64) (n - 458752) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) ordWs ⋆
        array (t := i32) (work + 196608#64) suppWs ⋆
        array (t := i32) (work + 262144#64) permWs ⋆
        array (t := i32) (work + 327680#64) markWs ⋆ R)) m := by
    have ha : (work + 393216#64) + 65536#64 = work + 458752#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; framecalc using hm
  have hr6 := merge_slice_region hl6 (by omega) hm6
  rw [show 65536 + (n - 458752) = n - 393216 by omega] at hr6
  have hm5 : (array (t := i32) (work + 327680#64) markWs ⋆
      region ((work + 327680#64) + 65536#64) (n - 393216) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) ordWs ⋆
        array (t := i32) (work + 196608#64) suppWs ⋆
        array (t := i32) (work + 262144#64) permWs ⋆ R)) m := by
    have ha : (work + 327680#64) + 65536#64 = work + 393216#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; framecalc using hr6
  have hr5 := merge_slice_region hl5 (by omega) hm5
  rw [show 65536 + (n - 393216) = n - 327680 by omega] at hr5
  have hm4 : (array (t := i32) (work + 262144#64) permWs ⋆
      region ((work + 262144#64) + 65536#64) (n - 327680) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) ordWs ⋆
        array (t := i32) (work + 196608#64) suppWs ⋆ R)) m := by
    have ha : (work + 262144#64) + 65536#64 = work + 327680#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; framecalc using hr5
  have hr4 := merge_slice_region hl4 (by omega) hm4
  rw [show 65536 + (n - 327680) = n - 262144 by omega] at hr4
  have hm3 : (array (t := i32) (work + 196608#64) suppWs ⋆
      region ((work + 196608#64) + 65536#64) (n - 262144) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) ordWs ⋆ R)) m := by
    have ha : (work + 196608#64) + 65536#64 = work + 262144#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; framecalc using hr4
  have hr3 := merge_slice_region hl3 (by omega) hm3
  rw [show 65536 + (n - 262144) = n - 196608 by omega] at hr3
  have hm2 : (array (t := i32) (work + 131072#64) ordWs ⋆
      region ((work + 131072#64) + 65536#64) (n - 196608) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆ R)) m := by
    have ha : (work + 131072#64) + 65536#64 = work + 196608#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; framecalc using hr3
  have hr2 := merge_slice_region hl2 (by omega) hm2
  rw [show 65536 + (n - 196608) = n - 131072 by omega] at hr2
  have hm1 : (array (t := i32) (work + 65536#64) offsWs ⋆
      region ((work + 65536#64) + 65536#64) (n - 131072) ⋆
      (array (t := i32) work outWs ⋆ R)) m := by
    have ha : (work + 65536#64) + 65536#64 = work + 131072#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; framecalc using hr2
  have hr1 := merge_slice_region hl1 (by omega) hm1
  rw [show 65536 + (n - 131072) = n - 65536 by omega] at hr1
  framecalc using hr1

public theorem collapse_vsb1_work_all {work : BitVec 64} {n : Nat}
    {outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) :
    (region work n ⋆ R) m := by
  have htail := collapse_vsb1_work_tail hn hfit hlens hm
  have hfull := merge_slice_region hlens.1 (by omega) htail
  rwa [show 65536 + (n - 65536) = n by omega] at hfull

/-! ## 2. `vsb1_verify_and_emit` WP Proof -/

private theorem rollback_copy_wp {Γ : Env}
    (hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec)
    {cnf cert work totWBv : BitVec 64}
    {cs certs outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)}
    {nv0 : Nat} {F0 : List (List Nat)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hlens : Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs)
    (hcsL : cs.length ≤ 16384)
    (hdec : Cnf1Decoded cs nv0 F0)
    (htotEq : totWBv.toNat = (cs.getD 3 0#32).toNat)
    (hm : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (outWs' ordWs' suppWs' permWs' markWs' seenWs' : List (BitVec 32))
        (mem' : Mem 64),
      Vsb1SliceLens outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' →
      (r = 0#64 ∨ r = 1#64) →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' ⋆ R) mem' →
      (∃ outNv outCls, Cnf1Decoded outWs' outNv outCls ∧
        (SatExists outCls ↔ SatExists F0)) →
      Q (r, ()) mem') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_copy_u32"
      (Arg.var work, Arg.var cnf, Arg.var totWBv, ()) fun _ =>
        .ret (Arg.imm 0, ())) m := by
  have htotLeCs : totWBv.toNat ≤ cs.length := by rw [htotEq]; exact hdec.2.2.2.2.2.1
  have htotLeOut : totWBv.toNat ≤ outWs.length := by rw [hlens.1]; omega
  refine wp_call_of_spec _ _ (hCopy (work, cnf, totWBv, ()) m _ X
    ⟨outWs, cs,
      array (t := i32) cert certs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) ordWs ⋆
        array (t := i32) (work + 196608#64) suppWs ⋆
        array (t := i32) (work + 262144#64) permWs ⋆
        array (t := i32) (work + 327680#64) markWs ⋆
        array (t := i32) (work + 393216#64) seenWs ⋆ R,
      by framecalc, htotLeOut, htotLeCs, by rw [hlens.1]; decide, by omega, ?_⟩)
  intro outR mR houtRL htkR _ hmR
  sym =>
    fsteps
    tactic =>
      have houtRL16 : outR.length = 16384 := houtRL.trans hlens.1
      rw [htotEq] at htkR
      exact hQ 0#64 outR ordWs suppWs permWs markWs seenWs mR
        ⟨houtRL16, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hlens.2.2.2.2.1,
          hlens.2.2.2.2.2.1, hlens.2.2.2.2.2.2⟩
        (Or.inl rfl) (by framecalc using hmR)
        ⟨nv0, F0, cnf1Decoded_of_copy hdec houtRL16 hcsL htkR, Iff.rfl⟩

private theorem rollback_reset_copy_wp {Γ : Env}
    (hReset : Γ.Has "vsb1_reset_perm" vsb1ResetPermSpec)
    (hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec)
    {cnf cert work nvBv totWBv : BitVec 64}
    {cs certs outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)}
    {nv0 : Nat} {F0 : List (List Nat)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hlens : Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs)
    (hnv8192 : nv0 ≤ 8192) (hnvEq : nvBv.toNat = nv0)
    (hcsL : cs.length ≤ 16384) (hdec : Cnf1Decoded cs nv0 F0)
    (htotEq : totWBv.toNat = (cs.getD 3 0#32).toNat)
    (hm : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (outWs' ordWs' suppWs' permWs' markWs' seenWs' : List (BitVec 32))
        (mem' : Mem 64),
      Vsb1SliceLens outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' →
      (r = 0#64 ∨ r = 1#64) →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' ⋆ R) mem' →
      (∃ outNv outCls, Cnf1Decoded outWs' outNv outCls ∧
        (SatExists outCls ↔ SatExists F0)) →
      Q (r, ()) mem') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_reset_perm"
      (Arg.var (work + 196608#64), Arg.var (work + 262144#64), Arg.var nvBv, ()) fun _ =>
        .call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_copy_u32"
          (Arg.var work, Arg.var cnf, Arg.var totWBv, ()) fun _ =>
            .ret (Arg.imm 0, ())) m := by
  have hnvS : nvBv.toNat ≤ suppWs.length := by rw [hnvEq, hlens.2.2.2.1]; omega
  have hnvP : nvBv.toNat ≤ permWs.length := by rw [hnvEq, hlens.2.2.2.2.1]; omega
  refine wp_call_of_spec _ _ (hReset (work + 196608#64, work + 262144#64, nvBv, ()) m _ X
    ⟨suppWs, permWs,
      array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) ordWs ⋆
        array (t := i32) (work + 327680#64) markWs ⋆
        array (t := i32) (work + 393216#64) seenWs ⋆ R,
      by framecalc, by rw [hnvEq]; exact hnv8192, hnvS, hnvP,
      by rw [hlens.2.2.2.1]; decide, by rw [hlens.2.2.2.2.1]; decide, ?_⟩)
  intro suppR permR m1 hsuppRL hpermRL _ hm1
  exact rollback_copy_wp hCopy
    ⟨hlens.1, hlens.2.1, hlens.2.2.1, hsuppRL.trans hlens.2.2.2.1,
      hpermRL.trans hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, hlens.2.2.2.2.2.2⟩
    hcsL hdec htotEq (by framecalc using hm1) hQ

private structure Vsb1GenCtx (Γ : Env) (cnf cert work nvBv nClsBv totWBv nOrdBv nGensBv : BitVec 64)
    (cs certs offsWs ord1 : List (BitVec 32)) (nv0 : Nat) (F0 : List (List Nat))
    (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) : Prop where
  hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec
  hReset : Γ.Has "vsb1_reset_perm" vsb1ResetPermSpec
  hLoadGen : Γ.Has "vsb1_load_gen_perm" vsb1LoadGenPermSpec
  hCheckBij : Γ.Has "vsb1_check_bijective" vsb1CheckBijectiveSpec
  hCheckCls : Γ.Has "vsb1_check_gen_clauses" vsb1CheckGenClausesSpec
  hCheckPref : Γ.Has "vsb1_check_ord_prefix" vsb1CheckOrdPrefixSpec
  hEmitSbp : Γ.Has "vsb1_emit_sbp" vsb1EmitSbpSpec
  hcs16384 : cs.length ≤ 16384
  hnv8192 : nv0 ≤ 8192
  hcert32 : certs.length < 2 ^ 32
  htot4 : 4 ≤ (cs.getD 3 0#32).toNat
  htotCs : (cs.getD 3 0#32).toNat ≤ cs.length
  hnClsLe : (cs.getD 2 0#32).toNat ≤ 16384
  hnvBvNat : nvBv.toNat = nv0
  hnClsBvNat : nClsBv.toNat = (cs.getD 2 0#32).toNat
  htotWBvNat : totWBv.toNat = (cs.getD 3 0#32).toNat
  hnOrdNat : nOrdBv.toNat ≤ nv0
  hdec : Cnf1Decoded cs nv0 F0
  hscan : ScanClausesRel cs (2 * nv0) 4 (cs.getD 3 0#32).toNat
    (offsWs.take (cs.getD 2 0#32).toNat) F0
  hordBnd : ∀ q < nOrdBv.toNat, (ord1.getD q 0#32).toNat < nv0
  hQ : ∀ (r : BitVec 64) (outWs' ordWs' suppWs' permWs' markWs' seenWs' : List (BitVec 32))
      (mem' : Mem 64),
    Vsb1SliceLens outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' →
    (r = 0#64 ∨ r = 1#64) →
    (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' ⋆ R) mem' →
    (∃ outNv outCls, Cnf1Decoded outWs' outNv outCls ∧
      (SatExists outCls ↔ SatExists F0)) →
    Q (r, ()) mem'

private def vsb1RollbackExpr (cnf work totWBv : BitVec 64) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_copy_u32"
    (Arg.var work, Arg.var cnf, Arg.var totWBv, ()) fun _ =>
    .ret (Arg.imm 0, ())

private def vsb1ResetRollbackExpr (cnf work nvBv totWBv : BitVec 64) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_reset_perm"
    (Arg.var (work + 196608#64), Arg.var (work + 262144#64), Arg.var nvBv, ()) fun _ =>
    vsb1RollbackExpr cnf work totWBv

private def vsb1GenCallsExpr (cnf cert work nvBv nClsBv totWBv nOrdBv cpos g
    sposBv tposBv iposBv nSuppBv nTouchBv sbpLenBv needBv : BitVec 64)
    (J : Cont [i64, i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "vsb1_load_gen_perm"
    (Arg.var cert, Arg.var sposBv, Arg.var nSuppBv, Arg.var nvBv,
      Arg.var (work + 196608#64), Arg.var (work + 262144#64), ()) fun p =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
            args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
    .jnz (Arg.var p.fst) (vsb1ResetRollbackExpr cnf work nvBv totWBv)
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "vsb1_check_bijective"
        (Arg.var cert, Arg.var sposBv, Arg.var nSuppBv,
          Arg.var (work + 196608#64), Arg.var (work + 393216#64), Arg.var nvBv, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
        .jnz (Arg.var p.fst) (vsb1ResetRollbackExpr cnf work nvBv totWBv)
          (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "vsb1_check_gen_clauses"
            (Arg.var cnf, Arg.var nClsBv, Arg.var cert, Arg.var tposBv,
              Arg.var nTouchBv, Arg.var work, ()) fun p =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                    args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
            .jnz (Arg.var p.fst) (vsb1ResetRollbackExpr cnf work nvBv totWBv)
              (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "vsb1_check_ord_prefix"
                (Arg.var (work + 131072#64), Arg.var nOrdBv, Arg.var cert, Arg.var iposBv,
                  Arg.var sbpLenBv, Arg.var (work + 196608#64), ()) fun p =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                        args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
                .jnz (Arg.var p.fst) (vsb1ResetRollbackExpr cnf work nvBv totWBv)
                  (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "vsb1_emit_sbp"
                    (Arg.var work, Arg.var (work + 131072#64), Arg.var cert, Arg.var iposBv,
                      Arg.var sbpLenBv, Arg.var (work + 262144#64), ()) fun p =>
                    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                            args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
                    .jnz (Arg.var p.fst) (vsb1ResetRollbackExpr cnf work nvBv totWBv)
                      (.call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_reset_perm"
                        (Arg.var (work + 196608#64), Arg.var (work + 262144#64),
                          Arg.var nvBv, ()) fun _ =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var cpos, Arg.var needBv, ()) } fun p =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var g, Arg.imm 1, ()) } fun p_1 =>
                        .jump J (Arg.var p.fst, Arg.var p_1.fst, ()))))))

private theorem vsb1_gen_calls_wp {Γ : Env}
    {cnf cert work nvBv nClsBv totWBv nOrdBv nGensBv cpos g : BitVec 64}
    {sposBv tposBv iposBv nSuppBv nTouchBv sbpLenBv needBv : BitVec 64}
    {cs certs offsWs ord1 outL suppL permL markL seenL : List (BitVec 32)}
    {nv0 curMv : Nat} {F0 Facc : List (List Nat)}
    {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64, i64]}
    (ctx : Vsb1GenCtx Γ cnf cert work nvBv nClsBv totWBv nOrdBv nGensBv cs certs offsWs ord1
      nv0 F0 R Q X)
    (hlL : Vsb1SliceLens outL offsWs ord1 suppL permL markL seenL)
    (hgLt : g.toNat < nGensBv.toNat)
    (hdecL : Cnf1Decoded outL curMv Facc)
    (hinvL : Vsb1StreamInv nv0 ((ord1.take nOrdBv.toNat).map BitVec.toNat) F0 curMv Facc)
    (hidL : ∀ v < nv0, suppL.getD v 0#32 = 0#32 ∧ (permL.getD v 0#32).toNat = 2 * v)
    (hmzL : ∀ x < 2 * nv0, markL.getD x 0#32 = 0#32)
    (hml : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outL offsWs ord1 suppL permL markL seenL ⋆ R) ml)
    (hsposNat : sposBv.toNat = cpos.toNat + 3)
    (htposNat : tposBv.toNat = cpos.toNat + 3 + 2 * nSuppBv.toNat)
    (hiposNat : iposBv.toNat = cpos.toNat + 3 + 2 * nSuppBv.toNat + 2 * nTouchBv.toNat)
    (hneedFit : cpos.toNat + 3 + 2 * nSuppBv.toNat + 2 * nTouchBv.toNat + sbpLenBv.toNat ≤
      certs.length)
    (ih : ∀ ys m',
      (nGensBv.toNat - ys.2.1.toNat < nGensBv.toNat - g.toNat) →
      (∃ (outL' suppL' permL' markL' seenL' : List (BitVec 32))
        (curMv' : Nat) (Facc' : List (List Nat)),
        Vsb1SliceLens outL' offsWs ord1 suppL' permL' markL' seenL' ∧
        ys.2.1.toNat ≤ nGensBv.toNat ∧
        Cnf1Decoded outL' curMv' Facc' ∧
        Vsb1StreamInv nv0 ((ord1.take nOrdBv.toNat).map BitVec.toNat) F0 curMv' Facc' ∧
        (∀ v < nv0, suppL'.getD v 0#32 = 0#32 ∧ (permL'.getD v 0#32).toNat = 2 * v) ∧
        (∀ x < 2 * nv0, markL'.getD x 0#32 = 0#32) ∧
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vsb1WorkSlices work outL' offsWs ord1 suppL' permL' markL' seenL' ⋆ R) m') →
      J ys m') :
    wp Γ Q X (vsb1GenCallsExpr cnf cert work nvBv nClsBv totWBv nOrdBv cpos g
      sposBv tposBv iposBv nSuppBv nTouchBv sbpLenBv needBv J) ml := by
  unfold vsb1GenCallsExpr vsb1ResetRollbackExpr vsb1RollbackExpr
  have hcert60 : certs.length < 2 ^ 60 := by have := ctx.hcert32; omega
  have hnv8192 := ctx.hnv8192
  have hnvBvNat := ctx.hnvBvNat
  have hcs16384 := ctx.hcs16384
  have htotWBvNat := ctx.htotWBvNat
  refine wp_call_of_spec _ _ (ctx.hLoadGen
    (cert, sposBv, nSuppBv, nvBv, work + 196608#64, work + 262144#64, ()) ml _ X
    ⟨certs, suppL, permL,
      array (t := i32) cnf cs ⋆ array (t := i32) work outL ⋆
        array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) ord1 ⋆
        array (t := i32) (work + 327680#64) markL ⋆
        array (t := i32) (work + 393216#64) seenL ⋆ R,
      by unfold Vsb1WorkSlices at hml; framecalc using hml, by omega,
      by rw [hnvBvNat]; exact hnv8192,
      by rw [hnvBvNat, hlL.2.2.2.1]; omega,
      by rw [hnvBvNat, hlL.2.2.2.2.1]; omega, hcert60,
      by rw [hlL.2.2.2.1]; decide,
      by rw [hlL.2.2.2.2.1]; decide,
      by rw [hnvBvNat]; exact hidL, ?_⟩)
  intro rLoad suppG permG mG hsuppGL hpermGL hrLoad01 hmG hloadOk
  clear hml
  c0_let_simp
  refine wp_jnz_of (fun _ => rollback_reset_copy_wp ctx.hReset ctx.hCopy
    ⟨hlL.1, hlL.2.1, hlL.2.2.1, hsuppGL.trans hlL.2.2.2.1,
      hpermGL.trans hlL.2.2.2.2.1, hlL.2.2.2.2.2.1, hlL.2.2.2.2.2.2⟩
    hnv8192 hnvBvNat hcs16384 ctx.hdec htotWBvNat
    (by unfold Vsb1WorkSlices; framecalc using hmG) ctx.hQ) (fun hcL => ?_)
  have hrLoad1 : rLoad = 1#64 := by
    rcases hrLoad01 with rfl | rfl
    · simp at hcL
    · rfl
  have ⟨hpermGBnd, hidG⟩ := hloadOk hrLoad1
  rw [hnvBvNat] at hpermGBnd hidG
  refine wp_call_of_spec _ _ (ctx.hCheckBij
    (cert, sposBv, nSuppBv, work + 196608#64, work + 393216#64, nvBv, ()) mG _ X
    ⟨certs, suppG, seenL,
      array (t := i32) cnf cs ⋆ array (t := i32) work outL ⋆
        array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) ord1 ⋆
        array (t := i32) (work + 262144#64) permG ⋆
        array (t := i32) (work + 327680#64) markL ⋆ R,
      by framecalc using hmG, by omega,
      by rw [hnvBvNat]; exact hnv8192,
      by rw [hsuppGL, hnvBvNat, hlL.2.2.2.1]; omega,
      by rw [hnvBvNat, hlL.2.2.2.2.2.2]; omega, hcert60,
      by rw [hsuppGL, hlL.2.2.2.1]; decide,
      by rw [hlL.2.2.2.2.2.2]; decide, ?_⟩)
  intro rBij seenG mB hseenGL hrBij01 hmB
  clear hmG
  have hlGB : Vsb1SliceLens outL offsWs ord1 suppG permG markL seenG :=
    ⟨hlL.1, hlL.2.1, hlL.2.2.1, hsuppGL.trans hlL.2.2.2.1,
      hpermGL.trans hlL.2.2.2.2.1, hlL.2.2.2.2.2.1,
      hseenGL.trans hlL.2.2.2.2.2.2⟩
  c0_let_simp
  refine wp_jnz_of (fun _ => rollback_reset_copy_wp ctx.hReset ctx.hCopy
    hlGB hnv8192 hnvBvNat hcs16384 ctx.hdec htotWBvNat
    (by unfold Vsb1WorkSlices; framecalc using hmB) ctx.hQ) (fun _ => ?_)
  refine wp_call_of_spec _ _ (ctx.hCheckCls
    (cnf, nClsBv, cert, tposBv, nTouchBv, work, ()) mB _ X
    ⟨cs, certs, outL, offsWs, ord1, suppG, permG, markL, seenG,
      nv0, (cs.getD 3 0#32).toNat, F0, R,
      by unfold Vsb1WorkSlices; framecalc using hmB, hlGB, hnv8192,
      by rw [ctx.hnClsBvNat]; exact ctx.hnClsLe, ctx.htot4, ctx.htotCs, by omega,
      by omega, hcert60, by rw [ctx.hnClsBvNat]; exact ctx.hscan,
      hpermGBnd, hidG, hmzL, ?_⟩)
  intro rCls markG mC hmarkGL16 hrCls01 hmzG hmC hclsOk
  clear hmB
  have hlGC : Vsb1SliceLens outL offsWs ord1 suppG permG markG seenG :=
    ⟨hlGB.1, hlGB.2.1, hlGB.2.2.1, hlGB.2.2.2.1, hlGB.2.2.2.2.1,
      hmarkGL16, hlGB.2.2.2.2.2.2⟩
  c0_let_simp
  refine wp_jnz_of (fun _ => rollback_reset_copy_wp ctx.hReset ctx.hCopy
    hlGC hnv8192 hnvBvNat hcs16384 ctx.hdec htotWBvNat hmC ctx.hQ) (fun hcC => ?_)
  have hrCls1 : rCls = 1#64 := by
    rcases hrCls01 with rfl | rfl
    · simp at hcC
    · rfl
  have hpresG := hclsOk hrCls1
  have hnOrdNat := ctx.hnOrdNat
  refine wp_call_of_spec _ _ (ctx.hCheckPref
    (work + 131072#64, nOrdBv, cert, iposBv, sbpLenBv, work + 196608#64, ()) mC _ X
    ⟨ord1, certs, suppG, permG, nv0,
      array (t := i32) cnf cs ⋆ array (t := i32) work outL ⋆
        array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 262144#64) permG ⋆
        array (t := i32) (work + 327680#64) markG ⋆
        array (t := i32) (work + 393216#64) seenG ⋆ R,
      by unfold Vsb1WorkSlices at hmC; framecalc using hmC, by rw [hlGC.2.2.1]; omega, by omega,
      by rw [hlGC.2.2.2.1]; omega, by rw [hlGC.2.2.2.2.1]; omega,
      by rw [hlGC.2.2.1]; decide, hcert60,
      by rw [hlGC.2.2.2.1]; decide, ctx.hordBnd, hidG, ?_⟩)
  intro rPref hrPref01 hprefOk
  c0_let_simp
  refine wp_jnz_of (fun _ => rollback_reset_copy_wp ctx.hReset ctx.hCopy
    hlGC hnv8192 hnvBvNat hcs16384 ctx.hdec htotWBvNat hmC ctx.hQ) (fun hcP => ?_)
  have hrPref1 : rPref = 1#64 := by
    rcases hrPref01 with rfl | rfl
    · simp at hcP
    · rfl
  obtain ⟨hsbp1, _, hidxSl, hordPref⟩ := hprefOk hrPref1
  refine wp_call_of_spec _ _ (ctx.hEmitSbp
    (work, work + 131072#64, cert, iposBv, sbpLenBv, work + 262144#64, ()) mC _ X
    ⟨outL, ord1, certs, permG, nv0, curMv, nOrdBv.toNat, Facc,
      array (t := i32) cnf cs ⋆
        array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 196608#64) suppG ⋆
        array (t := i32) (work + 327680#64) markG ⋆
        array (t := i32) (work + 393216#64) seenG ⋆ R,
      by unfold Vsb1WorkSlices at hmC; framecalc using hmC, hlGC.1, hlGC.2.2.1, hlGC.2.2.2.2.1,
      by omega, by omega, hcert60, hsbp1, hinvL.mv_le, hnv8192,
      hdecL, ctx.hordBnd, hpermGBnd, hidxSl, ?_⟩)
  intro rEmit outNext mE houtNextL hrEmit01 hmE hemitOk
  clear hmC
  have hlGE : Vsb1SliceLens outNext offsWs ord1 suppG permG markG seenG :=
    ⟨houtNextL, hlGC.2.1, hlGC.2.2.1, hlGC.2.2.2.1,
      hlGC.2.2.2.2.1, hlGC.2.2.2.2.2.1, hlGC.2.2.2.2.2.2⟩
  c0_let_simp
  refine wp_jnz_of (fun _ => rollback_reset_copy_wp ctx.hReset ctx.hCopy
    hlGE hnv8192 hnvBvNat hcs16384 ctx.hdec htotWBvNat
    (by unfold Vsb1WorkSlices; framecalc using hmE) ctx.hQ) (fun hcE => ?_)
  have hrEmit1 : rEmit = 1#64 := by
    rcases hrEmit01 with rfl | rfl
    · simp at hcE
    · rfl
  have hdecNext := hemitOk hrEmit1
  refine wp_call_of_spec _ _ (ctx.hReset
    (work + 196608#64, work + 262144#64, nvBv, ()) mE _ X
    ⟨suppG, permG,
      array (t := i32) work outNext ⋆ array (t := i32) cnf cs ⋆
        array (t := i32) cert certs ⋆
        array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) ord1 ⋆
        array (t := i32) (work + 327680#64) markG ⋆
        array (t := i32) (work + 393216#64) seenG ⋆ R,
      by framecalc using hmE, by rw [hnvBvNat]; exact hnv8192,
      by rw [hlGE.2.2.2.1, hnvBvNat]; omega,
      by rw [hlGE.2.2.2.2.1, hnvBvNat]; omega,
      by rw [hlGE.2.2.2.1]; decide,
      by rw [hlGE.2.2.2.2.1]; decide, ?_⟩)
  intro suppN permN mN hsuppNL hpermNL hidN hmN
  clear hmE
  have hg1 : (g + 1).toNat = g.toNat + 1 :=
    bv64_add_p3 g 1 (by show g.toNat + 1 < 2 ^ 64; omega)
  c0_let_simp
  refine ih (_, _, ()) mN (by dsimp only; omega) ?_
  rw [hnvBvNat] at hidN
  let pairs := decodeSbpPairs ord1 certs permG iposBv.toNat sbpLenBv.toNat
  have hpB : ∀ p ∈ pairs, p.1 < nv0 ∧ p.2 < 2 * nv0 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨idx, hidx, rfl⟩
    have hu := ctx.hordBnd _ (hidxSl idx hidx)
    exact ⟨hu, hpermGBnd _ hu⟩
  exact ⟨outNext, suppN, permN, markG, seenG,
    curMv + sbpAuxCount pairs, Facc ++ sbpGenClauses curMv pairs,
    ⟨houtNextL, hlGE.2.1, hlGE.2.2.1, hsuppNL.trans hlGE.2.2.2.1,
      hpermNL.trans hlGE.2.2.2.2.1, hlGE.2.2.2.2.2.1, hlGE.2.2.2.2.2.2⟩,
    by dsimp only; omega, hdecNext,
    vsb1StreamInv_step hinvL hpresG hordPref hpB, hidN, hmzG,
    by unfold Vsb1WorkSlices; framecalc using hmN⟩

private structure Vsb1LoopBodyBox (Γ : Env) (cnf cert work nOrdBv nGensBv totWBv g : BitVec 64)
    (cs certs offsWs ord1 outL suppL permL markL seenL : List (BitVec 32))
    (nv0 curMv : Nat) (F0 Facc : List (List Nat))
    (R : Mem 64 → Prop) (ml : Mem 64) (Q : Post [i64]) (X : XPost)
    (J : Cont [i64, i64]) : Prop where
  hlL : Vsb1SliceLens outL offsWs ord1 suppL permL markL seenL
  hdecL : Cnf1Decoded outL curMv Facc
  hinvL : Vsb1StreamInv nv0 ((ord1.take nOrdBv.toNat).map BitVec.toNat) F0 curMv Facc
  hidL : ∀ v < nv0, suppL.getD v 0#32 = 0#32 ∧ (permL.getD v 0#32).toNat = 2 * v
  hmzL : ∀ x < 2 * nv0, markL.getD x 0#32 = 0#32
  hrb : wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_copy_u32"
    (Arg.var work, Arg.var cnf, Arg.var totWBv, ()) fun _ => .ret (Arg.imm 0, ())) ml
  ih : ∀ ys m',
    (nGensBv.toNat - ys.2.1.toNat < nGensBv.toNat - g.toNat) →
    (∃ (outL' suppL' permL' markL' seenL' : List (BitVec 32))
      (curMv' : Nat) (Facc' : List (List Nat)),
      Vsb1SliceLens outL' offsWs ord1 suppL' permL' markL' seenL' ∧
      ys.2.1.toNat ≤ nGensBv.toNat ∧
      Cnf1Decoded outL' curMv' Facc' ∧
      Vsb1StreamInv nv0 ((ord1.take nOrdBv.toNat).map BitVec.toNat) F0 curMv' Facc' ∧
      (∀ v < nv0, suppL'.getD v 0#32 = 0#32 ∧ (permL'.getD v 0#32).toNat = 2 * v) ∧
      (∀ x < 2 * nv0, markL'.getD x 0#32 = 0#32) ∧
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outL' offsWs ord1 suppL' permL' markL' seenL' ⋆ R) m') →
    J ys m'

private def vsb1GenStepExpr (cnf cert cwords work nvBv nClsBv totWBv nOrdBv nGensBv : BitVec 64)
    (J : Cont [i64, i64]) (cpos g : BitVec 64) : Expr Val Cont [i64] :=
  (Blocks.cons
    (fun p : Tup Val [i64, i64] =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl,
              args := (Arg.var p.snd.fst, Arg.var nGensBv, ()) } fun p_1 =>
      .jnz (Arg.var p_1.fst)
        (.group (fun _ =>
            Blocks.cons (fun _ : Tup Val [] => vsb1RollbackExpr cnf work totWBv) Blocks.nil)
          fun Js =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var p.fst, Arg.var cwords, ()) } fun p_2 =>
          .jnz (Arg.var p_2.fst) (.jump Js.fst ())
            (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                     args := (Arg.var cwords, Arg.var p.fst, ()) } fun p_3 =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl,
                     args := (Arg.var p_3.fst, Arg.imm 3, ()) } fun p_4 =>
             .jnz (Arg.var p_4.fst) (.jump Js.fst ())
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p.fst, Arg.imm 0, ()) } fun p_5 =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_5.fst, Arg.imm 4, ()) } fun p_6 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var cert, Arg.var p_6.fst, ()) } fun p_7 =>
                .load i32 (Arg.var p_7.fst) fun ld =>
                .let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var ld, ()) } fun p_8 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_9 =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_9.fst, Arg.imm 4, ()) } fun p_10 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var cert, Arg.var p_10.fst, ()) } fun p_11 =>
                .load i32 (Arg.var p_11.fst) fun ld =>
                .let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var ld, ()) } fun p_12 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p.fst, Arg.imm 2, ()) } fun p_13 =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_13.fst, Arg.imm 4, ()) } fun p_14 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var cert, Arg.var p_14.fst, ()) } fun p_15 =>
                .load i32 (Arg.var p_15.fst) fun ld =>
                .let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var ld, ()) } fun p_16 =>
                .group (fun _ =>
                    Blocks.cons (fun _ : Tup Val [] => vsb1RollbackExpr cnf work totWBv) Blocks.nil)
                  fun Js =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                          args := (Arg.var p_8.fst, Arg.imm 0, ()) } fun p_17 =>
                  .jnz (Arg.var p_17.fst) (.jump Js.fst ())
                    (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                             args := (Arg.var p_8.fst, Arg.var nvBv, ()) } fun p_18 =>
                     .jnz (Arg.var p_18.fst) (.jump Js.fst ())
                       (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                                args := (Arg.var p_12.fst, Arg.var nClsBv, ()) } fun p_19 =>
                        .jnz (Arg.var p_19.fst) (.jump Js.fst ())
                          (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                                   args := (Arg.var p_16.fst, Arg.imm 0, ()) } fun p_20 =>
                           .jnz (Arg.var p_20.fst) (.jump Js.fst ())
                             (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                                      args := (Arg.var p_16.fst, Arg.imm 64, ()) } fun p_21 =>
                              .jnz (Arg.var p_21.fst) (.jump Js.fst ())
                                (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var p_8.fst, Arg.imm 2, ()) } fun p_22 =>
                                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.imm 3, Arg.var p_22.fst, ()) } fun p_23 =>
                                 .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var p_12.fst, Arg.imm 2, ()) } fun p_24 =>
                                 .let_
                                   { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var p_23.fst, Arg.var p_24.fst, ()) } fun p_25 =>
                                 .let_
                                   { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var p_25.fst, Arg.var p_16.fst, ()) } fun p_26 =>
                                 .let_
                                   { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var p.fst, Arg.var p_26.fst, ()) } fun p_27 =>
                                 .let_
                                   { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                                     args := (Arg.var p_27.fst, Arg.var cwords, ()) } fun p_28 =>
                                 .jnz (Arg.var p_28.fst) (vsb1RollbackExpr cnf work totWBv)
                                   (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var p.fst, Arg.imm 3, ()) } fun p_29 =>
                                    .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var p_8.fst, Arg.imm 2, ()) } fun p_30 =>
                                    .let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p_29.fst, Arg.var p_30.fst, ()) }
                                      fun p_31 =>
                                    .let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p_12.fst, Arg.imm 2, ()) } fun p_32 =>
                                    .let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p_31.fst, Arg.var p_32.fst, ()) }
                                      fun p_33 =>
                                    vsb1GenCallsExpr cnf cert work nvBv nClsBv totWBv nOrdBv
                                      p.fst p.snd.fst p_29.fst p_31.fst p_33.fst
                                      p_8.fst p_12.fst p_16.fst p_26.fst J)))))))))
        (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                 args := (Arg.var p.fst, Arg.var cwords, ()) } fun p =>
         .jnz (Arg.var p.fst) (vsb1RollbackExpr cnf work totWBv)
           (.ret (Arg.imm 1, ()))))
    Blocks.nil).get Member.here (cpos, g, ())

private theorem vsb1_gen_step_wp {Γ : Env}
    {cnf cert cwords work nvBv nClsBv totWBv nOrdBv nGensBv cpos g : BitVec 64}
    {cs certs offsWs ord1 outL suppL permL markL seenL : List (BitVec 32)}
    {nv0 curMv : Nat} {F0 Facc : List (List Nat)}
    {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64, i64]}
    (hctx : Vsb1GenCtx Γ cnf cert work nvBv nClsBv totWBv nOrdBv nGensBv cs certs offsWs ord1
      nv0 F0 R Q X)
    (hbox : Vsb1LoopBodyBox Γ cnf cert work nOrdBv nGensBv totWBv g
      cs certs offsWs ord1 outL suppL permL markL seenL nv0 curMv F0 Facc R ml Q X J)
    (hcwords : cwords.toNat = certs.length)
    (hcert32 : certs.length < 2 ^ 32)
    (hnv8192 : nv0 ≤ 8192)
    (hnClsLe : (cs.getD 2 0#32).toNat ≤ 16384)
    (hnvBvNat : nvBv.toNat = nv0)
    (hnClsBvNat : nClsBv.toNat = (cs.getD 2 0#32).toNat)
    (hml : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outL offsWs ord1 suppL permL markL seenL ⋆ R) ml) :
    wp Γ Q X (vsb1GenStepExpr cnf cert cwords work nvBv nClsBv totWBv nOrdBv nGensBv J cpos g)
      ml := by
  unfold vsb1GenStepExpr vsb1RollbackExpr
  by_cases hgLt : g.toNat < nGensBv.toNat
  · sym =>
      fsteps
      · tactic => exact hbox.hrb
      · tactic => exact hbox.hrb
      · tactic => exact hbox.hrb
      · tactic => exact hbox.hrb
      · tactic => exact hbox.hrb
      · tactic => exact hbox.hrb
      · tactic => exact hbox.hrb
      · tactic => exact hbox.hrb
      · ftactic =>
          have hcposLe : ¬ cwords.toNat < cpos.toNat := ‹_›
          have hcposRem :
              ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 <
                (3 : BitVec 64).toNat := ‹_›
          have hcpos3 : cpos.toNat + 3 ≤ certs.length := by
            change ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < 3 at hcposRem
            omega
          have hc0N : (cpos.toNat + 0) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat := by
            omega
          have hc1N : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 1 := by
            omega
          have hc2N : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 2 := by
            omega
          have hb2 : ¬ nvBv.toNat <
              certs[(cpos.toNat + 0) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
          have hb3 : ¬ nClsBv.toNat <
              certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
          have hb5 : ¬ (64 : BitVec 64).toNat <
              certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
          simp only [getElem_eq_getD_u32, bv32_toNat_mod64,
            hc0N, hc1N, hc2N,
            show (2 : BitVec 64).toNat = 2 from rfl,
            show (3 : BitVec 64).toNat = 3 from rfl,
            show (64 : BitVec 64).toNat = 64 from rfl] at hb2 hb3 hb5 hc
          have hidxC0Eq : ((cpos + 0#64) * 4#64).toNat / 4 = cpos.toNat := by
            rw [idx32_add_bv cpos 0#64 (by change cpos.toNat + 0 < 2 ^ 60; omega)]
            change cpos.toNat + 0 = cpos.toNat; omega
          have hidxC1Eq : ((cpos + 1#64) * 4#64).toNat / 4 = cpos.toNat + 1 := by
            rw [idx32_add_bv cpos 1#64 (by change cpos.toNat + 1 < 2 ^ 60; omega)]
            change cpos.toNat + 1 = cpos.toNat + 1; rfl
          have hidxC2Eq : ((cpos + 2#64) * 4#64).toNat / 4 = cpos.toNat + 2 := by
            rw [idx32_add_bv cpos 2#64 (by change cpos.toNat + 2 < 2 ^ 60; omega)]
            change cpos.toNat + 2 = cpos.toNat + 2; rfl
          have hidxC0 : ((cpos + 0#64) * 4#64).toNat / 4 < certs.length := by omega
          have hidxC1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length := by omega
          have hidxC2 : ((cpos + 2#64) * 4#64).toNat / 4 < certs.length := by omega
          let nSuppBv := BitVec.setWidth 64 (certs[((cpos + 0#64) * 4#64).toNat / 4]'hidxC0)
          let nTouchBv := BitVec.setWidth 64 (certs[((cpos + 1#64) * 4#64).toNat / 4]'hidxC1)
          let sbpLenBv := BitVec.setWidth 64 (certs[((cpos + 2#64) * 4#64).toNat / 4]'hidxC2)
          have hnS0 : nSuppBv.toNat = (certs.getD cpos.toNat 0#32).toNat := by
            dsimp only [nSuppBv]
            rw [bv_setWidth64_toNat, getElem_idx_eq_getD certs hidxC0 (by omega) hidxC0Eq]
          have hnT0 : nTouchBv.toNat = (certs.getD (cpos.toNat + 1) 0#32).toNat := by
            dsimp only [nTouchBv]
            rw [bv_setWidth64_toNat, getElem_idx_eq_getD certs hidxC1 (by omega) hidxC1Eq]
          have hsL0 : sbpLenBv.toNat = (certs.getD (cpos.toNat + 2) 0#32).toNat := by
            dsimp only [sbpLenBv]
            rw [bv_setWidth64_toNat, getElem_idx_eq_getD certs hidxC2 (by omega) hidxC2Eq]
          have hnSuppLe : nSuppBv.toNat ≤ nv0 := by omega
          have hnTouchLe : nTouchBv.toNat ≤ nClsBv.toNat := by omega
          have hsbpLe64 : sbpLenBv.toNat ≤ 64 := by omega
          have hneedFit : cpos.toNat + 3 + 2 * nSuppBv.toNat +
              2 * nTouchBv.toNat + sbpLenBv.toNat ≤ certs.length := by
            rw [hnClsBvNat] at hnTouchLe; omega
          let sposBv := cpos + 3#64
          let tposBv := sposBv + nSuppBv * 2#64
          let iposBv := tposBv + nTouchBv * 2#64
          let needBv := 3#64 + nSuppBv * 2#64 + nTouchBv * 2#64 + sbpLenBv
          have hsposNat : sposBv.toNat = cpos.toNat + 3 :=
            bv64_add_p3 cpos 3#64 (by show cpos.toNat + 3 < 2 ^ 64; omega)
          have htposNat : tposBv.toNat = cpos.toNat + 3 + 2 * nSuppBv.toNat := by
            dsimp only [tposBv]
            rw [bv64_add_p3 sposBv (nSuppBv * 2#64)
              (by rw [hsposNat, bv64_mul2_p3 nSuppBv (by omega)]; omega),
              hsposNat, bv64_mul2_p3 nSuppBv (by omega)]
          have hiposNat : iposBv.toNat =
              cpos.toNat + 3 + 2 * nSuppBv.toNat + 2 * nTouchBv.toNat := by
            dsimp only [iposBv]
            have hmT := bv64_mul2_p3 nTouchBv (by rw [hnClsBvNat] at hnTouchLe; omega)
            rw [bv64_add_p3 tposBv (nTouchBv * 2#64)
              (by rw [htposNat, hmT]; omega), htposNat, hmT]
          exact vsb1_gen_calls_wp (needBv := needBv)
            hctx hbox.hlL hgLt hbox.hdecL hbox.hinvL hbox.hidL hbox.hmzL
            hml hsposNat htposNat hiposNat hneedFit hbox.ih
  · sym =>
      fsteps_nogrp
      · tactic => exact hbox.hrb
      · tactic =>
          exact hctx.hQ 1#64 outL ord1 suppL permL markL seenL ml hbox.hlL
            (Or.inr rfl) hml ⟨curMv, Facc, hbox.hdecL, vsb1StreamInv_equisat hbox.hinvL⟩

private structure Vsb1EntryCtx (Γ : Env) (cnf cert work : BitVec 64)
    (cs certs outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32))
    (nv0 : Nat) (F0 : List (List Nat)) (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) : Prop where
  hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec
  hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec
  hReset : Γ.Has "vsb1_reset_perm" vsb1ResetPermSpec
  hCheckOrd : Γ.Has "vsb1_check_ord" vsb1CheckOrdSpec
  hLoadGen : Γ.Has "vsb1_load_gen_perm" vsb1LoadGenPermSpec
  hCheckBij : Γ.Has "vsb1_check_bijective" vsb1CheckBijectiveSpec
  hCheckCls : Γ.Has "vsb1_check_gen_clauses" vsb1CheckGenClausesSpec
  hCheckPref : Γ.Has "vsb1_check_ord_prefix" vsb1CheckOrdPrefixSpec
  hEmitSbp : Γ.Has "vsb1_emit_sbp" vsb1EmitSbpSpec
  hlens : Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs
  hdec : Cnf1Decoded cs nv0 F0
  hscan : ScanClausesRel cs (2 * nv0) 4 (cs.getD 3 0#32).toNat
    (offsWs.take (cs.getD 2 0#32).toNat) F0
  hQ : ∀ (r : BitVec 64) (outWs' ordWs' suppWs' permWs' markWs' seenWs' : List (BitVec 32))
      (mem' : Mem 64),
    Vsb1SliceLens outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' →
    (r = 0#64 ∨ r = 1#64) →
    (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' ⋆ R) mem' →
    (∃ outNv outCls, Cnf1Decoded outWs' outNv outCls ∧
      (SatExists outCls ↔ SatExists F0)) →
    Q (r, ()) mem'

public theorem vsb1_verify_and_emit_wp (Γ : Env)
    (hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec)
    (hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec)
    (hReset : Γ.Has "vsb1_reset_perm" vsb1ResetPermSpec)
    (hCheckOrd : Γ.Has "vsb1_check_ord" vsb1CheckOrdSpec)
    (hLoadGen : Γ.Has "vsb1_load_gen_perm" vsb1LoadGenPermSpec)
    (hCheckBij : Γ.Has "vsb1_check_bijective" vsb1CheckBijectiveSpec)
    (hCheckCls : Γ.Has "vsb1_check_gen_clauses" vsb1CheckGenClausesSpec)
    (hCheckPref : Γ.Has "vsb1_check_ord_prefix" vsb1CheckOrdPrefixSpec)
    (hEmitSbp : Γ.Has "vsb1_emit_sbp" vsb1EmitSbpSpec) :
    ∀ xs m Q X, vsb1VerifyAndEmitSpec xs m Q X →
      Func.wp Γ vsb1_verify_and_emit_body xs m Q X := by
  rintro ⟨cnf, cert, cwords, work, ⟨⟩⟩ mem Q X
    ⟨cs, certs, outWs, offsWs, ordWs, suppWs, permWs, markWs, seenWs,
      nv0, F0, R, hm, hlens, hcwords, hcert32, hcs16384, hnv8192, hdec, hscan, hQ⟩
  have hcs4 : 4 ≤ cs.length := hdec.1
  have hnv0Eq : (cs.getD 1 0#32).toNat = nv0 := hdec.2.2.1.symm
  have htot4 : 4 ≤ (cs.getD 3 0#32).toNat := hdec.2.2.2.2.1
  have htotCs : (cs.getD 3 0#32).toNat ≤ cs.length := hdec.2.2.2.2.2.1
  have h4_4 : (4 : Nat) / 4 = 1 := rfl
  have h8_4 : (8 : Nat) / 4 = 2 := rfl
  have h12_4 : (12 : Nat) / 4 = 3 := rfl
  have hnClsLe : (cs.getD 2 0#32).toNat ≤ 16384 := by
    have hb := scanClausesRel_bounds (by omega) hscan
    have htkL := hb.2.2.1
    rw [List.length_take] at htkL
    obtain ⟨offsD, hoffsDL, hscanD⟩ := hdec.2.2.2.2.2.2
    have hbD := (scanClausesRel_bounds (by rw [List.length_take]; omega) hscanD).2.2.1
    have := hlens.2.1
    omega
  have hentry : Vsb1EntryCtx Γ cnf cert work cs certs outWs offsWs ordWs suppWs permWs markWs
      seenWs nv0 F0 R Q X :=
    ⟨hCopy, hZero, hReset, hCheckOrd, hLoadGen, hCheckBij, hCheckCls, hCheckPref, hEmitSbp,
     hlens, hdec, hscan, hQ⟩
  clear hCopy hZero hReset hCheckOrd hLoadGen hCheckBij hCheckCls hCheckPref hEmitSbp
    hlens hdec hscan hQ
  unfold Func.wp vsb1_verify_and_emit_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let nvBv := BitVec.setWidth 64 (cs[4 / 4]'(by omega))
      let nClsBv := BitVec.setWidth 64 (cs[8 / 4]'(by omega))
      let totWBv := BitVec.setWidth 64 (cs[12 / 4]'(by omega))
      have hnvBvNat : nvBv.toNat = nv0 := by
        dsimp only [nvBv]; rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs _ (by omega), h4_4,
          hnv0Eq]
      have hnClsBvNat : nClsBv.toNat = (cs.getD 2 0#32).toNat := by
        dsimp only [nClsBv]; rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs _ (by omega), h8_4]
      have htotWBvNat : totWBv.toNat = (cs.getD 3 0#32).toNat := by
        dsimp only [totWBv]; rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs _ (by omega), h12_4]
      have htotLeOut : totWBv.toNat ≤ outWs.length := by rw [htotWBvNat, hentry.hlens.1]; omega
      have htotLeCs : totWBv.toNat ≤ cs.length := by rw [htotWBvNat]; exact htotCs
      refine wp_call_of_spec _ _ (hentry.hCopy (work, cnf, totWBv, ()) mem _ X
        ⟨outWs, cs,
          array (t := i32) cert certs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
            array (t := i32) (work + 131072#64) ordWs ⋆
            array (t := i32) (work + 196608#64) suppWs ⋆
            array (t := i32) (work + 262144#64) permWs ⋆
            array (t := i32) (work + 327680#64) markWs ⋆
            array (t := i32) (work + 393216#64) seenWs ⋆ R,
          by unfold Vsb1WorkSlices at hm; framecalc using hm, htotLeOut, htotLeCs,
          by rw [hentry.hlens.1]; decide, by omega, ?_⟩)
      intro out0 m0 hout0L htk0 _ hm0
      clear hm
      have hout0L16 : out0.length = 16384 := hout0L.trans hentry.hlens.1
      rw [htotWBvNat] at htk0
      have hdec0 : Cnf1Decoded out0 nv0 F0 :=
        cnf1Decoded_of_copy hentry.hdec hout0L16 hcs16384 htk0
      have hm0w : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vsb1WorkSlices work out0 offsWs ordWs suppWs permWs markWs seenWs ⋆ R) m0 := by
        unfold Vsb1WorkSlices; framecalc using hm0
      have retInit0 : Q (0#64, ()) m0 :=
        hentry.hQ 0#64 out0 ordWs suppWs permWs markWs seenWs m0
          ⟨hout0L16, hentry.hlens.2.1, hentry.hlens.2.2.1, hentry.hlens.2.2.2.1,
            hentry.hlens.2.2.2.2.1, hentry.hlens.2.2.2.2.2.1, hentry.hlens.2.2.2.2.2.2⟩
          (Or.inl rfl) hm0w ⟨nv0, F0, hdec0, Iff.rfl⟩
      clear hm0 htotLeOut htotLeCs hout0L htk0
      sym =>
        fsteps_nogrp
        ftactic =>
                rename_i hc4 _ _ hnOrdLeNv0
                have hcert4 : 4 ≤ certs.length := by
                  change ¬ cwords.toNat < 4 at hc4; omega
                let nOrdBv := BitVec.setWidth 64 (certs[4 / 4]'(by omega))
                let nGensBv := BitVec.setWidth 64 (certs[8 / 4]'(by omega))
                simp only [getElem_eq_getD_u32, bv32_toNat_mod64, h4_4] at hnOrdLeNv0
                have hnOrdNat : nOrdBv.toNat ≤ nv0 := by
                  dsimp only [nOrdBv]
                  rw [bv_setWidth64_toNat, getElem_eq_getD_u32 certs _ (by omega), h4_4]; omega
                have h4OrdCond := hc
                have h4OrdNat : (4#64 + nOrdBv).toNat = 4 + nOrdBv.toNat := by
                  dsimp only [nOrdBv]; rw [BitVec.toNat_add, bv_setWidth64_toNat]
                  change (4 + _) % 2 ^ 64 = _; omega
                have h4OrdLe : 4 + nOrdBv.toNat ≤ certs.length := by
                  simp only [getElem_eq_getD_u32, h4_4,
                    show (4 : BitVec 64).toNat = 4 from rfl] at h4OrdCond
                  dsimp only [nOrdBv]
                  rw [bv_setWidth64_toNat, getElem_eq_getD_u32 certs _ (by omega), h4_4]; omega
                have hnOrdOa : nOrdBv.toNat ≤ ordWs.length := by rw [hentry.hlens.2.2.1]; omega
                have hnvSn : nvBv.toNat ≤ seenWs.length := by
                  rw [hnvBvNat, hentry.hlens.2.2.2.2.2.2]; omega
                refine wp_call_of_spec _ _ (hentry.hCheckOrd
                  (cert, nOrdBv, nvBv, work + 131072#64, work + 393216#64, ()) m0 _ X
                  ⟨certs, ordWs, seenWs,
                    array (t := i32) work out0 ⋆ array (t := i32) cnf cs ⋆
                      array (t := i32) (work + 65536#64) offsWs ⋆
                      array (t := i32) (work + 196608#64) suppWs ⋆
                      array (t := i32) (work + 262144#64) permWs ⋆
                      array (t := i32) (work + 327680#64) markWs ⋆ R,
                    by unfold Vsb1WorkSlices at hm0w; framecalc using hm0w,
                    h4OrdLe, hnOrdOa, hnvSn, by omega,
                    by rw [hentry.hlens.2.2.1]; decide,
                    by rw [hentry.hlens.2.2.2.2.2.2]; decide, ?_⟩)
                intro rOrd ord1 seen1 m1 hord1L hseen1L hrOrd01 hm1 hordOk
                focus
                    clear hm0w retInit0
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact hentry.hQ 0#64 out0 ord1 suppWs permWs markWs seen1 m1
                            ⟨hout0L16, hentry.hlens.2.1, hord1L.trans hentry.hlens.2.2.1,
                              hentry.hlens.2.2.2.1, hentry.hlens.2.2.2.2.1,
                              hentry.hlens.2.2.2.2.2.1, hseen1L.trans hentry.hlens.2.2.2.2.2.2⟩
                            (Or.inl rfl) (by unfold Vsb1WorkSlices; framecalc using hm1)
                            ⟨nv0, F0, hdec0, Iff.rfl⟩
                      · ftactic =>
                          have hrOrd1 : rOrd = 1#64 := by
                            rcases hrOrd01 with rfl | rfl; exact absurd rfl hc; rfl
                          have hordBnd : ∀ q < nOrdBv.toNat, (ord1.getD q 0#32).toNat < nv0 := by
                            rw [← hnvBvNat]; exact hordOk hrOrd1
                          have hnvSupp : nvBv.toNat ≤ suppWs.length := by
                            rw [hnvBvNat, hentry.hlens.2.2.2.1]; omega
                          have hnvPerm : nvBv.toNat ≤ permWs.length := by
                            rw [hnvBvNat, hentry.hlens.2.2.2.2.1]; omega
                          have h2nvEq : (nvBv * 2#64).toNat = 2 * nv0 := by
                            rw [BitVec.toNat_mul, hnvBvNat, show (2#64).toNat = 2 from rfl]; omega
                          have h2nvMark : (nvBv * 2#64).toNat ≤ markWs.length := by
                            rw [h2nvEq, hentry.hlens.2.2.2.2.2.1]; omega
                          refine wp_call_of_spec _ _ (hentry.hReset
                            (work + 196608#64, work + 262144#64, nvBv, ()) m1 _ X
                            ⟨suppWs, permWs,
                              array (t := i32) cert certs ⋆ array (t := i32) work out0 ⋆
                                array (t := i32) (work + 131072#64) ord1 ⋆
                                array (t := i32) (work + 393216#64) seen1 ⋆
                                array (t := i32) cnf cs ⋆
                                array (t := i32) (work + 65536#64) offsWs ⋆
                                array (t := i32) (work + 327680#64) markWs ⋆ R,
                              by framecalc using hm1, by rw [hnvBvNat]; exact hnv8192,
                              hnvSupp, hnvPerm, by rw [hentry.hlens.2.2.2.1]; decide,
                              by rw [hentry.hlens.2.2.2.2.1]; decide, ?_⟩)
                          intro supp1 perm1 m2 hsupp1L hperm1L hid1 hm2
                          clear hm1
                          c0_let_simp
                          refine wp_call_of_spec _ _ (hentry.hZero
                            (work + 327680#64, nvBv * 2#64, ()) m2 _ X
                            ⟨markWs,
                              array (t := i32) (work + 196608#64) supp1 ⋆
                                array (t := i32) (work + 262144#64) perm1 ⋆
                                array (t := i32) cert certs ⋆ array (t := i32) work out0 ⋆
                                array (t := i32) (work + 131072#64) ord1 ⋆
                                array (t := i32) (work + 393216#64) seen1 ⋆
                                array (t := i32) cnf cs ⋆
                                array (t := i32) (work + 65536#64) offsWs ⋆
                                R,
                              by framecalc using hm2, h2nvMark,
                              by rw [hentry.hlens.2.2.2.2.2.1]; decide, ?_⟩)
                          intro mark1 m3 hmark1L hmark1Z hm3
                          clear hm2
                          c0_let_simp
                          rw [h2nvEq] at hmark1Z; rw [hnvBvNat] at hid1
                          have hctx : Vsb1GenCtx Γ cnf cert work nvBv nClsBv totWBv nOrdBv nGensBv
                              cs certs offsWs ord1 nv0 F0 R Q X :=
                            ⟨hentry.hCopy, hentry.hReset, hentry.hLoadGen, hentry.hCheckBij,
                             hentry.hCheckCls, hentry.hCheckPref, hentry.hEmitSbp,
                             hcs16384, hnv8192, hcert32, htot4, htotCs, hnClsLe,
                             hnvBvNat, hnClsBvNat, htotWBvNat, hnOrdNat, hentry.hdec, hentry.hscan,
                             hordBnd, hentry.hQ⟩
                          let ordList := (ord1.take nOrdBv.toNat).map BitVec.toNat
                          have hF0Vars : VarsBounded nv0 F0 :=
                            scanClausesRel_varsBounded (by omega) hentry.hscan
                          have hlInit : Vsb1SliceLens out0 offsWs ord1 supp1 perm1 mark1 seen1 :=
                            ⟨hout0L16, hentry.hlens.2.1, hord1L.trans hentry.hlens.2.2.1,
                              hsupp1L.trans hentry.hlens.2.2.2.1,
                              hperm1L.trans hentry.hlens.2.2.2.2.1,
                              hmark1L.trans hentry.hlens.2.2.2.2.2.1,
                              hseen1L.trans hentry.hlens.2.2.2.2.2.2⟩
                          have hinvInit : Vsb1StreamInv nv0 ordList F0 nv0 F0 :=
                            vsb1StreamInv_init ordList hF0Vars
                          have hm3' : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                              Vsb1WorkSlices work out0 offsWs ord1 supp1 perm1 mark1 seen1 ⋆ R)
                              m3 := by unfold Vsb1WorkSlices; framecalc using hm3
                          clear hentry hordOk hordBnd hF0Vars hnOrdOa hnvSn hnvSupp hnvPerm
                            h2nvEq h2nvMark hout0L16 hord1L hseen1L hsupp1L hperm1L hmark1L hm3
                          refine wp_loop_inv (ts := [i64, i64])
                            (fun (cpos, g, ()) ml =>
                              ∃ (outL suppL permL markL seenL : List (BitVec 32))
                                (curMv : Nat) (Facc : List (List Nat)),
                                Vsb1SliceLens outL offsWs ord1 suppL permL markL seenL ∧
                                g.toNat ≤ nGensBv.toNat ∧
                                Cnf1Decoded outL curMv Facc ∧
                                Vsb1StreamInv nv0 ordList F0 curMv Facc ∧
                                (∀ v < nv0, suppL.getD v 0#32 = 0#32 ∧
                                  (permL.getD v 0#32).toNat = 2 * v) ∧
                                (∀ x < 2 * nv0, markL.getD x 0#32 = 0#32) ∧
                                (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                                  Vsb1WorkSlices work outL offsWs ord1 suppL permL markL seenL ⋆
                                    R) ml)
                            (fun (_, g, ()) _ => nGensBv.toNat - g.toNat)
                            (fun J hJ => ?_) (fun J (cpos, g, ()) ml hg ih => ?_)
                          · sym =>
                              fsteps_nogrp
                              tactic =>
                                exact ⟨out0, supp1, perm1, mark1, seen1, nv0, F0,
                                  hlInit, Nat.zero_le _, hdec0, hinvInit, hid1, hmark1Z, hm3'⟩
                          · clear hlInit hinvInit hdec0 hid1 hmark1Z hm3'
                            rcases hg with ⟨outL, suppL, permL, markL, seenL, curMv, Facc,
                              hlL, hgLe, hdecL, hinvL, hidL, hmzL, hml⟩
                            have hbox : Vsb1LoopBodyBox Γ cnf cert work nOrdBv nGensBv totWBv g
                                cs certs offsWs ord1 outL suppL permL markL seenL
                                nv0 curMv F0 Facc R ml Q X J :=
                              ⟨hlL, hdecL, hinvL, hidL, hmzL,
                               rollback_copy_wp hctx.hCopy hlL hctx.hcs16384 hctx.hdec
                                 hctx.htotWBvNat hml hctx.hQ,
                               fun ys m' hmeas hinv => ih ys m' hmeas hinv⟩
                            exact vsb1_gen_step_wp hctx hbox hcwords hcert32 hnv8192 hnClsLe
                              hnvBvNat hnClsBvNat hml

/-! ## 3. `vsb1_symbreak_bytes` WP Proof & `ModuleOk` -/

private theorem carve_wasm_arena {work wcap : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (work + 458752#64) (n - 458752) ⋆ R) m) :
    ∃ v0 v1 v2 : BitVec 64,
      (cell64 (work + 458752#64) v0 ⋆
        cell64 (work + 458752#64 + 8#64) v1 ⋆
        cell64 (work + 458752#64 + 16#64) v2 ⋆
        region (work + 458776#64) 65512 ⋆
        region (work + 524288#64) wcap.toNat ⋆
        region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat) ⋆ R) m := by
  rw [region_split_at (a := work + 458752#64) (m1 := 24) (m2 := n - 458776)
    (b := work + 458776#64) (by omega) (by rw [BitVec.add_assoc]; congr 1)
    (by omega)] at hm
  rw [region_split_at (a := work + 458776#64) (m1 := 65512) (m2 := n - 524288)
    (b := work + 524288#64) (by omega) (by rw [BitVec.add_assoc]; congr 1)
    (by omega)] at hm
  rw [region_split_at (a := work + 524288#64) (m1 := wcap.toNat) (m2 := n - 524288 - wcap.toNat)
    (b := (work + 524288#64) + wcap) (by omega)
    (by congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wcap.isLt])
    (by omega)] at hm
  have hm24 : (region (work + 458752#64) (8 * 3) ⋆
      (region (work + 458776#64) 65512 ⋆
        region (work + 524288#64) wcap.toNat ⋆
        region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat) ⋆ R)) m := by
    change (region (work + 458752#64) 24 ⋆ _) m; framecalc using hm
  have hmArr := sep_mono (fun _ hr => region_to_array64 3 (by decide) hr) hm24
  rw [sep_ex_l] at hmArr
  obtain ⟨vs, hmArr⟩ := hmArr
  rw [sep_pure_l] at hmArr
  obtain ⟨hvlen, hmArr⟩ := hmArr
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hvlen
  simp only [array64_cons, array64_nil, sep_emp] at hmArr
  have ha8 : (work + 458752#64) + (8 : BitVec 64) + (8 : BitVec 64) =
      (work + 458752#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha8, show ((8 : BitVec 64) : BitVec 64) = 8#64 from rfl] at hmArr
  exact ⟨v0, v1, v2, by framecalc using hmArr⟩

private theorem uncarve_wasm_arena {work wcap v0 v1 v2 : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (_hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (work + 458752#64) v0 ⋆
      cell64 (work + 458752#64 + 8#64) v1 ⋆
      cell64 (work + 458752#64 + 16#64) v2 ⋆
      region (work + 458776#64) 65512 ⋆
      region (work + 524288#64) wcap.toNat ⋆
      region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat) ⋆ R) m) :
    (region (work + 458752#64) (n - 458752) ⋆ R) m := by
  have h24 : (array64 (work + 458752#64) [v0, v1, v2] ⋆
      (region (work + 458776#64) 65512 ⋆
        region (work + 524288#64) wcap.toNat ⋆
        region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat) ⋆ R)) m := by
    simp only [array64_cons, array64_nil, sep_emp]
    have ha8 : (work + 458752#64) + (8 : BitVec 64) + (8 : BitVec 64) =
        (work + 458752#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha8, show ((8 : BitVec 64) : BitVec 64) = 8#64 from rfl]
    framecalc using hm
  have hr24 := sep_mono (fun _ ha => array64_to_region (by simp) ha) h24
  change (region (work + 458752#64) 24 ⋆ _) m at hr24
  have hwcapBv : wcap = BitVec.ofNat 64 wcap.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wcap.isLt]
  have hm3 : ((region (work + 524288#64) wcap.toNat ⋆
      region ((work + 524288#64) + BitVec.ofNat 64 wcap.toNat) (n - 524288 - wcap.toNat)) ⋆
      (region (work + 458752#64) 24 ⋆ region (work + 458776#64) 65512 ⋆ R)) m := by
    rw [← hwcapBv]; framecalc using hr24
  rw [region_merge_eq (n := n - 524288) (by omega) (by omega)] at hm3
  have hm2 : ((region (work + 458776#64) 65512 ⋆
      region ((work + 458776#64) + BitVec.ofNat 64 65512) (n - 524288)) ⋆
      (region (work + 458752#64) 24 ⋆ R)) m := by
    have ha2 : (work + 458776#64) + BitVec.ofNat 64 65512 = work + 524288#64 := by
      rw [BitVec.add_assoc]; congr 1
    rw [ha2]; framecalc using hm3
  rw [region_merge_eq (n := n - 458776) (by omega) (by omega)] at hm2
  have hm1 : ((region (work + 458752#64) 24 ⋆
      region ((work + 458752#64) + BitVec.ofNat 64 24) (n - 458776)) ⋆ R) m := by
    have ha1 : (work + 458752#64) + BitVec.ofNat 64 24 = work + 458776#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha1]; framecalc using hm2
  rwa [region_merge_eq (n := n - 458752) (by omega) (by omega)] at hm1

private theorem uncarve_cert_and_work_tail
    {outWork inCnf in2 wcap memBase memLen' : BitVec 64}
    {n cwordsNat : Nat}
    {inWs certWs outF offs1 ordF suppF permF markF seenF : List (BitVec 32)}
    {bs1 bs2 : List UInt8} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hn : 1048576 ≤ n) (hfitW : n ≤ 2 ^ 64)
    (hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    (hmemBase : memBase = outWork + 524288#64)
    (hcwFit : 81920 + 4 * cwordsNat ≤ wcap.toNat)
    (hcertWsL : certWs.length = cwordsNat)
    (hinWsFit : 4 * inWs.length ≤ 2 ^ 64) (hinBytes : bytesOf (t := i32) inWs = bs1)
    (hlensF : Vsb1SliceLens outF offs1 ordF suppF permF markF seenF)
    (hm5 : (array (t := i32) inCnf inWs ⋆ array (t := i32) (memBase + 81920#64) certWs ⋆
      Vsb1WorkSlices outWork outF offs1 ordF suppF permF markF seenF ⋆
      (region memBase 81920 ⋆
        region ((memBase + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
          (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
        cell64 (outWork + 458752#64) memBase ⋆
        cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆
        region (outWork + 458776#64) 65512 ⋆
        region (memBase + wcap) (n - 524288 - wcap.toNat) ⋆
        bytes in2 bs2 ⋆ R)) m5) :
    (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outF ⋆
      region (outWork + 65536#64) (n - 65536) ⋆ R) m5 := by
  subst hmemBase
  let mb := outWork + 524288#64
  have hm5' : (array (t := i32) (mb + 81920#64) certWs ⋆
      (region mb 81920 ⋆
        region ((mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
          (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
        cell64 (outWork + 458752#64) mb ⋆ cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆ region (outWork + 458776#64) 65512 ⋆
        region (mb + wcap) (n - 524288 - wcap.toNat) ⋆
        Vsb1WorkSlices outWork outF offs1 ordF suppF permF markF seenF ⋆
        array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m5 := by framecalc using hm5
  have hmCertReg : (region (mb + 81920#64) (4 * cwordsNat) ⋆
      (region mb 81920 ⋆
        region ((mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
          (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
        cell64 (outWork + 458752#64) mb ⋆ cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆ region (outWork + 458776#64) 65512 ⋆
        region (mb + wcap) (n - 524288 - wcap.toNat) ⋆
        Vsb1WorkSlices outWork outF offs1 ordF suppF permF markF seenF ⋆
        array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m5 := by
    refine sep_mono (fun _ ha => ?_) hm5'
    have := wcap.isLt
    have hr := array_to_region (t := i32) (by change 4 * certWs.length ≤ 2 ^ 64; omega) ha
    simpa [Ty.bytes, Ty.size, i32, hcertWsL] using hr
  have hcMerge1 : ((region (mb + 81920#64) (4 * cwordsNat) ⋆
      region ((mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
        (wcap.toNat - 81920 - 4 * cwordsNat)) ⋆
      (region mb 81920 ⋆
        cell64 (outWork + 458752#64) mb ⋆ cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆ region (outWork + 458776#64) 65512 ⋆
        region (mb + wcap) (n - 524288 - wcap.toNat) ⋆
        Vsb1WorkSlices outWork outF offs1 ordF suppF permF markF seenF ⋆
        array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m5 := by framecalc using hmCertReg
  rw [region_merge_eq (n := wcap.toNat - 81920) (by omega) (by omega)] at hcMerge1
  have hcMerge2 : ((region mb 81920 ⋆ region (mb + BitVec.ofNat 64 81920) (wcap.toNat - 81920)) ⋆
      (cell64 (outWork + 458752#64) mb ⋆ cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆ region (outWork + 458776#64) 65512 ⋆
        region (mb + wcap) (n - 524288 - wcap.toNat) ⋆
        Vsb1WorkSlices outWork outF offs1 ordF suppF permF markF seenF ⋆
        array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m5 := by framecalc using hcMerge1
  rw [region_merge_eq (n := wcap.toNat) (by omega) (by omega)] at hcMerge2
  have hmUncarve5 := uncarve_wasm_arena (work := outWork) (wcap := wcap)
    (v0 := mb) (v1 := memLen') (v2 := wcap) (n := n) (m := m5) hn hfitW hwcapLo hwcapHi
    (R := Vsb1WorkSlices outWork outF offs1 ordF suppF permF markF seenF ⋆
      array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R) (by framecalc using hcMerge2)
  have hmTail5 := collapse_vsb1_work_tail (work := outWork) (n := n) (m := m5) hn hfitW hlensF
    (R := array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R) (by framecalc using hmUncarve5)
  rw [array32_eq_bytes_s inCnf inWs hinWsFit, hinBytes] at hmTail5
  framecalc using hmTail5

public theorem vsb1_symbreak_bytes_wp (Γ : Env)
    (hScan : Γ.Has "vsb1_scan_clauses" vsb1ScanClausesSpec)
    (hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec)
    (hWasm : Γ.Has "vibesat_wasm_symbreak" vsb1WasmExternSpec)
    (hVer : Γ.Has "vsb1_verify_and_emit" vsb1VerifyAndEmitSpec) :
    ∀ xs m Q X, vsb1SymbreakBytesSpec xs m Q X →
      Func.wp Γ vsb1_symbreak_bytes_body xs m Q X := by
  rintro ⟨inCnf, len1, in2, len2, outWork, n, ⟨⟩⟩ mem Q X
    ⟨bs1, bs2, R, hm, hlen1, hlen2, hfit1, hfit2, hfitW, hQ⟩
  have ret0 : ∀ m', (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n.toNat ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) (fun _ => hm') (fun h => absurd h (by decide))
  unfold Func.wp vsb1_symbreak_bytes_body
  by_cases halign : len1 &&& 3#64 ≠ 0#64
  · sym =>
      fsteps_nogrp
      tactic => exact ret0 mem hm
  have halign0 : len1 &&& 3#64 = 0#64 := Classical.not_not.mp halign
  have hmod4 := toNat_mod4_of_and3_s len1 halign0
  have hshr2 := toNat_shr2_s len1
  obtain ⟨inWs, hinWsLen, hinBytes⟩ :=
    exists_words32_s (len1 >>> (2 : BitVec 64)).toNat bs1 (by omega)
  sym =>
    fsteps_nogrp
    · tactic => exact ret0 mem hm
    · tactic => exact ret0 mem hm
    · tactic => exact ret0 mem hm
    · ftactic =>
        have hlen1Ge16 : ¬ len1.toNat < (16 : BitVec 64).toNat := ‹_›
        have hlen1Le64k : ¬ (65536 : BitVec 64).toNat < len1.toNat := ‹_›
        have hnGe1M : ¬ n.toNat < (1048576 : BitVec 64).toNat := hc
        change ¬ len1.toNat < 16 at hlen1Ge16
        change ¬ 65536 < len1.toNat at hlen1Le64k
        change ¬ n.toNat < 1048576 at hnGe1M
        have hinWsBnd : 4 ≤ inWs.length ∧ inWs.length ≤ 16384 := by omega
        obtain ⟨out0, offs0, ord0, supp0, perm0, mark0, seen0, hlens0, hmCarved⟩ :=
          carve_vsb1_work (work := outWork) (n := n.toNat) (m := mem) (by omega) (by omega)
            (R := bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ R) (by framecalc using hm)
        rw [← hinBytes, ← array32_eq_bytes_s inCnf inWs (by omega)] at hmCarved
        refine wp_call_of_spec _ _ (hScan
          (inCnf, len1 >>> (2 : BitVec 64), outWork + 65536#64, 16384#64, ()) mem _ X
          ⟨inWs, offs0,
            array (t := i32) outWork out0 ⋆ array (t := i32) (outWork + 131072#64) ord0 ⋆
              array (t := i32) (outWork + 196608#64) supp0 ⋆
              array (t := i32) (outWork + 262144#64) perm0 ⋆
              array (t := i32) (outWork + 327680#64) mark0 ⋆
              array (t := i32) (outWork + 393216#64) seen0 ⋆
              region (outWork + 458752#64) (n.toNat - 458752) ⋆ bytes in2 bs2 ⋆ R,
            by framecalc using hmCarved, hinWsLen.symm, hlens0.2.1.symm,
            by omega, by rw [hlens0.2.1]; decide, ?_⟩)
        intro rScan offs1 m1 hoffs1L hrScan01 hm1 hscanOk
        sym =>
          fsteps_nogrp
          · tactic =>
              have hlens1 : Vsb1SliceLens out0 offs1 ord0 supp0 perm0 mark0 seen0 :=
                ⟨hlens0.1, hoffs1L.trans hlens0.2.1, hlens0.2.2.1, hlens0.2.2.2.1,
                  hlens0.2.2.2.2.1, hlens0.2.2.2.2.2.1, hlens0.2.2.2.2.2.2⟩
              have hmReg := collapse_vsb1_work_all (n := n.toNat) (m := m1) (by omega) (by omega)
                hlens1 (R := array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                (by framecalc using hm1)
              rw [array32_eq_bytes_s inCnf inWs (by omega), hinBytes] at hmReg
              exact ret0 m1 (by framecalc using hmReg)
          · ftactic =>
              have hrScan1 : rScan = 1#64 := by
                rcases hrScan01 with rfl | rfl; exact absurd rfl hc; rfl
              obtain ⟨_, hmagic, hnv8192, hnclsCap, htot4, htotCs, htotCap, inCls, hscanRel⟩ :=
                hscanOk hrScan1
              let inNv := (inWs.getD 1 0#32).toNat
              have hinDec : Cnf1Decoded inWs inNv inCls :=
                ⟨by omega, hmagic, rfl, by dsimp [inNv]; omega, htot4,
                  by omega, offs1.take (inWs.getD 2 0#32).toNat,
                  List.length_take_of_le (by rw [hoffs1L, hlens0.2.1]; exact hnclsCap),
                  scanClausesRel_take_self htotCs hscanRel⟩
              have h12_4 : (12 : Nat) / 4 = 3 := rfl
              let totWBv := BitVec.setWidth 64 (inWs[3]'(by omega))
              have htotWBvNat : totWBv.toNat = (inWs.getD 3 0#32).toNat := by
                dsimp only [totWBv]
                rw [bv_setWidth64_toNat, getElem_eq_getD_u32 inWs 3 (by omega)]
              have htotOut : totWBv.toNat ≤ out0.length := by
                rw [htotWBvNat, hlens0.1]; omega
              have htotIn : totWBv.toNat ≤ inWs.length := by
                rw [htotWBvNat]; exact htotCs
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_of_spec _ _ (hCopy (outWork, inCnf, totWBv, ()) m1 _ X
                    ⟨out0, inWs,
                      array (t := i32) (outWork + 65536#64) offs1 ⋆
                        array (t := i32) (outWork + 131072#64) ord0 ⋆
                        array (t := i32) (outWork + 196608#64) supp0 ⋆
                        array (t := i32) (outWork + 262144#64) perm0 ⋆
                        array (t := i32) (outWork + 327680#64) mark0 ⋆
                        array (t := i32) (outWork + 393216#64) seen0 ⋆
                        region (outWork + 458752#64) (n.toNat - 458752) ⋆ bytes in2 bs2 ⋆ R,
                      by framecalc using hm1, htotOut, htotIn,
                      by rw [hlens0.1]; decide, by omega, ?_⟩)
                  intro out1 m2 hout1L htk1 _ hm2
                  have hout1L16 : out1.length = 16384 := hout1L.trans hlens0.1
                  rw [htotWBvNat] at htk1
                  have hout1Dec : Cnf1Decoded out1 inNv inCls :=
                    cnf1Decoded_of_copy hinDec hout1L16 (by omega) htk1
                  have hlens2 : Vsb1SliceLens out1 offs1 ord0 supp0 perm0 mark0 seen0 :=
                    ⟨hout1L16, hoffs1L.trans hlens0.2.1, hlens0.2.2.1, hlens0.2.2.2.1,
                      hlens0.2.2.2.2.1, hlens0.2.2.2.2.2.1, hlens0.2.2.2.2.2.2⟩
                  have retFallback1 : ∀ mF,
                      (Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0 seen0 ⋆
                        region (outWork + 458752#64) (n.toNat - 458752) ⋆
                        (array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) mF →
                      Q (1#64, ()) mF := fun mF hmF => by
                    have htail := collapse_vsb1_work_tail (by omega) (by omega) hlens2 hmF
                    rw [array32_eq_bytes_s inCnf inWs (by omega), hinBytes] at htail
                    exact hQ 1#64 mF (Or.inr rfl) (fun h => absurd h (by decide))
                      (fun _ => ⟨by omega, inWs, out1, inNv, inNv, inCls, inCls,
                        hinBytes, hout1L16, hinDec, hout1Dec, Iff.rfl, by framecalc using htail⟩)
                  let wcap := (n - 524288#64) &&& (~~~65535#64)
                  by_cases hwcapBad : wcap.toNat < 524288 ∨ 33554432 < wcap.toNat
                  · rcases hwcapBad with hwLt | hwGt
                    · sym =>
                        fsteps_nogrp
                        tactic => exact retFallback1 m2 (by framecalc using hm2)
                    · by_cases hwLt : wcap.toNat < 524288
                      · exact False.elim (by omega)
                      · sym =>
                          fsteps_nogrp
                          tactic => exact retFallback1 m2 (by framecalc using hm2)
                  · have hwcapLo0 : ¬ wcap.toNat < 524288 := fun h => hwcapBad (Or.inl h)
                    have hwcapHi0 : ¬ 33554432 < wcap.toNat := fun h => hwcapBad (Or.inr h)
                    have hwcapBnd :
                        ¬ wcap.toNat < (524288 : BitVec 64).toNat ∧
                        ¬ (33554432 : BitVec 64).toNat < wcap.toNat :=
                      ⟨hwcapLo0, hwcapHi0⟩
                    rcases hwcapBnd with ⟨hwcapLoB, hwcapHiB⟩
                    have hwcapLe : wcap.toNat ≤ n.toNat - 524288 := by
                      dsimp only [wcap]
                      have hsub : (n - 524288#64).toNat = n.toNat - 524288 :=
                        bv64_sub_p3 n 524288#64 (by show 524288 ≤ n.toNat; omega)
                      rw [BitVec.toNat_and, hsub]; exact Nat.and_le_left
                    obtain ⟨v0, v1, v2, hmArena⟩ :=
                      carve_wasm_arena (work := outWork) (wcap := wcap) (n := n.toNat)
                        (m := m2) (by omega) (by omega) (by omega) hwcapLe
                        (R := Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0 seen0 ⋆
                          array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                        (by framecalc using hm2)
                    let vmCtx := outWork + 458752#64
                    let memBase := outWork + 524288#64
                    rw [region_split_at (a := memBase) (m1 := 16384)
                        (m2 := 65536 + (wcap.toNat - 81920))
                        (b := memBase + 16384#64) (by omega) rfl (by omega),
                      region_split_at (a := memBase + 16384#64) (m1 := 65536)
                        (m2 := wcap.toNat - 81920)
                        (b := memBase + 81920#64) (by omega)
                        (by rw [BitVec.add_assoc]; congr 1) (by omega)] at hmArena
                    have hmWin64 : (region (memBase + 16384#64) (4 * 16384) ⋆
                        (cell64 vmCtx v0 ⋆ cell64 (vmCtx + 8#64) v1 ⋆
                          cell64 (vmCtx + 16#64) v2 ⋆
                          region (outWork + 458776#64) 65512 ⋆
                          region memBase 16384 ⋆
                          region (memBase + 81920#64) (wcap.toNat - 81920) ⋆
                          region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                          Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0 seen0 ⋆
                          array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m2 := by
                      change (region (memBase + 16384#64) 65536 ⋆ _) m2
                      framecalc using hmArena
                    have hmWinArr := sep_mono
                      (fun _ hr => region_to_array_bits (b := 4) (memBase + 16384#64) 16384
                        (by decide) hr) hmWin64
                    rw [sep_ex_l] at hmWinArr
                    obtain ⟨wIn0, hmWinArr⟩ := hmWinArr
                    rw [sep_pure_l] at hmWinArr
                    obtain ⟨hwIn0L, hmWinArr⟩ := hmWinArr
                    have htotWin : totWBv.toNat ≤ wIn0.length := by rw [hwIn0L]; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i hm2c
                        refine wp_call_of_spec _ _ (hCopy
                          (memBase + 16384#64, inCnf, totWBv, ()) _ _ X
                          ⟨wIn0, inWs,
                            region memBase 16384 ⋆
                              region (memBase + 81920#64) (wcap.toNat - 81920) ⋆
                              cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                              cell64 (vmCtx + 16#64) wcap ⋆
                              region (outWork + 458776#64) 65512 ⋆
                              region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                              Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0 seen0 ⋆
                              bytes in2 bs2 ⋆ R,
                            by framecalc using hm2c, htotWin, htotIn,
                            by rw [hwIn0L]; decide, by omega, ?_⟩)
                        intro wIn1 m3 hwIn1L _ _ hm3
                        c0_let_simp
                        have hwInReg := array16384_to_region (a := memBase + 16384#64)
                          (m := m3) (hwIn1L.trans hwIn0L)
                          (R := region memBase 16384 ⋆
                            region (memBase + 81920#64) (wcap.toNat - 81920) ⋆
                            cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                            cell64 (vmCtx + 16#64) wcap ⋆
                            region (outWork + 458776#64) 65512 ⋆
                            region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                            Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0 seen0 ⋆
                            array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                          (by framecalc using hm3)
                        have haWrest : (memBase + 16384#64) + BitVec.ofNat 64 65536 =
                            memBase + 81920#64 := by rw [BitVec.add_assoc]; congr 1
                        have hwMerge1 : ((region (memBase + 16384#64) 65536 ⋆
                            region ((memBase + 16384#64) + BitVec.ofNat 64 65536)
                              (wcap.toNat - 81920)) ⋆
                            (region memBase 16384 ⋆
                              cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                              cell64 (vmCtx + 16#64) wcap ⋆
                              region (outWork + 458776#64) 65512 ⋆
                              region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                              Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0 seen0 ⋆
                              array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m3 := by
                          rw [haWrest]; framecalc using hwInReg
                        rw [region_merge_eq (n := wcap.toNat - 16384) (by omega)
                          (by omega)] at hwMerge1
                        have hwMerge2 : ((region memBase 16384 ⋆
                            region (memBase + BitVec.ofNat 64 16384) (wcap.toNat - 16384)) ⋆
                            (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                              cell64 (vmCtx + 16#64) wcap ⋆
                              region (outWork + 458776#64) 65512 ⋆
                              region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                              Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0 seen0 ⋆
                              array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m3 := by
                          framecalc using hwMerge1
                        rw [region_merge_eq (n := wcap.toNat) (by omega) (by omega)]
                          at hwMerge2
                        let R_host : Mem 64 → Prop :=
                          region (outWork + 458776#64) 65512 ⋆
                            region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                            Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0 seen0 ⋆
                            array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R
                        have hWmem3 : WasmMemInv true vmCtx memBase wcap wcap R_host m3 := by
                          unfold WasmMemInv; simp only [↓reduceIte]
                          refine ⟨Nat.le_refl _, ?_⟩
                          change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                            cell64 (vmCtx + 16#64) wcap ⋆ region memBase wcap.toNat ⋆
                            R_host) m3
                          dsimp only [R_host]; framecalc using hwMerge2
                        refine wp_call_of_spec _ _ (hWasm
                          (vmCtx, 80000000#64, 16384#32, 81920#32, 131072#32, ()) m3 _ X
                          ⟨memBase, wcap, wcap, R_host, hWmem3, ?_⟩)
                        rintro ⟨wSt, wRem, wLen, ⟨⟩⟩ m4 ⟨_, _, memLen', _, hWmem4⟩
                        clear hm hmCarved hm1 hm2 hmArena hmWin64 hmWinArr hm2c hm3
                          hwInReg hwMerge1 hwMerge2 hWmem3
                        unfold WasmMemInv at hWmem4; simp only [↓reduceIte] at hWmem4
                        rcases hWmem4 with ⟨_, hFrame4⟩
                        change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                          cell64 (vmCtx + 16#64) wcap ⋆ region memBase wcap.toNat ⋆
                          R_host) m4 at hFrame4
                        have retWasmFallback : Q (1#64, ()) m4 := by
                          have hF4 := hFrame4
                          dsimp only [R_host] at hF4
                          have hmUncarve := uncarve_wasm_arena (work := outWork)
                            (wcap := wcap) (v0 := memBase) (v1 := memLen') (v2 := wcap)
                            (n := n.toNat) (m := m4) (by omega) (by omega) (by omega) hwcapLe
                            (R := Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0
                                seen0 ⋆
                              array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                            (by framecalc using hF4)
                          exact retFallback1 m4 (by framecalc using hmUncarve)
                        by_cases hwAlign : wLen &&& 3#32 ≠ 0#32
                        · sym =>
                            fsteps
                            · tactic => exact retWasmFallback
                            · tactic => exact retWasmFallback
                            · tactic => exact retWasmFallback
                            · tactic => exact retWasmFallback
                        have hwAlign0 : wLen &&& 3#32 = 0#32 := Classical.not_not.mp hwAlign
                        have hwMod4 := toNat_mod4_of_and3_u32_s wLen hwAlign0
                        have hwShr2 := toNat_shr2_u32_s wLen
                        sym =>
                          fsteps
                          · tactic => exact retWasmFallback
                          · tactic => exact retWasmFallback
                          · tactic => exact retWasmFallback
                          · ftactic =>
                              have hwGe16 : ¬ wLen.toNat < (16 : BitVec 32).toNat := ‹_›
                              have hwLe128k : ¬ (131072 : BitVec 32).toNat < wLen.toNat := ‹_›
                              change ¬ wLen.toNat < 16 at hwGe16
                              change ¬ 131072 < wLen.toNat at hwLe128k
                              let cwordsNat := (wLen >>> (2 : BitVec 32)).toNat
                              have hcw4 : 4 * cwordsNat = wLen.toNat := by
                                dsimp only [cwordsNat]; omega
                              dsimp only [R_host] at hFrame4
                              rw [region_split_at (a := memBase) (m1 := 81920)
                                  (m2 := 4 * cwordsNat + (wcap.toNat - 81920 - 4 * cwordsNat))
                                  (b := memBase + 81920#64) (by omega) rfl (by omega),
                                region_split_at (a := memBase + 81920#64) (m1 := 4 * cwordsNat)
                                  (m2 := wcap.toNat - 81920 - 4 * cwordsNat)
                                  (b := (memBase + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
                                  (by omega) rfl (by omega)] at hFrame4
                              have hmCertPre : (region (memBase + 81920#64) (4 * cwordsNat) ⋆
                                  (region memBase 81920 ⋆
                                    region ((memBase + 81920#64) +
                                      BitVec.ofNat 64 (4 * cwordsNat))
                                      (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
                                    cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                                    cell64 (vmCtx + 16#64) wcap ⋆
                                    region (outWork + 458776#64) 65512 ⋆
                                    region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                                    Vsb1WorkSlices outWork out1 offs1 ord0 supp0 perm0 mark0
                                      seen0 ⋆
                                    array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m4 := by
                                framecalc using hFrame4
                              have hmCertArr := sep_mono
                                (fun _ hr => region_to_array_bits (b := 4)
                                  (memBase + 81920#64) cwordsNat (by omega) hr) hmCertPre
                              rw [sep_ex_l] at hmCertArr
                              obtain ⟨certWs, hmCertArr⟩ := hmCertArr
                              rw [sep_pure_l] at hmCertArr
                              obtain ⟨hcertWsL, hmCertArr⟩ := hmCertArr
                              refine wp_call_of_spec _ _ (hVer
                                (inCnf, memBase + 81920#64,
                                  BitVec.setWidth 64 (wLen >>> (2 : BitVec 32)),
                                  outWork, ()) m4 _ X
                                ⟨inWs, certWs, out1, offs1, ord0, supp0, perm0, mark0, seen0,
                                  inNv, inCls,
                                  region memBase 81920 ⋆
                                    region ((memBase + 81920#64) +
                                      BitVec.ofNat 64 (4 * cwordsNat))
                                      (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
                                    cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                                    cell64 (vmCtx + 16#64) wcap ⋆
                                    region (outWork + 458776#64) 65512 ⋆
                                    region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                                    bytes in2 bs2 ⋆ R,
                                  by framecalc using hmCertArr, hlens2,
                                  by rw [bv_setWidth64_toNat, hcertWsL],
                                  by omega, hinWsBnd.2, hnv8192,
                                  hinDec, hscanRel, ?_⟩)
                              intro _ outF ordF suppF permF markF seenF m5 hlensF _ hm5
                                ⟨outNv, outCls, houtDecF, hequisatF⟩
                              have hmFinal := uncarve_cert_and_work_tail (by omega) (by omega)
                                (by omega) hwcapLe rfl (by omega) hcertWsL (by omega) hinBytes
                                hlensF hm5
                              c0_let_simp
                              exact hQ 1#64 m5 (Or.inr rfl)
                                (fun h => absurd h (by decide))
                                (fun _ => ⟨by omega, inWs, outF, inNv, outNv,
                                  inCls, outCls, hinBytes, hlensF.1, hinDec,
                                  houtDecF, hequisatF, hmFinal⟩)

/-! ## 4. Open Host Environment & `ModuleOk vsb1HostEnv vsb1HostMod` -/

@[expose] public def vsb1HostEnv : Env
  | "vibesat_wasm_symbreak",
      [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32],
      [.bits 32, .bits 64, .bits 32] => vsb1WasmExternSpec
  | "vsb1_copy_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => vsb1CopySpec
  | "vsb1_zero_u32", [.bits 64, .bits 64], [.bits 64] => vsb1ZeroSpec
  | "vsb1_reset_perm", [.bits 64, .bits 64, .bits 64], [.bits 64] => vsb1ResetPermSpec
  | "vsb1_scan_clauses", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1ScanClausesSpec
  | "vsb1_check_ord", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1CheckOrdSpec
  | "vsb1_load_gen_perm",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1LoadGenPermSpec
  | "vsb1_check_bijective",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1CheckBijectiveSpec
  | "vsb1_check_untouched", [.bits 64, .bits 64, .bits 64], [.bits 64] => vsb1CheckUntouchedSpec
  | "vsb1_check_subsumed",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => vsb1CheckSubsumedSpec
  | "vsb1_check_gen_clauses",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1CheckGenClausesSpec
  | "vsb1_check_ord_prefix",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1CheckOrdPrefixSpec
  | "vsb1_emit_sbp",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1EmitSbpSpec
  | "vsb1_verify_and_emit",
      [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => vsb1VerifyAndEmitSpec
  | "vsb1_symbreak_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1SymbreakBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem vsb1HostMod_acyclic : vsb1HostMod.checkAcyclic = true := by t_kernel_rfl

public theorem vsb1HostMod_ok : ModuleOk vsb1HostEnv vsb1HostMod := by
  refine Module.moduleOk_of_checkAcyclic vsb1HostMod_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [vsb1HostMod, vsb1_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact vsb1_copy_u32_wf
    · exact vsb1_zero_u32_wf
    · exact vsb1_reset_perm_wf
    · exact vsb1_scan_clauses_wf
    · exact vsb1_check_ord_wf
    · exact vsb1_load_gen_perm_wf
    · exact vsb1_check_bijective_wf
    · exact vsb1_check_untouched_wf
    · exact vsb1_check_subsumed_wf
    · exact vsb1_check_gen_clauses_wf
    · exact vsb1_check_ord_prefix_wf
    · exact vsb1_emit_sbp_wf
    · exact vsb1_verify_and_emit_wf
    · exact vsb1_symbreak_bytes_wf
  · simp only [vsb1HostMod, vsb1_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact vsb1_copy_u32_wp vsb1HostEnv
    · exact vsb1_zero_u32_wp vsb1HostEnv
    · exact vsb1_reset_perm_wp vsb1HostEnv
    · exact vsb1_scan_clauses_wp vsb1HostEnv
    · exact vsb1_check_ord_wp vsb1HostEnv (fun _ _ _ _ h => h)
    · exact vsb1_load_gen_perm_wp vsb1HostEnv
    · exact vsb1_check_bijective_wp vsb1HostEnv (fun _ _ _ _ h => h)
    · exact vsb1_check_untouched_wp vsb1HostEnv
    · exact vsb1_check_subsumed_wp vsb1HostEnv
    · exact vsb1_check_gen_clauses_wp vsb1HostEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact vsb1_check_ord_prefix_wp vsb1HostEnv
    · exact vsb1_emit_sbp_wp vsb1HostEnv
    · exact vsb1_verify_and_emit_wp vsb1HostEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact vsb1_symbreak_bytes_wp vsb1HostEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.Vibesat.Sym
