/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.IndInv.Src.Module
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Core
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Common
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Scan
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Emit

/-!
# `ii_build` Composition & Final Heap Collapse (`Cec/IndInv/Proofs/Build.lean`)

Proves `ii_build_wp`: FrameCalc V2 WP soundness for `ii_build` against `iiBuildSpec`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.IndInv.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv

/-! ## 1. Witness-Arena Unpack, Collapse & `CEC2` Encoding Collapse -/

private def iiPads (s : WcCtxState) : Mem 64 → Prop :=
  region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (align8Nat (4 * s.L.toNat) - 4 * s.L.toNat) ⋆
  region (s.lrst + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
  region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat))
    (align8Nat (4 * s.n_bad.toNat) - 4 * s.n_bad.toNat) ⋆
  region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (align8Nat (4 * s.C.toNat) - 4 * s.C.toNat) ⋆
  region (s.val + BitVec.ofNat 64 (s.M.toNat + 1)) (align8Nat (s.M.toNat + 1) - (s.M.toNat + 1)) ⋆
  region (s.state + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat)

private theorem ii_arena_unpack {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (wcArenaMem s lnxt lrst bad cons ands val st ⋆ R) m) :
    (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      iiPads s ⋆ region (iiTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m := by
  unfold wcArenaMem at hm
  unfold iiPads iiTail
  dsimp only at hm ⊢
  framecalc using hm

private theorem ii_arena_collapse {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hLn : lnxt.length = s.L.toNat) (hLr : lrst.length = s.L.toNat)
    (hBd : bad.length = s.n_bad.toNat) (hCn : cons.length = s.C.toNat)
    (hAn : ands.length = 2 * s.A.toNat) (hVl : val.length = s.M.toNat + 1)
    (hSt : st.length = s.L.toNat)
    (hm : (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      iiPads s ⋆ region (iiTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧ (bytesMem s.work_ptr workBs' ⋆ R) m := by
  refine wcArenaMem_to_bytesMem hPtrs hLn hLr hBd hCn hAn hVl hSt ?_
  unfold wcArenaMem
  unfold iiPads iiTail at hm
  dsimp only at hm ⊢
  framecalc using hm

private theorem toBytes_natCast_succ_ii (k n : Nat) :
    Int.toBytes (k + 1) (n : Int) =
      UInt8.ofNat (n % 256) :: Int.toBytes k ((n / 256 : Nat) : Int) := by
  simp only [Int.toBytes, Int.take]
  have h1 : ((n : Int) % (2 : Int) ^ 8).toNat = n % 256 := by omega
  have h2 : (n : Int) / 256 = ((n / 256 : Nat) : Int) := by omega
  rw [h1, h2]

private theorem toBytes4_toInt_eq_u32LE_ii (x : BitVec 32) :
    Int.toBytes 4 x.toInt = u32LE x.toNat := by
  rw [← Int.toBytes_emod]
  have hx : x.toInt.take (8 * 4) = (x.toNat : Int) := by
    have hlt := x.isLt
    have hc := BitVec.toInt_eq_msb_cond x
    show x.toInt % (2 : Int) ^ (8 * 4) = ↑x.toNat
    have h32 : (2 : Int) ^ (8 * 4) = 4294967296 := rfl
    have h32' : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
    rw [h32]
    split at hc <;> rw [hc] <;> (try rw [h32']) <;> omega
  rw [hx, toBytes_natCast_succ_ii, toBytes_natCast_succ_ii, toBytes_natCast_succ_ii,
    toBytes_natCast_succ_ii]
  have hb : ∀ a : Nat, a &&& 0xFF = a % 256 := fun a => by
    have := Nat.and_two_pow_sub_one_eq_mod a 8
    simpa using this
  simp only [Int.toBytes, u32LE, hb, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

private theorem array_i32_to_bytesMem_u32sLE_ii (a : BitVec 64) (ws : List (BitVec 32))
    {m : Mem 64} (hm : array (t := i32) a ws m) :
    bytesMem a (u32sLE (ws.map BitVec.toNat)) m := by
  induction ws generalizing a m with
  | nil =>
    rw [array_nil (t := i32)] at hm
    simpa [u32sLE] using hm
  | cons x xs ih =>
    rw [array_cons (t := i32)] at hm
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    have hb0 : bytesMem a (u32LE x.toNat) ml := by
      have h := bytes_to_bytesMem (a := a)
        (bs := Int.toBytes 4 ((toBits i32 x).setWidth (8 * i32.bytes)).toInt)
        (by simp [Int.toBytes_length]) hl
      have hx : ((toBits i32 x).setWidth (8 * i32.bytes)).toInt = x.toInt := rfl
      rwa [hx, toBytes4_toInt_eq_u32LE_ii] at h
    have hmr := ih _ hr
    have hb4 : BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (u32LE x.toNat).length := rfl
    rw [hb4] at hmr
    simp only [List.map_cons, u32sLE, List.flatMap_cons]
    rw [bytesMem_append]
    exact sep_iff.mpr ⟨ml, mr, hun, hdisj, hb0, hmr⟩

private theorem u32sLE_length_ii (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [u32sLE, List.flatMap_cons, List.length_append] at ih ⊢; rw [ih]
    simp [u32LE]; omega

private theorem iiPairsFlat_map_toNat (ps : List (UInt32 × UInt32)) :
    (iiPairsFlat ps).map BitVec.toNat =
      (ps.map fun q => (q.1.toNat, q.2.toNat)).flatMap fun q => [q.1, q.2] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [iiPairsFlat, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      UInt32.toNat_toBitVec] at ih ⊢
    rw [ih]

private theorem ii_encode_eq {g : Aiger19} {ci : IndInv} {p : CecProb} (hwf : g.Wf)
    (hp : indInvProb g ci = some p) :
    encodeCecProbOf p =
      u32sLE ((iiHdrWords (IndInv.nPi g) (IndInv.nGates g ci) (IndInv.nOut ci)).map BitVec.toNat) ++
      u32sLE ((iiPairsFlat (IndInv.gates g ci)).map BitVec.toNat) ++
      u32sLE ((iiPairsFlat (IndInv.outs g ci)).map BitVec.toNat) := by
  obtain ⟨hok, rfl⟩ := IndInv.indInvProb_eq hp
  obtain ⟨_, hOut, hNodes, _⟩ := IndInv.ok_iff.mp hok
  have hGL : (IndInv.gates g ci).length = IndInv.nGates g ci := IndInv.gates_length hwf ci
  have hOL : (IndInv.outs g ci).length = IndInv.nOut ci := IndInv.outs_length g ci
  unfold cecMaxNodes at hNodes
  unfold cecMaxOut at hOut
  simp only [encodeCecProbOf, encodeCecProb, IndInv.aig, iiHdrWords, List.map_cons,
    List.map_nil, List.toList_toArray, List.length_map, hGL, hOL, iiPairsFlat_map_toNat]
  congr 3
  simp only [cec2Magic, cec2Version, BitVec.toNat_ofNat, List.cons.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, trivial⟩ <;> (symm; apply Nat.mod_eq_of_lt; omega)

private theorem join_region_bytes_ii {a : BitVec 64} {xs : List UInt8} {n : Nat}
    (hn : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ region (a + BitVec.ofNat 64 xs.length) n) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + n ∧ (bytesMem a ys ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, hreg⟩
  obtain ⟨b, hbl, hb⟩ := region_to_bytesMem hn hreg
  refine ⟨xs ++ b, by simp [hbl], sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩⟩
  rw [bytesMem_append]
  exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs, hb⟩

private theorem join_bytes_bytes_ii {a : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ bytesMem (a + BitVec.ofNat 64 xs.length) ys) ⋆ R) m) :
    (bytesMem a (xs ++ ys) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  refine sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩
  rwa [bytesMem_append]

private theorem join_array32_bytes_ii {a : BitVec 64} {xs : List UInt8}
    {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 xs.length) ws) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + 4 * ws.length ∧ (bytesMem a ys ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, harr⟩
  obtain ⟨bs, hbl, hb⟩ := array_i32_to_bytesMem _ ws harr
  refine ⟨xs ++ bs, by simp [hbl], sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩⟩
  rw [bytesMem_append]
  exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs, hb⟩

private theorem sep_lcomm_ii {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem ii_arenaPre_to_bytesMem {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hLnxtL : lnxt.length = s.L.toNat) (hLrstL : lrst.length = s.L.toNat)
    (hBadL : bad.length = s.n_bad.toNat) (hConsL : cons.length = s.C.toNat)
    (hAndsL : ands.length = 2 * s.A.toNat) (hValL : val.length = s.M.toNat + 1)
    (hStL : st.length = s.L.toNat)
    (hm0 : (wcCtxMem s.work_ptr s ⋆ (array (t := i32) s.lnxt lnxt ⋆ (bytesMem s.lrst lrst ⋆
      (array (t := i32) s.bad bad ⋆ (array (t := i32) s.cons cons ⋆
      (array (t := i32) s.ands ands ⋆ (bytesMem s.val val ⋆ (bytesMem s.state st ⋆
      (iiPads s ⋆ R))))))))) m) :
    ∃ pre : List UInt8, pre.length = wcNeedBytes s ∧ (bytesMem s.work_ptr pre ⋆ R) m := by
  have hm : (wcCtxMem s.work_ptr s ⋆ (array (t := i32) s.lnxt lnxt ⋆
      (region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat))
        (align8Nat (4 * s.L.toNat) - 4 * s.L.toNat) ⋆
      (bytesMem s.lrst lrst ⋆
      (region (s.lrst + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
      (array (t := i32) s.bad bad ⋆
      (region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat))
        (align8Nat (4 * s.n_bad.toNat) - 4 * s.n_bad.toNat) ⋆
      (array (t := i32) s.cons cons ⋆
      (region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat))
        (align8Nat (4 * s.C.toNat) - 4 * s.C.toNat) ⋆
      (array (t := i32) s.ands ands ⋆
      (bytesMem s.val val ⋆
      (region (s.val + BitVec.ofNat 64 (s.M.toNat + 1))
        (align8Nat (s.M.toNat + 1) - (s.M.toNat + 1)) ⋆
      (bytesMem s.state st ⋆
      (region (s.state + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
        R)))))))))))))) m := by
    unfold iiPads at hm0; framecalc using hm0
  clear hm0
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hSt, hNeed⟩
  have hAl : ∀ k, k ≤ align8Nat k := fun k => by unfold align8Nat; omega
  unfold wcNeedBytes at hNeed
  let szLnxt := align8Nat (4 * s.L.toNat)
  let szLrst := align8Nat s.L.toNat
  let szBad  := align8Nat (4 * s.n_bad.toNat)
  let szCons := align8Nat (4 * s.C.toNat)
  let szAnds := 8 * s.A.toNat
  let szVal  := align8Nat (s.M.toNat + 1)
  let szSt   := align8Nat s.L.toNat
  obtain ⟨b0, hb0L, hm0⟩ := wcCtxMem_to_bytesMem_frame hm
  rw [← sep_assoc] at hm0
  have hp0 : s.lnxt = s.work_ptr + BitVec.ofNat 64 b0.length := by rw [hLnxt, hb0L]
  rw [hp0] at hm0
  obtain ⟨b1, hb1L, hm1⟩ := join_array32_bytes_ii hm0
  rw [← sep_assoc] at hm1
  have hp1 : s.work_ptr + BitVec.ofNat 64 b0.length + BitVec.ofNat 64 (4 * s.L.toNat) =
      s.work_ptr + BitVec.ofNat 64 b1.length := by
    rw [ptr_add_ofNat_assoc, hb1L, hLnxtL]
  rw [hp1] at hm1
  obtain ⟨b2, hb2L, hm2⟩ := join_region_bytes_ii (by omega) hm1
  have hb2Le : b2.length = wcCtxBytesNat + szLnxt := by have := hAl (4 * s.L.toNat); omega
  rw [← sep_assoc] at hm2
  have hp2 : s.lrst = s.work_ptr + BitVec.ofNat 64 b2.length := by
    rw [hLrst, hLnxt, ptr_add_ofNat_assoc, hb2Le]
  rw [hp2] at hm2
  have hm3 := join_bytes_bytes_ii hm2
  let b3 := b2 ++ lrst
  have hb3L : b3.length = wcCtxBytesNat + szLnxt + s.L.toNat := by
    simp only [b3, List.length_append, hb2Le, hLrstL]
  rw [← sep_assoc] at hm3
  have hp3 : s.work_ptr + BitVec.ofNat 64 b2.length + BitVec.ofNat 64 s.L.toNat =
      s.work_ptr + BitVec.ofNat 64 b3.length := by rw [ptr_add_ofNat_assoc, hb2Le, hb3L]
  rw [hp3] at hm3
  obtain ⟨b4, hb4L, hm4⟩ := join_region_bytes_ii (by omega) hm3
  have hb4Le : b4.length = wcCtxBytesNat + szLnxt + szLrst := by
    have := hAl s.L.toNat; simp only [List.length_append] at hb4L; omega
  rw [← sep_assoc] at hm4
  have hp4 : s.bad = s.work_ptr + BitVec.ofNat 64 b4.length := by
    rw [hBad, hLrst, hLnxt, hb4Le]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp4] at hm4
  obtain ⟨b5, hb5L, hm5⟩ := join_array32_bytes_ii hm4
  rw [← sep_assoc] at hm5
  have hp5 : s.work_ptr + BitVec.ofNat 64 b4.length + BitVec.ofNat 64 (4 * s.n_bad.toNat) =
      s.work_ptr + BitVec.ofNat 64 b5.length := by rw [ptr_add_ofNat_assoc, hb5L, hBadL]
  rw [hp5] at hm5
  obtain ⟨b6, hb6L, hm6⟩ := join_region_bytes_ii (by omega) hm5
  have hb6Le : b6.length = wcCtxBytesNat + szLnxt + szLrst + szBad := by
    have := hAl (4 * s.n_bad.toNat); omega
  rw [← sep_assoc] at hm6
  have hp6 : s.cons = s.work_ptr + BitVec.ofNat 64 b6.length := by
    rw [hCons, hBad, hLrst, hLnxt, hb6Le]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp6] at hm6
  obtain ⟨b7, hb7L, hm7⟩ := join_array32_bytes_ii hm6
  rw [← sep_assoc] at hm7
  have hp7 : s.work_ptr + BitVec.ofNat 64 b6.length + BitVec.ofNat 64 (4 * s.C.toNat) =
      s.work_ptr + BitVec.ofNat 64 b7.length := by rw [ptr_add_ofNat_assoc, hb7L, hConsL]
  rw [hp7] at hm7
  obtain ⟨b8, hb8L, hm8⟩ := join_region_bytes_ii (by omega) hm7
  have hb8Le : b8.length = wcCtxBytesNat + szLnxt + szLrst + szBad + szCons := by
    have := hAl (4 * s.C.toNat); omega
  rw [← sep_assoc] at hm8
  have hp8 : s.ands = s.work_ptr + BitVec.ofNat 64 b8.length := by
    rw [hAnds, hCons, hBad, hLrst, hLnxt, hb8Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp8] at hm8
  obtain ⟨b9, hb9L, hm9⟩ := join_array32_bytes_ii hm8
  have hb9Le : b9.length = wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds := by omega
  rw [← sep_assoc] at hm9
  have hp9 : s.val = s.work_ptr + BitVec.ofNat 64 b9.length := by
    rw [hVal, hAnds, hCons, hBad, hLrst, hLnxt, hb9Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp9] at hm9
  have hm10 := join_bytes_bytes_ii hm9
  let b10 := b9 ++ val
  have hb10L : b10.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + (s.M.toNat + 1) := by
    simp only [b10, List.length_append, hb9Le, hValL]
  rw [← sep_assoc] at hm10
  have hp10 : s.work_ptr + BitVec.ofNat 64 b9.length + BitVec.ofNat 64 (s.M.toNat + 1) =
      s.work_ptr + BitVec.ofNat 64 b10.length := by rw [ptr_add_ofNat_assoc, hb9Le, hb10L]
  rw [hp10] at hm10
  obtain ⟨b11, hb11L, hm11⟩ := join_region_bytes_ii (by omega) hm10
  have hb11Le : b11.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal := by
    have := hAl (s.M.toNat + 1); simp only [List.length_append] at hb11L; omega
  rw [← sep_assoc] at hm11
  have hp11 : s.state = s.work_ptr + BitVec.ofNat 64 b11.length := by
    rw [hSt, hVal, hAnds, hCons, hBad, hLrst, hLnxt, hb11Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp11] at hm11
  have hm12 := join_bytes_bytes_ii hm11
  let b12 := b11 ++ st
  have hb12L : b12.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal + s.L.toNat := by
    simp only [b12, List.length_append, hb11Le, hStL]
  rw [← sep_assoc] at hm12
  have hp12 : s.work_ptr + BitVec.ofNat 64 b11.length + BitVec.ofNat 64 s.L.toNat =
      s.work_ptr + BitVec.ofNat 64 b12.length := by rw [ptr_add_ofNat_assoc, hb11Le, hb12L]
  rw [hp12] at hm12
  obtain ⟨b13, hb13L, hm13⟩ := join_region_bytes_ii (by omega) hm12
  have hb13Le : b13.length = wcNeedBytes s := by
    unfold wcNeedBytes; have := hAl s.L.toNat; simp only [List.length_append] at hb13L; omega
  exact ⟨b13, hb13Le, hm13⟩

private theorem ii_cec2_collapse {g : Aiger19} {ci : IndInv} {p : CecProb} {ix : IndInvCtxState}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hwf : g.Wf) (hp : indInvProb g ci = some p) (hCM : IndInvCtxMatch ix g ci)
    (hOut : ix.out0 = ix.gate0 + BitVec.ofNat 64 (8 * ix.n_gates.toNat))
    (hm : (P ⋆ (array (t := i32) (ix.gate0 - 20#64)
        (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
      (array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
      (array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆ R)))) m) :
    (P ⋆ (bytesMem (ix.gate0 - 20#64) (encodeCecProbOf p) ⋆ R)) m := by
  obtain ⟨_, _, _, hNpi, hNg, hNo, _⟩ := hCM
  rw [hNpi, hNg, hNo] at hm
  rw [hNg] at hOut
  have hGL : (IndInv.gates g ci).length = IndInv.nGates g ci := IndInv.gates_length hwf ci
  have hG : ix.gate0 - 20#64 + BitVec.ofNat 64 (u32sLE ((iiHdrWords (IndInv.nPi g)
      (IndInv.nGates g ci) (IndInv.nOut ci)).map BitVec.toNat)).length = ix.gate0 := by
    rw [u32sLE_length_ii]
    simp only [iiHdrWords, List.length_map, List.length_cons, List.length_nil]
    exact BitVec.sub_add_cancel _ _
  have hO : ix.gate0 - 20#64 + BitVec.ofNat 64 (u32sLE ((iiHdrWords (IndInv.nPi g)
      (IndInv.nGates g ci) (IndInv.nOut ci)).map BitVec.toNat) ++
      u32sLE ((iiPairsFlat (IndInv.gates g ci)).map BitVec.toNat)).length = ix.out0 := by
    rw [List.length_append, u32sLE_length_ii, u32sLE_length_ii, List.length_map, List.length_map,
      iiPairsFlat_length, hGL, hOut, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp only [iiHdrWords, List.length_cons, List.length_nil]
    rw [show (BitVec.ofNat 64 (4 * (0 + 1 + 1 + 1 + 1 + 1)) : BitVec 64) = 20#64 from rfl,
      BitVec.sub_add_cancel]
    congr 2; omega
  rw [ii_encode_eq hwf hp, bytesMem_append, bytesMem_append, hG, hO]
  simp only [sep_assoc]
  refine sep_mono_r (fun _ h => ?_) hm
  refine sep_mono (fun _ h1 => array_i32_to_bytesMem_u32sLE_ii _ _ h1)
    (sep_mono_r (fun _ h' => ?_) h)
  refine sep_mono (fun _ h2 => array_i32_to_bytesMem_u32sLE_ii _ _ h2)
    (sep_mono_r (fun _ h'' => ?_) h')
  exact sep_mono (fun _ h3 => array_i32_to_bytesMem_u32sLE_ii _ _ h3) h''

private theorem ii_enc_length {g : Aiger19} {ci : IndInv} {p : CecProb} (hwf : g.Wf)
    (hp : indInvProb g ci = some p) :
    (encodeCecProbOf p).length = 20 + 8 * IndInv.nGates g ci + 8 * IndInv.nOut ci := by
  rw [ii_encode_eq hwf hp]
  simp only [List.length_append, u32sLE_length_ii, List.length_map, iiPairsFlat_length,
    IndInv.gates_length hwf ci, IndInv.outs_length g ci, iiHdrWords, List.length_cons,
    List.length_nil]
  omega

private theorem ii_final_collapse {s : WcCtxState} {ix : IndInvCtxState} {g : Aiger19}
    {ci : IndInv} {p : CecProb} {val st : List UInt8} {pl : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : g.Wf) (hp : indInvProb g ci = some p) (hWM : IiModelMatch s g)
    (hCM : IndInvCtxMatch ix g ci) (hPtrs : WcArenaPtrs s) (hTail : IndInvTailPtrs s ix)
    (hFit : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hVal : val.length = s.M.toNat + 1) (hSt : st.length = s.L.toNat)
    (hpl : pl.toNat = 20 + 8 * IndInv.nGates g ci + 8 * IndInv.nOut ci)
    (hm : (wcCtxMem s.work_ptr s ⋆ iiModelMem s g ⋆ bytesMem s.val val ⋆
      bytesMem s.state st ⋆ iiPads s ⋆ indInvCtxMem (iiTail s) ix ⋆
      array (t := i32) (ix.gate0 - 20#64)
        (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
      array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
      array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆
      region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat)) (iiRestBytes s ix) ⋆ R) m) :
    ∃ pre post : List UInt8,
      ix.gate0 - 20#64 = s.work_ptr + BitVec.ofNat 64 pre.length ∧
      pl.toNat = (encodeCecProbOf p).length ∧
      pre.length + (encodeCecProbOf p).length + post.length = s.work_cap.toNat ∧
      (bytesMem s.work_ptr pre ⋆ bytesMem (ix.gate0 - 20#64) (encodeCecProbOf p) ⋆
        bytesMem (ix.gate0 - 20#64 + pl) post ⋆ R) m := by
  obtain ⟨hGI, hGL, hGA, hGM, hGNb, hGC, _⟩ := hWM
  have hBwf := hwf.base_wf
  simp only [iiModelMem, sep_assoc] at hm
  obtain ⟨pre0, hpre0, h1⟩ := ii_arenaPre_to_bytesMem hPtrs
    (by simp [hBwf.latchNext_sz, hGL]) (by simp [hBwf.latchReset_sz, hGL])
    (by simp [hGNb]) (by simp [hGC]) (by simp [hBwf.ands_sz, hGA]) hVal hSt hm
  obtain ⟨c, hc, h1'⟩ := indInvCtxMem_to_bytesMem_frame (sep_lcomm_ii h1)
  have h1'' := sep_lcomm_ii h1'
  rw [← sep_assoc] at h1''
  have hpT : iiTail s = s.work_ptr + BitVec.ofNat 64 pre0.length := by rw [hpre0]; rfl
  rw [hpT] at h1''
  have h2 := join_bytes_bytes_ii h1''
  let pre := pre0 ++ c
  have hpre : pre.length = wcNeedBytes s + indInvCtxBytesNat := by
    simp only [pre, List.length_append, hpre0, hc]
  have h3 := ii_cec2_collapse hwf hp hCM hTail.2.1 h2
  have h4 := sep_lcomm_ii (sep_mono_r (fun _ h => sep_lcomm_ii h) h3)
  obtain ⟨hg0, ho0, hBound⟩ := hTail
  obtain ⟨_, _, _, _, hNg, hNo, _⟩ := hCM
  have hNeed : wcNeedBytes s ≤ s.work_cap.toNat := hPtrs.2.2.2.2.2.2.2
  have hTailN : (iiTail s).toNat = s.work_ptr.toNat + wcNeedBytes s := by
    unfold iiTail; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hTailN, hNg, hNo] at hBound
  simp only [indInvCtxBytesNat] at hBound
  have hG0N : ix.gate0.toNat = s.work_ptr.toNat + wcNeedBytes s + 40 + 20 := by
    rw [hg0, BitVec.toNat_add, BitVec.toNat_ofNat, hTailN]; simp only [indInvCtxBytesNat]; omega
  have hO0N : ix.out0.toNat = s.work_ptr.toNat + wcNeedBytes s + 40 + 20 +
      8 * IndInv.nGates g ci := by
    rw [ho0, hNg, BitVec.toNat_add, BitVec.toNat_ofNat, hG0N]; omega
  have hRestLe : iiRestBytes s ix ≤ 2 ^ 64 := by unfold iiRestBytes; omega
  obtain ⟨post, hpost, h5⟩ := region_to_bytesMem_frame hRestLe h4
  have hEncL := ii_enc_length hwf hp
  have hPre : ix.gate0 - 20#64 = s.work_ptr + BitVec.ofNat 64 pre.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hG0N, hpre]
    simp only [indInvCtxBytesNat]; omega
  have hRest : ix.gate0 - 20#64 + pl = ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, hG0N, hO0N, hpl, hNo]
    omega
  refine ⟨pre, post, hPre, by rw [hpl, hEncL], ?_, ?_⟩
  · rw [hpre, hEncL, hpost]
    unfold iiRestBytes
    rw [hO0N, hNo]; simp only [indInvCtxBytesNat]; omega
  · rw [hRest]
    simp only [sep_assoc]
    exact sep_mono_r (fun _ h => sep_lcomm_ii h) (sep_lcomm_ii h5)

/-! ## 2. Gate/Output Slice Split & Rejoin Helper for the 4 Emitter Stages -/

private theorem array_i32_join4 {a : BitVec 64} {l1 l2 l3 l4 : List (BitVec 32)} :
    (array (t := i32) a l1 ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * l1.length)) l2 ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * (l1.length + l2.length))) l3 ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * (l1.length + l2.length + l3.length))) l4) =
    array (t := i32) a (l1 ++ l2 ++ l3 ++ l4) := by
  have j2 : ∀ (p : BitVec 64) (xs ys : List (BitVec 32)),
      (array (t := i32) p xs ⋆ array (t := i32) (p + BitVec.ofNat 64 (4 * xs.length)) ys) =
        array (t := i32) p (xs ++ ys) := fun p xs ys => by
    funext m; apply propext
    have h := array_i32_split p (xs ++ ys) (by simp : xs.length ≤ (xs ++ ys).length)
    simp only [List.take_left, List.drop_left] at h; rw [h]
  rw [j2 a l1 l2,
    show 4 * (l1.length + l2.length) = 4 * (l1 ++ l2).length by simp,
    j2 a (l1 ++ l2) l3,
    show 4 * (l1.length + l2.length + l3.length) = 4 * (l1 ++ l2 ++ l3).length by simp; omega,
    j2 a (l1 ++ l2 ++ l3) l4]

private theorem array_i32_split4 {a : BitVec 64} {xs : List (BitVec 32)} {n1 n2 n3 : Nat}
    (h : n1 + n2 + n3 ≤ xs.length) :
    ∃ l1 l2 l3 l4 : List (BitVec 32),
      l1.length = n1 ∧ l2.length = n2 ∧ l3.length = n3 ∧ l4.length = xs.length - (n1 + n2 + n3) ∧
      array (t := i32) a xs =
        (array (t := i32) a l1 ⋆
         array (t := i32) (a + BitVec.ofNat 64 (4 * n1)) l2 ⋆
         array (t := i32) (a + BitVec.ofNat 64 (4 * (n1 + n2))) l3 ⋆
         array (t := i32) (a + BitVec.ofNat 64 (4 * (n1 + n2 + n3))) l4) := by
  let l1 := xs.take n1
  let l2 := (xs.drop n1).take n2
  let l3 := (xs.drop (n1 + n2)).take n3
  let l4 := xs.drop (n1 + n2 + n3)
  have h1 : l1.length = n1 := by simp [l1]; omega
  have h2 : l2.length = n2 := by simp [l2]; omega
  have h3 : l3.length = n3 := by simp [l3]; omega
  have h4 : l4.length = xs.length - (n1 + n2 + n3) := by simp [l4]
  have hEq : l1 ++ l2 ++ l3 ++ l4 = xs := by
    have hd3 : l4 = (xs.drop (n1 + n2)).drop n3 := by simp only [l4, List.drop_drop]
    have ha : l3 ++ l4 = xs.drop (n1 + n2) := by
      rw [hd3]; exact List.take_append_drop n3 _
    have hd2 : xs.drop (n1 + n2) = (xs.drop n1).drop n2 := by rw [List.drop_drop]
    have hb : l2 ++ (l3 ++ l4) = xs.drop n1 := by
      rw [ha, hd2]; exact List.take_append_drop n2 _
    rw [List.append_assoc, List.append_assoc, hb]; exact List.take_append_drop n1 xs
  refine ⟨l1, l2, l3, l4, h1, h2, h3, h4, ?_⟩
  rw [← hEq, ← array_i32_join4, h1, h2, h3]

private theorem parseIndInv_clauses_aux {bs : List UInt8} {L : Nat} {ci : IndInv}
    (h : parseIndInv bs L = some ci) :
    parseInvClausesAux bs L ci.clauses.length 16 [] = some (ci.clauses, bs.length) := by
  unfold parseIndInv at h
  rcases h4 : rd32List bs 4 0 #[] with _ | ⟨hdr, pos0⟩
  · simp [h4] at h
  simp only [h4] at h
  have hp0 : pos0 = 16 := by
    unfold rd32List at h4
    rcases hr0 : rd32LE bs 0 with _ | ⟨_, p1⟩ <;> simp [hr0] at h4
    have h01 : p1 = 4 := by unfold rd32LE at hr0; split at hr0 <;> simp at hr0; exact hr0.2.symm
    subst h01; unfold rd32List at h4
    rcases hr1 : rd32LE bs 4 with _ | ⟨_, p2⟩ <;> simp [hr1] at h4
    have h12 : p2 = 8 := by unfold rd32LE at hr1; split at hr1 <;> simp at hr1; exact hr1.2.symm
    subst h12; unfold rd32List at h4
    rcases hr2 : rd32LE bs 8 with _ | ⟨_, p3⟩ <;> simp [hr2] at h4
    have h23 : p3 = 12 := by unfold rd32LE at hr2; split at hr2 <;> simp at hr2; exact hr2.2.symm
    subst h23; unfold rd32List at h4
    rcases hr3 : rd32LE bs 12 with _ | ⟨_, p4⟩ <;> simp [hr3] at h4
    have h34 : p4 = 16 := by unfold rd32LE at hr3; split at hr3 <;> simp at hr3; exact hr3.2.symm
    subst h34; unfold rd32List at h4; injection h4 with hEq; exact (Prod.mk.inj hEq).2.symm
  subst hp0
  split at h
  · rcases hc : parseInvClausesAux bs L (hdr.getD 3 0).toNat 16 [] with _ | ⟨cls, posEnd⟩
    · rw [hc] at h; cases h
    rw [hc] at h
    by_cases hEnd : posEnd = bs.length
    · have hBeq : (posEnd == bs.length) = true := beq_iff_eq.mpr hEnd
      simp only [hBeq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hLen := parseInvClausesAux_length _ _ _ _ hc
      dsimp only; rw [hLen, ← hEnd]; exact hc
    · have hBeq : (posEnd == bs.length) = false := beq_false_of_ne hEnd
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  · cases h

/-! ## 3. `ii_build` Post-Setup Emitter Sequence -/

private theorem ii_emit_all_finish {s : WcCtxState} {ix : IndInvCtxState} {g : Aiger19}
    {ci : IndInv} {workPtr workCap : BitVec 64} {workBs aigBs invBs val st : List UInt8}
    {pl : BitVec 64} {R : Mem 64 → Prop} {mF : Mem 64}
    (hParseG : parseAiger19 aigBs = some g) (hwf : g.Wf)
    (hParseCi : parseIndInv invBs g.base.L = some ci)
    (hWM : IiModelMatch s g) (hCM : IndInvCtxMatch ix g ci)
    (hPtrs : WcArenaPtrs s) (hTail : IndInvTailPtrs s ix)
    (hPad : iiPad64 workPtr ≤ workCap.toNat)
    (hWorkLen : workBs.length = workCap.toNat)
    (hWp : s.work_ptr = workPtr + BitVec.ofNat 64 (iiPad64 workPtr))
    (hWc : s.work_cap.toNat = workCap.toNat - iiPad64 workPtr)
    (hFitAll : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hVal : val.length = s.M.toNat + 1) (hSt : st.length = s.L.toNat)
    (hpl : pl.toNat = 20 + 8 * IndInv.nGates g ci + 8 * IndInv.nOut ci)
    (hmF : (wcCtxMem s.work_ptr s ⋆ iiModelMem s g ⋆ bytesMem s.val val ⋆
      bytesMem s.state st ⋆ iiPads s ⋆ indInvCtxMem (iiTail s) ix ⋆
      array (t := i32) (ix.gate0 - 20#64)
        (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
      array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
      array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆
      region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat)) (iiRestBytes s ix) ⋆
      (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆
        bytesMem s.aig_ptr aigBs ⋆ bytesMem s.wit_ptr invBs ⋆ R)) mF) :
    ∃ (g : Aiger19) (ci : IndInv) (p : CecProb) (pre post : List UInt8),
      parseAiger19 aigBs = some g ∧
      parseIndInv invBs g.base.L = some ci ∧
      indInvProb g ci = some p ∧
      pl.toNat = (encodeCecProbOf p).length ∧
      ix.gate0 - 20#64 = workPtr + BitVec.ofNat 64 pre.length ∧
      pre.length + (encodeCecProbOf p).length + post.length = workCap.toNat ∧
      workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
      (bytesMem s.aig_ptr aigBs ⋆ bytesMem s.wit_ptr invBs ⋆ bytesMem workPtr pre ⋆
        bytesMem (ix.gate0 - 20#64) (encodeCecProbOf p) ⋆
        bytesMem (ix.gate0 - 20#64 + pl) post ⋆ R) mF := by
  obtain ⟨p, hp⟩ : ∃ p, indInvProb g ci = some p := by
    unfold indInvProb; simp only [hCM.2.2.2.2.2.2, ↓reduceIte]; exact ⟨_, rfl⟩
  have hSFit : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64 := by
    rw [hWp, hWc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : iiPad64 workPtr < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨pre1, post, hpp1, hplL, hSum1, hm1⟩ :=
    ii_final_collapse hwf hp hWM hCM hPtrs hTail hSFit hVal hSt hpl hmF
  have hTakeLen : (workBs.take (iiPad64 workPtr)).length = iiPad64 workPtr := by
    simp only [List.length_take, hWorkLen]; omega
  let preAll := workBs.take (iiPad64 workPtr) ++ pre1
  have hPreLen : preAll.length = iiPad64 workPtr + pre1.length := by
    simp only [preAll, List.length_append, hTakeLen]
  have hPreJoin : (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆ bytesMem s.work_ptr pre1) =
      bytesMem workPtr preAll := by
    rw [bytesMem_append, hTakeLen, hWp]
  have hppAll : ix.gate0 - 20#64 = workPtr + BitVec.ofNat 64 preAll.length := by
    rw [hpp1, hWp, ptr_add_ofNat_assoc, hPreLen]
  have hm2 : (bytesMem s.aig_ptr aigBs ⋆ bytesMem s.wit_ptr invBs ⋆
      (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆ bytesMem s.work_ptr pre1) ⋆
      bytesMem (ix.gate0 - 20#64) (encodeCecProbOf p) ⋆
      bytesMem (ix.gate0 - 20#64 + pl) post ⋆ R) mF := by
    framecalc using hm1
  rw [hPreJoin] at hm2
  exact ⟨g, ci, p, preAll, post, hParseG, hParseCi, hp, hplL, hppAll, by omega, hFitAll, hm2⟩

private theorem ii_gates_outs_rejoin {s3 : WcCtxState} {ix : IndInvCtxState} {g : Aiger19}
    {ci : IndInv} {curRes : List (UInt32 × UInt32) × UInt32 × Nat} {RF : Mem 64 → Prop}
    {m8 : Mem 64}
    (hwfG : g.Wf) (hGA3 : g.base.A = s3.A.toNat) (hGCons3 : g.cons.size = s3.C.toNat)
    (hIxProp : ix.prop.toNat = ci.prop)
    (hCurEq : curRes = IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses)
    (hGA1 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat)) =
      iiGateAddr ix (IndInv.nPi g + 1 + g.base.A))
    (hGA2 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
      2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses))) =
      iiGateAddr ix curRes.2.2)
    (hGA3' : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
      2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses) + 2 * (s3.C.toNat + 1))) =
      iiGateAddr ix (curRes.2.2 + g.cons.size + 1))
    (hm8 : (array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
      array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) (iiPairsFlat curRes.1) ⋆
      array (t := i32) (iiGateAddr ix curRes.2.2)
        (iiPairsFlat (IndInv.consGates curRes.2.2 curRes.2.1 g.cons ++
          [IndInv.badGate curRes.2.2 curRes.2.1 g.cons (g.badLits.getD ix.prop.toNat 0)])) ⋆
      array (t := i32) (iiGateAddr ix (curRes.2.2 + g.cons.size + 1))
        (iiPairsFlat (IndInv.nxtInvAux g.base.latchNext (curRes.2.2 + g.cons.size + 1)
          (IndInv.consChainEnd curRes.2.2 curRes.2.1 g.cons.size) ci.clauses).1) ⋆
      array (t := i32) ix.out0
        (iiPairsFlat [(UInt32.ofNat (2 * (curRes.2.2 + g.cons.size)), 0)]) ⋆
      array (t := i32) (ix.out0 + 8#64)
        (iiPairsFlat (IndInv.nxtInvAux g.base.latchNext (curRes.2.2 + g.cons.size + 1)
          (IndInv.consChainEnd curRes.2.2 curRes.2.1 g.cons.size) ci.clauses).2) ⋆ RF) m8) :
    (array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
      array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆ RF) m8 := by
  subst hCurEq
  have hCurM := IndInv.curInvAux_meta g.base.I ci.clauses (IndInv.nPi g + 1 + g.base.A) 1
  have hGatesJoin :
      (array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
       array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A))
         (iiPairsFlat (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).1) ⋆
       array (t := i32)
         (iiGateAddr ix
           (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2)
         (iiPairsFlat (IndInv.consGates
           (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2
           (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.1 g.cons ++
           [IndInv.badGate
             (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2
             (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.1 g.cons
             (g.badLits.getD ci.prop 0)])) ⋆
       array (t := i32)
         (iiGateAddr ix
           ((IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2 +
             g.cons.size + 1))
         (iiPairsFlat (IndInv.nxtInvAux g.base.latchNext
           ((IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2 +
             g.cons.size + 1)
           (IndInv.consChainEnd
             (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2
             (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.1
             g.cons.size) ci.clauses).1)) =
      array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) := by
    rw [← hGA1, ← hGA2, ← hGA3',
      show 2 * s3.A.toNat = (iiPairsFlat g.base.ands.toList).length by
        rw [iiPairsFlat_length, Array.length_toList, hwfG.base_wf.ands_sz, hGA3],
      show 2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses) =
        (iiPairsFlat (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1
          ci.clauses).1).length
        by rw [iiPairsFlat_length, hCurM.1],
      show 2 * (s3.C.toNat + 1) = (iiPairsFlat (IndInv.consGates
          (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2
          (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.1 g.cons ++
          [IndInv.badGate
            (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2
            (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.1 g.cons
            (g.badLits.getD ci.prop 0)])).length by
        rw [iiPairsFlat_length, List.length_append, IndInv.consGates, List.length_map,
          List.length_range, List.length_singleton, hGCons3],
      array_i32_join4]
    congr 1
    simp only [IndInv.gates, IndInv.miterParts, iiPairsFlat_append, List.append_assoc]
  have hOutsJoin :
      (array (t := i32) ix.out0
        (iiPairsFlat [(UInt32.ofNat (2 *
          ((IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2 +
            g.cons.size)), 0)]) ⋆
       array (t := i32) (ix.out0 + 8#64)
        (iiPairsFlat (IndInv.nxtInvAux g.base.latchNext
          ((IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2 +
            g.cons.size + 1)
          (IndInv.consChainEnd
            (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2
            (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.1
            g.cons.size) ci.clauses).2)) =
      array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) := by
    let cr := IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses
    have h := array_i32_split ix.out0
      (iiPairsFlat [(UInt32.ofNat (2 * (cr.2.2 + g.cons.size)), 0)] ++
        iiPairsFlat (IndInv.nxtInvAux g.base.latchNext (cr.2.2 + g.cons.size + 1)
          (IndInv.consChainEnd cr.2.2 cr.2.1 g.cons.size) ci.clauses).2)
      (k := 2) (by simp [iiPairsFlat])
    simp only [show (iiPairsFlat [(UInt32.ofNat (2 * (cr.2.2 + g.cons.size)), 0)]).length = 2
      from rfl, List.take_left', List.drop_left'] at h
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (4 * 2) from rfl, ← h, ← iiPairsFlat_append]
    rfl
  rw [hIxProp] at hm8
  rw [← hGatesJoin, ← hOutsJoin]
  framecalc using hm8

private theorem ii_layout_facts {s1 s2 : WcCtxState} {hdr : AigerHdr19}
    {ctxAddr cap aigPtr aigLen invPtr invLen : BitVec 64}
    (hs1W : s1.work_ptr = ctxAddr) (hs1C : s1.work_cap = cap)
    (hs1Ap : s1.aig_ptr = aigPtr) (hs1Al : s1.aig_len = aigLen)
    (hs1Wp : s1.wit_ptr = invPtr) (hs1Wl : s1.wit_len = invLen)
    (hMatch : WcHdrMatch s1 hdr) (hPres : WcLayoutPreserves s2 s1) :
    (s2.work_ptr = ctxAddr ∧ s2.work_cap = cap ∧ s2.aig_ptr = aigPtr ∧
      s2.aig_len = aigLen ∧ s2.wit_ptr = invPtr ∧ s2.wit_len = invLen ∧
      s2.M = s1.M ∧ s2.I = s1.I ∧ s2.L = s1.L ∧ s2.O = s1.O ∧ s2.A = s1.A ∧
      s2.B = s1.B ∧ s2.C = s1.C ∧ s2.J = s1.J ∧ s2.F = s1.F ∧ s2.n_bad = s1.n_bad ∧
      s2.aig_pos = s1.aig_pos) ∧ WcHdrMatch s2 hdr := by
  rcases hPres with ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18⟩
  rcases hMatch with ⟨mM, mI, mL, mO, mA, mB, mC, mJ, mF, mNb, mBd, mSum⟩
  exact ⟨⟨by rw [h7, hs1W], by rw [h8, hs1C], by rw [h1, hs1Ap], by rw [h2, hs1Al],
      by rw [h4, hs1Wp], by rw [h5, hs1Wl], h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h3⟩,
    ⟨by rw [h9]; exact mM, by rw [h10]; exact mI, by rw [h11]; exact mL, by rw [h12]; exact mO,
      by rw [h13]; exact mA, by rw [h14]; exact mB, by rw [h15]; exact mC, by rw [h16]; exact mJ,
      by rw [h17]; exact mF, by rw [h18]; exact mNb, mBd, mSum⟩⟩

private theorem ii_setup_ctx_match {s3 : WcCtxState} {ix : IndInvCtxState}
    {g : Aiger19} {ci : IndInv}
    (hGI3 : g.base.I = s3.I.toNat) (hGL3 : g.base.L = s3.L.toNat)
    (hGA3 : g.base.A = s3.A.toNat) (hGBad3 : g.badLits.size = s3.n_bad.toNat)
    (hGCons3 : g.cons.size = s3.C.toNat)
    (hCiProp : ci.prop < s3.n_bad.toNat)
    (hCiSat : ci.clauses.all (clauseSatInit g.base.latchReset) = true)
    (hIxProp : ix.prop.toNat = ci.prop) (hIxNcl : ix.n_clauses.toNat = ci.clauses.length)
    (hIxNlit : ix.n_lits.toNat = ci.totalLits)
    (hIxNpi : ix.n_pi.toNat = s3.I.toNat + s3.L.toNat)
    (hIxNg : ix.n_gates.toNat = s3.A.toNat + s3.C.toNat + 1 + ci.clauses.length + 2 * ci.totalLits)
    (hIxNo : ix.n_out.toNat = 1 + ci.clauses.length)
    (hNoMax : ix.n_out.toNat ≤ cecMaxOut)
    (hNodesMax : ix.n_pi.toNat + 1 + ix.n_gates.toNat < cecMaxNodes) :
    IndInvCtxMatch ix g ci := by
  have hOkCi : IndInv.ok g ci = true := by
    rw [IndInv.ok_iff]
    refine ⟨by rw [hGBad3]; exact hCiProp,
      by unfold IndInv.nOut; rw [← hIxNo]; exact hNoMax,
      by unfold IndInv.nPi IndInv.nGates
         rw [hGI3, hGL3, hGA3, hGCons3, ← hIxNpi, ← hIxNg]; exact hNodesMax,
      hCiSat⟩
  exact ⟨hIxProp, hIxNcl, hIxNlit,
    by unfold IndInv.nPi; rw [hGI3, hGL3]; exact hIxNpi,
    by unfold IndInv.nGates; rw [hGA3, hGCons3]; exact hIxNg,
    hIxNo, hOkCi⟩

private theorem ii_build_emit_3calls (Γ : Env)
    (hCurInv : Γ.Has "ii_emit_cur_inv" iiEmitCurInvSpec)
    (hConsBad : Γ.Has "ii_emit_cons_bad" iiEmitConsBadSpec)
    (hNxtInv : Γ.Has "ii_emit_nxt_inv" iiEmitNxtInvSpec)
    {s3 : WcCtxState} {ix : IndInvCtxState} {g : Aiger19} {ci : IndInv}
    {ctxAddr : BitVec 64} {nd0 : BitVec 32} {invBs : List UInt8}
    {g2 g3 g4 o0 o1 : List (BitVec 32)} {RRest : Mem 64 → Prop} {m5 : Mem 64}
    {Q : Post [.bool, i64, i64]} {X : XPost} {k : Expr Val Cont [.bool, i64, i64]}
    (hwfG : g.Wf) (hWM : IiModelMatch s3 g) (hCM : IndInvCtxMatch ix g ci)
    (hInvLen : invBs.length = s3.wit_len.toNat)
    (hInvFit : s3.wit_ptr.toNat + invBs.length < 2 ^ 64)
    (hClAux : parseInvClausesAux invBs s3.L.toNat ix.n_clauses.toNat 16 [] =
      some (ci.clauses, invBs.length))
    (hNd0 : nd0.toNat = IndInv.nPi g + 1 + g.base.A)
    (hCiProp : ci.prop < s3.n_bad.toNat)
    (hNoMax : ix.n_out.toNat ≤ cecMaxOut)
    (hNodesMax : ix.n_pi.toNat + 1 + ix.n_gates.toNat < cecMaxNodes)
    (hg2L : g2.length = 2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses))
    (hg3L : g3.length = 2 * (s3.C.toNat + 1))
    (hg4L : g4.length = 2 * IndInv.totalLitsList ci.clauses)
    (ho0L : o0.length = 2) (ho1L : o1.length = 2 * ci.clauses.length)
    (hGA1 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat)) =
      iiGateAddr ix (IndInv.nPi g + 1 + g.base.A))
    (hGA2 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
      2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses))) =
      iiGateAddr ix (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2)
    (hGA3' : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
      2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses) + 2 * (s3.C.toNat + 1))) =
      iiGateAddr ix
        ((IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2 +
          g.cons.size + 1))
    (hm5 : (wcCtxMem ctxAddr s3 ⋆ indInvCtxMem (iiTail s3) ix ⋆
      array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆
      array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
      (bytesMem s3.wit_ptr invBs ⋆ bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
       array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
       array (t := i32) s3.bad (wcU32List g.badLits) ⋆
       array (t := i32) s3.cons (wcU32List g.cons) ⋆
       array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) g2 ⋆
       array (t := i32)
         (iiGateAddr ix (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2)
         g3 ⋆
       array (t := i32)
         (iiGateAddr ix
           ((IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2 +
             g.cons.size + 1)) g4 ⋆
       array (t := i32) ix.out0 o0 ⋆ array (t := i32) (ix.out0 + 8#64) o1 ⋆ RRest)) m5)
    (hk : ∀ m8,
      (array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
       array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆
       (wcCtxMem ctxAddr s3 ⋆ indInvCtxMem (iiTail s3) ix ⋆
        bytesMem s3.wit_ptr invBs ⋆ iiModelMem s3 g ⋆ RRest)) m8 →
      wp Γ Q X k m8) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) (bs := [i32, i32]) "ii_emit_cur_inv"
          (Arg.var ctxAddr, Arg.var (iiTail s3), Arg.var nd0, ()) fun p =>
        Expr.call (as := [i64, i64, i32, i32]) (bs := [i32, i32]) "ii_emit_cons_bad"
          (Arg.var ctxAddr, Arg.var (iiTail s3), Arg.var p.1, Arg.var p.2.1, ()) fun p =>
        Expr.call (as := [i64, i64, i32, i32]) (bs := []) "ii_emit_nxt_inv"
          (Arg.var ctxAddr, Arg.var (iiTail s3), Arg.var p.1, Arg.var p.2.1, ()) fun _ => k)
      m5 := by
  obtain ⟨hGI3, hGL3, hGA3, _, hGBad3, hGCons3, _⟩ := hWM
  obtain ⟨hIxProp, hIxNcl, hIxNlit, hIxNpi, hIxNg, hIxNo, _⟩ := hCM
  let curRes := IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses
  have hCurM := IndInv.curInvAux_meta g.base.I ci.clauses (IndInv.nPi g + 1 + g.base.A) 1
  have hMaxN : cecMaxNodes = 0x04000000 := rfl
  let RFixed : Mem 64 → Prop :=
    bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
    array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆ RRest
  apply wp_call_of_spec; apply hCurInv
  dsimp only [vals, Arg.val]
  refine ⟨s3, ix, invBs, ci.clauses, g2,
    array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
    array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
    array (t := i32) s3.bad (wcU32List g.badLits) ⋆
    array (t := i32) s3.cons (wcU32List g.cons) ⋆
    array (t := i32) (iiGateAddr ix curRes.2.2) g3 ⋆
    array (t := i32) (iiGateAddr ix (curRes.2.2 + g.cons.size + 1)) g4 ⋆
    array (t := i32) ix.out0 o0 ⋆ array (t := i32) (ix.out0 + 8#64) o1 ⋆ RFixed,
    hInvLen, hInvFit, hClAux, by rw [hNd0, hIxNpi]; omega,
    by unfold IndInv.nPi at hIxNpi; omega,
    by rw [hNd0]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega,
    hg2L, by rw [hNd0]; dsimp only [RFixed]; framecalc using hm5, ?_⟩
  intro m6 hm6
  rw [hNd0, ← hGI3] at hm6 ⊢
  have hCurNd32 : (BitVec.ofNat 32 curRes.2.2).toNat = curRes.2.2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      rw [hCurM.2]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega)]
  apply wp_call_of_spec; apply hConsBad
  dsimp only [vals, Arg.val]
  refine ⟨s3, ix, g.cons, g.badLits, g3, o0,
    bytesMem s3.wit_ptr invBs ⋆
    array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
    array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) (iiPairsFlat curRes.1) ⋆
    array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
    array (t := i32) (iiGateAddr ix (curRes.2.2 + g.cons.size + 1)) g4 ⋆
    array (t := i32) (ix.out0 + 8#64) o1 ⋆ RFixed,
    hGCons3, by rw [hGBad3, hIxProp]; exact hCiProp,
    by rw [hCurNd32, hCurM.2, hIxNpi]; omega,
    by rw [hCurNd32, hCurM.2]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega,
    hg3L, ho0L, by rw [hCurNd32]; framecalc using hm6, ?_⟩
  intro m7 hm7
  rw [hCurNd32, ← hGCons3] at hm7 ⊢
  have hConsNd32 : (BitVec.ofNat 32 (curRes.2.2 + g.cons.size + 1)).toNat =
      curRes.2.2 + g.cons.size + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      rw [hCurM.2]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega)]
  apply wp_call_of_spec; apply hNxtInv
  dsimp only [vals, Arg.val]
  refine ⟨s3, ix, invBs, g.base.latchNext, ci.clauses, g4, o1,
    array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
    array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) (iiPairsFlat curRes.1) ⋆
    array (t := i32) (iiGateAddr ix curRes.2.2)
      (iiPairsFlat (IndInv.consGates curRes.2.2 curRes.2.1 g.cons ++
        [IndInv.badGate curRes.2.2 curRes.2.1 g.cons (g.badLits.getD ix.prop.toNat 0)])) ⋆
    array (t := i32) ix.out0 (iiPairsFlat [(UInt32.ofNat (2 * (curRes.2.2 + g.cons.size)), 0)]) ⋆
    array (t := i32) s3.bad (wcU32List g.badLits) ⋆
    array (t := i32) s3.cons (wcU32List g.cons) ⋆ RFixed,
    hInvLen, hInvFit, by rw [hwfG.base_wf.latchNext_sz, hGL3], hClAux,
    by rw [hConsNd32, hCurM.2, hIxNpi]; omega,
    by rw [hConsNd32, hCurM.2]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega,
    by unfold IndInv.nOut at hIxNo; unfold cecMaxOut at hNoMax; omega, hg4L, ho1L,
    by rw [hConsNd32]; framecalc using hm7, ?_⟩
  intro m8 hm8
  have hE1 : ({ toBitVec := (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1
      ci.clauses).2.1.toBitVec } : UInt32) = curRes.2.1 := rfl
  have hE2 : ({ toBitVec := (IndInv.consChainEnd curRes.2.2 curRes.2.1
      g.cons.size).toBitVec } : UInt32) =
      IndInv.consChainEnd curRes.2.2 curRes.2.1 g.cons.size := rfl
  rw [hConsNd32, hE1, hE2] at hm8
  exact hk m8 (ii_gates_outs_rejoin hwfG hGA3 hGCons3 hIxProp (curRes := curRes) rfl
    hGA1 hGA2 hGA3'
    (RF := wcCtxMem ctxAddr s3 ⋆ indInvCtxMem (iiTail s3) ix ⋆
      bytesMem s3.wit_ptr invBs ⋆ iiModelMem s3 g ⋆ RRest)
    (m8 := m8) (by unfold iiModelMem; dsimp only [RFixed] at hm8; framecalc using hm8))

/-! ## 4. `ii_build_wp` -/

/-- FrameCalc V2 WP soundness for `ii_build`. -/
public theorem ii_build_wp (Γ : Env)
    (hInit : Γ.Has "ii_init" iiInitSpec)
    (hHdr : Γ.Has "wc_parse_hdr" wcParseHdrSpec)
    (hLayout : Γ.Has "wc_layout" wcLayoutSpec)
    (hLoad : Γ.Has "wc_load_aiger" wcLoadAigerSpec)
    (hSetup : Γ.Has "ii_setup" iiSetupSpec)
    (hCopy : Γ.Has "ii_copy_ands" iiCopyAndsSpec)
    (hCurInv : Γ.Has "ii_emit_cur_inv" iiEmitCurInvSpec)
    (hConsBad : Γ.Has "ii_emit_cons_bad" iiEmitConsBadSpec)
    (hNxtInv : Γ.Has "ii_emit_nxt_inv" iiEmitNxtInvSpec) :
    ∀ xs m Q X, iiBuildSpec xs m Q X → Func.wp Γ ii_build_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨aigBs, invBs, workBs, R, hAigLen, hInvLen, hWorkLen, hm, hQ⟩
  let QRej : Mem 64 → Prop := fun m' =>
    ∃ workBs' : List UInt8, workBs'.length = workCap.toNat ∧
      (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs' ⋆ R) m'
  have hFinishRej : ∀ m', QRej m' → Q (false, 0#64, 0#64, ()) m' := fun m' hRej =>
    hQ false 0#64 0#64 m' (fun _ => hRej) (fun h => by cases h)
  have hJoinPad : ∀ {pad : Nat} {w : BitVec 64} {tail : List UInt8} {m' : Mem 64},
      pad ≤ workCap.toNat → w = workPtr + BitVec.ofNat 64 pad →
      tail.length = workCap.toNat - pad →
      (bytesMem workPtr (workBs.take pad) ⋆ bytesMem w tail ⋆
        bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ R) m' →
      QRej m' := by
    intro pad w tail m' hPadLe hW hTailLen hm'
    have hTakeL : (workBs.take pad).length = pad := by simp [List.length_take, hWorkLen]; omega
    have hW' : w = workPtr + BitVec.ofNat 64 (workBs.take pad).length := by rw [hTakeL]; exact hW
    refine ⟨workBs.take pad ++ tail, by simp [hTakeL, hTailLen]; omega, ?_⟩
    have hm1 : ((bytesMem workPtr (workBs.take pad) ⋆ bytesMem w tail) ⋆
        (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ R)) m' := by framecalc using hm'
    rw [hW', ← bytesMem_append] at hm1
    framecalc using hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hInit
      dsimp only [vals, Arg.val]
      refine ⟨workBs, bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ R,
        hWorkLen, by framecalc using hm, ?_⟩
      intro ctxAddr m0 hInit0 hInitNz
      sym =>
        fsteps_nogrp
        · ftactic =>
            obtain ⟨workBs', hLen, hm0'⟩ := hInit0 ‹ctxAddr = 0#64›
            exact hFinishRej m0 ⟨workBs', hLen, by framecalc using hm0'⟩
        · ftactic =>
            obtain ⟨hPadCap, hCtxEq, _, hAigFit, hInvFit, hWorkFit,
              s0, hs0Ap, hs0Al, _, hs0Wp, hs0Wl, _, hs0Work, hs0Cap, hm0⟩ :=
              hInitNz ‹ctxAddr ≠ 0#64›
            let pad := iiPad64 workPtr
            have hPadLe : pad ≤ workCap.toNat := by omega
            have hWcapN : s0.work_cap.toNat = workCap.toNat - pad := by
              rw [hs0Cap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := workCap.isLt; omega)]
            have hSFit0 : s0.work_ptr.toNat + s0.work_cap.toNat < 2 ^ 64 := by
              rw [hs0Work, hCtxEq, hWcapN, BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : pad < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
              omega
            let RPre : Mem 64 → Prop :=
              bytesMem workPtr (workBs.take pad) ⋆ bytesMem invPtr invBs ⋆ R
            have hm0' : (wcCtxMem ctxAddr s0 ⋆ bytesMem s0.aig_ptr aigBs ⋆
                (region (s0.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                  (s0.work_cap.toNat - wcCtxBytesNat) ⋆ RPre)) m0 := by
              rw [hs0Ap, hs0Work, hWcapN]; dsimp only [RPre]; framecalc using hm0
            clear hm0
            apply wp_call_of_spec; apply hHdr
            dsimp only [vals, Arg.val]
            refine ⟨s0, aigBs, region (s0.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
              (s0.work_cap.toNat - wcCtxBytesNat) ⋆ RPre,
              by rw [hs0Al, hAigLen], by rw [hs0Ap, hs0Al]; exact hAigFit, hm0', ?_⟩
            intro okH s1 m1 hHT hHF hm1
            cases okH
            · sym =>
                fsteps_nogrp
                ftactic =>
                  have hs1F := hHF rfl; subst hs1F
                  obtain ⟨tail', hTailL, hmW'⟩ := wcCtx_region_to_bytesMem
                    (by rw [hWcapN]; omega)
                    (by rw [hs0Ap, hs0Work] at hm1; framecalc using hm1 :
                      (wcCtxMem s1.work_ptr s1 ⋆
                        region (s1.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                          (s1.work_cap.toNat - wcCtxBytesNat) ⋆
                        (bytesMem aigPtr aigBs ⋆ RPre)) m1)
                  rw [hWcapN] at hTailL; rw [hs0Work] at hmW'; dsimp only [RPre] at hmW'
                  exact hFinishRej m1 (hJoinPad hPadLe hCtxEq hTailL (by framecalc using hmW'))
            · obtain ⟨hdr, p1, hHdrP, hs1Eq, hMatch, hs1Pos⟩ := hHT rfl
              have hs1W : s1.work_ptr = ctxAddr ∧ s1.work_cap = s0.work_cap := by
                rw [hs1Eq, hs0Work]; exact ⟨rfl, rfl⟩
              have hS1MBd : s1.M.toNat ≤ wcAigerMaxMNat :=
                hMatch.1 ▸ hMatch.2.2.2.2.2.2.2.2.2.2.1
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hLayout
                  dsimp only [vals, Arg.val]
                  refine ⟨s1, bytesMem aigPtr aigBs ⋆ RPre, hs1W.1.symm,
                    by rw [hs1W.2, hWcapN]; omega,
                    by rw [hs1W.1, hs1W.2, ← hs0Work]; exact hSFit0, hS1MBd,
                    by rw [hs0Work, hs0Ap] at hm1; rw [hs1W.1, hs1W.2]; framecalc using hm1, ?_⟩
                  intro okL m2 hLT hLF
                  cases okL
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hmF := hLF rfl
                        obtain ⟨tail', hTailL, hmW'⟩ := wcCtx_region_to_bytesMem
                          (by rw [hs1W.2, hWcapN]; omega) hmF
                        rw [hs1W.2, hWcapN] at hTailL; rw [hs1W.1] at hmW'
                        dsimp only [RPre] at hmW'
                        exact hFinishRej m2
                          (hJoinPad hPadLe hCtxEq hTailL (by framecalc using hmW'))
                  · obtain ⟨s2, ln0, lr0, bd0, cn0, an0, vl0, st0, hPres, hPtrs2,
                      hLn0, hLr0, hBd0, hCn0, hAn0, hVl0, hSt0, hm2⟩ := hLT rfl
                    obtain ⟨hs2F, hMatch2⟩ := ii_layout_facts hs1W.1 hs1W.2
                      (by rw [hs1Eq, hs0Ap]) (by rw [hs1Eq, hs0Al])
                      (by rw [hs1Eq, hs0Wp]) (by rw [hs1Eq, hs0Wl]) hMatch hPres
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hLoad
                        dsimp only [vals, Arg.val]
                        refine ⟨s2, hdr, aigBs, ln0, lr0, bd0, cn0, an0, vl0, st0, RPre,
                          hs2F.1.symm, by rw [hs2F.2.2.2.1, hAigLen],
                          by rw [hs2F.2.2.1, hs2F.2.2.2.1]; exact hAigFit,
                          by rw [hs2F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hs1Pos]; exact hHdrP,
                          hMatch2,
                          by rw [hs2F.2.2.2.2.2.2.2.2.1]; exact hLn0,
                          by rw [hs2F.2.2.2.2.2.2.2.2.1]; exact hLr0,
                          by rw [hs2F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hBd0,
                          by rw [hs2F.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hCn0,
                          by rw [hs2F.2.2.2.2.2.2.2.2.2.2.1]; exact hAn0,
                          by rw [hs2F.2.2.2.2.2.2.1]; exact hVl0,
                          by rw [hs2F.2.2.2.2.2.2.2.2.1]; exact hSt0,
                          by rw [hs2F.2.2.1]; framecalc using hm2, ?_⟩
                        intro okA s3 ln1 lr1 bd1 cn1 an1 m3 hLn1 hLr1 hBd1 hCn1 hAn1
                          ⟨pA, hs3Eq⟩ hAT hm3
                        cases okA
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              rw [hs2F.2.2.1] at hm3
                              obtain ⟨tail', hTailL, hmW'⟩ := wcArenaMem_to_bytesMem
                                (by rw [hs3Eq]; exact hPtrs2) (by rw [hs3Eq]; exact hLn1)
                                (by rw [hs3Eq]; exact hLr1) (by rw [hs3Eq]; exact hBd1)
                                (by rw [hs3Eq]; exact hCn1) (by rw [hs3Eq]; exact hAn1)
                                (by rw [hs3Eq, hs2F.2.2.2.2.2.2.1]; exact hVl0)
                                (by rw [hs3Eq, hs2F.2.2.2.2.2.2.2.2.1]; exact hSt0)
                                (by framecalc using hm3 :
                                  (wcArenaMem s3 ln1 lr1 bd1 cn1 an1 vl0 st0 ⋆
                                    (bytesMem aigPtr aigBs ⋆ RPre)) m3)
                              rw [hs3Eq, hs2F.2.1, hWcapN] at hTailL
                              rw [hs3Eq, hs2F.1] at hmW'; dsimp only [RPre] at hmW'
                              exact hFinishRej m3
                                (hJoinPad hPadLe hCtxEq hTailL (by framecalc using hmW'))
                        · obtain ⟨g, hParseG, hGI, hGL, _, hGA, hGM, hGBad, hGCons,
                            hLn1Eq, hLr1Eq, hBd1Eq, hCn1Eq, hAn1Eq⟩ := hAT rfl
                          have hwfG : g.Wf := parseAiger19_wf hParseG
                          have hs3F : s3.work_ptr = ctxAddr ∧ s3.work_cap = s0.work_cap ∧
                              s3.aig_ptr = aigPtr ∧ s3.wit_ptr = invPtr ∧
                              s3.wit_len = invLen := by
                            rw [hs3Eq]
                            exact ⟨hs2F.1, hs2F.2.1, hs2F.2.2.1, hs2F.2.2.2.2.1, hs2F.2.2.2.2.2.1⟩
                          have hPtrs3 : WcArenaPtrs s3 := by rw [hs3Eq]; exact hPtrs2
                          have hMatch3 : WcHdrMatch s3 hdr := by rw [hs3Eq]; exact hMatch2
                          have hGI3 : g.base.I = s3.I.toNat := by rw [hs3Eq]; exact hGI
                          have hGL3 : g.base.L = s3.L.toNat := by rw [hs3Eq]; exact hGL
                          have hGA3 : g.base.A = s3.A.toNat := by rw [hs3Eq]; exact hGA
                          have hGM3 : g.base.M = s3.M.toNat := by rw [hs3Eq]; exact hGM
                          have hGBad3 : g.badLits.size = s3.n_bad.toNat := by
                            rw [hs3Eq]; exact hGBad
                          have hGCons3 : g.cons.size = s3.C.toNat := by rw [hs3Eq]; exact hGCons
                          have hVl3 : vl0.length = s3.M.toNat + 1 := by
                            rw [hs3Eq, hs2F.2.2.2.2.2.2.1]; exact hVl0
                          have hSt3 : st0.length = s3.L.toNat := by
                            rw [hs3Eq, hs2F.2.2.2.2.2.2.2.2.1]; exact hSt0
                          have hMBd3 : s3.M.toNat ≤ wcAigerMaxMNat :=
                            hMatch3.1 ▸ hMatch3.2.2.2.2.2.2.2.2.2.2.1
                          have hMSum3 : s3.M.toNat = s3.I.toNat + s3.L.toNat + s3.A.toNat := by
                            rw [hMatch3.1, hMatch3.2.1, hMatch3.2.2.1, hMatch3.2.2.2.2.1]
                            exact hMatch3.2.2.2.2.2.2.2.2.2.2.2
                          have hWFit3 : s3.work_ptr.toNat + s3.work_cap.toNat < 2 ^ 64 := by
                            rw [hs3F.1, hs3F.2.1, ← hs0Work]; exact hSFit0
                          rw [hs2F.2.2.1] at hm3
                          have hm3u := ii_arena_unpack
                            (by framecalc using hm3 :
                              (wcArenaMem s3 ln1 lr1 bd1 cn1 an1 vl0 st0 ⋆
                                (bytesMem aigPtr aigBs ⋆ RPre)) m3)
                          rw [hLn1Eq, hLr1Eq, hBd1Eq, hCn1Eq, hAn1Eq, hs3F.1] at hm3u
                          let RArena : Mem 64 → Prop :=
                            array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
                            array (t := i32) s3.bad (wcU32List g.badLits) ⋆
                            array (t := i32) s3.cons (wcU32List g.cons) ⋆
                            array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆
                            bytesMem s3.val vl0 ⋆ bytesMem s3.state st0 ⋆ iiPads s3 ⋆
                            bytesMem workPtr (workBs.take pad) ⋆ bytesMem aigPtr aigBs ⋆ R
                          have hm3b : (wcCtxMem ctxAddr s3 ⋆ bytesMem s3.wit_ptr invBs ⋆
                              bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                              region (iiTail s3) (s3.work_cap.toNat - wcNeedBytes s3) ⋆
                              RArena) m3 := by
                            rw [hs3F.2.2.2.1]; dsimp only [RArena, RPre] at hm3u ⊢
                            framecalc using hm3u
                          clear hm3u hm3
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hSetup
                              dsimp only [vals, Arg.val]
                              refine ⟨s3, invBs, g.base.latchReset, RArena, hs3F.1.symm,
                                hPtrs3, hWFit3, hMBd3, hMSum3,
                                by rw [hs3F.2.2.2.2]; exact hInvLen,
                                by rw [hs3F.2.2.2.1, hInvLen]; exact hInvFit,
                                by rw [hwfG.base_wf.latchReset_sz, hGL3], hm3b, ?_⟩
                              intro ixAddr m4 hSF hST
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hm4 := hSF ‹ixAddr = 0#64›
                                    dsimp only [RArena] at hm4
                                    rw [← hs3F.1, hs3F.2.2.2.1] at hm4
                                    obtain ⟨tail', hTailL, hmW'⟩ := ii_arena_collapse hPtrs3
                                      (by rw [wcU32List_length, hwfG.base_wf.latchNext_sz, hGL3])
                                      (by rw [wcRstBytes_length, hwfG.base_wf.latchReset_sz, hGL3])
                                      (by rw [wcU32List_length, hGBad3])
                                      (by rw [wcU32List_length, hGCons3])
                                      (by rw [wcAndsFlat_length, hwfG.base_wf.ands_sz, hGA3])
                                      hVl3 hSt3 (R := bytesMem workPtr (workBs.take pad) ⋆
                                        bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ R)
                                      (m := m4) (by framecalc using hm4)
                                    rw [hs3F.2.1, hWcapN] at hTailL; rw [hs3F.1] at hmW'
                                    exact hFinishRej m4
                                      (hJoinPad hPadLe hCtxEq hTailL (by framecalc using hmW'))
                                · ftactic =>
                                    obtain ⟨hIxEq, ci, ix, gJ, oJ, hParseCi, hCiProp, hCiSat,
                                      hIxProp, hIxNcl, hIxNlit, hIxNpi, hIxNg, hIxNo,
                                      hNoMax, hNodesMax, hTail, hGJL, hOJL, hm4⟩ :=
                                      hST ‹ixAddr ≠ 0#64›
                                    subst hIxEq
                                    have hParseCiG : parseIndInv invBs g.base.L = some ci := by
                                      rw [hGL3]; exact hParseCi
                                    have hWM : IiModelMatch s3 g :=
                                      ⟨hGI3, hGL3, hGA3, hGM3, hGBad3, hGCons3, hMBd3⟩
                                    have hCM : IndInvCtxMatch ix g ci := ii_setup_ctx_match
                                      hGI3 hGL3 hGA3 hGBad3 hGCons3 hCiProp hCiSat hIxProp hIxNcl
                                      hIxNlit hIxNpi hIxNg hIxNo hNoMax hNodesMax
                                    have hClAux : parseInvClausesAux invBs s3.L.toNat
                                        ix.n_clauses.toNat 16 [] =
                                        some (ci.clauses, invBs.length) := by
                                      rw [hIxNcl]; exact parseIndInv_clauses_aux hParseCi
                                    have hN1 : 2 * s3.A.toNat + 2 * (ci.clauses.length +
                                        IndInv.totalLitsList ci.clauses) + 2 * (s3.C.toNat + 1) ≤
                                        gJ.length := by
                                      rw [hGJL, hIxNg]; unfold IndInv.totalLits; omega
                                    obtain ⟨g1, g2, g3, g4, hg1L, hg2L, hg3L, hg4L, hSplitG⟩ :=
                                      array_i32_split4 (a := ix.gate0) hN1
                                    have hO2 : 2 ≤ oJ.length := by rw [hOJL, hIxNo]; omega
                                    rw [hSplitG, array_i32_split ix.out0 oJ hO2] at hm4
                                    have hMaxN : cecMaxNodes = 0x04000000 := rfl
                                    have hNd0Val : (ix.n_pi + 1 + s3.A).toNat =
                                        IndInv.nPi g + 1 + g.base.A := by
                                      rw [BitVec.toNat_add, BitVec.toNat_add,
                                        show (1 : BitVec 32).toNat = 1 from rfl, hIxNpi,
                                        ← hGI3, ← hGL3, ← hGA3]
                                      unfold IndInv.nPi at *; omega
                                    have hGA1 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat)) =
                                        iiGateAddr ix (IndInv.nPi g + 1 + g.base.A) := by
                                      unfold iiGateAddr; rw [hCM.2.2.2.1, hGA3]; congr 2; omega
                                    let curRes := IndInv.curInvAux g.base.I
                                      (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses
                                    have hCurM := IndInv.curInvAux_meta g.base.I ci.clauses
                                      (IndInv.nPi g + 1 + g.base.A) 1
                                    have hGA2 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
                                        2 * (ci.clauses.length +
                                          IndInv.totalLitsList ci.clauses))) =
                                        iiGateAddr ix curRes.2.2 := by
                                      unfold iiGateAddr; rw [hCurM.2, hCM.2.2.2.1, hGA3]
                                      congr 2; omega
                                    have hGA3' : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
                                        2 * (ci.clauses.length +
                                          IndInv.totalLitsList ci.clauses) +
                                        2 * (s3.C.toNat + 1))) =
                                        iiGateAddr ix (curRes.2.2 + g.cons.size + 1) := by
                                      unfold iiGateAddr; rw [hCurM.2, hCM.2.2.2.1, hGA3, hGCons3]
                                      congr 2; omega
                                    rw [hGA1, hGA2, hGA3',
                                      show BitVec.ofNat 64 (4 * 2) = 8#64 from rfl] at hm4
                                    dsimp only [RArena] at hm4
                                    let RRest : Mem 64 → Prop :=
                                      array (t := i32) (ix.gate0 - 20#64)
                                        (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat
                                          ix.n_out.toNat) ⋆
                                      region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat))
                                        (iiRestBytes s3 ix) ⋆
                                      bytesMem s3.val vl0 ⋆ bytesMem s3.state st0 ⋆ iiPads s3 ⋆
                                      bytesMem workPtr (workBs.take pad) ⋆
                                      bytesMem aigPtr aigBs ⋆ R
                                    have hm4r : (wcCtxMem ctxAddr s3 ⋆ indInvCtxMem (iiTail s3) ix ⋆
                                        array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆
                                        array (t := i32) ix.gate0 g1 ⋆
                                        (bytesMem s3.wit_ptr invBs ⋆
                                         bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                                         array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
                                         array (t := i32) s3.bad (wcU32List g.badLits) ⋆
                                         array (t := i32) s3.cons (wcU32List g.cons) ⋆
                                         array (t := i32)
                                           (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) g2 ⋆
                                         array (t := i32) (iiGateAddr ix curRes.2.2) g3 ⋆
                                         array (t := i32)
                                           (iiGateAddr ix (curRes.2.2 + g.cons.size + 1)) g4 ⋆
                                         array (t := i32) ix.out0 (oJ.take 2) ⋆
                                         array (t := i32) (ix.out0 + 8#64) (oJ.drop 2) ⋆
                                         RRest)) m4 := by
                                      dsimp only [RRest]; framecalc using hm4
                                    clear hm4
                                    apply wp_call_of_spec; apply hCopy
                                    dsimp only [vals, Arg.val]
                                    refine ⟨s3, ix, g.base.ands, g1, _,
                                      by rw [hwfG.base_wf.ands_sz, hGA3],
                                      by unfold wcAigerMaxMNat at hMBd3; omega,
                                      hg1L, hm4r, ?_⟩
                                    intro m5 hm5
                                    rw [wcCtxMem_eq_At, indInvCtxMem_eq_At] at hm5
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rw [← wcCtxMem_eq_At, ← indInvCtxMem_eq_At] at hm5
                                        refine ii_build_emit_3calls Γ hCurInv hConsBad hNxtInv
                                          hwfG hWM hCM (by rw [hs3F.2.2.2.2]; exact hInvLen)
                                          (by rw [hs3F.2.2.2.1, hInvLen]; exact hInvFit)
                                          hClAux hNd0Val hCiProp hNoMax hNodesMax hg2L hg3L
                                          (by rw [hg4L, hGJL, hIxNg]; unfold IndInv.totalLits
                                              omega)
                                          (by simp [List.length_take]; omega)
                                          (by simp [List.length_drop, hOJL, hIxNo]; omega)
                                          hGA1 hGA2 hGA3' hm5 ?_
                                        intro m8 hm8J
                                        rw [indInvCtxMem_eq_At] at hm8J
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rw [← indInvCtxMem_eq_At] at hm8J
                                            have hplN : (20#64 +
                                                8#64 * BitVec.setWidth 64 ix.n_gates +
                                                8#64 * BitVec.setWidth 64 ix.n_out).toNat =
                                                20 + 8 * IndInv.nGates g ci +
                                                  8 * IndInv.nOut ci := by
                                              rw [← hCM.2.2.2.2.1, ← hCM.2.2.2.2.2.1]
                                              have h1 := ix.n_gates.isLt
                                              have h2 := ix.n_out.isLt
                                              wnf; omega
                                            have hFin := ii_emit_all_finish hParseG hwfG hParseCiG
                                              hWM hCM hPtrs3 hTail hPadLe hWorkLen
                                              (by rw [hs3F.1, hCtxEq])
                                              (by rw [hs3F.2.1, hWcapN])
                                              hWorkFit hVl3 hSt3 hplN (mF := m8)
                                              (by rw [hs3F.1, hs3F.2.2.1]
                                                  dsimp only [RRest] at hm8J; framecalc using hm8J)
                                            rw [hs3F.2.2.1, hs3F.2.2.2.1] at hFin
                                            exact hQ true (ix.gate0 - 20#64) _ m8
                                              (fun h => absurd h (by decide)) (fun _ => hFin)

end LeanQbe.T.Examples.Cec.IndInv.Proofs
