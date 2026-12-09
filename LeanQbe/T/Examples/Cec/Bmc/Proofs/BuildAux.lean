/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Bmc.Spec.Core
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.Examples.Cec.Bmc.Proofs.Common
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# `bmc_build` Final Heap Collapse (`Cec/Bmc/Proofs/BuildAux.lean`)

Provides `bmcPads` (the alignment padding regions of the reused witness arena) and
`bmc_final_collapse`: after a successful unrolling, the whole work buffer splits into
`bytesMem work_ptr pre ⋆ bytesMem cec2 (encodeCecProbOf p) ⋆ bytesMem (cec2 + len) post`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Bmc.Spec

/-- Alignment padding regions of the reused witness arena (`[len, align8 len)` per array). -/
@[expose] public def bmcPads (s : WcCtxState) : Mem 64 → Prop :=
  region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (align8Nat (4 * s.L.toNat) - 4 * s.L.toNat) ⋆
  region (s.lrst + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
  region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat))
    (align8Nat (4 * s.n_bad.toNat) - 4 * s.n_bad.toNat) ⋆
  region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (align8Nat (4 * s.C.toNat) - 4 * s.C.toNat) ⋆
  region (s.val + BitVec.ofNat 64 (s.M.toNat + 1)) (align8Nat (s.M.toNat + 1) - (s.M.toNat + 1)) ⋆
  region (s.state + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat)

/-! ## 1. `i32` Word Arrays as `CEC2` Little-Endian Bytes -/

private theorem toBytes_natCast_succ (k n : Nat) :
    Int.toBytes (k + 1) (n : Int) =
      UInt8.ofNat (n % 256) :: Int.toBytes k ((n / 256 : Nat) : Int) := by
  simp only [Int.toBytes, Int.take]
  have h1 : ((n : Int) % (2 : Int) ^ 8).toNat = n % 256 := by omega
  have h2 : (n : Int) / 256 = ((n / 256 : Nat) : Int) := by omega
  rw [h1, h2]

private theorem toBytes4_toInt_eq_u32LE (x : BitVec 32) :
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
  rw [hx, toBytes_natCast_succ, toBytes_natCast_succ, toBytes_natCast_succ,
    toBytes_natCast_succ]
  have hb : ∀ a : Nat, a &&& 0xFF = a % 256 := fun a => by
    have := Nat.and_two_pow_sub_one_eq_mod a 8
    simpa using this
  simp only [Int.toBytes, u32LE, hb, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

private theorem array_i32_to_bytesMem_u32sLE (a : BitVec 64) (ws : List (BitVec 32))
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
      rwa [hx, toBytes4_toInt_eq_u32LE] at h
    have hmr := ih _ hr
    have hb4 : BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (u32LE x.toNat).length := rfl
    rw [hb4] at hmr
    simp only [List.map_cons, u32sLE, List.flatMap_cons]
    rw [bytesMem_append]
    exact sep_iff.mpr ⟨ml, mr, hun, hdisj, hb0, hmr⟩

private theorem u32sLE_length (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [u32sLE, List.flatMap_cons, List.length_append] at ih ⊢; rw [ih]
                    simp [u32LE]; omega

private theorem bmcPairsFlat_map_toNat (ps : List (UInt32 × UInt32)) :
    (bmcPairsFlat ps).map BitVec.toNat =
      (ps.map fun q => (q.1.toNat, q.2.toNat)).flatMap fun q => [q.1, q.2] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [bmcPairsFlat, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      UInt32.toNat_toBitVec] at ih ⊢
    rw [ih]

private theorem bmcPairsFlat_len (ps : List (UInt32 × UInt32)) :
    (bmcPairsFlat ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [bmcPairsFlat, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem bmc_encode_eq {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) :
    encodeCecProbOf p =
      u32sLE ((bmcHdrWords (Bmc.nPi g k) ((k + 1) * Bmc.blk g) (k + 1)).map BitVec.toNat) ++
      u32sLE ((bmcPairsFlat (Bmc.gates g i k)).map BitVec.toNat) ++
      u32sLE ((bmcPairsFlat (Bmc.outs g k)).map BitVec.toNat) := by
  obtain ⟨hok, rfl⟩ := Bmc.bmcProb_eq hp
  obtain ⟨_, hOut, hNodes⟩ := Bmc.ok_iff.mp hok
  have hGL : (Bmc.gates g i k).length = (k + 1) * Bmc.blk g := Bmc.gates_length hwf i k
  have hOL : (Bmc.outs g k).length = k + 1 := by simp [Bmc.outs]
  unfold cecMaxNodes at hNodes
  unfold cecMaxOut at hOut
  simp only [encodeCecProbOf, encodeCecProb, Bmc.aig, bmcHdrWords, List.map_cons,
    List.map_nil, List.toList_toArray, List.length_map, hGL, hOL, bmcPairsFlat_map_toNat]
  congr 3
  simp only [cec2Magic, cec2Version, BitVec.toNat_ofNat, List.cons.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, trivial⟩ <;> (symm; apply Nat.mod_eq_of_lt; omega)

/-! ## 2. Witness-Arena Prefix Collapse -/

private theorem join_region_bytes_bmc {a : BitVec 64} {xs : List UInt8} {n : Nat}
    (hn : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ region (a + BitVec.ofNat 64 xs.length) n) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + n ∧ (bytesMem a ys ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, hreg⟩
  obtain ⟨b, hbl, hb⟩ := region_to_bytesMem hn hreg
  refine ⟨xs ++ b, by simp [hbl], sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩⟩
  rw [bytesMem_append]
  exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs, hb⟩

private theorem join_bytes_bytes_bmc {a : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ bytesMem (a + BitVec.ofNat 64 xs.length) ys) ⋆ R) m) :
    (bytesMem a (xs ++ ys) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  refine sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩
  rwa [bytesMem_append]

private theorem join_array32_bytes_bmc {a : BitVec 64} {xs : List UInt8}
    {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 xs.length) ws) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + 4 * ws.length ∧ (bytesMem a ys ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, harr⟩
  obtain ⟨bs, hbl, hb⟩ := array_i32_to_bytesMem _ ws harr
  refine ⟨xs ++ bs, by simp [hbl], sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩⟩
  rw [bytesMem_append]
  exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs, hb⟩

/-- Collapse the witness arena (without its trailing `bmcTail` region) into `need` bytes. -/
private theorem bmc_arenaPre_to_bytesMem {s : WcCtxState}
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
      (bmcPads s ⋆ R))))))))) m) :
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
    unfold bmcPads at hm0
    framecalc using hm0
  clear hm0
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hSt, -⟩
  have align8_pad_le : ∀ x : Nat, align8Nat x - x ≤ 2 ^ 64 := fun x => by
    unfold align8Nat; omega
  have add_align8_sub : ∀ a x : Nat, a + x + (align8Nat x - x) = a + align8Nat x := fun a x => by
    unfold align8Nat; omega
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
  obtain ⟨b1, hb1L, hm1⟩ := join_array32_bytes_bmc hm0
  rw [← sep_assoc] at hm1
  have hp1 : s.work_ptr + BitVec.ofNat 64 b0.length + BitVec.ofNat 64 (4 * s.L.toNat) =
      s.work_ptr + BitVec.ofNat 64 b1.length := by
    rw [ptr_add_ofNat_assoc, hb1L, hLnxtL]
  rw [hp1] at hm1
  obtain ⟨b2, hb2L, hm2⟩ := join_region_bytes_bmc (align8_pad_le _) hm1
  have hb2Le : b2.length = wcCtxBytesNat + szLnxt := by
    rw [hb2L, hb1L, hb0L, hLnxtL]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm2
  have hp2 : s.lrst = s.work_ptr + BitVec.ofNat 64 b2.length := by
    rw [hLrst, hLnxt, ptr_add_ofNat_assoc, hb2Le]
  rw [hp2] at hm2
  have hm3 := join_bytes_bytes_bmc hm2
  let b3 := b2 ++ lrst
  have hb3L : b3.length = wcCtxBytesNat + szLnxt + s.L.toNat := by
    simp only [b3, List.length_append, hb2Le, hLrstL]
  rw [← sep_assoc] at hm3
  have hp3 : s.work_ptr + BitVec.ofNat 64 b2.length + BitVec.ofNat 64 s.L.toNat =
      s.work_ptr + BitVec.ofNat 64 b3.length := by
    rw [ptr_add_ofNat_assoc, hb2Le, hb3L]
  rw [hp3] at hm3
  obtain ⟨b4, hb4L, hm4⟩ := join_region_bytes_bmc (align8_pad_le _) hm3
  have hb4Le : b4.length = wcCtxBytesNat + szLnxt + szLrst := by
    rw [hb4L, hb3L]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm4
  have hp4 : s.bad = s.work_ptr + BitVec.ofNat 64 b4.length := by
    rw [hBad, hLrst, hLnxt, hb4Le]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp4] at hm4
  obtain ⟨b5, hb5L, hm5⟩ := join_array32_bytes_bmc hm4
  rw [← sep_assoc] at hm5
  have hp5 : s.work_ptr + BitVec.ofNat 64 b4.length + BitVec.ofNat 64 (4 * s.n_bad.toNat) =
      s.work_ptr + BitVec.ofNat 64 b5.length := by
    rw [ptr_add_ofNat_assoc, hb5L, hBadL]
  rw [hp5] at hm5
  obtain ⟨b6, hb6L, hm6⟩ := join_region_bytes_bmc (align8_pad_le _) hm5
  have hb6Le : b6.length = wcCtxBytesNat + szLnxt + szLrst + szBad := by
    rw [hb6L, hb5L, hb4Le, hBadL]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm6
  have hp6 : s.cons = s.work_ptr + BitVec.ofNat 64 b6.length := by
    rw [hCons, hBad, hLrst, hLnxt, hb6Le]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp6] at hm6
  obtain ⟨b7, hb7L, hm7⟩ := join_array32_bytes_bmc hm6
  rw [← sep_assoc] at hm7
  have hp7 : s.work_ptr + BitVec.ofNat 64 b6.length + BitVec.ofNat 64 (4 * s.C.toNat) =
      s.work_ptr + BitVec.ofNat 64 b7.length := by
    rw [ptr_add_ofNat_assoc, hb7L, hConsL]
  rw [hp7] at hm7
  obtain ⟨b8, hb8L, hm8⟩ := join_region_bytes_bmc (align8_pad_le _) hm7
  have hb8Le : b8.length = wcCtxBytesNat + szLnxt + szLrst + szBad + szCons := by
    rw [hb8L, hb7L, hb6Le, hConsL]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm8
  have hp8 : s.ands = s.work_ptr + BitVec.ofNat 64 b8.length := by
    rw [hAnds, hCons, hBad, hLrst, hLnxt, hb8Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp8] at hm8
  obtain ⟨b9, hb9L, hm9⟩ := join_array32_bytes_bmc hm8
  have hb9Le : b9.length = wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds := by
    rw [hb9L, hb8Le, hAndsL]; simp only [szAnds, ← Nat.mul_assoc]
  rw [← sep_assoc] at hm9
  have hp9 : s.val = s.work_ptr + BitVec.ofNat 64 b9.length := by
    rw [hVal, hAnds, hCons, hBad, hLrst, hLnxt, hb9Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp9] at hm9
  have hm10 := join_bytes_bytes_bmc hm9
  let b10 := b9 ++ val
  have hb10L : b10.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + (s.M.toNat + 1) := by
    simp only [b10, List.length_append, hb9Le, hValL]
  rw [← sep_assoc] at hm10
  have hp10 : s.work_ptr + BitVec.ofNat 64 b9.length + BitVec.ofNat 64 (s.M.toNat + 1) =
      s.work_ptr + BitVec.ofNat 64 b10.length := by
    rw [ptr_add_ofNat_assoc, hb9Le, hb10L]
  rw [hp10] at hm10
  obtain ⟨b11, hb11L, hm11⟩ := join_region_bytes_bmc (align8_pad_le _) hm10
  have hb11Le : b11.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal := by
    rw [hb11L, hb10L]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm11
  have hp11 : s.state = s.work_ptr + BitVec.ofNat 64 b11.length := by
    rw [hSt, hVal, hAnds, hCons, hBad, hLrst, hLnxt, hb11Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp11] at hm11
  have hm12 := join_bytes_bytes_bmc hm11
  let b12 := b11 ++ st
  have hb12L : b12.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal + s.L.toNat := by
    simp only [b12, List.length_append, hb11Le, hStL]
  rw [← sep_assoc] at hm12
  have hp12 : s.work_ptr + BitVec.ofNat 64 b11.length + BitVec.ofNat 64 s.L.toNat =
      s.work_ptr + BitVec.ofNat 64 b12.length := by
    rw [ptr_add_ofNat_assoc, hb11Le, hb12L]
  rw [hp12] at hm12
  obtain ⟨b13, hb13L, hm13⟩ := join_region_bytes_bmc (align8_pad_le _) hm12
  have hb13Le : b13.length = wcNeedBytes s := by
    rw [hb13L, hb12L]; exact add_align8_sub _ _
  exact ⟨b13, hb13Le, hm13⟩

/-! ## 3. BmcCtx, Latch Maps, CEC2 Buffer & Rest -/

private theorem sep_lcomm' {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem bmc_tail_pre_collapse {s : WcCtxState} {b : BmcCtxState} {pre0 : List UInt8}
    {X Y : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hTail : BmcTailPtrs s b) (hpre0 : pre0.length = wcNeedBytes s)
    (hX : X.length = s.L.toNat) (hY : Y.length = s.L.toNat)
    (hm : (bytesMem s.work_ptr pre0 ⋆ (bmcCtxMem (bmcTail s) b ⋆
      (array (t := i32) b.lm0 X ⋆ (array (t := i32) b.lm1 Y ⋆ R)))) m) :
    ∃ pre : List UInt8, pre.length = wcNeedBytes s + bmcCtxBytesNat + 8 * s.L.toNat ∧
      (bytesMem s.work_ptr pre ⋆ R) m := by
  obtain ⟨hlm0, hlm1, -, -, -⟩ := hTail
  obtain ⟨c, hc, h2⟩ := bmcCtxMem_to_bytesMem_frame (sep_lcomm' hm)
  have h3 := sep_lcomm' h2
  rw [← sep_assoc] at h3
  have hpT : bmcTail s = s.work_ptr + BitVec.ofNat 64 pre0.length := by rw [hpre0]; rfl
  rw [hpT] at h3
  have h4 := join_bytes_bytes_bmc h3
  rw [← sep_assoc] at h4
  have hp0 : b.lm0 = s.work_ptr + BitVec.ofNat 64 (pre0 ++ c).length := by
    rw [hlm0, hpT, ptr_add_ofNat_assoc, List.length_append, hc]
  rw [hp0] at h4
  obtain ⟨d, hd, h5⟩ := join_array32_bytes_bmc h4
  rw [← sep_assoc] at h5
  have hp1 : b.lm1 = s.work_ptr + BitVec.ofNat 64 d.length := by
    rw [hlm1, hp0, ptr_add_ofNat_assoc, hd, hX]
  rw [hp1] at h5
  obtain ⟨e, he, h6⟩ := join_array32_bytes_bmc h5
  refine ⟨e, ?_, h6⟩
  rw [he, hd, List.length_append, hc, hpre0, hX, hY]
  omega

private theorem bmc_cec2_collapse {g : Aiger19} {i k : Nat} {p : CecProb} {b : BmcCtxState}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hwf : g.Wf) (hp : bmcProb g i k = some p) (hCM : BmcCtxMatch b g i k)
    (hOut : b.out0 = b.gate0 + BitVec.ofNat 64 (8 * ((b.k.toNat + 1) * b.blk.toNat)))
    (hm : (P ⋆ (array (t := i32) (b.gate0 - 20#64)
        (bmcHdrWords b.n_pi.toNat ((k + 1) * b.blk.toNat) (k + 1)) ⋆
      (array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g i k)) ⋆
      (array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g k)) ⋆ R)))) m) :
    (P ⋆ (bytesMem (b.gate0 - 20#64) (encodeCecProbOf p) ⋆ R)) m := by
  obtain ⟨hnpi, hblk, -, hk, -⟩ := hCM
  rw [hnpi, hblk] at hm
  rw [hk, hblk] at hOut
  have hGL : (Bmc.gates g i k).length = (k + 1) * Bmc.blk g := Bmc.gates_length hwf i k
  have hG : b.gate0 - 20#64 + BitVec.ofNat 64 (u32sLE ((bmcHdrWords (Bmc.nPi g k)
      ((k + 1) * Bmc.blk g) (k + 1)).map BitVec.toNat)).length = b.gate0 := by
    rw [u32sLE_length]
    simp only [bmcHdrWords, List.length_map, List.length_cons, List.length_nil]
    exact BitVec.sub_add_cancel _ _
  have hO : b.gate0 - 20#64 + BitVec.ofNat 64 (u32sLE ((bmcHdrWords (Bmc.nPi g k)
      ((k + 1) * Bmc.blk g) (k + 1)).map BitVec.toNat) ++
      u32sLE ((bmcPairsFlat (Bmc.gates g i k)).map BitVec.toNat)).length = b.out0 := by
    rw [List.length_append, u32sLE_length, u32sLE_length, List.length_map, List.length_map,
      bmcPairsFlat_len, hGL, hOut, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp only [bmcHdrWords, List.length_cons, List.length_nil]
    rw [show (BitVec.ofNat 64 (4 * (0 + 1 + 1 + 1 + 1 + 1)) : BitVec 64) = 20#64 from rfl,
      BitVec.sub_add_cancel]
    congr 2
    omega
  rw [bmc_encode_eq hwf hp, bytesMem_append, bytesMem_append, hG, hO]
  simp only [sep_assoc]
  refine sep_mono_r (fun _ h => ?_) hm
  refine sep_mono (fun _ h1 => array_i32_to_bytesMem_u32sLE _ _ h1)
    (sep_mono_r (fun _ h' => ?_) h)
  refine sep_mono (fun _ h2 => array_i32_to_bytesMem_u32sLE _ _ h2)
    (sep_mono_r (fun _ h'' => ?_) h')
  exact sep_mono (fun _ h3 => array_i32_to_bytesMem_u32sLE _ _ h3) h''

private theorem bmc_enc_length {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) :
    (encodeCecProbOf p).length = 20 + 8 * ((k + 1) * Bmc.blk g) + 8 * (k + 1) := by
  rw [bmc_encode_eq hwf hp]
  simp only [List.length_append, u32sLE_length, List.length_map, bmcPairsFlat_len,
    Bmc.gates_length hwf i k, bmcHdrWords, List.length_cons, List.length_nil]
  simp [Bmc.outs]
  omega

/-! ## 4. `bmc_final_collapse` -/

/-- Final heap collapse of `bmc_build`: the whole work buffer is `pre ++ cec2 ++ post`. -/
public theorem bmc_final_collapse {s : WcCtxState} {b : BmcCtxState} {g : Aiger19} {i k : Nat}
    {p : CecProb} {X Y : List (BitVec 32)} {val st : List UInt8} {pl : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : g.Wf) (hp : bmcProb g i k = some p) (hWM : WcModelMatch s g)
    (hCM : BmcCtxMatch b g i k) (hPtrs : WcArenaPtrs s) (hTail : BmcTailPtrs s b)
    (hFit : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hX : X.length = s.L.toNat) (hY : Y.length = s.L.toNat)
    (hVal : val.length = s.M.toNat + 1) (hSt : st.length = s.L.toNat)
    (hpl : pl.toNat = 20 + 8 * ((k + 1) * Bmc.blk g) + 8 * (k + 1))
    (hm : (wcCtxMem s.work_ptr s ⋆ bmcModelMem s g ⋆ bytesMem s.val val ⋆
      bytesMem s.state st ⋆ bmcPads s ⋆ bmcCtxMem (bmcTail s) b ⋆
      array (t := i32) b.lm0 X ⋆ array (t := i32) b.lm1 Y ⋆
      array (t := i32) (b.gate0 - 20#64)
        (bmcHdrWords b.n_pi.toNat ((k + 1) * b.blk.toNat) (k + 1)) ⋆
      array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g i k)) ⋆
      array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g k)) ⋆
      region (b.out0 + BitVec.ofNat 64 (8 * (k + 1))) (bmcRestBytes s b) ⋆ R) m) :
    ∃ pre post : List UInt8,
      b.gate0 - 20#64 = s.work_ptr + BitVec.ofNat 64 pre.length ∧
      pl.toNat = (encodeCecProbOf p).length ∧
      pre.length + (encodeCecProbOf p).length + post.length = s.work_cap.toNat ∧
      (bytesMem s.work_ptr pre ⋆ bytesMem (b.gate0 - 20#64) (encodeCecProbOf p) ⋆
        bytesMem (b.gate0 - 20#64 + pl) post ⋆ R) m := by
  obtain ⟨hGI, hGL, hGA, hGM, hGNb, hGC, hMle⟩ := hWM
  have hBwf := hwf.base_wf
  simp only [bmcModelMem, sep_assoc] at hm
  obtain ⟨pre0, hpre0, h1⟩ := bmc_arenaPre_to_bytesMem hPtrs
    (by simp [hBwf.latchNext_sz, hGL]) (by simp [hBwf.latchReset_sz, hGL])
    (by simp [hGNb]) (by simp [hGC]) (by simp [hBwf.ands_sz, hGA]) hVal hSt hm
  obtain ⟨pre, hpre, h2⟩ := bmc_tail_pre_collapse hTail hpre0 hX hY h1
  have h3 := bmc_cec2_collapse hwf hp hCM hTail.2.2.2.1 h2
  have h4 := sep_lcomm' (sep_mono_r (fun _ h => sep_lcomm' h) h3)
  obtain ⟨hlm0, hlm1, hg0, ho0, hBound⟩ := hTail
  obtain ⟨hnpi, hblk, -, hk, -⟩ := hCM
  have hNeed : wcNeedBytes s ≤ s.work_cap.toNat := hPtrs.2.2.2.2.2.2.2
  simp only [bmcCtxBytesNat, hk, hblk] at hBound ho0
  have bv64_add_toNat : ∀ {p : BitVec 64} {a : Nat},
      p.toNat + a < 2 ^ 64 → (p + BitVec.ofNat 64 a).toNat = p.toNat + a := fun {p a} h => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := a) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h),
      Nat.mod_eq_of_lt h]
  have hTailN : (bmcTail s).toNat = s.work_ptr.toNat + wcNeedBytes s :=
    bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hNeed _) hFit)
  have hB : s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat +
      (20 + 8 * ((k + 1) * Bmc.blk g) + 8 * (k + 1)) < 2 ^ 64 := by
    rw [← hTailN]; exact Nat.lt_of_le_of_lt hBound hFit
  have hLm0N : b.lm0.toNat = s.work_ptr.toNat + wcNeedBytes s + 48 := by
    rw [hlm0, bv64_add_toNat (by
      rw [hTailN]; simp only [bmcCtxBytesNat]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hB),
      hTailN]; rfl
  have hLm1N : b.lm1.toNat = s.work_ptr.toNat + wcNeedBytes s + 48 + 4 * s.L.toNat := by
    rw [hlm1, bv64_add_toNat (by
      rw [hLm0N]
      have h4le8 : 4 * s.L.toNat ≤ 8 * s.L.toNat := Nat.mul_le_mul_right _ (by decide)
      exact Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_left h4le8 _) (Nat.le_add_right _ _)) hB), hLm0N]
  have hG0N : b.gate0.toNat =
      s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat + 20 := by
    have h44 : ∀ a l : Nat, a + 4 * l + (4 * l + 20) = a + 8 * l + 20 := fun a l => by omega
    rw [hg0, bv64_add_toNat (by
      rw [hLm1N, h44]
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _)
        hB), hLm1N, h44]
  have hO0N : b.out0.toNat = s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat + 20 +
      8 * ((k + 1) * Bmc.blk g) := by
    rw [ho0, bv64_add_toNat (by
      rw [hG0N]
      exact Nat.lt_of_le_of_lt (by
        rw [Nat.add_assoc (s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat)]
        exact Nat.add_le_add_left (Nat.le_add_right _ _) _) hB), hG0N]
  have hRestLe : bmcRestBytes s b ≤ 2 ^ 64 := by
    unfold bmcRestBytes
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt hFit)
  obtain ⟨post, hpost, h5⟩ := region_to_bytesMem_frame hRestLe h4
  have hEncL := bmc_enc_length hwf hp
  have hPre : b.gate0 - 20#64 = s.work_ptr + BitVec.ofNat 64 pre.length := by
    rw [hg0, hlm1, hlm0, hpre]
    unfold bmcTail
    simp only [ptr_add_ofNat_assoc, bmcCtxBytesNat]
    have h44 : ∀ a l : Nat, a + 4 * l + (4 * l + 20) = a + 8 * l + 20 := fun a l => by omega
    rw [h44, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ 20#64
  have hRest : b.gate0 - 20#64 + pl = b.out0 + BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [show pl = BitVec.ofNat 64 pl.toNat from (BitVec.ofNat_toNat 64 pl).symm, hpl, ho0]
    rw [Nat.add_assoc 20, BitVec.ofNat_add, ← BitVec.add_assoc,
      show BitVec.ofNat 64 20 = 20#64 from rfl,
      BitVec.sub_add_cancel, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨pre, post, hPre, by rw [hpl, hEncL], ?_, ?_⟩
  · rw [hpre, hEncL, hpost]
    unfold bmcRestBytes
    rw [hO0N, hk]
    simp only [bmcCtxBytesNat]
    have hEq : ∀ wp wc w b c d : Nat,
        wp + w + 48 + b + (20 + c + d) ≤ wp + wc →
        w + 48 + b + (20 + c + d) + (wp + wc - (wp + w + 48 + b + 20 + c + d)) = wc :=
      fun _ _ _ _ _ _ h => by omega
    rw [hTailN] at hBound
    exact hEq s.work_ptr.toNat s.work_cap.toNat (wcNeedBytes s) (8 * s.L.toNat)
      (8 * ((k + 1) * Bmc.blk g)) (8 * (k + 1)) hBound
  · rw [hRest]
    simp only [sep_assoc]
    exact sep_mono_r (fun _ h => sep_lcomm' h) (sep_lcomm' h5)

end LeanQbe.T.Examples.Cec.Bmc.Proofs
