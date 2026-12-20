/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.Examples.Bitblast.DetReloc.HdrReloc
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Det.BoundaryKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
import Kraken.Mem

/-!
# Bitblast Core Env Bridges & `bv_init_workspace` Carve Relocation (`Bitblast.DetReloc.PhaseReloc`)

Shared `bbCoreModule` membership, byte/header conversion helpers, `Env.ofModule` bridges,
`memRel_bvBlastMemAt_transfer`, and `bv_init_workspace_carve_reloc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Internal.Sat Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

public instance bbCoreModule_noStackAlloc : ModuleNoStackAlloc bbCoreModule := ⟨by t_kernel_rfl⟩
open LeanQbe.T.Examples.Bitblast.Proofs.Driver

/-! ## 0. Pure `Nat`, `BitVec` & Separation Micro-Helpers -/

private theorem nat_le_of_add_lt {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h

private theorem nat_add_sub_le_eq {a b c : Nat} (h : b ≤ c) : a + b + (c - b) = a + c := by
  rw [Nat.add_assoc, Nat.add_sub_of_le h]

private theorem nat_add_sub_add_cancel {a b c : Nat} (h : a + b ≤ c) :
    b + (c - (a + b)) = c - a := by
  rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' h)]

private theorem nat_min_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : min b (c - a) = b :=
  Nat.min_eq_left (Nat.le_sub_of_add_le' h)

private theorem bv64_add_128_ofNat (w : BitVec 64) (n : Nat) :
    w + BitVec.ofNat 64 (128 + n) = (w + 128#64) + BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem vp_fit_lt {cfg : RelocCfg} {ρ : Placement} (hV : ValidPlacement cfg ρ)
    {r : RegionId} (hr : r < cfg.numRegions) : (ρ.base r).toNat + ρ.size r < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits r hr)

private theorem cell64_eq_bytes (a v : BitVec 64) :
    cell64 a v = bytes a (Int.toBytes 8 v.toInt) := rfl

private theorem bvBlastMemAt_rassoc (hp : BitVec 64) (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
    (ab so : List (BitVec 32)) (aw : List (BitVec 64)) (ht lp : List (BitVec 32)) :
    bvBlastMemAt hp cfg hdr ab so aw ht lp =
      (bvHdrMem hp hdr ⋆
        (array (t := i32) (cfg.work_base + 128) ab ⋆
        (region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
        (array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
        (region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
        (array64 cfg.aig_ptr aw ⋆
        (array (t := i32) cfg.ht_ptr ht ⋆
        (array (t := i32) cfg.lits_ptr lp ⋆
         region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (cfg.lits_bytes - 4 * cfg.lits_cap))))))))) := by
  unfold bvBlastMemAt
  simp only [sep_assoc]

private theorem array32_pad_region_merge {a : BitVec 64} {xs : List (BitVec 32)} {n k : Nat}
    (hlen : xs.length = n) (hle : 4 * n ≤ k) (hfit : k ≤ 2 ^ 64) :
    ∀ f, (array (t := i32) a xs ⋆ region (a + BitVec.ofNat 64 (4 * n)) (k - 4 * n)) f →
      region a k f := fun _ hf => by
  have h4 : i32.bytes * xs.length = 4 * n := by rw [hlen]; rfl
  have ha := sep_mono (P' := region a (4 * n))
    (fun _ h => h4 ▸ array_to_region (h4.symm ▸ Nat.le_trans hle hfit) h) hf
  rwa [region_merge_eq (n := k) (Nat.add_sub_of_le hle) hfit] at ha

private theorem bvWorkspace_sum_eq {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    (hok : BVWorkspaceOkGen false cfg hdr ab so aw ht lp) :
    cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes =
      cfg.avail - 128 := by
  have h := hok.total_eq
  simp only [Nat.add_assoc] at h
  rw [← h, Nat.add_sub_cancel_left]
  simp only [Nat.add_assoc]

/-! ## 1. `bbCoreModule` Membership, Byte/Header Helpers, & `Env.ofModule` Bridges -/

/-- Read a little-endian `u64` word from byte list `bs` at byte offset `off`. -/
@[expose] public def loadWord64LE (bs : List UInt8) (off : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes ((bs.drop off).take 8))

private theorem bbCoreModule_externs : bbCoreModule.externs = [] := rfl

private theorem bbCoreFns_decomp :
    bbCoreModule.fns = Validate.fns ++ Aig.fns ++ Tseitin.fns ++ OpsCore.fns ++
      OpsShiftMul.fns ++ OpsDivCpop.fns ++ Driver.fns.take 6 := by
  change bitblastFns.dropLast = _
  unfold bitblastFns
  rw [List.dropLast_append_of_ne_nil (by simp [Driver.fns, Driver.driver_fns])]
  have ht : Driver.fns.dropLast = Driver.fns.take 6 := by
    rw [List.dropLast_eq_take]; rfl
  rw [ht]

public theorem mem_bbCore_validate : Validate.fns[3] ∈ bbCoreModule.fns := by
  rw [bbCoreFns_decomp]; simp [List.mem_append]

public theorem mem_bbCore_initWorkspace : Driver.fns[5] ∈ bbCoreModule.fns := by
  rw [bbCoreFns_decomp]
  refine List.mem_append_right _ ?_
  have hd : Driver.fns.take 6 =
      [Driver.fns[0], Driver.fns[1], Driver.fns[2], Driver.fns[3],
       Driver.fns[4], Driver.fns[5]] := rfl
  rw [hd]; simp

public theorem mem_bbCore_evalProgram : Driver.fns[4] ∈ bbCoreModule.fns := by
  rw [bbCoreFns_decomp]
  refine List.mem_append_right _ ?_
  have hd : Driver.fns.take 6 =
      [Driver.fns[0], Driver.fns[1], Driver.fns[2], Driver.fns[3],
       Driver.fns[4], Driver.fns[5]] := rfl
  rw [hd]; simp

public theorem mem_bbCore_coiMark : Tseitin.fns[0] ∈ bbCoreModule.fns := by
  rw [bbCoreFns_decomp]; simp [List.mem_append]

public theorem mem_bbCore_dimacsWrite : Tseitin.fns[7] ∈ bbCoreModule.fns := by
  rw [bbCoreFns_decomp]; simp [List.mem_append]

public theorem bvSolveBytesFn_eq :
    bvSolveBytesFn = ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Driver.bv_solve_bytes_body⟩ := by
  have hne : Driver.fns ≠ [] := by intro h; simp [Driver.fns, Driver.driver_fns] at h
  have haux : ∀ (l : List Fn) (hl : l ≠ []),
      l = (Validate.fns ++ Aig.fns ++ Tseitin.fns ++ OpsCore.fns ++
        OpsShiftMul.fns ++ OpsDivCpop.fns) ++ Driver.fns →
      l.getLast hl = Driver.fns.getLast hne := by
    rintro _ _ rfl
    exact List.getLast_append_of_ne_nil _ hne
  have h1 : bvSolveBytesFn = Driver.fns[6] := by
    change bitblastFns.getLast bitblastFns_ne_nil = Driver.fns.getLast hne
    exact haux bitblastFns bitblastFns_ne_nil (by unfold bitblastFns; simp only)
  rw [h1]; rfl

public theorem bv64_add_ofNat_toNat_local {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (nat_le_of_add_lt h), Nat.mod_eq_of_lt h]

public theorem bv64_sub_max_contra (w c : BitVec 64)
    (h : ((18446744073709551615 - w).ult c) = true) (hlt : w.toNat + c.toNat < 2 ^ 64) :
    False := by
  have hmax : (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  have hw : w.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt w.isLt
  have hsub : (18446744073709551615 - w).toNat = 2 ^ 64 - 1 - w.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hmax.symm ▸ hw)), hmax]
  simp only [BitVec.ult, decide_eq_true_eq, hsub] at h
  have h1 := Nat.add_lt_add_left h w.toNat
  rw [Nat.add_sub_of_le hw] at h1
  exact Nat.not_lt.mpr (Nat.succ_le_of_lt h1) hlt

public theorem bv64_pad_zero_of_dvd {w : BitVec 64} (hdvd : 64 ∣ w.toNat) :
    ((8 : BitVec 64) - (w &&& (7 : BitVec 64))) &&& (7 : BitVec 64) = 0#64 := by
  have hm : (w &&& (7 : BitVec 64)).toNat = w.toNat % 8 := by
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod w.toNat 3
  have h8 : w.toNat % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (by decide) hdvd)
  have hzero : w &&& (7 : BitVec 64) = 0#64 := BitVec.eq_of_toNat_eq (by rw [hm, h8]; rfl)
  rw [hzero, BitVec.sub_zero]; decide

public theorem toBytes8_ofInt_ofBytes {bs : List UInt8} (h8 : bs.length = 8) :
    Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt = bs := by
  have hmod : (Int.ofBytes bs).bmod (2 ^ 64) % (2 ^ 64 : Nat) =
      Int.ofBytes bs % (2 ^ 64 : Nat) := Int.bmod_emod
  rw [← Int.toBytes_emod, BitVec.toInt_ofInt]
  simp only [Int.take]
  rw [show (2 : Int) ^ (8 * 8) = ((2 ^ 64 : Nat) : Int) from by decide, hmod,
    ← show (2 : Int) ^ (8 * 8) = ((2 ^ 64 : Nat) : Int) from by decide,
    ← Int.take, Int.toBytes_emod, ← h8, Int.toBytes_ofBytes_all]

public theorem store_bytes_u64_head {a v : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h8 : 8 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes a bs ⋆ R) m) :
    storeOk m i64 a ∧
      (bytes a (Int.toBytes 8 v.toInt ++ bs.drop 8) ⋆ R) (storeMem m i64 a v) := by
  have hsp : bytes a bs = (bytes a (bs.take 8) ⋆ bytes (a + 8#64) (bs.drop 8)) := by
    change Eq (bs.At a) = (Eq ((bs.take 8).At a) ⋆ Eq ((bs.drop 8).At (a + 8#64)))
    have he := Mem.At_append_sep (bs.take 8) (bs.drop 8) a
      (by rw [List.length_take_of_le h8, List.length_drop, Nat.add_sub_of_le h8]; exact hfit)
    rw [List.take_append_drop, List.length_take_of_le h8] at he
    exact he
  let w0 : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes (bs.take 8))
  have hcell0 : cell64 a w0 = bytes a (bs.take 8) := by
    rw [cell64_eq_bytes, toBytes8_ofInt_ofBytes (List.length_take_of_le h8)]
  have hm_cell : (cell64 a w0 ⋆ (bytes (a + 8#64) (bs.drop 8) ⋆ R)) m := by
    rw [hsp, sep_assoc, ← hcell0] at hm; exact hm
  obtain ⟨hok, hm'⟩ := store_cell64 v hm_cell
  refine ⟨hok, ?_⟩
  have he2 := Mem.At_append_sep (Int.toBytes 8 v.toInt) (bs.drop 8) a
    (by rw [Int.toBytes_length, List.length_drop, Nat.add_sub_of_le h8]; exact hfit)
  rw [Int.toBytes_length] at he2
  rw [cell64_eq_bytes, ← sep_assoc] at hm'
  change ((Eq ((Int.toBytes 8 v.toInt).At a) ⋆ Eq ((bs.drop 8).At (a + 8#64))) ⋆ R)
    (storeMem m i64 a v) at hm'
  rwa [← he2] at hm'

public theorem bvHdrBytes_take8 (s : BVHdrState) :
    (bvHdrBytes s).take 8 = Int.toBytes 8 s.work_base.toInt := by
  unfold bvHdrBytes BVHdrState.u64s bytesOf
  simp only [List.flatMap_cons, toBits, Ty.bytes, Ty.size]
  have hsw : (s.work_base.setWidth 64).toInt = s.work_base.toInt := by
    rw [BitVec.setWidth_eq]
  rw [hsw, List.append_assoc, List.append_assoc]
  exact List.take_left' (Int.toBytes_length 8 _)

public theorem bytes_append_join {a : BitVec 64} {xs ys : List UInt8}
    (hfit : xs.length + ys.length ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys ⋆ R) m) :
    (bytes a (xs ++ ys) ⋆ R) m := by
  have he := Mem.At_append_sep xs ys a hfit
  change ((Eq (xs.At a) ⋆ Eq (ys.At (a + BitVec.ofNat 64 xs.length))) ⋆ R) m at hm
  rwa [← he] at hm

public theorem mem_sep_assoc_3 {A B C : Mem 64 → Prop} {m a b c : Mem 64}
    (hu : m = a.union (b.union c)) (h0 : a.inter (b.union c) = ∅) (h12 : b.inter c = ∅)
    (ha : A a) (hb : B b) (hc : C c) : (A ⋆ B ⋆ C) m := by
  have h : (A ⋆ (B ⋆ C)) m :=
    sep_iff.mpr ⟨a, b.union c, hu.symm, h0, ha, sep_iff.mpr ⟨b, c, rfl, h12, hb, hc⟩⟩
  rwa [← sep_assoc] at h

public theorem eq_sep_eq_unique {a b m m' : Mem 64}
    (h1 : (Eq a ⋆ Eq b) m) (h2 : (Eq a ⋆ Eq b) m') : m' = m := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp h1
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2]

public theorem eq_frame_extract {m_sub : Mem 64} {P F : Mem 64 → Prop} {m : Mem 64}
    (hP : P m_sub) (hF : (Eq m_sub ⋆ F) m) : (P ⋆ F) m :=
  sep_mono (fun _ h => h ▸ hP) hF

public theorem sep_split_sub {P Q R : Mem 64 → Prop} {m : Mem 64} (hm : ((P ⋆ Q) ⋆ R) m) :
    ∃ m_sub m_rest, (Eq m_sub ⋆ Eq m_rest) m ∧ (P ⋆ Q) m_sub ∧ R m_rest := by
  obtain ⟨a, b, hu, hd, hpq, hr⟩ := sep_iff.mp hm
  exact ⟨a, b, sep_iff.mpr ⟨a, b, hu, hd, rfl, rfl⟩, hpq, hr⟩

public theorem env_ofModule_bbCore_interpFn {fn : Fn} (hfn : fn ∈ bbCoreModule.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hwp : Func.wp (Env.ofModule bbCoreModule bbCoreAtEnv) fn.body xs m Q
      (fun _ _ _ _ => False)) :
    ∃ fuel r m', interpFn bbCoreModule fuel fn xs m = .ok r m' ∧ Q r m' :=
  interpFn_terminates_of_wp bbCoreAt_moduleOk rfl hfn hwp

private theorem bbCoreSpecTable_sigs_eq :
    bbCoreModule.fns.map Fn.sig = bbCoreSpecTable.map SpecEntry.sig := by
  have hV : Spec.Validate.specs.map SpecEntry.sig = Src.Validate.fns.map Fn.sig := rfl
  have hA : Spec.Aig.specs.map SpecEntry.sig = Src.Aig.fns.map Fn.sig := rfl
  have hT : bbTseitinAtSpecs.map SpecEntry.sig = Src.Tseitin.fns.map Fn.sig := rfl
  have hC : Spec.OpsCore.specs.map SpecEntry.sig = Src.OpsCore.fns.map Fn.sig := rfl
  have hS : Spec.OpsShiftMul.specs.map SpecEntry.sig = Src.OpsShiftMul.fns.map Fn.sig := rfl
  have hD : Spec.OpsDivCpop.specs.map SpecEntry.sig = Src.OpsDivCpop.fns.map Fn.sig := rfl
  have hR : bbDriverAtSpecs.map SpecEntry.sig = (Src.Driver.fns.take 6).map Fn.sig := rfl
  rw [bbCoreFns_decomp]
  simp only [bbCoreSpecTable, List.map_append, List.append_assoc, hV, hA, hT, hC, hS, hD, hR]

public theorem env_ofModule_bbCore_has_row {e : SpecEntry}
    (he : e ∈ bbCoreSpecTable) (hx : e.spec.XFree) :
    (Env.ofModule bbCoreModule bbCoreAtEnv).Has e.name e.spec := by
  intro xs m Q X h
  have hsig : (e.name, e.as, e.rs) ∈ bbCoreModule.sigs := by
    simp only [Module.sigs, bbCoreModule_externs, List.map_nil, List.append_nil,
      bbCoreSpecTable_sigs_eq]
    exact List.mem_map_of_mem he
  exact ⟨hsig, Env.ofTable_of_mem he bbCoreSpecTable_nodup (hx xs m Q X _ h)⟩

public theorem bvBlastMemAt_to_region_bytes {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {hdr : BVHdrState} {ab so : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} {m : Mem 64}
    (hok : BVWorkspaceOkGen false cfg hdr ab so aw ht lp)
    (hm : bvBlastMemAt hp cfg hdr ab so aw ht lp m) :
    ∃ dataBs : List UInt8, dataBs.length = cfg.avail - 128 ∧
      (bvHdrMem hp hdr ⋆ bytes (cfg.work_base + 128) dataBs) m := by
  have hS := bvWorkspace_sum_eq hok
  have hS64 : cfg.avail - 128 ≤ 2 ^ 64 := Nat.le_of_lt (nat_le_of_add_lt hok.fit.2)
  have hS_le : cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots +
      cfg.lits_bytes ≤ 2 ^ 64 := hS.symm ▸ hS64
  have h45 : 4 * cfg.ht_slots + cfg.lits_bytes ≤ 2 ^ 64 := by
    rw [Nat.add_assoc] at hS_le; exact Nat.le_trans (Nat.le_add_left _ _) hS_le
  have h345 : 8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes ≤ 2 ^ 64 := by
    have h' : (cfg.atom_bytes + cfg.slice_bytes) +
        (8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes) ≤ 2 ^ 64 := by
      simpa only [Nat.add_assoc] using hS_le
    exact Nat.le_trans (Nat.le_add_left _ _) h'
  have h2345 : cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes ≤ 2 ^ 64 := by
    have h' : cfg.atom_bytes +
        (cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes) ≤ 2 ^ 64 := by
      simpa only [Nat.add_assoc] using hS_le
    exact Nat.le_trans (Nat.le_add_left _ _) h'
  have h0 := (bvBlastMemAt_rassoc hp cfg hdr ab so aw ht lp) ▸ hm
  have r1 := array32_pad_region_merge (a := cfg.lits_ptr) hok.lits_len hok.lits_fit
    (Nat.le_trans (Nat.le_add_left _ _) h45)
  have r2 : ∀ f, (array (t := i32) cfg.ht_ptr ht ⋆ region cfg.lits_ptr cfg.lits_bytes) f →
      region cfg.ht_ptr (4 * cfg.ht_slots + cfg.lits_bytes) f := fun _ hf => by
    have h4 : i32.bytes * ht.length = 4 * cfg.ht_slots := by rw [hok.ht_len]; rfl
    have ha := sep_mono (P' := region cfg.ht_ptr (4 * cfg.ht_slots))
      (fun _ h => h4 ▸ array_to_region (h4.symm ▸ Nat.le_trans (Nat.le_add_right _ _) h45) h) hf
    rwa [hok.lits_ptr_eq, region_merge_eq rfl h45] at ha
  have r3 : ∀ f, (array64 cfg.aig_ptr aw ⋆
      region cfg.ht_ptr (4 * cfg.ht_slots + cfg.lits_bytes)) f →
      region cfg.aig_ptr (8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes) f := fun _ hf => by
    have ha := sep_mono (P' := region cfg.aig_ptr (8 * cfg.aig_cap))
      (fun _ h => hok.aig_len_eq ▸ array64_to_region
        (hok.aig_len_eq.symm ▸ Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) h345)) h) hf
    rwa [hok.ht_ptr_eq, region_merge_eq (Nat.add_assoc _ _ _).symm h345] at ha
  have r4 : ∀ f, (array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        (cfg.slice_bytes - 4 * cfg.n_nodes)) f →
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) cfg.slice_bytes f :=
    fun f hf => by
      rw [show cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes) =
        (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) +
          BitVec.ofNat 64 (4 * cfg.n_nodes) from by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at hf
      exact array32_pad_region_merge hok.so_len hok.slice_align
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) h2345))) f hf
  have r5 : ∀ f, (array (t := i32) (cfg.work_base + 128) ab ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        (cfg.atom_bytes - 4 * cfg.n_vars)) f →
      region (cfg.work_base + 128) cfg.atom_bytes f := fun f hf => by
    rw [bv64_add_128_ofNat] at hf
    exact array32_pad_region_merge hok.ab_len hok.atom_align
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hS_le)))) f hf
  have h1 := sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r r1)))))) h0
  have h2 := sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r (fun _ => sep_mono_r r2))))) h1
  have h3 := sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r r3)))) h2
  have h4 : (bvHdrMem hp hdr ⋆
      (region (cfg.work_base + 128) cfg.atom_bytes ⋆
       (region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) cfg.slice_bytes ⋆
        region cfg.aig_ptr (8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes)))) m := by
    have h4b := sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r
      (fun _ hf => sep_mono r4 (by rwa [← sep_assoc] at hf)))) h3
    exact sep_mono_r (fun _ hf => sep_mono r5 (by rwa [← sep_assoc] at hf)) h4b
  have h5 : (region (cfg.work_base + 128) (cfg.avail - 128) ⋆ bvHdrMem hp hdr) m := by
    have ha : (bvHdrMem hp hdr ⋆
        (region (cfg.work_base + 128) cfg.atom_bytes ⋆
         region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
           (cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes))) m :=
      sep_mono_r (fun _ => sep_mono_r (fun _ hf => by
        rwa [hok.aig_ptr_eq,
          show cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + cfg.slice_bytes) =
            (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) +
              BitVec.ofNat 64 cfg.slice_bytes from by rw [BitVec.ofNat_add, ← BitVec.add_assoc],
          region_merge_eq (n := cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots +
            cfg.lits_bytes) (by simp only [Nat.add_assoc]) h2345] at hf)) h4
    have hb : (bvHdrMem hp hdr ⋆ region (cfg.work_base + 128) (cfg.avail - 128)) m :=
      sep_mono_r (fun _ hf => by
        rwa [bv64_add_128_ofNat, show (128#64 : BitVec 64) = 128 from rfl,
          region_merge_eq (n := cfg.avail - 128) (by rw [← hS]; simp only [Nat.add_assoc]) hS64]
          at hf) ha
    rwa [sep_comm] at hb
  obtain ⟨dataBs, hlen, hm_b⟩ := region_sep_elim h5
  exact ⟨dataBs, hlen, by rwa [sep_comm] at hm_b⟩

public theorem memRel_bvBlastMemAt_transfer {mc : CellKind}
    (hmc : mc = .optPtr 2 true ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair (mkBvRelocCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : MemRel (mkBvRelocCfg mc) ρ₁ ρ₂ m₁ m₂)
    {cfg₁ : BVWorkspaceCfg} {progBytes : List UInt8} {hdr₁ : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hc1_wb : cfg₁.work_base + 128#64 = ρ₁.base 2) (hc1_av : 128 ≤ cfg₁.avail)
    (hc1_le : cfg₁.avail - 128 ≤ ρ₁.size 2)
    (hok1 : BVWorkspaceOkGen false cfg₁ hdr₁ ab so aw ht lp)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁ ab so aw ht lp) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
    let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
    BVWorkspaceOkGen false cfg₂ hdr₂ ab so aw ht lp ∧
    (bytes (ρ₂.base 0) progBytes ⋆ bvBlastMemAt (ρ₂.base 1) cfg₂ hdr₂ ab so aw ht lp) m₂ := by
  intro δ₀ δ₁ δ₂ cfg₂ hdr₂
  have hN : (mkBvRelocCfg mc).numRegions = 3 := rfl
  have hr0 : 0 < (mkBvRelocCfg mc).numRegions := by rw [hN]; decide
  have hr2 : 2 < (mkBvRelocCfg mc).numRegions := by rw [hN]; decide
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 hr2).symm
  have hfit1_0 := vp_fit_lt hvp.valid₁ hr0
  have hfit1_2 := vp_fit_lt hvp.valid₁ hr2
  have hfit2_2 := vp_fit_lt hvp.valid₂ hr2
  have hc2_wb : cfg₂.work_base + 128#64 = ρ₂.base 2 := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg]
    rw [bv64_add_right_comm, hc1_wb, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have hok2 : BVWorkspaceOkGen false cfg₂ hdr₂ ab so aw ht lp := {
    hok1 with
    fit := ⟨hc1_av, by
      rw [show (cfg₂.work_base + 128).toNat = (ρ₂.base 2).toNat from congrArg BitVec.toNat hc2_wb]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (hsz2 ▸ hc1_le) _) hfit2_2⟩
    hdr_we := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_we, bv64_add_right_comm]
    hdr_ab := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_ab, bv64_add_right_comm]
    hdr_so := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_so, bv64_add_right_comm]
    hdr_aig := by dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1.hdr_aig]
    hdr_ht := by dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1.hdr_ht]
    hdr_lits := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1.hdr_lits]
    aig_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1.aig_ptr_eq, bv64_add_right_comm]
    ht_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1.ht_ptr_eq, bv64_add_right_comm]
    lits_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1.lits_ptr_eq, bv64_add_right_comm] }
  refine ⟨hok2, ?_⟩
  let D : BVWorkspaceCfg → Mem 64 → Prop := fun c =>
    array (t := i32) (c.work_base + 128) ab ⋆
    (region (c.work_base + BitVec.ofNat 64 (128 + 4 * c.n_vars)) (c.atom_bytes - 4 * c.n_vars) ⋆
    (array (t := i32) (c.work_base + BitVec.ofNat 64 (128 + c.atom_bytes)) so ⋆
    (region (c.work_base + BitVec.ofNat 64 (128 + c.atom_bytes + 4 * c.n_nodes))
      (c.slice_bytes - 4 * c.n_nodes) ⋆
    (array64 c.aig_ptr aw ⋆
    (array (t := i32) c.ht_ptr ht ⋆
    (array (t := i32) c.lits_ptr lp ⋆
    region (c.lits_ptr + BitVec.ofNat 64 (4 * c.lits_cap)) (c.lits_bytes - 4 * c.lits_cap)))))))
  have hm1_d : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ D cfg₁) m₁ := by
    rw [bvBlastMemAt_rassoc, ← sep_assoc] at hm1; exact hm1
  have hS_sz2 : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
      cfg₁.lits_bytes ≤ ρ₁.size 2 := bvWorkspace_sum_eq hok1 ▸ hc1_le
  have hsz2_64 : ρ₁.size 2 ≤ 2 ^ 64 := Nat.le_of_lt (nat_le_of_add_lt hfit1_2)
  have hP4 : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots ≤
      ρ₁.size 2 := Nat.le_trans (Nat.le_add_right _ _) hS_sz2
  have hP3 : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap ≤ ρ₁.size 2 :=
    Nat.le_trans (Nat.le_add_right _ _) hP4
  have hP2 : cfg₁.atom_bytes + cfg₁.slice_bytes ≤ ρ₁.size 2 :=
    Nat.le_trans (Nat.le_add_right _ _) hP3
  have hP1 : cfg₁.atom_bytes ≤ ρ₁.size 2 := Nat.le_trans (Nat.le_add_right _ _) hP2
  have hab_b : i32.bytes * ab.length ≤ ρ₁.size 2 := by
    rw [show i32.bytes * ab.length = 4 * cfg₁.n_vars by rw [hok1.ab_len]; rfl]
    exact Nat.le_trans hok1.atom_align hP1
  have hso_b : cfg₁.atom_bytes + i32.bytes * so.length ≤ ρ₁.size 2 := by
    rw [show i32.bytes * so.length = 4 * cfg₁.n_nodes by rw [hok1.so_len]; rfl]
    exact Nat.le_trans (Nat.add_le_add_left hok1.slice_align _) hP2
  have haw_b : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * aw.length ≤ ρ₁.size 2 := by
    rw [hok1.aig_len_eq]; exact hP3
  have hht_b : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap +
      i32.bytes * ht.length ≤ ρ₁.size 2 := by
    rw [show i32.bytes * ht.length = 4 * cfg₁.ht_slots by rw [hok1.ht_len]; rfl]; exact hP4
  have hlp_b : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
      i32.bytes * lp.length ≤ ρ₁.size 2 := by
    rw [show i32.bytes * lp.length = 4 * cfg₁.lits_cap by rw [hok1.lits_len]; rfl]
    exact Nat.le_trans (Nat.add_le_add_left hok1.lits_fit _) hS_sz2
  have hD_dom : ∀ mD, D cfg₁ mD → ∀ p ∈ mD, inRegion ρ₁ 2 p := by
    intro mD hmD
    have hwb1 : cfg₁.work_base + BitVec.ofNat 64 (128 + 4 * cfg₁.n_vars) =
        ρ₁.base 2 + BitVec.ofNat 64 (4 * cfg₁.n_vars) := by rw [bv64_add_128_ofNat, hc1_wb]
    have hwb2 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes) =
        ρ₁.base 2 + BitVec.ofNat 64 cfg₁.atom_bytes := by rw [bv64_add_128_ofNat, hc1_wb]
    have hwb3 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes + 4 * cfg₁.n_nodes) =
        ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + 4 * cfg₁.n_nodes) := by
      rw [Nat.add_assoc 128, bv64_add_128_ofNat, hc1_wb]
    have hwb4 : cfg₁.aig_ptr =
        ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes) := by
      rw [hok1.aig_ptr_eq, Nat.add_assoc 128, bv64_add_128_ofNat, hc1_wb]
    have hwb5 : cfg₁.ht_ptr =
        ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap) := by
      rw [hok1.ht_ptr_eq, hwb4, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hwb6 : cfg₁.lits_ptr = ρ₁.base 2 + BitVec.ofNat 64
        (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots) := by
      rw [hok1.lits_ptr_eq, hwb5, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hwb7 : cfg₁.lits_ptr + BitVec.ofNat 64 (4 * cfg₁.lits_cap) = ρ₁.base 2 + BitVec.ofNat 64
        (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
          4 * cfg₁.lits_cap) := by
      rw [hwb6, BitVec.add_assoc, ← BitVec.ofNat_add]
    dsimp only [D] at hmD; simp only [sep_iff] at hmD
    rcases hmD with ⟨m_ab, m_rest1, rfl, _, hm_ab, m_ap, m_rest2, rfl, _, hm_ap,
      m_so, m_rest3, rfl, _, hm_so, m_sp, m_rest4, rfl, _, hm_sp,
      m_aw, m_rest5, rfl, _, hm_aw, m_ht, m_rest6, rfl, _, hm_ht,
      m_lp, m_lpad, rfl, _, hm_lp, hm_lpad⟩
    intro p hp; simp only [union_eq, mem_union_iff] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
    · exact array_subset_inRegion (t := i32)
        ⟨0, by rw [Nat.zero_add]; exact hab_b, by simp [hc1_wb]⟩
        (Nat.le_trans hab_b hsz2_64) hm_ab p hp
    · exact region_subset_inRegion
        ⟨4 * cfg₁.n_vars, by rw [Nat.add_sub_of_le hok1.atom_align]; exact hP1, hwb1⟩ hm_ap p hp
    · exact array_subset_inRegion (t := i32) ⟨cfg₁.atom_bytes, hso_b, hwb2⟩
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hso_b hsz2_64)) hm_so p hp
    · exact region_subset_inRegion ⟨cfg₁.atom_bytes + 4 * cfg₁.n_nodes,
        by rw [nat_add_sub_le_eq hok1.slice_align]; exact hP2, hwb3⟩ hm_sp p hp
    · exact array64_subset_inRegion ⟨cfg₁.atom_bytes + cfg₁.slice_bytes, haw_b, hwb4⟩
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans haw_b hsz2_64)) hm_aw p hp
    · exact array_subset_inRegion (t := i32)
        ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap, hht_b, hwb5⟩
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hht_b hsz2_64)) hm_ht p hp
    · exact array_subset_inRegion (t := i32)
        ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots, hlp_b, hwb6⟩
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hlp_b hsz2_64)) hm_lp p hp
    · exact region_subset_inRegion
        ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
          4 * cfg₁.lits_cap, by rw [nat_add_sub_le_eq hok1.lits_fit]; exact hS_sz2, hwb7⟩
        hm_lpad p hp
  have hD_sh : ∀ b₁ b₂, MemShift δ₂ b₁ b₂ → D cfg₁ b₁ → D cfg₂ b₂ := fun b₁ b₂ hsh hb1 => by
    dsimp only [D] at hb1 ⊢
    have h64 : ∀ n, n ≤ ρ₁.size 2 → n ≤ 2 ^ 64 := fun _ h => Nat.le_trans h hsz2_64
    have hd1 := MemShift.sep hsh
      (fun _ _ h => h.array (t := i32) (h64 _ hab_b))
      (fun _ _ h => MemShift.sep h
        (fun _ _ h => h.region (h64 _ (Nat.le_trans (Nat.sub_le _ _) hP1)))
        (fun _ _ h => MemShift.sep h
          (fun _ _ h => h.array (t := i32) (h64 _ (Nat.le_trans (Nat.le_add_left _ _) hso_b)))
          (fun _ _ h => MemShift.sep h
            (fun _ _ h => h.region (h64 _ (Nat.le_trans (Nat.sub_le _ _)
              (Nat.le_trans (Nat.le_add_left _ _) hP2))))
            (fun _ _ h => MemShift.sep h
              (fun _ _ h => h.array64 (h64 _ (Nat.le_trans (Nat.le_add_left _ _) haw_b)))
              (fun _ _ h => MemShift.sep h
                (fun _ _ h => h.array (t := i32)
                  (h64 _ (Nat.le_trans (Nat.le_add_left _ _) hht_b)))
                (fun _ _ h => MemShift.sep h
                  (fun _ _ h => h.array (t := i32)
                    (h64 _ (Nat.le_trans (Nat.le_add_left _ _) hlp_b)))
                  (fun _ _ h => h.region (h64 _ (Nat.le_trans (Nat.sub_le _ _)
                    (Nat.le_trans (Nat.le_add_left _ _) hS_sz2)))))))))) hb1
    simpa only [cfg₂, relocateBVWorkspaceCfg, bv64_add_right_comm] using hd1
  have htr : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆ D cfg₂) m₂ :=
    memRel_3region_transfer hmc hvp hsz1 hm
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
      hD_dom
      (fun _ _ h hb => by
        simpa [Placement.base_add_delta] using h.bytes_shift
          (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hp_len (Nat.le_add_left _ _)) hfit1_0))
          hb)
      hD_sh hm1_d
  rw [bvBlastMemAt_rassoc, ← sep_assoc]
  exact htr

/-! ## 2. `bv_init_workspace` Carve Relocation (`bv_init_workspace_carve_reloc`) -/

private theorem bvInitOutDataBytes_length {progBytes initBytes : List UInt8} {avail : Nat}
    {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    (hinit : initBytes.length = avail)
    (hnv : cfg.n_vars = u32At progBytes 2) (hnn : cfg.n_nodes = u32At progBytes 3)
    (haa : 4 * cfg.n_vars ≤ cfg.atom_bytes) (hsa : 4 * cfg.n_nodes ≤ cfg.slice_bytes)
    (hlf : 4 * cfg.lits_cap ≤ cfg.lits_bytes)
    (htot : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
      4 * cfg.ht_slots + cfg.lits_bytes = avail)
    (hex : bvInitCfgExact progBytes avail cfg hdr) :
    (bvInitOutDataBytes progBytes avail initBytes).length = avail - 128 := by
  rcases hex with ⟨ha, hs, hac, hht, hlc, hlb, _⟩
  unfold bvInitOutDataBytes
  dsimp only
  have hbytes32 : i32.bytes = 4 := rfl
  have hab_len : (bvInitAtomBases progBytes (u32At progBytes 2)).length = u32At progBytes 2 := by
    simp [bvInitAtomBases]
  have hht_len : (List.replicate (bvInitHtSlotsLoop (avail -
      (128 + align8 (4 * u32At progBytes 2) + align8 (4 * u32At progBytes 3))) 1) 0#32).length =
      cfg.ht_slots := by rw [List.length_replicate, hht]
  simp only [List.length_append, bytesOf_length, List.length_take, List.length_drop, hbytes32,
    hab_len, hinit, hht_len]
  rw [← hlc, ← hht, ← hac, ← hs, ← ha, ← hnn, ← hnv]
  have h5 : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots +
      4 * cfg.lits_cap ≤ avail :=
    htot ▸ Nat.add_le_add_left hlf _
  have h4 : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap ≤ avail :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) h5)
  have h3 : 128 + cfg.atom_bytes + cfg.slice_bytes ≤ avail :=
    Nat.le_trans (Nat.le_add_right _ _) h4
  have h2 : 128 + cfg.atom_bytes ≤ avail := Nat.le_trans (Nat.le_add_right _ _) h3
  rw [nat_min_sub_of_add_le (by rw [nat_add_sub_le_eq haa]; exact h2),
    nat_min_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left hsa _) h3),
    nat_min_sub_of_add_le (by rw [nat_add_sub_le_eq hsa]; exact h3),
    nat_min_sub_of_add_le h4,
    nat_min_sub_of_add_le h5]
  rw [Nat.add_sub_of_le haa, nat_add_sub_le_eq hsa]
  simp only [Nat.add_assoc] at h5
  simpa only [Nat.add_assoc] using nat_add_sub_add_cancel h5

public theorem bv_init_workspace_sub_bytes {progPtr workBase dataBase : BitVec 64}
    {avail : Nat} {progBytes workInit : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {m : Mem 64}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hdb_eq : workBase + 128#64 = dataBase)
    (hinit_len : workInit.length = avail)
    (hm : (bytes progPtr progBytes ⋆ bytes workBase workInit) m) :
    ∃ (fuel : Nat) (ret : Bool) (m' : Mem 64),
      interpFn bbCoreModule fuel (Driver.fns[5])
        ⟨workBase, workBase, BitVec.ofNat 64 avail, progPtr, ()⟩ m = .ok (ret, ()) m' ∧
      (ret = true ↔ bvInitFitsCond progBytes avail) ∧
      (ret = false → m' = m) ∧
      (ret = true →
        ∃ (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
          (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
          (htSlots litsPool : List (BitVec 32)),
          cfg.work_base = workBase ∧
          cfg.avail = avail ∧
          hdr.work_base = workBase ∧
          hdr.oom = 0#32 ∧
          BlastEvalInvGen false cfg progPtr progBytes vars cwords nodes prog hdr
            ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩
            atomBases sliceOffs aigWords htSlots litsPool 0 ∧
          (bytes progPtr progBytes ⋆
            bvBlastMemAt workBase cfg hdr atomBases sliceOffs aigWords htSlots litsPool) m' ∧
          128 ≤ avail ∧
          bvInitCfgExact progBytes avail cfg hdr ∧
          (bytes progPtr progBytes ⋆ bvHdrMem workBase hdr ⋆
            bytes dataBase (bvInitOutDataBytes progBytes avail workInit)) m') := by
  have hRead := env_ofModule_bbCore_has_row
    (e := ⟨"bv_read_u32", [i64, i64], [i32], bvReadU32Spec, true⟩)
    (by simp [bbCoreSpecTable, Spec.Validate.specs]) (fun _ _ _ _ _ h => h)
  have hCount := env_ofModule_bbCore_has_row
    (e := ⟨"bv_count_atoms", [i64, i32], [i64], bvCountAtomsSpec, true⟩)
    (by simp [bbCoreSpecTable, Spec.Validate.specs]) (fun _ _ _ _ _ h => h)
  have hAigInit := env_ofModule_bbCore_has_row
    (e := ⟨"bv_aig_init", [i64, i64, i32, i64, i32, i32], [], bvAigInitSpec, true⟩)
    (by simp [bbCoreSpecTable, Spec.Aig.specs]) (fun _ _ _ _ _ h => h)
  have hav_bv : (BitVec.ofNat 64 avail).toNat = avail := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_le_of_add_lt hwb_fit)]
  have hm' : (bytes progPtr progBytes ⋆ bytes workBase workInit ⋆ emp) m := by
    rw [sep_emp]; exact hm
  have hwp : Func.wp (Env.ofModule bbCoreModule bbCoreAtEnv) Driver.bv_init_workspace_body
      ⟨workBase, workBase, BitVec.ofNat 64 avail, progPtr, ()⟩ m
      (fun r m' =>
        (r.1 = true ↔ bvInitFitsCond progBytes avail) ∧
        (r.1 = false → m' = m) ∧
        (r.1 = true →
          ∃ (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
            (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
            (htSlots litsPool : List (BitVec 32)),
            cfg.work_base = workBase ∧
            cfg.avail = avail ∧
            hdr.work_base = workBase ∧
            hdr.oom = 0#32 ∧
            BlastEvalInvGen false cfg progPtr progBytes vars cwords nodes prog hdr
              ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩
              atomBases sliceOffs aigWords htSlots litsPool 0 ∧
            (bytes progPtr progBytes ⋆
              bvBlastMemAt workBase cfg hdr atomBases sliceOffs aigWords htSlots litsPool) m' ∧
            128 ≤ avail ∧
            bvInitCfgExact progBytes avail cfg hdr ∧
            (bytes progPtr progBytes ⋆ bvHdrMem workBase hdr ⋆
              bytes dataBase (bvInitOutDataBytes progBytes avail workInit)) m'))
      (fun _ _ _ _ => False) := by
    refine bv_init_workspace_bytes_wp (Env.ofModule bbCoreModule bbCoreAtEnv)
      hRead hCount hAigInit workBase (BitVec.ofNat 64 avail) progPtr progBytes workInit
      vars cwords nodes prog emp m _ _ hp hprog_fit (by rw [hav_bv]; exact hwb_fit)
      (by rw [hav_bv]; exact hinit_len) hm' ?_ ?_
    · intro hfits cfg hdr ab so aw ht lp m' hwb hav hoom hinv hm_b h128 hex hm_out
      rw [hav_bv] at hfits hav h128 hex hm_out
      have hhdr_wb : hdr.work_base = workBase := hwb ▸ hinv.ws_ok.hdr_wb
      refine ⟨⟨fun _ => hfits, fun _ => rfl⟩, (fun hf => by cases hf), fun _ => ?_⟩
      refine ⟨cfg, hdr, ab, so, aw, ht, lp, hwb, hav, hhdr_wb, hoom, hinv.toUnpinned, ?_,
        h128, hex, ?_⟩
      · change (bytes progPtr progBytes ⋆ bvBlastMemAt cfg.work_base cfg hdr ab so aw ht lp ⋆
          emp) m' at hm_b
        rw [hwb, sep_emp] at hm_b; exact hm_b
      · rw [hdb_eq, sep_emp] at hm_out; exact hm_out
    · intro hnf
      rw [hav_bv] at hnf
      exact ⟨⟨(fun h => by cases h), fun hf => absurd hf hnf⟩, fun _ => rfl, (fun h => by cases h)⟩
  obtain ⟨fuel, res, m', hrun, hq⟩ := env_ofModule_bbCore_interpFn mem_bbCore_initWorkspace hwp
  rcases res with ⟨ret, ⟨⟩⟩
  exact ⟨fuel, ret, m', hrun, hq⟩

private theorem bv_init_workspace_hdr_reloc {ρ₁ ρ₂ : Placement}
    {progBytes : List UInt8} {avail : Nat}
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2)
    (hav1 : avail = 128 + ρ₁.size 2)
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr}
    {cfg₁ cfg₂ : BVWorkspaceCfg} {hdr₁ hdr₂ : BVHdrState}
    {ab₁ so₁ ab₂ so₂ : List (BitVec 32)} {aw₁ aw₂ : List (BitVec 64)}
    {ht₁ lp₁ ht₂ lp₂ : List (BitVec 32)}
    (hc1_wb : cfg₁.work_base = ρ₁.base 1) (hc1_av : cfg₁.avail = avail)
    (hhwb1 : hdr₁.work_base = ρ₁.base 1) (hoom1 : hdr₁.oom = 0#32)
    (hinv1 : BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁
      ⟨countAtoms progBytes cfg₁.n_vars - 1, #[]⟩ ab₁ so₁ aw₁ ht₁ lp₁ 0)
    (hex1 : bvInitCfgExact progBytes avail cfg₁ hdr₁)
    (hc2_wb : cfg₂.work_base = ρ₂.base 1) (hc2_av : cfg₂.avail = avail)
    (hhwb2 : hdr₂.work_base = ρ₂.base 1) (hoom2 : hdr₂.oom = 0#32)
    (hinv2 : BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂
      ⟨countAtoms progBytes cfg₂.n_vars - 1, #[]⟩ ab₂ so₂ aw₂ ht₂ lp₂ 0)
    (hex2 : bvInitCfgExact progBytes avail cfg₂ hdr₂) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    hdr₂ = relocateBVHdr hdr₁ δ₀ δ₁ δ₂ ∧
    cfg₂ = relocateBVWorkspaceCfg cfg₁ δ₂ ∧
    BVHdrPtrsValid (.optPtr 2 true) ρ₁ hdr₁ := by
  intro δ₀ δ₁ δ₂
  have hok1 := hinv1.ws_ok; have hok2 := hinv2.ws_ok
  have hd_12 : ρ₁.base 2 + δ₂ = ρ₂.base 2 := Placement.base_add_delta ρ₁ ρ₂ 2
  have hd_10 : ρ₁.base 0 + δ₀ = ρ₂.base 0 := Placement.base_add_delta ρ₁ ρ₂ 0
  have hd_11 : ρ₁.base 1 + δ₁ = ρ₂.base 1 := Placement.base_add_delta ρ₁ ρ₂ 1
  rcases hex1 with ⟨ha1, hs1, hac1, hht1, hlc1, hlb1, hmp1, hds1, hll1, hdl1⟩
  rcases hex2 with ⟨ha2, hs2, hac2, hht2, hlc2, hlb2, hmp2, hds2, hll2, hdl2⟩
  have hnv1 := hinv1.nv_eq; have hnv2 := hinv2.nv_eq
  have hnn1 := hinv1.nn_eq; have hnn2 := hinv2.nn_eq
  have hcfg_eq : cfg₂ = relocateBVWorkspaceCfg cfg₁ δ₂ := by
    have hap1 : cfg₁.aig_ptr =
        ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes) := by
      rw [hok1.aig_ptr_eq, hc1_wb, Nat.add_assoc 128, bv64_add_128_ofNat, hwb1]
    have hap2 : cfg₂.aig_ptr =
        ρ₂.base 2 + BitVec.ofNat 64 (cfg₂.atom_bytes + cfg₂.slice_bytes) := by
      rw [hok2.aig_ptr_eq, hc2_wb, Nat.add_assoc 128, bv64_add_128_ofNat, hwb2]
    have hap_rel : cfg₂.aig_ptr = cfg₁.aig_ptr + δ₂ := by
      rw [hap2, hap1, ha2, ha1, hs2, hs1, bv64_add_right_comm, hd_12]
    have hht_rel : cfg₂.ht_ptr = cfg₁.ht_ptr + δ₂ := by
      rw [hok2.ht_ptr_eq, hok1.ht_ptr_eq, hap_rel, hac2, hac1, bv64_add_right_comm]
    have hlp_rel : cfg₂.lits_ptr = cfg₁.lits_ptr + δ₂ := by
      rw [hok2.lits_ptr_eq, hok1.lits_ptr_eq, hht_rel, hht2, hht1, bv64_add_right_comm]
    have hwb_rel : cfg₂.work_base = cfg₁.work_base + δ₂ := by
      have hc : (cfg₁.work_base + δ₂) + 128#64 = cfg₂.work_base + 128#64 := by
        rw [bv64_add_right_comm, hc1_wb, hwb1, hd_12, ← hwb2, hc2_wb]
      simpa only [bv64_add_sub_cancel] using (congrArg (· - 128#64) hc).symm
    cases cfg₁; cases cfg₂
    simp only [relocateBVWorkspaceCfg, BVWorkspaceCfg.mk.injEq]
    exact ⟨hwb_rel, hc2_av.trans hc1_av.symm, hnv2.trans hnv1.symm, hnn2.trans hnn1.symm,
      hac2.trans hac1.symm, hht2.trans hht1.symm, hlc2.trans hlc1.symm, ha2.trans ha1.symm,
      hs2.trans hs1.symm, hap_rel, hht_rel, hlp_rel, hlb2.trans hlb1.symm⟩
  have hhdr_eq : hdr₂ = relocateBVHdr hdr₁ δ₀ δ₁ δ₂ := by
    have hwb_h : hdr₂.work_base = hdr₁.work_base + δ₁ := by rw [hhwb2, hhwb1, hd_11]
    have hwe_h : hdr₂.work_end = hdr₁.work_end + δ₂ := by
      rw [hok2.hdr_we, hok1.hdr_we, hc2_wb, hc1_wb, hc2_av, hc1_av, hav1,
        bv64_add_128_ofNat, bv64_add_128_ofNat, hwb2, hwb1, bv64_add_right_comm, hd_12]
    have hpp_h : hdr₂.prog_ptr = hdr₁.prog_ptr + δ₀ := by
      rw [hinv2.prog_ptr_eq, hinv1.prog_ptr_eq, hd_10]
    have hap_h : hdr₂.aig_ptr = hdr₁.aig_ptr + δ₂ := by
      rw [hok2.hdr_aig, hok1.hdr_aig, hcfg_eq]; rfl
    have hht_h : hdr₂.ht_ptr = hdr₁.ht_ptr + δ₂ := by
      rw [hok2.hdr_ht, hok1.hdr_ht, hcfg_eq]; rfl
    have hab_h : hdr₂.atom_base_ptr = hdr₁.atom_base_ptr + δ₂ := by
      rw [hok2.hdr_ab, hok1.hdr_ab, hc2_wb, hc1_wb,
        show (128 : BitVec 64) = 128#64 from rfl, hwb2, hwb1, hd_12]
    have hso_h : hdr₂.slice_off_ptr = hdr₁.slice_off_ptr + δ₂ := by
      rw [hok2.hdr_so, hok1.hdr_so, hc2_wb, hc1_wb, bv64_add_128_ofNat, bv64_add_128_ofNat,
        hwb2, hwb1, ha2, ha1, bv64_add_right_comm, hd_12]
    have hlp_h : hdr₂.lits_ptr = hdr₁.lits_ptr + δ₂ := by
      rw [hok2.hdr_lits, hok1.hdr_lits, hcfg_eq]; rfl
    have hmp_h : hdr₂.marks_ptr =
        if hdr₁.marks_ptr == 0#64 then 0#64 else hdr₁.marks_ptr + δ₂ := by rw [hmp1, hmp2]; rfl
    have hds_h : hdr₂.dimacs_start =
        if hdr₁.dimacs_start == 0#64 then 0#64 else hdr₁.dimacs_start + δ₂ := by
      rw [hds1, hds2]; rfl
    have hna_h : hdr₂.num_atoms = hdr₁.num_atoms := BitVec.eq_of_toNat_eq <| by
      rw [hinv2.aig_inv.num_atoms_eq, hinv1.aig_inv.num_atoms_eq, hinv2.atoms_eq, hinv1.atoms_eq,
        hnv1, hnv2]
    have hal_h : hdr₂.aig_len = hdr₁.aig_len := BitVec.eq_of_toNat_eq <| by
      rw [hinv2.aig_inv.aig_len_eq, hinv1.aig_inv.aig_len_eq, hinv2.atoms_eq, hinv1.atoms_eq,
        hnv1, hnv2]
    have hnv_h : hdr₂.n_vars = hdr₁.n_vars := hok2.hdr_nv.trans (by rw [hok1.hdr_nv, hnv1, hnv2])
    have hnn_h : hdr₂.n_nodes = hdr₁.n_nodes := hok2.hdr_nn.trans (by rw [hok1.hdr_nn, hnn1, hnn2])
    have hnc_h : hdr₂.n_cwords = hdr₁.n_cwords :=
      BitVec.eq_of_toNat_eq (hinv2.nc_eq.trans hinv1.nc_eq.symm)
    have hrt_h : hdr₂.root_node = hdr₁.root_node :=
      BitVec.eq_of_toNat_eq (hinv2.root_eq.trans hinv1.root_eq.symm)
    have hac_h : hdr₂.aig_cap = hdr₁.aig_cap :=
      hok2.hdr_acap.trans (by rw [hok1.hdr_acap, hac1, hac2])
    have hhtm_h : hdr₂.ht_mask = hdr₁.ht_mask := by
      rw [hok2.hdr_htmask, hok1.hdr_htmask, hht2, hht1]
    have hlc_h : hdr₂.lits_cap = hdr₁.lits_cap :=
      hok2.hdr_lcap.trans (by rw [hok1.hdr_lcap, hlc1, hlc2])
    cases hdr₁; cases hdr₂
    simp only [relocateBVHdr, BVHdrState.mk.injEq]
    exact ⟨hwb_h, hwe_h, hpp_h, hap_h, hht_h, hab_h, hso_h, hlp_h, hmp_h, hds_h,
      hnv_h, hnn_h, hnc_h, hrt_h, hna_h, hal_h, hac_h, hhtm_h, hll2.trans hll1.symm, hlc_h,
      hoom2.trans hoom1.symm, hdl2.trans hdl1.symm⟩
  have hS_eq : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
      cfg₁.lits_bytes = ρ₁.size 2 := by
    rw [bvWorkspace_sum_eq hok1, hc1_av, hav1, Nat.add_sub_cancel_left]
  have hP4 : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots ≤
      ρ₁.size 2 := hS_eq ▸ Nat.le_add_right _ _
  have hP3 : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap ≤ ρ₁.size 2 :=
    Nat.le_trans (Nat.le_add_right _ _) hP4
  have hP2 : cfg₁.atom_bytes + cfg₁.slice_bytes ≤ ρ₁.size 2 :=
    Nat.le_trans (Nat.le_add_right _ _) hP3
  refine ⟨hhdr_eq, hcfg_eq, {
    wb := ⟨0, Nat.zero_le _, by rw [hhwb1]; simp⟩
    we := ⟨ρ₁.size 2, Nat.le_refl _, by
      rw [hok1.hdr_we, hc1_wb, hc1_av, hav1, bv64_add_128_ofNat, hwb1]⟩
    pp := ⟨0, Nat.zero_le _, by rw [hinv1.prog_ptr_eq]; simp⟩
    aig := ⟨cfg₁.atom_bytes + cfg₁.slice_bytes, hP2, by
      rw [hok1.hdr_aig, hok1.aig_ptr_eq, hc1_wb, Nat.add_assoc 128, bv64_add_128_ofNat, hwb1]⟩
    ht := ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap, hP3, by
      rw [hok1.hdr_ht, hok1.ht_ptr_eq, hok1.aig_ptr_eq, hc1_wb, Nat.add_assoc 128,
        bv64_add_128_ofNat, hwb1, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    ab := ⟨0, Nat.zero_le _, by
      rw [hok1.hdr_ab, hc1_wb, show (128 : BitVec 64) = 128#64 from rfl, hwb1]; simp⟩
    so := ⟨cfg₁.atom_bytes, Nat.le_trans (Nat.le_add_right _ _) hP2, by
      rw [hok1.hdr_so, hc1_wb, bv64_add_128_ofNat, hwb1]⟩
    lp := ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots, hP4, by
      rw [hok1.hdr_lits, hok1.lits_ptr_eq, hok1.ht_ptr_eq, hok1.aig_ptr_eq, hc1_wb,
        Nat.add_assoc 128, bv64_add_128_ofNat, hwb1, BitVec.add_assoc, ← BitVec.ofNat_add,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [Nat.add_assoc]⟩
    mp := Or.inl ⟨rfl, hmp1⟩
    ds := Or.inl hds1 }⟩

private theorem bv_carve_work_fit {ρ : Placement} (hV : ValidPlacement bvPreMarkCfg ρ)
    (hsz1 : ρ.size 1 = 128) (hwb : ρ.base 1 + 128#64 = ρ.base 2) :
    (ρ.base 1).toNat + (128 + ρ.size 2) < 2 ^ 64 := by
  have hN : bvPreMarkCfg.numRegions = 3 := rfl
  have hf1 : (ρ.base 1).toNat + 128 < 2 ^ 64 := hsz1 ▸ vp_fit_lt hV (by rw [hN]; decide)
  have hw : (ρ.base 2).toNat = (ρ.base 1).toNat + 128 := by
    rw [← hwb, bv64_add_ofNat_toNat_local hf1]
  rw [← Nat.add_assoc, ← hw]
  exact vp_fit_lt hV (by rw [hN]; decide)

/-- **`bv_init_workspace` Carve Relocation (`bvPreMarkCfg`):**
Given `ParsedBVP1 progBytes`, identical logical inputs `(progBytes, workInit)` at two valid
placements `ρ₁, ρ₂` (`ρ_i.size 1 = 128`, `ρ_i.base 1 + 128#64 = ρ_i.base 2`), `bv_init_workspace`
either returns `false` on both runs without modifying memory, OR returns `true` on both runs
producing `MemRel bvPreMarkCfg ρ₁ ρ₂ m₁' m₂'` with relocated `hdr₂` and `cfg₂`. -/
public theorem bv_init_workspace_carve_reloc {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPreMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2)
    {progBytes workInit : List UInt8}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hinit_len : workInit.length = 128 + ρ₁.size 2)
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {m₁ m₂ : Mem 64}
    (hm₁ : (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1) workInit) m₁)
    (hm₂ : (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1) workInit) m₂) :
    let avail := workInit.length
    ∃ (fuel₁ : Nat) (fuel₂ : Nat) (ret : Bool) (m₁' m₂' : Mem 64),
      interpFn bbCoreModule fuel₁ (Driver.fns[5])
        ⟨ρ₁.base 1, ρ₁.base 1, BitVec.ofNat 64 avail, ρ₁.base 0, ()⟩ m₁ = .ok (ret, ()) m₁' ∧
      interpFn bbCoreModule fuel₂ (Driver.fns[5])
        ⟨ρ₂.base 1, ρ₂.base 1, BitVec.ofNat 64 avail, ρ₂.base 0, ()⟩ m₂ = .ok (ret, ()) m₂' ∧
      (ret = true ↔ bvInitFitsCond progBytes avail) ∧
      (ret = false → m₁' = m₁ ∧ m₂' = m₂) ∧
      (ret = true →
        MemRel bvPreMarkCfg ρ₁ ρ₂ m₁' m₂' ∧
        ∃ (cfg₁ : BVWorkspaceCfg) (hdr₁ : BVHdrState)
          (ab₁ so₁ : List (BitVec 32)) (aw₁ : List (BitVec 64)) (ht₁ lp₁ : List (BitVec 32)),
          let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
          let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
          let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
          cfg₁.work_base = ρ₁.base 1 ∧ cfg₁.avail = avail ∧ hdr₁.oom = 0#32 ∧
          cfg₂.work_base = ρ₂.base 1 ∧ cfg₂.avail = avail ∧ hdr₂.oom = 0#32 ∧
          BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁
            ⟨countAtoms progBytes cfg₁.n_vars - 1, #[]⟩ ab₁ so₁ aw₁ ht₁ lp₁ 0 ∧
          BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂
            ⟨countAtoms progBytes cfg₂.n_vars - 1, #[]⟩ ab₁ so₁ aw₁ ht₁ lp₁ 0 ∧
          (bytes (ρ₁.base 0) progBytes ⋆
            bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁ ab₁ so₁ aw₁ ht₁ lp₁) m₁' ∧
          (bytes (ρ₂.base 0) progBytes ⋆
            bvBlastMemAt (ρ₂.base 1) cfg₂ hdr₂ ab₁ so₁ aw₁ ht₁ lp₁) m₂') := by
  have hN : bvPreMarkCfg.numRegions = 3 := rfl
  have hr0 : 0 < bvPreMarkCfg.numRegions := by rw [hN]; decide
  have hr1 : 1 < bvPreMarkCfg.numRegions := by rw [hN]; decide
  have hr2 : 2 < bvPreMarkCfg.numRegions := by rw [hN]; decide
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 hr0).symm
  have hsz1_2 : ρ₂.size 1 = 128 := (hvp.sameSize 1 hr1).symm.trans hsz1
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 hr2).symm
  have hfit1_0 := vp_fit_lt hvp.valid₁ hr0
  have hfit1_2 := vp_fit_lt hvp.valid₁ hr2
  have hfit2_0 := vp_fit_lt hvp.valid₂ hr0
  obtain ⟨f₁, ret₁, m₁', hr₁, hiff₁, hnf₁, hok₁⟩ := bv_init_workspace_sub_bytes hp
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hp_len _) hfit1_0)
    (bv_carve_work_fit hvp.valid₁ hsz1 hwb1) hwb1 hinit_len hm₁
  obtain ⟨f₂, ret₂, m₂', hr₂, hiff₂, hnf₂, hok₂⟩ := bv_init_workspace_sub_bytes hp
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (hsz0.symm ▸ hp_len) _) hfit2_0)
    (hsz2 ▸ bv_carve_work_fit hvp.valid₂ hsz1_2 hwb2) hwb2 hinit_len hm₂
  rw [← hinit_len] at hr₁ hr₂ hiff₁ hok₁ hiff₂ hok₂
  have hret_eq : ret₁ = ret₂ := by
    cases ret₁ <;> cases ret₂
    · rfl
    · exact False.elim (by have := hiff₂.mp rfl; exact absurd this (fun h => by cases hiff₁.mpr h))
    · exact False.elim (by have := hiff₁.mp rfl; exact absurd this (fun h => by cases hiff₂.mpr h))
    · rfl
  subst hret_eq
  refine ⟨f₁, f₂, ret₁, m₁', m₂', hr₁, hr₂, hiff₁, fun hf => ⟨hnf₁ hf, hnf₂ hf⟩, fun ht => ?_⟩
  obtain ⟨cfg₁, hdr₁, ab₁, so₁, aw₁, ht₁, lp₁, hc1_wb, hc1_av, hhwb1, hoom1, hinv1, hbl1,
    h128_1, hex1, hm_out1⟩ := hok₁ ht
  obtain ⟨cfg₂, hdr₂, ab₂, so₂, aw₂, ht₂, lp₂, hc2_wb, hc2_av, hhwb2, hoom2, hinv2, _, _, hex2,
    hm_out2⟩ := hok₂ ht
  obtain ⟨hhdr_eq, hcfg_eq, hptrs⟩ := bv_init_workspace_hdr_reloc hwb1 hwb2 hinit_len
    hc1_wb hc1_av hhwb1 hoom1 hinv1 hex1 hc2_wb hc2_av hhwb2 hoom2 hinv2 hex2
  let outBs := bvInitOutDataBytes progBytes workInit.length workInit
  have hout_len : outBs.length = ρ₁.size 2 :=
    (bvInitOutDataBytes_length rfl hinv1.nv_eq hinv1.nn_eq hinv1.ws_ok.atom_align
      hinv1.ws_ok.slice_align hinv1.ws_ok.lits_fit
      (by rw [← hc1_av]; exact hinv1.ws_ok.total_eq) hex1).trans
      (by rw [hinit_len, Nat.add_sub_cancel_left])
  have hsp1 := regionPart_3way_eq hvp.valid₁ hN
    (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
    (fun _ h p hp => bvHdrMem_subset_inRegion (Nat.le_of_eq hsz1.symm) h p hp)
    (fun _ h p hp => bytes_subset_inRegion
      ⟨0, by rw [Nat.zero_add]; exact Nat.le_of_eq hout_len, by simp⟩ h p hp)
    hm_out1
  have hsp2 := regionPart_3way_eq hvp.valid₂ hN
    (fun _ h p hp => bytes_subset_inRegion
      ⟨0, by rw [Nat.zero_add, hsz0]; exact hp_len, by simp⟩ h p hp)
    (fun _ h p hp => bvHdrMem_subset_inRegion (Nat.le_of_eq hsz1_2.symm) h p hp)
    (fun _ h p hp => bytes_subset_inRegion
      ⟨0, by rw [Nat.zero_add, hsz2]; exact Nat.le_of_eq hout_len, by simp⟩ h p hp)
    hm_out2
  obtain ⟨hP1, hH1, hD1, hm1_u, hm1_d0, hm1_d12⟩ := hsp1
  obtain ⟨hP2, hH2, hD2, hm2_u, hm2_d0, hm2_d12⟩ := hsp2
  have hmem_rel : MemRel bvPreMarkCfg ρ₁ ρ₂ m₁' m₂' := by
    refine memRel_mk_3region (Or.inl rfl) hvp hsz1
      (fun p hp => (mem_regionPart_iff hvp.valid₁ hr0).mp hp |>.1)
      (fun p hp => (mem_regionPart_iff hvp.valid₂ hr0).mp hp |>.1)
      (fun p hp => (mem_regionPart_iff hvp.valid₁ hr2).mp hp |>.1)
      (fun p hp => (mem_regionPart_iff hvp.valid₂ hr2).mp hp |>.1)
      ?_ ?_ hptrs
      (mem_sep_assoc_3 hm1_u hm1_d0 hm1_d12 rfl hH1 rfl)
      (mem_sep_assoc_3 hm2_u hm2_d0 hm2_d12 rfl (hhdr_eq ▸ hH2) rfl)
    · rw [← hP1, ← hP2]
      exact memShift_bytes_same
        (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hp_len (Nat.le_add_left _ _)) hfit1_0))
    · rw [← hD1, ← hD2]
      exact memShift_bytes_same
        (Nat.le_of_lt (Nat.lt_of_le_of_lt (hout_len.symm ▸ Nat.le_add_left _ _) hfit1_2))
  have ⟨hinv2_tr, hbl2_tr⟩ := memRel_bvBlast_transfer (Or.inl rfl) hvp hsz1 hmem_rel hp_len
    (by rw [hc1_wb, hwb1]) (by rw [hc1_av]; exact h128_1)
    (by rw [hc1_av, hinit_len, Nat.add_sub_cancel_left]; exact Nat.le_refl _) hinv1 hbl1
  exact ⟨hmem_rel, cfg₁, hdr₁, ab₁, so₁, aw₁, ht₁, lp₁, hc1_wb, hc1_av,
    hoom1, hcfg_eq ▸ hc2_wb, hc1_av, hoom1, hinv1, hinv2_tr, hbl1, hbl2_tr⟩

end LeanQbe.T.Examples.Bitblast.DetReloc
