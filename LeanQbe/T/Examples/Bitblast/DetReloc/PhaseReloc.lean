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
import LeanQbe.T.Det.BoundaryTactics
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
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Sat Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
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

/-! ## 1. `bbCoreModule` Membership, Byte/Header Helpers, & `Env.ofModule` Bridges -/

/-- Read a little-endian `u64` word from byte list `bs` at byte offset `off`. -/
@[expose] public def loadWord64LE (bs : List UInt8) (off : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes ((bs.drop off).take 8))

private theorem bbCoreModule_externs : bbCoreModule.externs = [] := rfl
private theorem bbCoreModule_exits : bbCoreModule.exits = [] := rfl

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
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem bv64_sub_toNat_local {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

public theorem bv64_sub_max_contra (w c : BitVec 64)
    (h : ((18446744073709551615 - w).ult c) = true) (hlt : w.toNat + c.toNat < 2 ^ 64) :
    False := by
  have hw := w.isLt
  have hsub : (18446744073709551615 - w).toNat = 2 ^ 64 - 1 - w.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 by simp]; omega)),
      show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 by simp]
  simp only [BitVec.ult, decide_eq_true_eq, hsub] at h
  omega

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
      (by simp [List.length_take_of_le h8, List.length_drop]; omega)
    rw [List.take_append_drop, List.length_take_of_le h8] at he
    exact he
  have hlen8 : (bs.take 8).length = 8 := List.length_take_of_le h8
  let w0 : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes (bs.take 8))
  have htb : Int.toBytes 8 w0.toInt = bs.take 8 := toBytes8_ofInt_ofBytes hlen8
  have hcell0 : bytes a (bs.take 8) = cell64 a w0 := by
    funext f; apply propext
    change (bs.take 8).At a = f ↔ cell (t := i64) a w0 f
    have h1 : cell (t := i64) a w0 = Eq ((Int.toBytes 8 w0.toInt).At a) := by
      funext g
      unfold cell
      rw [show i64.bytes = 8 from rfl, show 8 * 8 = 64 from rfl,
        show (toBits i64 w0 : BitVec 64) = w0 from rfl, BitVec.setWidth_eq]
    rw [h1, htb]
  have hm_cell : (cell64 a w0 ⋆ (bytes (a + 8#64) (bs.drop 8) ⋆ R)) m := by
    rw [hsp] at hm; rw [← hcell0]; exact sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_cell64 v hm_cell
  refine ⟨hok, ?_⟩
  have he2 := Mem.At_append_sep (Int.toBytes 8 v.toInt) (bs.drop 8) a
    (by rw [Int.toBytes_length, List.length_drop]; omega)
  rw [Int.toBytes_length] at he2
  have hc_at : cell64 a v = bytes a (Int.toBytes 8 v.toInt) := by
    funext f; apply propext
    change cell (t := i64) a v f ↔ (Int.toBytes 8 v.toInt).At a = f
    have h1 : cell (t := i64) a v = Eq ((Int.toBytes 8 v.toInt).At a) := by
      funext g
      unfold cell
      rw [show i64.bytes = 8 from rfl, show 8 * 8 = 64 from rfl,
        show (toBits i64 v : BitVec 64) = v from rfl, BitVec.setWidth_eq]
    rw [h1]
  rw [hc_at] at hm'
  have hm_j : ((bytes a (Int.toBytes 8 v.toInt) ⋆ bytes (a + 8#64) (bs.drop 8)) ⋆ R)
      (storeMem m i64 a v) := sep_cast hm' (by ac_rfl)
  change ((Eq ((Int.toBytes 8 v.toInt).At a) ⋆ Eq ((bs.drop 8).At (a + 8#64))) ⋆ R)
    (storeMem m i64 a v) at hm_j
  rw [← he2] at hm_j
  exact hm_j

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
  have hm' : ((bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  change ((Eq (xs.At a) ⋆ Eq (ys.At (a + BitVec.ofNat 64 xs.length))) ⋆ R) m at hm'
  rw [← he] at hm'
  exact hm'

public theorem mem_sep_assoc_3 {A B C : Mem 64 → Prop} {m a b c : Mem 64}
    (hu : m = a.union (b.union c)) (h0 : a.inter (b.union c) = ∅) (h12 : b.inter c = ∅)
    (ha : A a) (hb : B b) (hc : C c) : (A ⋆ B ⋆ C) m :=
  let h : (A ⋆ (B ⋆ C)) m :=
    sep_iff.mpr ⟨a, b.union c, hu.symm, h0, ha, sep_iff.mpr ⟨b, c, rfl, h12, hb, hc⟩⟩
  sep_cast h (by ac_rfl)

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
  have hbytes32 : i32.bytes = 4 := rfl
  have haa := hok.atom_align; have hsa := hok.slice_align; have hla := hok.lits_fit
  have htot := hok.total_eq; have hfit := hok.fit.2; have h128 := hok.fit.1
  have hab_l := hok.ab_len; have hso_l := hok.so_len; have haw_l := hok.aig_len_eq
  have hht_l := hok.ht_len; have hlp_l := hok.lits_len
  have h0 : (bvHdrMem hp hdr ⋆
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
        (cfg.lits_bytes - 4 * cfg.lits_cap))))))))) m := by
    unfold bvBlastMemAt at hm; exact sep_cast hm (by ac_rfl)
  have r1 : ∀ f, (array (t := i32) cfg.lits_ptr lp ⋆
      region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
        (cfg.lits_bytes - 4 * cfg.lits_cap)) f →
      region cfg.lits_ptr cfg.lits_bytes f := fun f hf => by
    have ha := sep_mono (P' := region cfg.lits_ptr (4 * cfg.lits_cap)) (fun _ h => by
      have h' : array (t := i32) cfg.lits_ptr lp _ := h
      rw [← hbytes32, ← hlp_l]; exact array_to_region (by rw [hbytes32]; omega) h') hf
    rwa [region_merge_eq (n := cfg.lits_bytes) (by omega) (by omega)] at ha
  have r2 : ∀ f, (array (t := i32) cfg.ht_ptr ht ⋆ region cfg.lits_ptr cfg.lits_bytes) f →
      region cfg.ht_ptr (4 * cfg.ht_slots + cfg.lits_bytes) f := fun f hf => by
    have ha := sep_mono (P' := region cfg.ht_ptr (4 * cfg.ht_slots)) (fun _ h => by
      have h' : array (t := i32) cfg.ht_ptr ht _ := h
      rw [← hbytes32, ← hht_l]; exact array_to_region (by rw [hbytes32]; omega) h') hf
    rw [hok.lits_ptr_eq, region_merge_eq (n := 4 * cfg.ht_slots + cfg.lits_bytes) rfl (by omega)]
      at ha
    exact ha
  have r3 : ∀ f, (array64 cfg.aig_ptr aw ⋆
      region cfg.ht_ptr (4 * cfg.ht_slots + cfg.lits_bytes)) f →
      region cfg.aig_ptr (8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes) f := fun f hf => by
    have ha := sep_mono (P' := region cfg.aig_ptr (8 * cfg.aig_cap)) (fun _ h => by
      have h' : array64 cfg.aig_ptr aw _ := h
      rw [← haw_l]; exact array64_to_region (by omega) h') hf
    rw [hok.ht_ptr_eq,
      region_merge_eq (n := 8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes) (by omega)
        (by omega)] at ha
    exact ha
  have r4 : ∀ f, (array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        (cfg.slice_bytes - 4 * cfg.n_nodes)) f →
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) cfg.slice_bytes f :=
    fun f hf => by
      have ha := sep_mono
        (P' := region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) (4 * cfg.n_nodes))
        (fun _ h => by
          have h' : array (t := i32)
              (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so _ := h
          rw [← hbytes32, ← hso_l]; exact array_to_region (by rw [hbytes32]; omega) h') hf
      rw [show cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes) =
        (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) +
          BitVec.ofNat 64 (4 * cfg.n_nodes) from by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        region_merge_eq (n := cfg.slice_bytes) (by omega) (by omega)] at ha
      exact ha
  have r5 : ∀ f, (array (t := i32) (cfg.work_base + 128) ab ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        (cfg.atom_bytes - 4 * cfg.n_vars)) f →
      region (cfg.work_base + 128) cfg.atom_bytes f := fun f hf => by
    have ha := sep_mono (P' := region (cfg.work_base + 128) (4 * cfg.n_vars)) (fun _ h => by
      have h' : array (t := i32) (cfg.work_base + 128) ab _ := h
      rw [← hbytes32, ← hab_l]; exact array_to_region (by rw [hbytes32]; omega) h') hf
    rw [show cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars) =
      (cfg.work_base + 128) + BitVec.ofNat 64 (4 * cfg.n_vars) from by
        rw [show (cfg.work_base + 128 : BitVec 64) = cfg.work_base + BitVec.ofNat 64 128 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add],
      region_merge_eq (n := cfg.atom_bytes) (by omega) (by omega)] at ha
    exact ha
  have h1 := sep_mono_r (fun _ h => sep_mono_r (fun _ h => sep_mono_r (fun _ h =>
    sep_mono_r (fun _ h => sep_mono_r (fun _ h => sep_mono_r (fun _ h =>
      sep_mono_r r1 h) h) h) h) h) h) h0
  have h2 := sep_mono_r (fun _ h => sep_mono_r (fun _ h => sep_mono_r (fun _ h =>
    sep_mono_r (fun _ h => sep_mono_r (fun _ h => sep_mono_r r2 h) h) h) h) h) h1
  have h3 := sep_mono_r (fun _ h => sep_mono_r (fun _ h => sep_mono_r (fun _ h =>
    sep_mono_r (fun _ h => sep_mono_r r3 h) h) h) h) h2
  have h4 : (bvHdrMem hp hdr ⋆
      (region (cfg.work_base + 128) cfg.atom_bytes ⋆
       (region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) cfg.slice_bytes ⋆
        region cfg.aig_ptr (8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes)))) m := by
    have h4b := sep_mono_r (fun _ h => sep_mono_r (fun _ h => sep_mono_r
      (fun _ hf => sep_mono r4 (by rwa [← sep_assoc] at hf)) h) h) h3
    exact sep_mono_r (fun _ hf => sep_mono r5 (by rwa [← sep_assoc] at hf)) h4b
  have h5 : (region (cfg.work_base + 128) (cfg.avail - 128) ⋆ bvHdrMem hp hdr) m := by
    have ha : (bvHdrMem hp hdr ⋆
        (region (cfg.work_base + 128) cfg.atom_bytes ⋆
         region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
           (cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes))) m := by
      refine sep_mono_r (fun _ h => sep_mono_r (fun f hf => ?_) h) h4
      rw [hok.aig_ptr_eq,
        show cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + cfg.slice_bytes) =
          (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) +
            BitVec.ofNat 64 cfg.slice_bytes from by rw [BitVec.ofNat_add, ← BitVec.add_assoc],
        region_merge_eq (n := cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes)
          (by omega) (by omega)] at hf
      exact hf
    have hb : (bvHdrMem hp hdr ⋆ region (cfg.work_base + 128) (cfg.avail - 128)) m := by
      refine sep_mono_r (fun f hf => ?_) ha
      rw [show cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes) =
        (cfg.work_base + 128) + BitVec.ofNat 64 cfg.atom_bytes from by
          rw [show (cfg.work_base + 128 : BitVec 64) = cfg.work_base + BitVec.ofNat 64 128 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add],
        region_merge_eq (n := cfg.avail - 128) (by omega) (by omega)] at hf
      exact hf
    rwa [sep_comm] at hb
  obtain ⟨dataBs, hlen, hm_b⟩ := region_sep_elim h5
  exact ⟨dataBs, hlen, by framecalc using hm_b⟩

private theorem bvCoiMemDataAt_to_region_bytes {hp dataBase aigPtr marksPtr : BitVec 64}
    {dataAvail : Nat} {hdr : BVHdrState} {aigUsed : List (BitVec 64)} {marks : List UInt8}
    {m : Mem 64}
    (hfit : dataBase.toNat + dataAvail < 2 ^ 64)
    (haig_ge : dataBase.toNat ≤ aigPtr.toNat)
    (hmptr : marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr.toNat + 8 * aigUsed.length + marks.length ≤ dataBase.toNat + dataAvail)
    (hm : bvCoiMemDataAt hp dataBase aigPtr marksPtr dataAvail hdr aigUsed marks m) :
    ∃ dataBs : List UInt8, dataBs.length = dataAvail ∧
      (bvHdrMem hp hdr ⋆ bytes dataBase dataBs) m := by
  have h8len : 8 * aigUsed.length < 2 ^ 64 := by omega
  let offA := aigPtr.toNat - dataBase.toNat
  have hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length := by
    rw [hmptr, bv64_add_ofNat_toNat_local (by omega)]
  have haig_eq : aigPtr = dataBase + BitVec.ofNat 64 offA := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat_toNat_local (by omega)]; omega
  have hm1 : (bvHdrMem hp hdr ⋆
      (region dataBase offA ⋆
       (array64 aigPtr aigUsed ⋆
        (bytes marksPtr marks ⋆
         region (marksPtr + BitVec.ofNat 64 marks.length)
           (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length)))))) m := by
    unfold bvCoiMemDataAt at hm; exact sep_cast hm (by ac_rfl)
  have r1 : ∀ f, (bytes marksPtr marks ⋆
      region (marksPtr + BitVec.ofNat 64 marks.length)
        (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))) f →
      region marksPtr (dataBase.toNat + dataAvail - marksPtr.toNat) f := fun f hf => by
    have ha := sep_mono (P' := region marksPtr marks.length) (fun _ h => bytes_to_region h) hf
    rw [region_merge_eq (n := dataBase.toNat + dataAvail - marksPtr.toNat) (by omega) (by omega)]
      at ha
    exact ha
  have r2 : ∀ f, (array64 aigPtr aigUsed ⋆
      region marksPtr (dataBase.toNat + dataAvail - marksPtr.toNat)) f →
      region aigPtr (dataBase.toNat + dataAvail - aigPtr.toNat) f := fun f hf => by
    have ha := sep_mono (P' := region aigPtr (8 * aigUsed.length))
      (fun _ h => array64_to_region (by omega) h) hf
    rw [hmptr, region_merge_eq (n := dataBase.toNat + dataAvail - aigPtr.toNat)
      (by rw [← hmptr, hmptr_nat]; omega) (by omega)] at ha
    exact ha
  have r3 : ∀ f, (region dataBase offA ⋆
      region aigPtr (dataBase.toNat + dataAvail - aigPtr.toNat)) f →
      region dataBase dataAvail f := fun f hf => by
    have hf' : (region dataBase offA ⋆
        region (dataBase + BitVec.ofNat 64 offA) (dataAvail - offA)) f := by
      have hlen_eq : dataBase.toNat + dataAvail - aigPtr.toNat = dataAvail - offA := by omega
      rw [← haig_eq, ← hlen_eq]; exact hf
    exact (congrFun (region_merge_eq (n := dataAvail) (by omega) (by omega)) f).mp hf'
  have h1 := sep_mono_r (fun _ h => sep_mono_r (fun _ h => sep_mono_r r1 h) h) hm1
  have h2 := sep_mono_r (fun _ h => sep_mono_r r2 h) h1
  have h3 := sep_mono_r r3 h2
  have h4 : (region dataBase dataAvail ⋆ bvHdrMem hp hdr) m := sep_cast h3 (by ac_rfl)
  obtain ⟨dataBs, hlen, hm_b⟩ := region_sep_elim h4
  exact ⟨dataBs, hlen, by framecalc using hm_b⟩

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
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (by rw [hN]; omega)).symm
  have htot := hok1.total_eq
  have hfit1_2 := hvp.valid₁.fits 2 (by rw [hN]; omega)
  have hfit2_2 := hvp.valid₂.fits 2 (by rw [hN]; omega)
  have hc2_wb : cfg₂.work_base + 128#64 = ρ₂.base 2 := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg]
    rw [bv64_add_right_comm, hc1_wb, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have hc2_wb_nat : (cfg₂.work_base + 128#64).toNat = (ρ₂.base 2).toNat :=
    congrArg BitVec.toNat hc2_wb
  have hok2 : BVWorkspaceOkGen false cfg₂ hdr₂ ab so aw ht lp := {
    fit := ⟨hc1_av, by
      rw [show (cfg₂.work_base + 128).toNat = (cfg₂.work_base + 128#64).toNat from rfl, hc2_wb_nat]
      dsimp only [cfg₂, relocateBVWorkspaceCfg]
      omega⟩
    hdr_wb := trivial
    hdr_we := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_we, bv64_add_right_comm]
    hdr_ab := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_ab, bv64_add_right_comm]
    hdr_so := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_so, bv64_add_right_comm]
    hdr_aig := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1.hdr_aig]
    hdr_ht := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1.hdr_ht]
    hdr_lits := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1.hdr_lits]
    hdr_nv := hok1.hdr_nv, hdr_nn := hok1.hdr_nn, hdr_acap := hok1.hdr_acap,
    hdr_htmask := hok1.hdr_htmask, hdr_lcap := hok1.hdr_lcap,
    atom_align := hok1.atom_align, slice_align := hok1.slice_align,
    aig_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1.aig_ptr_eq, bv64_add_right_comm]
    ht_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1.ht_ptr_eq, bv64_add_right_comm]
    lits_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1.lits_ptr_eq, bv64_add_right_comm]
    lits_fit := hok1.lits_fit, total_eq := htot,
    nv_lt := hok1.nv_lt, nn_lt := hok1.nn_lt, acap_lt := hok1.acap_lt,
    ht_pos := hok1.ht_pos, ht_lt := hok1.ht_lt, ht_mask_lt := hok1.ht_mask_lt,
    lcap_lt := hok1.lcap_lt, ab_len := hok1.ab_len, so_len := hok1.so_len,
    aig_len_eq := hok1.aig_len_eq, ht_len := hok1.ht_len, lits_len := hok1.lits_len }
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
    unfold bvBlastMemAt at hm1; dsimp only [D]; exact sep_cast hm1 (by ac_rfl)
  have htr : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆ D cfg₂) m₂ := by
    have hbytes32 : i32.bytes = 4 := rfl
    have hfit1_0 := hvp.valid₁.fits 0 (by rw [hN]; omega)
    have hD_dom : ∀ mD, D cfg₁ mD → ∀ p ∈ mD, inRegion ρ₁ 2 p := by
      intro mD hmD
      have hwb1 : cfg₁.work_base + BitVec.ofNat 64 (128 + 4 * cfg₁.n_vars) =
          ρ₁.base 2 + BitVec.ofNat 64 (4 * cfg₁.n_vars) := by
        rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb2 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes) =
          ρ₁.base 2 + BitVec.ofNat 64 cfg₁.atom_bytes := by
        rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb3 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes + 4 * cfg₁.n_nodes) =
          ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + 4 * cfg₁.n_nodes) := by
        rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have hwb4 : cfg₁.aig_ptr =
          ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes) := by
        rw [hok1.aig_ptr_eq, ← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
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
      have ha_aa := hok1.atom_align; have hs_aa := hok1.slice_align; have hl_aa := hok1.lits_fit
      have hab_l := hok1.ab_len; have hso_l := hok1.so_len; have haw_l := hok1.aig_len_eq
      have hht_l := hok1.ht_len; have hlp_l := hok1.lits_len
      dsimp only [D] at hmD
      simp only [sep_iff] at hmD
      rcases hmD with ⟨m_ab, m_rest1, rfl, _, hm_ab, m_ap, m_rest2, rfl, _, hm_ap,
        m_so, m_rest3, rfl, _, hm_so, m_sp, m_rest4, rfl, _, hm_sp,
        m_aw, m_rest5, rfl, _, hm_aw, m_ht, m_rest6, rfl, _, hm_ht,
        m_lp, m_lpad, rfl, _, hm_lp, hm_lpad⟩
      intro p hp
      simp only [union_eq, mem_union_iff] at hp
      rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
      · exact array_subset_inRegion (t := i32) ⟨0, by rw [hbytes32, hab_l]; omega, by simp [hc1_wb]⟩
          (by rw [hbytes32, hab_l]; omega) hm_ab p hp
      · exact region_subset_inRegion ⟨4 * cfg₁.n_vars, by omega, hwb1⟩ hm_ap p hp
      · exact array_subset_inRegion (t := i32)
          ⟨cfg₁.atom_bytes, by rw [hbytes32, hso_l]; omega, hwb2⟩
          (by rw [hbytes32, hso_l]; omega) hm_so p hp
      · exact region_subset_inRegion ⟨cfg₁.atom_bytes + 4 * cfg₁.n_nodes, by omega, hwb3⟩ hm_sp p hp
      · exact array64_subset_inRegion
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes, by rw [haw_l]; omega, hwb4⟩
          (by rw [haw_l]; omega) hm_aw p hp
      · exact array_subset_inRegion (t := i32)
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap,
            by rw [hbytes32, hht_l]; omega, hwb5⟩
          (by rw [hbytes32, hht_l]; omega) hm_ht p hp
      · exact array_subset_inRegion (t := i32)
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots,
            by rw [hbytes32, hlp_l]; omega, hwb6⟩ (by rw [hbytes32, hlp_l]; omega) hm_lp p hp
      · exact region_subset_inRegion
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
            4 * cfg₁.lits_cap, by omega, hwb7⟩ hm_lpad p hp
    have hD_sh : ∀ b₁ b₂, MemShift δ₂ b₁ b₂ → D cfg₁ b₁ → D cfg₂ b₂ := fun b₁ b₂ hsh hb1 => by
      dsimp only [D] at hb1 ⊢
      have haa := hok1.atom_align; have hsa := hok1.slice_align; have hla := hok1.lits_fit
      have hab_l := hok1.ab_len; have hso_l := hok1.so_len; have haw_l := hok1.aig_len_eq
      have hht_l := hok1.ht_len; have hlp_l := hok1.lits_len
      have hd1 := MemShift.sep hsh
        (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hab_l]; omega))
        (fun _ _ h => MemShift.sep h
          (fun _ _ h => h.region (by omega))
          (fun _ _ h => MemShift.sep h
            (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hso_l]; omega))
            (fun _ _ h => MemShift.sep h
              (fun _ _ h => h.region (by omega))
              (fun _ _ h => MemShift.sep h
                (fun _ _ h => h.array64 (by rw [haw_l]; omega))
                (fun _ _ h => MemShift.sep h
                  (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hht_l]; omega))
                  (fun _ _ h => MemShift.sep h
                    (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hlp_l]; omega))
                    (fun _ _ h => h.region (by omega)))))))) hb1
      simpa only [cfg₂, relocateBVWorkspaceCfg, bv64_add_right_comm] using hd1
    exact memRel_3region_transfer hmc hvp hsz1 hm
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
      hD_dom
      (fun _ _ h hb => by
        simpa [Placement.base_add_delta] using h.bytes_shift (by omega) hb)
      hD_sh hm1_d
  unfold bvBlastMemAt; dsimp only [D] at htr; exact sep_cast htr (by ac_rfl)

/-! ## 2. `bv_init_workspace` Carve Relocation (`bv_init_workspace_carve_reloc`) -/

private theorem bvInitOutDataBytes_length {progBytes initBytes : List UInt8} {avail : Nat}
    {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    (h128 : 128 ≤ avail) (hinit : initBytes.length = avail)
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
      cfg.ht_slots := by
    rw [List.length_replicate, hht]
  simp only [List.length_append, bytesOf_length, List.length_take, List.length_drop, hbytes32,
    hab_len, hinit, hht_len]
  rw [ha, hs, hac, hlb] at htot
  omega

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
    (by simp [bbCoreSpecTable, Spec.Validate.specs]) bvReadU32Spec_xfree
  have hCount := env_ofModule_bbCore_has_row
    (e := ⟨"bv_count_atoms", [i64, i32], [i64], bvCountAtomsSpec, true⟩)
    (by simp [bbCoreSpecTable, Spec.Validate.specs]) bvCountAtomsSpec_xfree
  have hAigInit := env_ofModule_bbCore_has_row
    (e := ⟨"bv_aig_init", [i64, i64, i32, i64, i32, i32], [], bvAigInitSpec, true⟩)
    (by simp [bbCoreSpecTable, Spec.Aig.specs]) bvAigInitSpec_xfree
  have hav_lt64 : avail < 2 ^ 64 := by omega
  have hav_bv : (BitVec.ofNat 64 avail).toNat = avail := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav_lt64]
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
      · change (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ emp) m' at hm_b
        have : bvBlastMem cfg hdr ab so aw ht lp =
            bvBlastMemAt cfg.work_base cfg hdr ab so aw ht lp := rfl
        rw [this, hwb] at hm_b
        rw [sep_emp] at hm_b; exact hm_b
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
  have hd_12 : ρ₁.base 2 + δ₂ = ρ₂.base 2 := by
    rw [show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl, Placement.base_add_delta]
  have hd_10 : ρ₁.base 0 + δ₀ = ρ₂.base 0 := by
    rw [show (δ₀ : BitVec 64) = ρ₁.delta ρ₂ 0 from rfl, Placement.base_add_delta]
  have hd_11 : ρ₁.base 1 + δ₁ = ρ₂.base 1 := by
    rw [show (δ₁ : BitVec 64) = ρ₁.delta ρ₂ 1 from rfl, Placement.base_add_delta]
  have hadd_128 : ∀ (w : BitVec 64) (n : Nat),
      w + BitVec.ofNat 64 (128 + n) = (w + 128#64) + BitVec.ofNat 64 n := fun w n => by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rcases hex1 with ⟨ha1, hs1, hac1, hht1, hlc1, hlb1, hmp1, hds1, hll1, hdl1⟩
  rcases hex2 with ⟨ha2, hs2, hac2, hht2, hlc2, hlb2, hmp2, hds2, hll2, hdl2⟩
  have hnv1 : cfg₁.n_vars = u32At progBytes 2 := hinv1.nv_eq
  have hnv2 : cfg₂.n_vars = u32At progBytes 2 := hinv2.nv_eq
  have hnn1 : cfg₁.n_nodes = u32At progBytes 3 := hinv1.nn_eq
  have hnn2 : cfg₂.n_nodes = u32At progBytes 3 := hinv2.nn_eq
  have hcfg_eq : cfg₂ = relocateBVWorkspaceCfg cfg₁ δ₂ := by
    have hap1 : cfg₁.aig_ptr =
        ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes) := by
      rw [hok1.aig_ptr_eq, hc1_wb, Nat.add_assoc 128, hadd_128, hwb1]
    have hap2 : cfg₂.aig_ptr =
        ρ₂.base 2 + BitVec.ofNat 64 (cfg₂.atom_bytes + cfg₂.slice_bytes) := by
      rw [hok2.aig_ptr_eq, hc2_wb, Nat.add_assoc 128, hadd_128, hwb2]
    have hap_rel : cfg₂.aig_ptr = cfg₁.aig_ptr + δ₂ := by
      rw [hap2, hap1, ha2, ha1, hs2, hs1, bv64_add_right_comm, hd_12]
    have hht_rel : cfg₂.ht_ptr = cfg₁.ht_ptr + δ₂ := by
      rw [hok2.ht_ptr_eq, hok1.ht_ptr_eq, hap_rel, hac2, hac1, bv64_add_right_comm]
    have hlp_rel : cfg₂.lits_ptr = cfg₁.lits_ptr + δ₂ := by
      rw [hok2.lits_ptr_eq, hok1.lits_ptr_eq, hht_rel, hht2, hht1, bv64_add_right_comm]
    have hwb_rel : cfg₂.work_base = cfg₁.work_base + δ₂ := by
      have hc : (cfg₁.work_base + δ₂) + 128#64 = cfg₂.work_base + 128#64 := by
        rw [bv64_add_right_comm, hc1_wb, hwb1, hd_12, ← hwb2, hc2_wb]
      have := congrArg (· - 128#64) hc
      simpa only [bv64_add_sub_cancel] using this.symm
    have hav_eq := hc2_av.trans hc1_av.symm
    have hnv_eq := hnv2.trans hnv1.symm
    have hnn_eq := hnn2.trans hnn1.symm
    have hac_eq := hac2.trans hac1.symm
    have hht_eq := hht2.trans hht1.symm
    have hlc_eq := hlc2.trans hlc1.symm
    have ha_eq := ha2.trans ha1.symm
    have hs_eq := hs2.trans hs1.symm
    have hlb_eq := hlb2.trans hlb1.symm
    cases cfg₁; cases cfg₂
    simp only [relocateBVWorkspaceCfg, BVWorkspaceCfg.mk.injEq]
    exact ⟨hwb_rel, hav_eq, hnv_eq, hnn_eq, hac_eq, hht_eq, hlc_eq, ha_eq, hs_eq,
      hap_rel, hht_rel, hlp_rel, hlb_eq⟩
  have hhdr_eq : hdr₂ = relocateBVHdr hdr₁ δ₀ δ₁ δ₂ := by
    have hwb_h : hdr₂.work_base = hdr₁.work_base + δ₁ := by
      rw [hhwb2, hhwb1, hd_11]
    have hwe_h : hdr₂.work_end = hdr₁.work_end + δ₂ := by
      rw [hok2.hdr_we, hok1.hdr_we, hc2_wb, hc1_wb, hc2_av, hc1_av, hav1, hadd_128, hadd_128,
        hwb2, hwb1, bv64_add_right_comm, hd_12]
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
      rw [hok2.hdr_so, hok1.hdr_so, hc2_wb, hc1_wb, hadd_128, hadd_128, hwb2, hwb1,
        ha2, ha1, bv64_add_right_comm, hd_12]
    have hlp_h : hdr₂.lits_ptr = hdr₁.lits_ptr + δ₂ := by
      rw [hok2.hdr_lits, hok1.hdr_lits, hcfg_eq]; rfl
    have hmp_h : hdr₂.marks_ptr =
        if hdr₁.marks_ptr == 0#64 then 0#64 else hdr₁.marks_ptr + δ₂ := by
      rw [hmp1, hmp2]; rfl
    have hds_h : hdr₂.dimacs_start =
        if hdr₁.dimacs_start == 0#64 then 0#64 else hdr₁.dimacs_start + δ₂ := by
      rw [hds1, hds2]; rfl
    have hna_h : hdr₂.num_atoms = hdr₁.num_atoms := by
      apply BitVec.eq_of_toNat_eq
      rw [hinv2.aig_inv.num_atoms_eq, hinv1.aig_inv.num_atoms_eq, hinv2.atoms_eq, hinv1.atoms_eq,
        hnv1, hnv2]
    have hal_h : hdr₂.aig_len = hdr₁.aig_len := by
      apply BitVec.eq_of_toNat_eq
      rw [hinv2.aig_inv.aig_len_eq, hinv1.aig_inv.aig_len_eq, hinv2.atoms_eq, hinv1.atoms_eq,
        hnv1, hnv2]
    have hhtm_h : hdr₂.ht_mask = hdr₁.ht_mask := by
      rw [hok2.hdr_htmask, hok1.hdr_htmask, hht2, hht1]
    have hnv_h : hdr₂.n_vars = hdr₁.n_vars := hok2.hdr_nv.trans (by rw [hok1.hdr_nv, hnv1, hnv2])
    have hnn_h : hdr₂.n_nodes = hdr₁.n_nodes := hok2.hdr_nn.trans (by rw [hok1.hdr_nn, hnn1, hnn2])
    have hnc_h : hdr₂.n_cwords = hdr₁.n_cwords :=
      BitVec.eq_of_toNat_eq (hinv2.nc_eq.trans hinv1.nc_eq.symm)
    have hrt_h : hdr₂.root_node = hdr₁.root_node :=
      BitVec.eq_of_toNat_eq (hinv2.root_eq.trans hinv1.root_eq.symm)
    have hac_h : hdr₂.aig_cap = hdr₁.aig_cap :=
      hok2.hdr_acap.trans (by rw [hok1.hdr_acap, hac1, hac2])
    have hlc_h : hdr₂.lits_cap = hdr₁.lits_cap :=
      hok2.hdr_lcap.trans (by rw [hok1.hdr_lcap, hlc1, hlc2])
    cases hdr₁; cases hdr₂
    simp only [relocateBVHdr, BVHdrState.mk.injEq]
    exact ⟨hwb_h, hwe_h, hpp_h, hap_h, hht_h, hab_h, hso_h, hlp_h, hmp_h, hds_h,
      hnv_h, hnn_h, hnc_h, hrt_h, hna_h, hal_h, hac_h, hhtm_h, hll2.trans hll1.symm, hlc_h,
      hoom2.trans hoom1.symm, hdl2.trans hdl1.symm⟩
  have hptrs : BVHdrPtrsValid (.optPtr 2 true) ρ₁ hdr₁ := by
    have htot := hok1.total_eq
    have haa := hok1.atom_align; have hsa := hok1.slice_align; have hla := hok1.lits_fit
    have hs2_ge : cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots ≤
        ρ₁.size 2 := by omega
    refine {
      wb := ⟨0, by omega, by rw [hhwb1]; simp⟩
      we := ⟨ρ₁.size 2, Nat.le_refl _, by
        rw [hok1.hdr_we, hc1_wb, hc1_av, hav1, hadd_128, hwb1]⟩
      pp := ⟨0, Nat.zero_le _, by rw [hinv1.prog_ptr_eq]; simp⟩
      aig := ⟨cfg₁.atom_bytes + cfg₁.slice_bytes, by omega, by
        rw [hok1.hdr_aig, hok1.aig_ptr_eq, hc1_wb, Nat.add_assoc 128, hadd_128, hwb1]⟩
      ht := ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap, by omega, by
        rw [hok1.hdr_ht, hok1.ht_ptr_eq, hok1.aig_ptr_eq, hc1_wb, Nat.add_assoc 128, hadd_128,
          hwb1, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      ab := ⟨0, Nat.zero_le _, by
        rw [hok1.hdr_ab, hc1_wb, show (128 : BitVec 64) = 128#64 from rfl, hwb1]; simp⟩
      so := ⟨cfg₁.atom_bytes, by omega, by
        rw [hok1.hdr_so, hc1_wb, hadd_128, hwb1]⟩
      lp := ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots, hs2_ge, by
        rw [hok1.hdr_lits, hok1.lits_ptr_eq, hok1.ht_ptr_eq, hok1.aig_ptr_eq, hc1_wb,
          Nat.add_assoc 128, hadd_128, hwb1, BitVec.add_assoc, ← BitVec.ofNat_add,
          BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [Nat.add_assoc]⟩
      mp := Or.inl ⟨rfl, hmp1⟩
      ds := Or.inl hds1 }
  exact ⟨hhdr_eq, hcfg_eq, hptrs⟩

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
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 (by rw [hN]; omega)).symm
  have hsz1_2 : ρ₂.size 1 = 128 := by rw [← hvp.sameSize 1 (by rw [hN]; omega), hsz1]
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (by rw [hN]; omega)).symm
  have hfit1_0 := hvp.valid₁.fits 0 (by rw [hN]; omega)
  have hfit1_2 := hvp.valid₁.fits 2 (by rw [hN]; omega)
  have hfit2_0 := hvp.valid₂.fits 0 (by rw [hN]; omega)
  have hfit2_2 := hvp.valid₂.fits 2 (by rw [hN]; omega)
  obtain ⟨f₁, ret₁, m₁', hr₁, hiff₁, hnf₁, hok₁⟩ := bv_init_workspace_sub_bytes hp (by omega)
    (by
      have hfit1_1 := hvp.valid₁.fits 1 (by rw [hN]; omega)
      have hw : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 128 := by
        rw [← hwb1, bv64_add_ofNat_toNat_local (by omega)]
      omega)
    hwb1 hinit_len hm₁
  obtain ⟨f₂, ret₂, m₂', hr₂, hiff₂, hnf₂, hok₂⟩ := bv_init_workspace_sub_bytes hp (by omega)
    (by
      have hfit2_1 := hvp.valid₂.fits 1 (by rw [hN]; omega)
      have hw : (ρ₂.base 2).toNat = (ρ₂.base 1).toNat + 128 := by
        rw [← hwb2, bv64_add_ofNat_toNat_local (by omega)]
      omega)
    hwb2 hinit_len hm₂
  rw [← hinit_len] at hr₁ hr₂ hiff₁ hok₁ hiff₂ hok₂
  have hret_eq : ret₁ = ret₂ := by
    cases ret₁ <;> cases ret₂
    · rfl
    · exact False.elim (by have := hiff₂.mp rfl; exact absurd this (fun h => by cases hiff₁.mpr h))
    · exact False.elim (by have := hiff₁.mp rfl; exact absurd this (fun h => by cases hiff₂.mpr h))
    · rfl
  subst hret_eq
  refine ⟨f₁, f₂, ret₁, m₁', m₂', hr₁, hr₂, hiff₁, ?_, ?_⟩
  · intro hf; exact ⟨hnf₁ hf, hnf₂ hf⟩
  · intro ht
    obtain ⟨cfg₁, hdr₁, ab₁, so₁, aw₁, ht₁, lp₁, hc1_wb, hc1_av, hhwb1, hoom1, hinv1, hbl1,
      h128_1, hex1, hm_out1⟩ := hok₁ ht
    obtain ⟨cfg₂, hdr₂, ab₂, so₂, aw₂, ht₂, lp₂, hc2_wb, hc2_av, hhwb2, hoom2, hinv2, _, _, hex2,
      hm_out2⟩ := hok₂ ht
    obtain ⟨hhdr_eq, hcfg_eq, hptrs⟩ := bv_init_workspace_hdr_reloc hwb1 hwb2 hinit_len
      hc1_wb hc1_av hhwb1 hoom1 hinv1 hex1 hc2_wb hc2_av hhwb2 hoom2 hinv2 hex2
    let outBs := bvInitOutDataBytes progBytes workInit.length workInit
    have hout_len : outBs.length = ρ₁.size 2 := by
      have hlen := bvInitOutDataBytes_length h128_1 (rfl : workInit.length = workInit.length)
        hinv1.nv_eq hinv1.nn_eq hinv1.ws_ok.atom_align hinv1.ws_ok.slice_align hinv1.ws_ok.lits_fit
        (by rw [← hc1_av]; exact hinv1.ws_ok.total_eq) hex1
      dsimp only [outBs]; omega
    have hsp1 := regionPart_3way_eq hvp.valid₁ hN
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
      (fun _ h p hp => bvHdrMem_subset_inRegion (by omega) h p hp)
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by dsimp only [outBs] at hout_len; omega, by simp⟩
        h p hp)
      hm_out1
    have hsp2 := regionPart_3way_eq hvp.valid₂ hN
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by omega, by simp⟩ h p hp)
      (fun _ h p hp => bvHdrMem_subset_inRegion (by omega) h p hp)
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by dsimp only [outBs] at hout_len; omega, by simp⟩
        h p hp)
      hm_out2
    obtain ⟨hP1, hH1, hD1, hm1_u, hm1_d0, hm1_d12⟩ := hsp1
    obtain ⟨hP2, hH2, hD2, hm2_u, hm2_d0, hm2_d12⟩ := hsp2
    have hmem_rel : MemRel bvPreMarkCfg ρ₁ ρ₂ m₁' m₂' := by
      have hm1_part := mem_sep_assoc_3 hm1_u hm1_d0 hm1_d12
        (rfl : regionPart ρ₁ 0 m₁' = regionPart ρ₁ 0 m₁') hH1
        (rfl : regionPart ρ₁ 2 m₁' = regionPart ρ₁ 2 m₁')
      have hm2_part := mem_sep_assoc_3 hm2_u hm2_d0 hm2_d12
        (rfl : regionPart ρ₂ 0 m₂' = regionPart ρ₂ 0 m₂') (hhdr_eq ▸ hH2)
        (rfl : regionPart ρ₂ 2 m₂' = regionPart ρ₂ 2 m₂')
      refine memRel_mk_3region (Or.inl rfl) hvp hsz1
        (fun p hp => (mem_regionPart_iff hvp.valid₁ (by rw [hN]; decide)).mp hp |>.1)
        (fun p hp => (mem_regionPart_iff hvp.valid₂ (by rw [hN]; decide)).mp hp |>.1)
        (fun p hp => (mem_regionPart_iff hvp.valid₁ (by rw [hN]; decide)).mp hp |>.1)
        (fun p hp => (mem_regionPart_iff hvp.valid₂ (by rw [hN]; decide)).mp hp |>.1)
        ?_ ?_ hptrs hm1_part hm2_part
      · rw [← hP1, ← hP2]; exact memShift_bytes_same (by omega)
      · rw [← hD1, ← hD2]
        exact memShift_bytes_same (by dsimp only [outBs] at hout_len; rw [hout_len]; omega)
    have ⟨hinv2_tr, hbl2_tr⟩ := memRel_bvBlast_transfer (Or.inl rfl) hvp hsz1 hmem_rel hp_len
      (by rw [hc1_wb, hwb1]) (by rw [hc1_av]; exact h128_1)
      (by rw [hc1_av]; omega) hinv1 hbl1
    refine ⟨hmem_rel, cfg₁, hdr₁, ab₁, so₁, aw₁, ht₁, lp₁, hc1_wb, hc1_av,
      hoom1, ?_, hc1_av, hoom1, hinv1, hinv2_tr, hbl1, hbl2_tr⟩
    rw [← hcfg_eq]; exact hc2_wb

end LeanQbe.T.Examples.Bitblast.DetReloc
