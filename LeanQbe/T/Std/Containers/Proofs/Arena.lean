/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.Arena
public import LeanQbe.T.Std.Containers.Spec.Arena
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proofs for `Arena` (`Std/Containers/Proofs/Arena.lean`)

FrameCalc WP proofs (`framecalc.check true`, `<= std3`) for all `5` bump-arena functions:
1. `c0_arena_init_wp` (`c0ArenaInitSpec`)
2. `c0_arena_alloc_wp` (`c0ArenaAllocSpec`)
3. `c0_arena_mark_wp` (`c0ArenaMarkSpec`)
4. `c0_arena_reset_wp` (`c0ArenaResetSpec`)
5. `c0_arena_free_wp` (`c0ArenaFreeSpec`)
and segment cert `c0ArenaSegCert : SegCert Spec.Slab.allocSpecs c0_arena_fns Spec.Arena.specs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Containers.Proofs.Arena

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Std.Alloc
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Containers.Src.Arena
open LeanQbe.T.Std.Containers.Spec.Arena
open scoped LeanQbe.T.FC

private theorem chunkOwnMem_to_full_region (nxt : BitVec 64) (c : ArenaChunk)
    (hcwf : c.Wf) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (chunkOwnMem nxt c ⋆ region (c.ptr + 32#64) c.used ⋆ R) m) :
    (region c.ptr c.allocCap ⋆ R) m := by
  have ⟨_, _, h32c, huc, _, _, _, hfit⟩ := hcwf
  unfold chunkOwnMem at hm
  let hdr : C0ArenaChunk :=
    { next := nxt, used := BitVec.ofNat 64 c.used,
      cap := BitVec.ofNat 64 c.cap, _pad := c.pad }
  have h1 : (bytes c.ptr hdr.toBytes ⋆
      (region (c.ptr + 32#64) c.used ⋆
       region (c.ptr + BitVec.ofNat 64 (32 + c.used)) (c.allocCap - 32 - c.used) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hlen : hdr.toBytes.length = 32 := C0ArenaChunk.toBytes_length hdr
  have hm1 : (region c.ptr 32 ⋆
      region (c.ptr + BitVec.ofNat 64 32) c.used ⋆
      region (c.ptr + BitVec.ofNat 64 (32 + c.used)) (c.allocCap - 32 - c.used) ⋆ R) m := by
    have h2 : (region c.ptr 32 ⋆
        (region (c.ptr + 32#64) c.used ⋆
         region (c.ptr + BitVec.ofNat 64 (32 + c.used)) (c.allocCap - 32 - c.used) ⋆ R)) m :=
      sep_mono (fun _ hx => by rw [← hlen]; exact bytes_to_region hx) h1
    exact sep_cast h2 (by ac_rfl)
  have hm2 : ((region c.ptr 32 ⋆ region (c.ptr + BitVec.ofNat 64 32) c.used) ⋆
      (region (c.ptr + BitVec.ofNat 64 (32 + c.used)) (c.allocCap - 32 - c.used) ⋆ R)) m :=
    sep_cast hm1 (by ac_rfl)
  rw [region_merge_of_sum (n1 := 32) (n2 := c.used) (n := 32 + c.used) rfl rfl (by omega)] at hm2
  have hm3 : ((region c.ptr (32 + c.used) ⋆
      region (c.ptr + BitVec.ofNat 64 (32 + c.used)) (c.allocCap - 32 - c.used)) ⋆ R) m :=
    sep_cast hm2 (by ac_rfl)
  rw [region_merge_of_sum (n1 := 32 + c.used) (n2 := c.allocCap - 32 - c.used)
    (n := c.allocCap) rfl (by omega) (by omega)] at hm3
  exact hm3

private theorem arenaClampCap_lt {req : BitVec 64} (h : req.toNat < 64) :
    arenaClampCap req = 4096#64 := by
  unfold arenaClampCap
  rw [ite_eq_left (by simp [BitVec.lt_def]; omega)]
  dsimp only
  rw [ite_eq_right (by decide : ¬ 0xFFFFFFFFFFFFFFC0#64 < 4096#64)]
  decide

private theorem arenaClampCap_gt {req : BitVec 64} (h1 : ¬ req.toNat < 64)
    (h2 : 0xFFFFFFFFFFFFFFC0 < req.toNat) :
    arenaClampCap req = 0xFFFFFFFFFFFFFFC0#64 := by
  unfold arenaClampCap
  rw [ite_eq_right (by simp [BitVec.lt_def]; omega)]
  dsimp only
  have hmax : (0xFFFFFFFFFFFFFFC0#64 : BitVec 64).toNat = 0xFFFFFFFFFFFFFFC0 := by decide
  rw [ite_eq_left (by rw [BitVec.lt_def, hmax]; exact h2)]
  decide

private theorem arenaClampCap_mid {req : BitVec 64} (h1 : ¬ req.toNat < 64)
    (h2 : ¬ 0xFFFFFFFFFFFFFFC0 < req.toNat) :
    arenaClampCap req = (req + 15#64) &&& ~~~15#64 := by
  unfold arenaClampCap
  rw [ite_eq_right (by simp [BitVec.lt_def]; omega)]
  dsimp only
  have hmax : (0xFFFFFFFFFFFFFFC0#64 : BitVec 64).toNat = 0xFFFFFFFFFFFFFFC0 := by decide
  rw [ite_eq_right (by rw [BitVec.lt_def, hmax]; exact h2)]

public section

/-- WP soundness proof for `c0_arena_init`. -/
theorem c0_arena_init_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_arena_init.as) (m : Mem 64) (Q : Post c0_arena_init.rs) (X : XPost),
    c0ArenaInitSpec xs m Q X → Func.wp Γ c0_arena_init.body xs m Q X := by
  dsimp [c0_arena_init]
  rintro ⟨a, req, ⟨⟩⟩ m Q X ⟨R, hm_reg, hQ⟩
  have h16 : region a arenaHdrBytes = region a C0Arena.sizeof := rfl
  rw [h16] at hm_reg
  obtain ⟨a0, hm_bytes⟩ := C0Arena.of_region_frame hm_reg
  clear hm_reg h16
  unfold Func.wp c0_arena_init_body
  sym =>
    fsteps
    all_goals ftactic =>
      unfold Arena.At chunksOwnMem chunkHeadPtr
      rw [sep_emp]
      have h64 : @BitVec.toNat 64 64 = 64 := by decide
      have hmax : @BitVec.toNat 64 0xFFFFFFFFFFFFFFC0 = 0xFFFFFFFFFFFFFFC0 := by decide
      simp only [h64, hmax] at *
      first
      | (rw [arenaClampCap_lt (by omega)]; exact ‹(bytes a _ ⋆ R) _›)
      | (rw [arenaClampCap_gt (by omega) (by omega)]; exact ‹(bytes a _ ⋆ R) _›)
      | (rw [arenaClampCap_mid (by omega) (by omega)]; exact ‹(bytes a _ ⋆ R) _›)

private theorem arenaAlignUp_zero : arenaAlignUp 0#64 = 16#64 := rfl

private theorem arenaAlignUp_nz {sz : BitVec 64} (h : sz ≠ 0#64) :
    arenaAlignUp sz = (sz + 15#64) &&& ~~~15#64 := by
  unfold arenaAlignUp
  rw [ite_eq_right h]

/-- WP soundness proof for `c0_arena_alloc`. -/
theorem c0_arena_alloc_wp (Γ : Env) (hMalloc : Γ.Has "c0_malloc" c0MallocSpec) :
    ∀ (xs : Tup Val c0_arena_alloc.as) (m : Mem 64) (Q : Post c0_arena_alloc.rs) (X : XPost),
    c0ArenaAllocSpec xs m Q X → Func.wp Γ c0_arena_alloc.body xs m Q X := by
  dsimp [c0_arena_alloc]
  rintro ⟨h, a, sz, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, chunks, dcap, R, hawf, hm, hQ⟩
  unfold Func.wp c0_arena_alloc_body
  by_cases hmax : arenaMaxAlloc < sz.toNat
  · sym =>
      fsteps
      · ftactic => exact Or.inl ⟨rfl, Or.inl hmax, hm⟩
      all_goals ftactic =>
        simp only [arenaMaxAlloc] at hmax
        have hbv : @BitVec.toNat 64 18446744073709551552 = 18446744073709551552 := by decide
        simp only [hbv] at *
        exact False.elim (by omega)
  · have hsz_le : sz.toNat ≤ arenaMaxAlloc := Nat.le_of_not_lt hmax
    have ⟨hasz_ge, hasz_le, hasz_al, hsz_le_asz⟩ := arenaAlignUp_wf hsz_le
    let asz := arenaAlignUp sz
    have hasz_eq : asz.toNat = (arenaAlignUp sz).toNat := rfl
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hbv : @BitVec.toNat 64 18446744073709551552 = arenaMaxAlloc := by decide
          simp only [hbv] at *
          exact False.elim (by omega)
      · ftactic =>
          refine wp_join_state1 (fun x => x) (fun x m' => x = asz ∧ m' = m) ?_ ?_
          · rintro J x m' ⟨rfl, rfl⟩
            dsimp only [Blocks.get, wp]
            by_cases hcb : Arena.CanBump chunks asz.toNat
            · rcases hcb with ⟨c, rest, rfl, hfit_c⟩
              have hcwf := (hawf.2.1 c List.mem_cons_self).1
              have ⟨hcnz, hcp16, h32c, huc, hu16, hcap16, hacap16, hc_bound⟩ := hcwf
              have hasz_fit : asz.toNat ≤ c.cap - c.used := by simpa [hasz_eq] using hfit_c
              have hasz_al' : asz.toNat % 16 = 0 := by simpa [hasz_eq] using hasz_al
              have hrem_le : c.used + asz.toNat ≤ c.cap := by omega
              have hrem_ac : 32 + c.used + asz.toNat ≤ c.allocCap := by omega
              have h264 : c.allocCap - 32 - c.used ≤ 2 ^ 64 := by omega
              let ptr := c.ptr + BitVec.ofNat 64 (32 + c.used)
              have hsplit_reg :
                  region (c.ptr + BitVec.ofNat 64 (32 + c.used)) (c.allocCap - 32 - c.used) =
                    (region ptr asz.toNat ⋆
                      region (c.ptr + BitVec.ofNat 64 (32 + (c.used + asz.toNat)))
                        (c.allocCap - 32 - (c.used + asz.toNat))) := by
                have hsp := region_split_eq (a := c.ptr + BitVec.ofNat 64 (32 + c.used))
                  (n1 := asz.toNat) (n2 := c.allocCap - 32 - (c.used + asz.toNat))
                  (by omega) h264
                rw [ptr_add_ofNat_assoc,
                  show 32 + c.used + asz.toNat = 32 + (c.used + asz.toNat) by omega] at hsp
                exact hsp
              unfold Arena.At chunksOwnMem chunkHeadPtr chunkOwnMem at hm
              rw [hsplit_reg] at hm
              have hptr_eq : c.ptr + 32#64 + BitVec.ofNat 64 c.used = ptr := by
                dsimp [ptr]
                rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ptr_add_ofNat_assoc]
              have hused_bv : BitVec.ofNat 64 c.used + asz =
                  BitVec.ofNat 64 (c.used + asz.toNat) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              have hptr_ne0 : ptr ≠ 0#64 := by
                intro h0
                have ht := congrArg BitVec.toNat h0
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)] at ht
                have hc_pos : 0 < c.ptr.toNat := by
                  have : c.ptr.toNat ≠ 0 := fun hz =>
                    hcnz (BitVec.eq_of_toNat_eq (by simpa using hz))
                  omega
                rw [BitVec.toNat_ofNat] at ht
                omega
              have hptr_al16 : ptr.toNat % 16 = 0 := by
                dsimp [ptr]
                have h32u : (BitVec.ofNat 64 (32 + c.used)).toNat = 32 + c.used := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hadd : c.ptr.toNat + (BitVec.ofNat 64 (32 + c.used)).toNat < 2 ^ 64 := by
                  omega
                rw [Nat.mod_eq_of_lt hadd, h32u]
                omega
              have hawf' : Arena.Wf (arenaBumpHead (c :: rest) asz.toNat) dcap live := by
                refine ⟨hawf.1, fun d hd => ?_, ?_⟩
                · simp only [arenaBumpHead, List.mem_cons] at hd
                  rcases hd with rfl | ht
                  · exact ⟨⟨hcnz, hcp16, h32c, hrem_le, by dsimp; omega,
                        hcap16, hacap16, hc_bound⟩,
                      (hawf.2.1 c List.mem_cons_self).2⟩
                  · exact hawf.2.1 d (List.mem_cons_of_mem c ht)
                · simpa [arenaBumpHead] using hawf.2.2
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state0 (α := Unit) (fun _ _ => False) (fun J _ _ hF => hF.elim) ?_
                  intro J hJ
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic =>
                      first
                      | exact False.elim (hcnz (‹c.ptr = 0›.trans rfl))
                      | exact False.elim (by
                          have h1 : (BitVec.ofNat 64 c.used).toNat = c.used := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          have h2 : (BitVec.ofNat 64 c.cap).toNat = c.cap := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          have h3 : (BitVec.ofNat 64 c.cap - BitVec.ofNat 64 c.used).toNat =
                              c.cap - c.used := by
                            rw [BitVec.toNat_sub, h1, h2]; omega
                          omega)
                      | exact Or.inr ⟨hsz_le, by simpa [hptr_eq] using hptr_ne0,
                          by simpa [hptr_eq] using hptr_al16, hsz_le_asz,
                          arenaBumpHead (c :: rest) asz.toNat, live, hawf',
                          Or.inl ⟨rfl, rfl, c, rest, rfl, hfit_c, hptr_eq⟩,
                          fun _ _ => rfl, by
                            unfold Arena.At chunksOwnMem arenaBumpHead chunkHeadPtr chunkOwnMem
                            dsimp only
                            have hptr_eq' : c.ptr + 32 + BitVec.ofNat 64 c.used = ptr := hptr_eq
                            rw [hptr_eq', ← hused_bv]
                            framecalc⟩
            · unfold Arena.At chunksOwnMem at hm
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state0 (α := Unit) (fun _ ml =>
                    (AllocHeapInv h poolBase poolCap live ⋆
                      bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } :
                        C0Arena).toBytes ⋆ chunksOwnMem chunks ⋆ R) ml) ?_ ?_
                  · rintro J2 _ ml hm_j2
                    dsimp only [Blocks.get, wp]
                    have hdcap_wf := hawf.1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state1 (fun x => x)
                          (fun x ml' => x = BitVec.ofNat 64 (max dcap.toNat asz.toNat) ∧
                            ml' = ml) ?_ ?_
                        · rintro J3 ccapBv ml' ⟨rfl, rfl⟩
                          have hsum_32 :
                              ((32 : BitVec 64) +
                                BitVec.ofNat 64 (max dcap.toNat asz.toNat)).toNat =
                                32 + max dcap.toNat asz.toNat := by
                            have hm1 : max dcap.toNat asz.toNat ≤ arenaMaxAlloc := by
                              have := hdcap_wf.2.1; omega
                            rw [BitVec.toNat_add, show @BitVec.toNat 64 32 = 32 from rfl,
                              BitVec.toNat_ofNat]
                            have hmax' :
                                max dcap.toNat asz.toNat % 2 ^ 64 = max dcap.toNat asz.toNat :=
                              Nat.mod_eq_of_lt (by unfold arenaMaxAlloc at hm1; omega)
                            rw [hmax']
                            unfold arenaMaxAlloc at hm1
                            exact Nat.mod_eq_of_lt (by omega)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
                              refine ⟨poolBase, poolCap, live,
                                bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } :
                                  C0Arena).toBytes ⋆ chunksOwnMem chunks ⋆ R,
                                sep_cast hm_j2 (by ac_rfl), ?_⟩
                              intro blk ml2 hmal
                              rcases hmal with ⟨rfl, hoom, hm_oom⟩ |
                                  ⟨allocCap, hblk_nz, hblk_al16, h32_le, _, _, h16_ac,
                                   hblk_bound, hnone, hm_blk⟩
                              · sym =>
                                  fsteps_nogrp
                                  all_goals ftactic =>
                                    first
                                    | exact False.elim (by contradiction)
                                    | (have hm1 : max dcap.toNat asz.toNat ≤ arenaMaxAlloc := by
                                         have := hdcap_wf.2.1; omega
                                       rw [hsum_32] at hoom
                                       refine Or.inl ⟨rfl, Or.inr ⟨hsz_le, hcb,
                                         by unfold arenaMaxAlloc at hm1; omega, hoom⟩, ?_⟩
                                       unfold Arena.At
                                       exact sep_cast hm_oom (by ac_rfl))
                              · have hm_max : max dcap.toNat asz.toNat ≤ arenaMaxAlloc := by
                                  have := hdcap_wf.2.1; omega
                                rw [hsum_32] at h32_le
                                have hmax_ge : asz.toNat ≤ max dcap.toNat asz.toNat :=
                                  Nat.le_max_right _ _
                                have hreg_32_rem :
                                    region blk allocCap =
                                      (region blk 32 ⋆
                                       region (blk + 32#64) asz.toNat ⋆
                                       region (blk + BitVec.ofNat 64 (32 + asz.toNat))
                                         (allocCap - 32 - asz.toNat)) := by
                                  have hs1 := region_split_eq (a := blk) (n1 := 32)
                                    (n2 := allocCap - 32) (n := allocCap) (by omega) (by omega)
                                  have hs2 := region_split_eq (a := blk + 32#64)
                                    (n1 := asz.toNat) (n2 := allocCap - 32 - asz.toNat)
                                    (n := allocCap - 32) (by omega) (by omega)
                                  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl] at hs2
                                  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl]
                                  rw [ptr_add_ofNat_assoc] at hs2
                                  rw [hs1, hs2, sep_assoc]
                                have hm_blk' : (region blk 32 ⋆
                                    (AllocHeapInv h poolBase poolCap
                                      (AllocMap.insert live blk allocCap) ⋆
                                    bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } :
                                      C0Arena).toBytes ⋆ chunksOwnMem chunks ⋆
                                    region (blk + 32#64) asz.toNat ⋆
                                    region (blk + BitVec.ofNat 64 (32 + asz.toNat))
                                      (allocCap - 32 - asz.toNat) ⋆ R)) ml2 := by
                                  have h1 : (region blk allocCap ⋆
                                      (AllocHeapInv h poolBase poolCap
                                          (AllocMap.insert live blk allocCap) ⋆
                                        bytes a
                                          ({ head := chunkHeadPtr chunks,
                                             chunk_cap := dcap } : C0Arena).toBytes ⋆
                                        chunksOwnMem chunks ⋆ R)) ml2 :=
                                    sep_cast hm_blk (by ac_rfl)
                                  rw [hreg_32_rem] at h1
                                  exact sep_cast h1 (by ac_rfl)
                                obtain ⟨c0, hm_c0⟩ := C0ArenaChunk.of_region_frame hm_blk'
                                clear hm_blk
                                let nc : ArenaChunk :=
                                  { ptr := blk, used := asz.toNat,
                                    cap := max dcap.toNat asz.toNat,
                                    allocCap := allocCap, pad := 0#64 }
                                have hnc_wf : nc.Wf := by
                                  refine ⟨hblk_nz, hblk_al16, h32_le, Nat.le_max_right _ _,
                                    hasz_al, ?_, h16_ac, hblk_bound⟩
                                  dsimp only [nc]
                                  by_cases hle_d : dcap.toNat ≤ asz.toNat
                                  · rw [Nat.max_eq_right hle_d]; exact hasz_al
                                  · rw [Nat.max_eq_left (Nat.le_of_not_le hle_d)]
                                    exact hdcap_wf.2.2
                                have hawf' :
                                    Arena.Wf (nc :: chunks) dcap
                                      (AllocMap.insert live blk allocCap) := by
                                  refine ⟨hdcap_wf, fun d hd => ?_, ?_⟩
                                  · rcases List.mem_cons.mp hd with rfl | ht
                                    · exact ⟨hnc_wf, AllocMap.insert_self _ _ _⟩
                                    · obtain ⟨hdwf, hdlive⟩ := hawf.2.1 d ht
                                      have hne : d.ptr ≠ blk := fun heq => by
                                        rw [heq, hnone] at hdlive; cases hdlive
                                      exact ⟨hdwf, by rw [AllocMap.insert_ne _ hne]; exact hdlive⟩
                                  · rw [List.map_cons, List.nodup_cons]
                                    refine ⟨fun hmem => ?_, hawf.2.2⟩
                                    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hmem
                                    have hdlive := (hawf.2.1 d hd).2
                                    rw [hdeq, hnone] at hdlive; cases hdlive
                                have hret_nz : blk + 32#64 ≠ 0#64 := by
                                  intro h0
                                  have ht := congrArg BitVec.toNat h0
                                  have h32_eq : (32#64 : BitVec 64).toNat = 32 := rfl
                                  have h0_eq : (0#64 : BitVec 64).toNat = 0 := rfl
                                  rw [BitVec.toNat_add, h32_eq, h0_eq,
                                    Nat.mod_eq_of_lt (by omega)] at ht
                                  have hpos : 0 < blk.toNat := by
                                    have : blk.toNat ≠ 0 := fun hz =>
                                      hblk_nz (BitVec.eq_of_toNat_eq (by simpa using hz))
                                    omega
                                  omega
                                have hret_al16 : (blk + 32#64).toNat % 16 = 0 := by
                                  have h32_eq : (32#64 : BitVec 64).toNat = 32 := rfl
                                  have hsum_blk : blk.toNat + 32 < 2 ^ 64 := by omega
                                  rw [BitVec.toNat_add, h32_eq, Nat.mod_eq_of_lt hsum_blk]
                                  omega
                                sym =>
                                  fsteps_nogrp
                                  all_goals ftactic =>
                                    first
                                    | exact False.elim (hblk_nz (‹blk = 0›.trans rfl))
                                    | exact False.elim (by contradiction)
                                    | (refine Or.inr ⟨hsz_le, hret_nz, hret_al16, hsz_le_asz,
                                         nc :: chunks, AllocMap.insert live blk allocCap, hawf',
                                         Or.inr ⟨blk, allocCap, hnone, rfl, rfl, rfl⟩,
                                         fun q hq => by
                                           apply AllocMap.insert_ne
                                           exact hq blk (by simp [nc]),
                                         ?_⟩
                                       unfold Arena.At
                                       rw [show chunksOwnMem (nc :: chunks) =
                                         (chunkOwnMem (chunkHeadPtr chunks) nc ⋆
                                           chunksOwnMem chunks) from rfl]
                                       rw [show chunkHeadPtr (nc :: chunks) = blk from rfl]
                                       unfold chunkOwnMem
                                       dsimp only [nc]
                                       rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                                       framecalc)
                        · intro J3 hJ3
                          by_cases hgt : dcap.toNat < asz.toNat
                          · sym =>
                              fsteps_nogrp
                              all_goals ftactic =>
                                first
                                | exact False.elim (by rw [BitVec.lt_def] at *; omega)
                                | refine ⟨by
                                    rw [show max dcap.toNat asz.toNat = asz.toNat by omega,
                                      BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl⟩
                          · sym =>
                              fsteps_nogrp
                              all_goals ftactic =>
                                first
                                | exact False.elim (by rw [BitVec.lt_def] at *; omega)
                                | refine ⟨by
                                    rw [show max dcap.toNat asz.toNat = dcap.toNat by omega,
                                      BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl⟩
                  · intro J2 hJ2
                    rcases chunks with _ | ⟨c, rest⟩
                    · simp only [chunkHeadPtr, sep_emp] at hm
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic =>
                          first
                          | exact False.elim (by contradiction)
                          | (apply hJ2 () _
                             unfold chunkHeadPtr chunksOwnMem; rw [sep_emp]; exact hm)
                    · have hfail : ¬ asz.toNat ≤ c.cap - c.used := fun hle =>
                        hcb ⟨c, rest, rfl, hle⟩
                      have hcwf := (hawf.2.1 c List.mem_cons_self).1
                      have hcnz : c.ptr ≠ 0#64 := hcwf.1
                      have huc : c.used ≤ c.cap := hcwf.2.2.2.1
                      have hc_lt : c.cap < 2 ^ 64 := by
                        have := hcwf.2.2.1; have := hcwf.2.2.2.2.2.2.2; omega
                      unfold chunkHeadPtr at hm ⊢
                      unfold chunkOwnMem at hm
                      dsimp only at hm ⊢
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic =>
                          first
                          | (apply hJ2 () _; unfold chunksOwnMem chunkHeadPtr chunkOwnMem;
                             exact sep_cast hm (by ac_rfl))
                          | (have h1 : (BitVec.ofNat 64 c.used).toNat = c.used := by
                               rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                             have h2 : (BitVec.ofNat 64 c.cap).toNat = c.cap := by
                               rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]
                             have h3 : (BitVec.ofNat 64 c.cap - BitVec.ofNat 64 c.used).toNat =
                                 c.cap - c.used := by
                               rw [BitVec.toNat_sub, h1, h2]; omega
                             exact False.elim (hfail (by omega)))
                          | (have h1 : (BitVec.ofNat 64 c.used).toNat = c.used := by
                               rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                             have h2 : (BitVec.ofNat 64 c.cap).toNat = c.cap := by
                               rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]
                             exact False.elim (by omega))
                          | exact False.elim (hcnz (‹c.ptr = 0›.trans rfl))
          · intro J hJ
            by_cases h0 : sz = 0#64
            · subst h0
              sym =>
                fsteps_nogrp
                all_goals ftactic =>
                  first
                  | exact absurd rfl (by intro h0'; exact ‹0#64 ≠ 0› h0')
                  | exact ⟨arenaAlignUp_zero.symm, rfl⟩
            · sym =>
                fsteps_nogrp
                all_goals ftactic =>
                  first
                  | exact False.elim (h0 (‹sz = 0›.trans rfl))
                  | exact ⟨(arenaAlignUp_nz h0).symm, rfl⟩

/-- WP soundness proof for `c0_arena_mark`. -/
theorem c0_arena_mark_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_arena_mark.as) (m : Mem 64) (Q : Post c0_arena_mark.rs) (X : XPost),
    c0ArenaMarkSpec xs m Q X → Func.wp Γ c0_arena_mark.body xs m Q X := by
  dsimp [c0_arena_mark]
  rintro ⟨a, ⟨⟩⟩ m Q X ⟨chunks, dcap, live, R, hawf, hm, hQ⟩
  unfold Func.wp c0_arena_mark_body
  rcases chunks with _ | ⟨c, rest⟩
  · unfold Arena.At chunksOwnMem chunkHeadPtr at hm
    rw [sep_emp] at hm
    sym =>
      fsteps
      · ftactic => exact MarkValid.nil
      · ftactic => rfl
      · ftactic => rfl
      · ftactic => rfl
      · ftactic => rfl
      · ftactic => rfl
      · ftactic =>
          unfold Arena.At chunksOwnMem chunkHeadPtr
          rw [sep_emp]
          exact hm
  · unfold Arena.At chunksOwnMem chunkHeadPtr chunkOwnMem at hm
    have hcwf := (hawf.2.1 c List.mem_cons_self).1
    have hcnz : c.ptr ≠ 0#64 := hcwf.1
    have h1 : c.used ≤ c.cap := hcwf.2.2.2.1
    have h2 : 32 + c.cap ≤ c.allocCap := hcwf.2.2.1
    have h3 : c.ptr.toNat + c.allocCap < 2 ^ 64 := hcwf.2.2.2.2.2.2.2
    have hmu : (BitVec.ofNat 64 c.used).toNat = c.used := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | exact False.elim (hcnz (‹c.ptr = 0›.trans rfl))
        | exact Or.inr ⟨[], c, rest, rfl, rfl, by rw [hmu]; exact Nat.le_refl _, by
            rw [hmu]; exact hcwf.2.2.2.2.1⟩
        | (simp [AfterMarkMem, dropUntilMark, takeUntilMark, chunksFullUsed,
            chunkUsedTail, hmu, region_zero, emp_sep])
        | (simp [resetChunks, dropUntilMark, hmu])
        | (simp [takeUntilMark])
        | rfl
        | (unfold Arena.At chunksOwnMem chunkHeadPtr chunkOwnMem; exact hm)

private theorem mark_split_facts {chunks : List ArenaChunk} {mc mu : BitVec 64}
    {live : AllocMap} (hlwf : Arena.LiveWf chunks live) (hmark : MarkValid chunks mc mu) :
    let popped := takeUntilMark mc chunks
    let tail := dropUntilMark mc chunks
    chunks = popped ++ tail ∧
    chunkHeadPtr tail = mc ∧
    (∀ c ∈ popped, c.ptr ≠ 0#64 ∧ c.ptr ≠ mc) ∧
    (∀ c rest, tail = c :: rest →
      c.ptr = mc ∧ c.ptr ≠ 0#64 ∧ mu.toNat ≤ c.used ∧ mu.toNat % 16 = 0) ∧
    AfterMarkMem chunks mc mu =
      (chunksFullUsed popped ⋆
        match tail with | [] => emp | c :: _ => chunkUsedTail c mu.toNat) := by
  dsimp only
  rcases hmark with ⟨rfl, rfl⟩ | ⟨pre, mcC, suf, hsp, hptr, hle, hmu16⟩
  · have hnz : ∀ c ∈ chunks, c.ptr ≠ 0#64 := fun c hc => (hlwf.1 c hc).1.1
    rw [takeUntilMark_zero hnz, dropUntilMark_zero hnz]
    refine ⟨(List.append_nil _).symm, rfl, fun c hc => ⟨hnz c hc, hnz c hc⟩, ?_, ?_⟩
    · intro _ _ hc; cases hc
    simp [AfterMarkMem, dropUntilMark_zero hnz, sep_emp]
  · subst hptr
    have hnd := hlwf.2
    rw [hsp] at hnd
    have htake : takeUntilMark mcC.ptr chunks = pre := by
      rw [hsp]; exact takeUntilMark_of_split hnd
    have hdrop : dropUntilMark mcC.ptr chunks = mcC :: suf := by
      rw [hsp]; exact dropUntilMark_of_split hnd
    rw [htake, hdrop]
    refine ⟨hsp, rfl, fun c hc => ⟨(hlwf.1 c (hsp ▸ List.mem_append_left _ hc)).1.1, ?_⟩,
      fun c rest hc => ?_, ?_⟩
    · intro heq
      rw [List.map_append, List.map_cons, List.nodup_append] at hnd
      exact hnd.2.2 c.ptr (List.mem_map_of_mem hc) mcC.ptr List.mem_cons_self heq
    · cases hc
      exact ⟨rfl, (hlwf.1 mcC (hsp ▸ List.mem_append_right _ List.mem_cons_self)).1.1,
        hle, hmu16⟩
    · simp only [AfterMarkMem, htake, hdrop]

/-- WP soundness proof for `c0_arena_reset`. -/
theorem c0_arena_reset_wp (Γ : Env) (hFree : Γ.Has "c0_free" c0FreeSpec) :
    ∀ (xs : Tup Val c0_arena_reset.as) (m : Mem 64) (Q : Post c0_arena_reset.rs) (X : XPost),
    c0ArenaResetSpec xs m Q X → Func.wp Γ c0_arena_reset.body xs m Q X := by
  dsimp [c0_arena_reset]
  rintro ⟨h, a, mc, mu, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, chunks, dcap, R, hawf, hmark, hm, hQ⟩
  unfold Func.wp c0_arena_reset_body
  let popped := takeUntilMark mc chunks
  let tail := dropUntilMark mc chunks
  obtain ⟨hsplit, htail_hd, hpop_ne, htail_hd_wf, hafter_eq⟩ := mark_split_facts hawf.2 hmark
  let tailMem := match tail with | [] => emp | c :: _ => chunkUsedTail c mu.toNat
  have hdrop_ne : ∀ k c rest, popped.drop k = c :: rest →
      c ∈ popped ∧ c.Wf ∧ eraseChunks live (popped.take k) c.ptr = some c.allocCap := by
    intro k c rest hdk
    have hc_pop : c ∈ popped := by
      have : c ∈ popped.drop k := by rw [hdk]; exact List.mem_cons_self
      exact List.mem_of_mem_drop this
    have hc_ch : c ∈ chunks := hsplit ▸ List.mem_append_left tail hc_pop
    have ⟨hcwf, hclive⟩ := hawf.2.1 c hc_ch
    refine ⟨hc_pop, hcwf, ?_⟩
    rw [eraseChunks_ne]
    · exact hclive
    · intro d hd heq
      have hnd : (popped.map ArenaChunk.ptr).Nodup := by
        have h1 := hawf.2.2
        rw [hsplit, List.map_append, List.nodup_append] at h1
        exact h1.1
      have htk : popped = popped.take k ++ c :: rest := by
        rw [← hdk, List.take_append_drop]
      rw [htk, List.map_append, List.map_cons, List.nodup_append] at hnd
      exact hnd.2.2 c.ptr (heq ▸ List.mem_map_of_mem hd) c.ptr List.mem_cons_self rfl
  rw [hafter_eq] at hm
  unfold Arena.At at hm
  have hm_sp : chunksOwnMem chunks = chunksOwnMem (popped ++ tail) := by rw [hsplit]
  rw [hm_sp] at hm
  change (AllocHeapInv h poolBase poolCap live ⋆
    (bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } : C0Arena).toBytes ⋆
      chunksOwnMem (popped ++ tail)) ⋆
    (chunksFullUsed popped ⋆ tailMem) ⋆ R) m at hm
  have hm0 : ((AllocHeapInv h poolBase poolCap (eraseChunks live (popped.take 0)) ⋆
      chunksOwnMem (popped.drop 0 ++ tail) ⋆ chunksFullUsed (popped.drop 0)) ⋆
      (bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } : C0Arena).toBytes ⋆
        tailMem ⋆ R)) m := by
    simp only [List.take_zero, List.drop_zero, eraseChunks]
    exact sep_cast hm (by ac_rfl)
  clear hm hafter_eq hm_sp
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record (ts := [i64]) (α := Nat)
        (fun k => (chunkHeadPtr (popped.drop k ++ tail), ()))
        (fun k => popped.length - k)
        (fun k => k ≤ popped.length)
        (fun k => AllocHeapInv h poolBase poolCap (eraseChunks live (popped.take k)) ⋆
          chunksOwnMem (popped.drop k ++ tail) ⋆ chunksFullUsed (popped.drop k))
        (bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } : C0Arena).toBytes ⋆
          tailMem ⋆ R)
        (fun L hL => by
          dsimp only [wp, vals, Arg.val]
          have hch0 : chunkHeadPtr (popped.drop 0 ++ tail) = chunkHeadPtr chunks := by
            rw [List.drop_zero, ← hsplit]
          rw [← hch0]
          refine hL 0 m (Nat.zero_le _) hm0)
        (fun L k ml hk_le hm_k ih => by
          dsimp only [Blocks.get, wp] at hm_k ⊢
          by_cases hk_lt : k < popped.length
          · obtain ⟨c, rest, hdrop_eq⟩ : ∃ c rest, popped.drop k = c :: rest := by
              have hne : popped.drop k ≠ [] := by simp [hk_lt]
              cases h : popped.drop k with
              | nil => exact absurd h hne
              | cons c rest => exact ⟨c, rest, rfl⟩
            obtain ⟨hc_pop, hcwf, hclive⟩ := hdrop_ne k c rest hdrop_eq
            have ⟨hcnz, hmc_ne⟩ := hpop_ne c hc_pop
            have hcur_eq : chunkHeadPtr (popped.drop k ++ tail) = c.ptr := by
              rw [hdrop_eq]; rfl
            rw [hcur_eq] at ⊢
            have hdrop_succ : popped.drop k = c :: popped.drop (k + 1) := by
              have htail_rest : popped.drop (k + 1) = rest := by
                rw [← List.tail_drop, hdrop_eq]; rfl
              exact hdrop_eq.trans (congrArg (c :: ·) htail_rest.symm)
            have htake_succ : popped.take (k + 1) = popped.take k ++ [c] :=
              List.append_cancel_right (by
                rw [List.take_append_drop, List.append_assoc, List.singleton_append,
                  ← hdrop_succ, List.take_append_drop] :
                popped.take (k + 1) ++ popped.drop (k + 1) =
                  (popped.take k ++ [c]) ++ popped.drop (k + 1))
            rw [hdrop_succ, List.cons_append] at hm_k
            simp only [chunksOwnMem, chunksFullUsed] at hm_k
            have hm_exp : (chunkOwnMem (chunkHeadPtr (popped.drop (k + 1) ++ tail)) c ⋆
                (region (c.ptr + 32#64) c.used ⋆
                  (AllocHeapInv h poolBase poolCap (eraseChunks live (popped.take k)) ⋆
                    chunksOwnMem (popped.drop (k + 1) ++ tail) ⋆
                    chunksFullUsed (popped.drop (k + 1)) ⋆
                    bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } : C0Arena).toBytes ⋆
                    tailMem ⋆ R))) ml :=
              sep_cast hm_k (by ac_rfl)
            have hm_hdr : ((bytes c.ptr
                ({ next := chunkHeadPtr (popped.drop (k + 1) ++ tail),
                   used := BitVec.ofNat 64 c.used, cap := BitVec.ofNat 64 c.cap,
                   _pad := c.pad } : C0ArenaChunk).toBytes ⋆
                (region (c.ptr + BitVec.ofNat 64 (32 + c.used)) (c.allocCap - 32 - c.used) ⋆
                 region (c.ptr + 32#64) c.used ⋆
                 (AllocHeapInv h poolBase poolCap (eraseChunks live (popped.take k)) ⋆
                   chunksOwnMem (popped.drop (k + 1) ++ tail) ⋆
                   chunksFullUsed (popped.drop (k + 1)) ⋆
                   bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } : C0Arena).toBytes ⋆
                   tailMem ⋆ R)))) ml := by
              unfold chunkOwnMem at hm_exp
              exact sep_cast hm_exp (by ac_rfl)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state0 (α := Unit) (fun _ _ => False) (fun J _ _ hF => hF.elim) ?_
                intro Js hJs
                sym =>
                  fsteps_nogrp
                  all_goals ftactic =>
                    first
                    | exact False.elim (hcnz (‹c.ptr = 0›.trans rfl))
                    | exact False.elim (‹¬ c.ptr ≠ 0› (fun h => hcnz (h.trans rfl)))
                    | exact False.elim (by contradiction)
                    | exact False.elim (hmc_ne ‹c.ptr = mc›)
                    | exact False.elim (‹¬ c.ptr ≠ mc› hmc_ne)
                    | (have hm_pair : (chunkOwnMem (chunkHeadPtr (popped.drop (k + 1) ++ tail)) c ⋆
                           region (c.ptr + 32#64) c.used ⋆
                           (AllocHeapInv h poolBase poolCap (eraseChunks live (popped.take k)) ⋆
                             chunksOwnMem (popped.drop (k + 1) ++ tail) ⋆
                             chunksFullUsed (popped.drop (k + 1)) ⋆
                             bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } :
                               C0Arena).toBytes ⋆ tailMem ⋆ R)) ml := by
                         unfold chunkOwnMem
                         exact sep_cast ‹_› (by ac_rfl)
                       have hm_reg := chunkOwnMem_to_full_region
                         (chunkHeadPtr (popped.drop (k + 1) ++ tail)) c hcwf hm_pair
                       have hm_free_in :
                           (AllocHeapInv h poolBase poolCap (eraseChunks live (popped.take k)) ⋆
                             region c.ptr c.allocCap ⋆
                             (chunksOwnMem (popped.drop (k + 1) ++ tail) ⋆
                               chunksFullUsed (popped.drop (k + 1)) ⋆
                               bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } :
                                 C0Arena).toBytes ⋆ tailMem ⋆ R)) ml :=
                         sep_cast hm_reg (by ac_rfl)
                       apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                       refine ⟨poolBase, poolCap, eraseChunks live (popped.take k),
                         chunksOwnMem (popped.drop (k + 1) ++ tail) ⋆
                           chunksFullUsed (popped.drop (k + 1)) ⋆
                           bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } :
                             C0Arena).toBytes ⋆ tailMem ⋆ R, ?_⟩
                       rw [ite_eq_right hcnz]
                       refine ⟨c.allocCap, hclive, hm_free_in, ?_⟩
                       intro ml2 hm_after_free
                       sym =>
                         fsteps_nogrp
                         all_goals ftactic =>
                           first
                           | omega
                           | (rw [htake_succ, eraseChunks_append]
                              simp only [eraseChunks]
                              exact sep_cast hm_after_free (by ac_rfl)))
          · have hk_eq : k = popped.length := by omega
            subst hk_eq
            rw [List.drop_length, List.nil_append, List.take_length] at hm_k
            rw [List.drop_length, List.nil_append, htail_hd] at ⊢
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state0 (α := Unit) (fun _ ml' => ml' = ml) ?_ ?_
                · rintro Js _ ml' hml'
                  rw [hml']
                  have hrst : resetChunks chunks mc mu =
                      match dropUntilMark mc chunks with
                      | [] => []
                      | c :: suf => { c with used := mu.toNat } :: suf := rfl
                  rcases htail_eq : dropUntilMark mc chunks with _ | ⟨mcC, suf⟩
                  · have hmc0 : mc = 0#64 := by rw [← htail_hd, htail_eq]; rfl
                    have hm_pre : (AllocHeapInv h poolBase poolCap (eraseChunks live popped) ⋆
                        bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } :
                          C0Arena).toBytes ⋆ R) ml := by
                      dsimp only [tailMem, tail] at hm_k
                      rw [htail_eq] at hm_k
                      simp only [chunksOwnMem, chunksFullUsed, sep_emp] at hm_k
                      exact sep_cast hm_k (by ac_rfl)
                    clear hm_k
                    have hawf' : Arena.Wf [] dcap (eraseChunks live popped) :=
                      ⟨hawf.1, ⟨fun _ hd => (by cases hd), List.nodup_nil⟩⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state0 (α := Unit) (fun _ ml'' =>
                          (AllocHeapInv h poolBase poolCap (eraseChunks live popped) ⋆
                            bytes a ({ head := mc, chunk_cap := dcap } :
                              C0Arena).toBytes ⋆ R) ml'') ?_ ?_
                        · rintro Js2 _ ml'' hm_done
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine ⟨by rw [hrst, htail_eq]; exact hawf',
                                fun q hq => eraseChunks_ne hq, ?_⟩
                              unfold Arena.At chunksOwnMem chunkHeadPtr
                              rw [hrst, htail_eq]
                              simp only [sep_emp]
                              have hm_done0 :
                                  (AllocHeapInv h poolBase poolCap (eraseChunks live popped) ⋆
                                    bytes a ({ head := 0#64, chunk_cap := dcap } :
                                      C0Arena).toBytes ⋆ R) ml'' := by
                                rw [← hmc0]; exact hm_done
                              exact sep_cast hm_done0 (by ac_rfl)
                        · intro Js2 hJs2
                          sym =>
                            fsteps_nogrp
                            all_goals ftactic =>
                              first
                              | exact False.elim (by rw [hmc0] at *; contradiction)
                              | (apply hJs2 () _; framecalc)
                  · obtain ⟨hmc_eq, hmc_nz, hmu_le, hmu_al16⟩ := htail_hd_wf mcC suf htail_eq
                    have hcwf_mc :=
                      (hawf.2.1 mcC (hsplit ▸ List.mem_append_right popped
                        (htail_eq ▸ List.mem_cons_self))).1
                    have hlive_tail : Arena.Wf ({ mcC with used := mu.toNat } :: suf) dcap
                        (eraseChunks live popped) := by
                      refine ⟨hawf.1, ?_⟩
                      have hlt := eraseChunks_liveWf hawf.2 (by rw [hsplit, htail_eq])
                      refine ⟨fun d hd => ?_, hlt.2⟩
                      rcases List.mem_cons.mp hd with rfl | ht
                      · have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcwf_mc
                        exact ⟨⟨h1, h2, h3, by dsimp; omega, by dsimp; exact hmu_al16, h6, h7, h8⟩,
                          (hlt.1 mcC List.mem_cons_self).2⟩
                      · exact hlt.1 d (List.mem_cons_of_mem mcC ht)
                    dsimp only [tailMem, tail] at hm_k
                    rw [htail_eq] at hm_k
                    unfold chunkUsedTail chunksOwnMem chunkOwnMem at hm_k
                    have hm_merged : (AllocHeapInv h poolBase poolCap (eraseChunks live popped) ⋆
                        bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } :
                          C0Arena).toBytes ⋆
                        bytes mcC.ptr
                          ({ next := chunkHeadPtr suf, used := BitVec.ofNat 64 mcC.used,
                             cap := BitVec.ofNat 64 mcC.cap, _pad := mcC.pad } :
                            C0ArenaChunk).toBytes ⋆
                        region (mcC.ptr + BitVec.ofNat 64 (32 + mu.toNat))
                          (mcC.allocCap - 32 - mu.toNat) ⋆
                        chunksOwnMem suf ⋆ R) ml := by
                      have ⟨_, _, h32c, huc, _, _, _, hfit⟩ := hcwf_mc
                      have hr : (region (mcC.ptr + BitVec.ofNat 64 (32 + mu.toNat))
                          (mcC.used - mu.toNat) ⋆
                          region (mcC.ptr + BitVec.ofNat 64 (32 + mcC.used))
                            (mcC.allocCap - 32 - mcC.used)) =
                          region (mcC.ptr + BitVec.ofNat 64 (32 + mu.toNat))
                            (mcC.allocCap - 32 - mu.toNat) := by
                        have hm_sum := region_merge_of_sum
                          (a := mcC.ptr + BitVec.ofNat 64 (32 + mu.toNat))
                          (p := mcC.ptr + BitVec.ofNat 64 (32 + mcC.used))
                          (n1 := mcC.used - mu.toNat)
                          (n2 := mcC.allocCap - 32 - mcC.used)
                          (n := mcC.allocCap - 32 - mu.toNat)
                          (by rw [ptr_add_ofNat_assoc,
                            show 32 + mu.toNat + (mcC.used - mu.toNat) = 32 + mcC.used by omega])
                          (by omega) (by omega)
                        exact hm_sum
                      have h1 : ((region (mcC.ptr + BitVec.ofNat 64 (32 + mu.toNat))
                          (mcC.used - mu.toNat) ⋆
                          region (mcC.ptr + BitVec.ofNat 64 (32 + mcC.used))
                            (mcC.allocCap - 32 - mcC.used)) ⋆
                          (AllocHeapInv h poolBase poolCap (eraseChunks live popped) ⋆
                            bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } :
                              C0Arena).toBytes ⋆
                            bytes mcC.ptr
                              ({ next := chunkHeadPtr suf, used := BitVec.ofNat 64 mcC.used,
                                 cap := BitVec.ofNat 64 mcC.cap, _pad := mcC.pad } :
                                C0ArenaChunk).toBytes ⋆
                            chunksOwnMem suf ⋆ R)) ml := by
                        simp only [chunksFullUsed] at hm_k
                        exact sep_cast hm_k (by ac_rfl)
                      rw [hr] at h1
                      exact sep_cast h1 (by ac_rfl)
                    clear hm_k
                    rw [← hmc_eq] at ⊢
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state0 (α := Unit) (fun _ ml'' =>
                          (AllocHeapInv h poolBase poolCap (eraseChunks live popped) ⋆
                            bytes a ({ head := mcC.ptr, chunk_cap := dcap } :
                              C0Arena).toBytes ⋆
                            bytes mcC.ptr
                              ({ next := chunkHeadPtr suf, used := mu,
                                 cap := BitVec.ofNat 64 mcC.cap, _pad := mcC.pad } :
                                C0ArenaChunk).toBytes ⋆
                            region (mcC.ptr + BitVec.ofNat 64 (32 + mu.toNat))
                              (mcC.allocCap - 32 - mu.toNat) ⋆
                            chunksOwnMem suf ⋆ R) ml'') ?_ ?_
                        · rintro Js2 _ ml'' hm_done
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine ⟨by rw [hrst, htail_eq]; exact hlive_tail,
                                fun q hq => eraseChunks_ne hq, ?_⟩
                              unfold Arena.At chunksOwnMem chunkHeadPtr chunkOwnMem
                              rw [hrst, htail_eq]
                              dsimp only
                              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                              exact sep_cast hm_done (by ac_rfl)
                        · intro Js2 hJs2
                          sym =>
                            fsteps_nogrp
                            all_goals ftactic =>
                              first
                              | exact False.elim (hmc_nz (‹mcC.ptr = 0›.trans rfl))
                              | exact False.elim (by contradiction)
                              | (apply hJs2 () _; framecalc using ‹_›)
                · intro Js hJs
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic =>
                      first
                      | exact False.elim (by contradiction)
                      | exact hJs () ml rfl)

/-- WP soundness proof for `c0_arena_free`. -/
theorem c0_arena_free_wp (Γ : Env) (hReset : Γ.Has "c0_arena_reset" c0ArenaResetSpec) :
    ∀ (xs : Tup Val c0_arena_free.as) (m : Mem 64) (Q : Post c0_arena_free.rs) (X : XPost),
    c0ArenaFreeSpec xs m Q X → Func.wp Γ c0_arena_free.body xs m Q X := by
  dsimp [c0_arena_free]
  rintro ⟨h, a, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, chunks, dcap, R, hawf, hm, hQ⟩
  unfold Func.wp c0_arena_free_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hReset; dsimp only [vals, Arg.val]
      refine ⟨poolBase, poolCap, live, chunks, dcap, R, hawf, Or.inl ⟨rfl, rfl⟩, hm, ?_⟩
      dsimp only
      rintro m' ⟨_, hother, hm'⟩
      have hnz : ∀ c ∈ chunks, c.ptr ≠ 0#64 := fun c hc => (hawf.2.1 c hc).1.1
      change (∀ q, (∀ c ∈ takeUntilMark 0#64 chunks, q ≠ c.ptr) →
        eraseChunks live (takeUntilMark 0#64 chunks) q = live q) at hother
      change (AllocHeapInv h poolBase poolCap (eraseChunks live (takeUntilMark 0#64 chunks)) ⋆
        Arena.At a (resetChunks chunks 0#64 0#64) dcap ⋆ R) m' at hm'
      rw [takeUntilMark_zero hnz] at hother hm'
      rw [show resetChunks chunks 0#64 0#64 = [] by
        simp [resetChunks, dropUntilMark_zero hnz]] at hm'
      exact hQ m' ⟨hother, hm'⟩

/-- Canonical segment certificate for `c0_arena_fns` (`5` functions). -/
theorem c0ArenaSegCert : SegCert Spec.Slab.allocSpecs c0_arena_fns Spec.Arena.specs := by
  intro Γ hAlloc hArena
  have hSlab := (Env.Sat.append_iff.mp hAlloc).2
  have hMalloc := has_c0_malloc hSlab
  have hFree := has_c0_free hSlab
  have hReset := has_c0_arena_reset hArena
  simp only [TableImpl, c0_arena_fns, Spec.Arena.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_arena_init_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_arena_alloc_wp Γ hMalloc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_arena_mark_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_arena_reset_wp Γ hFree⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_arena_free_wp Γ hReset⟩

end

end LeanQbe.T.Std.Containers.Proofs.Arena
