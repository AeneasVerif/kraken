/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.Base
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base
public import LeanQbe.T.Examples.Cec.Spec.Driver.Base
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# CEC v2 Arena, Layout Split/Collapse & Kitten Bridges (`Cec/Proofs/Common/Arena.lean`)

Provides conflict-free arena & sub-workspace bridges for `M2b` (`ConeSat`) and `M2c` (`Driver`):
- `cecSubWorkMem` / `cecKittenMem` / `cecSubWorkRaw` / `region` bridges (zero `Kissat.Proof.*`)
- `cecArenaMem_collapse` (unframed & framed, `(s.work_end - s.work_base).toNat` & `.toNat` diff)
- Inverse `cecArenaMem_of_raw_tail` & `bytesMem_split_ctx_tail` for `cec_compute_layout`/`init_ctx`
- Exact AC focus equalities for `strashStepMem`, `coneMapMem`, `coneSatMem`, `cec_init_tables`,
  `cec_parse_gates`, `cec_parse_outs`, `cec_eval_orig_cex`, and `cec_init_kitten`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Common

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Kissat.Spec

/-! ## `cecSubWorkMem`, `cecKittenMem`, `cecSubWorkRaw` & `region` Bridges -/

public theorem cecSubWorkRaw_to_region {subWork : BitVec 64} {subAvail : Nat}
    (hfit : subAvail ≤ 2 ^ 64) {m : Mem 64} (hm : cecSubWorkRaw subWork subAvail m) :
    region subWork subAvail m := by
  obtain ⟨bs, hlen, hb⟩ := hm
  exact bytesMem_to_region_len hlen hfit hb

public theorem region_to_cecSubWorkRaw {subWork : BitVec 64} {subAvail : Nat}
    (hfit : subAvail ≤ 2 ^ 64) {m : Mem 64} (hm : region subWork subAvail m) :
    cecSubWorkRaw subWork subAvail m :=
  region_to_bytesMem hfit hm

public theorem cecKittenMem_to_raw {subWork : BitVec 64} {subAvail : Nat} {hp : BitVec 64}
    {maxV : Nat} {m : Mem 64} (hm : cecKittenMem subWork subAvail hp maxV m) :
    cecSubWorkRaw subWork subAvail m :=
  hm.1

public theorem cecKittenMem_to_region {subWork : BitVec 64} {subAvail : Nat} {hp : BitVec 64}
    {maxV : Nat} (hfit : subAvail ≤ 2 ^ 64) {m : Mem 64}
    (hm : cecKittenMem subWork subAvail hp maxV m) :
    region subWork subAvail m :=
  cecSubWorkRaw_to_region hfit hm.1

public theorem cecSubWorkMem_to_raw {subWork : BitVec 64} {subAvail : Nat} {kittenOk : Bool}
    {hp : BitVec 64} {maxV : Nat} {m : Mem 64}
    (hm : cecSubWorkMem subWork subAvail kittenOk hp maxV m) :
    cecSubWorkRaw subWork subAvail m := by
  cases kittenOk
  · exact hm
  · exact hm.1

public theorem cecSubWorkMem_to_raw_frame {subWork : BitVec 64} {subAvail : Nat}
    {kittenOk : Bool} {hp : BitVec 64} {maxV : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cecSubWorkMem subWork subAvail kittenOk hp maxV ⋆ R) m) :
    (cecSubWorkRaw subWork subAvail ⋆ R) m :=
  sep_mono (fun _ => cecSubWorkMem_to_raw) hm

public theorem cecSubWorkMem_to_region {subWork : BitVec 64} {subAvail : Nat} {kittenOk : Bool}
    {hp : BitVec 64} {maxV : Nat} (hfit : subAvail ≤ 2 ^ 64) {m : Mem 64}
    (hm : cecSubWorkMem subWork subAvail kittenOk hp maxV m) :
    region subWork subAvail m :=
  cecSubWorkRaw_to_region hfit (cecSubWorkMem_to_raw hm)

public theorem cecSubWorkMem_to_region_frame {subWork : BitVec 64} {subAvail : Nat}
    {kittenOk : Bool} {hp : BitVec 64} {maxV : Nat} {R : Mem 64 → Prop}
    (hfit : subAvail ≤ 2 ^ 64) {m : Mem 64}
    (hm : (cecSubWorkMem subWork subAvail kittenOk hp maxV ⋆ R) m) :
    (region subWork subAvail ⋆ R) m :=
  sep_mono (fun _ => cecSubWorkMem_to_region hfit) hm

public theorem cecSubWorkRaw_split_kitten {subWork : BitVec 64} {subAvail : Nat}
    (havail : 2304 ≤ subAvail) (hfit : subAvail ≤ 2 ^ 64) {m : Mem 64}
    (hm : cecSubWorkRaw subWork subAvail m) :
    ∃ ext : List (BitVec 64), ext.length = 288 ∧
      (array64 subWork ext ⋆ region (subWork + 2304#64) (subAvail - 2304)) m := by
  have hreg : region subWork subAvail m := cecSubWorkRaw_to_region hfit hm
  have hsum : 2304 + (subAvail - 2304) = subAvail := by omega
  rw [region_split_eq hsum hfit] at hreg
  rcases sep_iff.mp hreg with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨ext, hlen, hext⟩ := region_to_array64 288 (by decide) hl
  exact ⟨ext, hlen, sep_iff.mpr ⟨ml, mr, hun, hdisj, hext, hr⟩⟩

public theorem cecKittenMem_unfold_kissat {subWork : BitVec 64} {subAvail : Nat}
    {hp : BitVec 64} {maxV : Nat} {m : Mem 64}
    (hm : cecKittenMem subWork subAvail hp maxV m) :
    ∃ (h : FullHdr) (ext : List (BitVec 64)),
      cecKittenMinAvailNat ≤ subAvail ∧
      hp = subWork + 2304#64 ∧
      subWork.toNat + subAvail < 2 ^ 64 ∧
      ext.length = 288 ∧
      CecKittenHdrOk h hp (subAvail - 2304) maxV ∧
      (array64 subWork ext ⋆ Eq (h.At hp) ⋆
        region (hp + 1152#64) (subAvail - 3456)) m :=
  hm.2

public theorem cecKittenMem_rebuild {subWork : BitVec 64} {subAvail : Nat} {hp : BitVec 64}
    {maxV : Nat} {h : FullHdr} {ext : List (BitVec 64)} {m : Mem 64}
    (hmin : cecKittenMinAvailNat ≤ subAvail)
    (hhp : hp = subWork + 2304#64)
    (hbound : subWork.toNat + subAvail < 2 ^ 64)
    (hext : ext.length = 288)
    (hhdr : CecKittenHdrOk h hp (subAvail - 2304) maxV)
    (hm : (array64 subWork ext ⋆ Eq (h.At hp) ⋆
      region (hp + 1152#64) (subAvail - 3456)) m) :
    cecKittenMem subWork subAvail hp maxV m := by
  have hfit : subAvail ≤ 2 ^ 64 := by omega
  have hminNat : 3456 ≤ subAvail := by
    have : cecKittenMinAvailNat = 524288 := rfl
    omega
  have hreg_l : ∀ ml, array64 subWork ext ml → region subWork 2304 ml := fun ml hml =>
    show region subWork (8 * 288) ml from array64_to_region_len hext (by decide) hml
  have hreg_m : ∀ mm, Eq (h.At hp) mm → region hp 1152 mm := fun mm hmm => by
    have hmm' : bytes hp h.toBytes mm := hmm
    exact FullHdr.toBytes_length h ▸ bytes_to_region hmm'
  have hm_r : (array64 subWork ext ⋆
      (Eq (h.At hp) ⋆ region (hp + 1152#64) (subAvail - 3456))) m := by
    rwa [← sep_assoc]
  have h12 : (region subWork 2304 ⋆
      (region hp 1152 ⋆ region (hp + 1152#64) (subAvail - 3456))) m :=
    sep_mono_r (fun _ hx => sep_mono hreg_m hx) (sep_mono hreg_l hm_r)
  have hhp1 : hp = subWork + BitVec.ofNat 64 2304 := hhp
  have hhp2 : hp + 1152#64 = hp + BitVec.ofNat 64 1152 := rfl
  rw [region_merge_of_sum hhp2 (by omega : 1152 + (subAvail - 3456) = subAvail - 2304)
    (by omega)] at h12
  rw [region_merge_of_sum hhp1 (by omega : 2304 + (subAvail - 2304) = subAvail) hfit] at h12
  exact ⟨region_to_cecSubWorkRaw hfit h12, h, ext, hmin, hhp, hbound, hext, hhdr, hm⟩

/-! ## `CecLayoutInv` Bounds & `cecArenaMem_collapse` -/

public theorem cecLayoutInv_work_bounds {s : CecCtxState} {b : CecBufs}
    (hlay : CecLayoutInv s b) :
    s.work_base.toNat < s.work_end.toNat ∧
    (s.work_end - s.work_base).toNat = s.work_end.toNat - s.work_base.toNat ∧
    s.sub_work.toNat ≤ s.work_end.toNat ∧
    s.work_end.toNat - s.work_base.toNat ≤ 2 ^ 64 := by
  have hwe : s.work_end.toNat < 2 ^ 64 := s.work_end.isLt
  have hcb : cecCtxBytesNat = 240 := rfl
  have hsubw := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwb_le_subw : s.work_base.toNat + 240 ≤ s.sub_work.toNat := by
    rw [hsubw, hcb]
    exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))))))
  have hbase_lt : s.work_base.toNat < s.work_end.toNat :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hwb_le_subw) hlt
  have hsub_eq : (s.work_end - s.work_base).toNat = s.work_end.toNat - s.work_base.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hbase_lt))
  refine ⟨hbase_lt, hsub_eq, Nat.le_of_lt hlt, Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt hwe)⟩

private theorem bytesMem_sep_join {a p : BitVec 64} {xs ys : List UInt8}
    (hp : p = a + BitVec.ofNat 64 xs.length) {m : Mem 64}
    (hm : (bytesMem a xs ⋆ bytesMem p ys) m) : bytesMem a (xs ++ ys) m := by
  rwa [bytesMem_join hp] at hm

private theorem join_step_frame {a p : BitVec 64} {n1 n2 : Nat}
    {P2 R : Mem 64 → Prop} {m : Mem 64} {bs1 : List UInt8} (hbs1 : bs1.length = n1)
    (h2 : ∀ x, P2 x → ∃ bs2 : List UInt8, bs2.length = n2 ∧ bytesMem p bs2 x)
    (hp : p = a + BitVec.ofNat 64 n1)
    (hm : (bytesMem a bs1 ⋆ (P2 ⋆ R)) m) :
    ∃ bs : List UInt8, bs.length = n1 + n2 ∧ (bytesMem a bs ⋆ R) m := by
  rw [← sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨m12, mr, hun, hdisj, h12, hrm⟩
  rcases sep_iff.mp h12 with ⟨m1, m2, hun1, hdisj1, hm1, hm2⟩
  obtain ⟨bs2, hbs2, hbm2⟩ := h2 m2 hm2
  have hp' : p = a + BitVec.ofNat 64 bs1.length := by rw [hbs1]; exact hp
  refine ⟨bs1 ++ bs2, by simp [hbs1, hbs2], sep_iff.mpr ⟨m12, mr, hun, hdisj, ?_, hrm⟩⟩
  exact bytesMem_sep_join hp' (sep_iff.mpr ⟨m1, m2, hun1, hdisj1, hm1, hbm2⟩)

private theorem join_step_last {a p : BitVec 64} {n1 n2 : Nat}
    {P2 : Mem 64 → Prop} {m : Mem 64} {bs1 : List UInt8} (hbs1 : bs1.length = n1)
    (h2 : ∀ x, P2 x → ∃ bs2 : List UInt8, bs2.length = n2 ∧ bytesMem p bs2 x)
    (hp : p = a + BitVec.ofNat 64 n1)
    (hm : (bytesMem a bs1 ⋆ P2) m) :
    ∃ bs : List UInt8, bs.length = n1 + n2 ∧ bytesMem a bs m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hun1, hdisj1, hm1, hm2⟩
  obtain ⟨bs2, hbs2, hbm2⟩ := h2 m2 hm2
  have hp' : p = a + BitVec.ofNat 64 bs1.length := by rw [hbs1]; exact hp
  exact ⟨bs1 ++ bs2, by simp [hbs1, hbs2],
    bytesMem_sep_join hp' (sep_iff.mpr ⟨m1, m2, hun1, hdisj1, hm1, hbm2⟩)⟩

public theorem cecArenaMem_collapse_toNat {s : CecCtxState} {b : CecBufs}
    (hlay : CecLayoutInv s b) {m : Mem 64} (hm : cecArenaMem s b m) :
    ∃ bs : List UInt8, bs.length = s.work_end.toNat - s.work_base.toNat ∧
      bytesMem s.work_base bs m := by
  rcases hlay with ⟨_, _, _, _, _, h_orig, h_new, h_sub, h_ht, h_out, h_n2l, h_l2n, h_cone,
    h_lits, h_dim, h_subw, h_subw_nat, h_subw_lt, _, _,
    hl_orig, hl_new, hl_sub, hl_ht, hl_out, hl_n2l, hl_l2n, hl_cone, hl_lits, hl_dim⟩
  have hcb : cecCtxBytesNat = 240 := rfl
  unfold cecArenaMem at hm
  simp only [sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hctx, hrest⟩
  have hm0 : (bytesMem s.work_base (toCecCtx s).toBytes ⋆ _) m :=
    sep_iff.mpr ⟨ml, mr, hun, hdisj, cecCtxMem_to_bytesMem hctx, hrest⟩
  clear hctx ml mr hun hdisj hrest hm
  have hlen0 : (toCecCtx s).toBytes.length = 240 := toCecCtx_toBytes_len s
  have hp0 : s.orig_aig = s.work_base + BitVec.ofNat 64 240 := h_orig
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hlen0
    (fun _ hx => by obtain ⟨xs, hxl, hxb⟩ := array64_to_bytesMem _ _ hx
                    exact ⟨xs, by rw [hxl, hl_orig], hxb⟩) hp0 hm0
  have hp1 : s.new_aig = s.work_base + BitVec.ofNat 64 (240 + 8 * s.orig_len.toNat) := by
    rw [h_new, hp0, ptr_add_ofNat_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => by obtain ⟨xs, hxl, hxb⟩ := array64_to_bytesMem _ _ hx
                    exact ⟨xs, by rw [hxl, hl_new], hxb⟩) hp1 hm
  have hp2 : s.subst = s.work_base +
      BitVec.ofNat 64 (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat) := by
    rw [h_sub, hp1, ptr_add_ofNat_assoc, Nat.add_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => by obtain ⟨xs, hxl, hxb⟩ := array_i32_to_bytesMem _ _ hx
                    exact ⟨xs, by rw [hxl, hl_sub], hxb⟩) hp2 hm
  have hp3 : s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat) = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat) := by
    rw [hp2, ptr_add_ofNat_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => ⟨b.subPad, rfl, hx⟩) hp3 hm
  have hp4 : s.ht = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
        b.subPad.length) := by
    rw [h_ht, hp2, ptr_add_ofNat_assoc, ← Nat.add_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => by obtain ⟨xs, hxl, hxb⟩ := array_i32_to_bytesMem _ _ hx
                    exact ⟨xs, by rw [hxl, hl_ht], hxb⟩) hp4 hm
  have hp5 : s.out_pairs = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
        b.subPad.length + 4 * s.ht_cap.toNat) := by
    rw [h_out, hp4, ptr_add_ofNat_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => by obtain ⟨xs, hxl, hxb⟩ := array64_to_bytesMem _ _ hx
                    exact ⟨xs, by rw [hxl, hl_out], hxb⟩) hp5 hm
  have hp6 : s.node_to_local = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
        b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat) := by
    rw [h_n2l, hp5, ptr_add_ofNat_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => by obtain ⟨xs, hxl, hxb⟩ := array_i32_to_bytesMem _ _ hx
                    exact ⟨xs, by rw [hxl, hl_n2l], hxb⟩) hp6 hm
  have hp7 : s.local_to_node = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
        b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 4 * s.new_cap.toNat) := by
    rw [h_l2n, hp6, ptr_add_ofNat_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => by obtain ⟨xs, hxl, hxb⟩ := array_i32_to_bytesMem _ _ hx
                    exact ⟨xs, by rw [hxl, hl_l2n], hxb⟩) hp7 hm
  have hp8 : s.cone_buf = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
        b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 4 * s.new_cap.toNat +
        4 * s.new_cap.toNat) := by
    rw [h_cone, hp7, ptr_add_ofNat_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => by obtain ⟨xs, hxl, hxb⟩ := array_i32_to_bytesMem _ _ hx
                    exact ⟨xs, by rw [hxl, hl_cone], hxb⟩) hp8 hm
  have hp9 : s.lits_buf = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
        b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 4 * s.new_cap.toNat +
        4 * s.new_cap.toNat + 4 * s.new_cap.toNat) := by
    rw [h_lits, hp8, ptr_add_ofNat_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => by obtain ⟨xs, hxl, hxb⟩ := array_i32_to_bytesMem _ _ hx
                    exact ⟨xs, by rw [hxl, hl_lits, show 4 * 4 = 16 by decide], hxb⟩) hp9 hm
  have hp10 : s.dimacs_buf = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
        b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 4 * s.new_cap.toNat +
        4 * s.new_cap.toNat + 4 * s.new_cap.toNat + 16) := by
    rw [h_dim, hp9, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_ofNat_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_frame hbs
    (fun _ hx => ⟨b.dimBs, hl_dim, hx⟩) hp10 hm
  have hp11 : s.sub_work = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
        b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 4 * s.new_cap.toNat +
        4 * s.new_cap.toNat + 4 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat) := by
    rw [h_subw, hp10, ptr_add_ofNat_assoc]
  obtain ⟨bs, hbs, hm⟩ := join_step_last hbs
    (fun _ hx => cecSubWorkMem_to_raw hx) hp11 hm
  refine ⟨bs, ?_, hm⟩
  rw [hbs]
  have h12 : ∀ a b : Nat, a + 4 * b + 4 * b + 4 * b = a + 12 * b := fun _ _ => by omega
  rw [hcb] at h_subw_nat
  rw [h12]
  have hsub : ∀ wp sw we d : Nat, sw = wp + d → sw < we → d + (we - sw) = we - wp :=
    fun _ _ _ _ h1 h2 => by omega
  exact hsub s.work_base.toNat s.sub_work.toNat s.work_end.toNat _
    (by simpa only [Nat.add_assoc] using h_subw_nat) h_subw_lt

public theorem cecArenaMem_collapse_toNat_frame {s : CecCtxState} {b : CecBufs}
    {R : Mem 64 → Prop} (hlay : CecLayoutInv s b) {m : Mem 64}
    (hm : (cecArenaMem s b ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = s.work_end.toNat - s.work_base.toNat ∧
      (bytesMem s.work_base bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨bs, hlen, hbl⟩ := cecArenaMem_collapse_toNat hlay hl
  exact ⟨bs, hlen, sep_iff.mpr ⟨ml, mr, hun, hdisj, hbl, hr⟩⟩

public theorem cecArenaMem_collapse {s : CecCtxState} {b : CecBufs}
    (hlay : CecLayoutInv s b) {m : Mem 64} (hm : cecArenaMem s b m) :
    ∃ bs : List UInt8, bs.length = (s.work_end - s.work_base).toNat ∧
      bytesMem s.work_base bs m := by
  obtain ⟨bs, hlen, hbm⟩ := cecArenaMem_collapse_toNat hlay hm
  exact ⟨bs, hlen.trans (cecLayoutInv_work_bounds hlay).2.1.symm, hbm⟩

public theorem cecArenaMem_collapse_frame {s : CecCtxState} {b : CecBufs}
    {R : Mem 64 → Prop} (hlay : CecLayoutInv s b) {m : Mem 64}
    (hm : (cecArenaMem s b ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = (s.work_end - s.work_base).toNat ∧
      (bytesMem s.work_base bs ⋆ R) m := by
  obtain ⟨bs, hlen, hbm⟩ := cecArenaMem_collapse_toNat_frame hlay hm
  exact ⟨bs, hlen.trans (cecLayoutInv_work_bounds hlay).2.1.symm, hbm⟩

public theorem cecArenaMem_to_region {s : CecCtxState} {b : CecBufs}
    (hlay : CecLayoutInv s b) {m : Mem 64} (hm : cecArenaMem s b m) :
    region s.work_base (s.work_end - s.work_base).toNat m := by
  obtain ⟨bs, hlen, hbm⟩ := cecArenaMem_collapse hlay hm
  have hfit := (cecLayoutInv_work_bounds hlay).2.2.2
  rw [← (cecLayoutInv_work_bounds hlay).2.1] at hfit
  exact bytesMem_to_region_len hlen hfit hbm

/-! ## Inverse Build / Init Splits (`cec_compute_layout`, `cec_init_ctx`) -/

private theorem push_arr64 {Done : Mem 64 → Prop} {a : BitVec 64} {tail : List UInt8}
    (k : Nat) (hk : 8 * k ≤ tail.length) (hfit : 8 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (Done ⋆ bytesMem a tail) m) :
    ∃ (xs : List (BitVec 64)) (rem : List UInt8),
      xs.length = k ∧ rem.length = tail.length - 8 * k ∧
      ((Done ⋆ array64 a xs) ⋆ bytesMem (a + BitVec.ofNat 64 (8 * k)) rem) m := by
  rw [bytesMem_split a tail hk, ← sep_assoc, sep_comm Done, sep_assoc] at hm
  obtain ⟨xs, hlen, hm'⟩ := bytesMem_to_array64_frame k
    (by simp [List.length_take, Nat.min_eq_left hk]) hfit hm
  rw [← sep_assoc, sep_comm (array64 a xs)] at hm'
  exact ⟨xs, tail.drop (8 * k), hlen, by simp, hm'⟩

private theorem push_arri32 {Done : Mem 64 → Prop} {a : BitVec 64} {tail : List UInt8}
    (k : Nat) (hk : 4 * k ≤ tail.length) (hfit : 4 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (Done ⋆ bytesMem a tail) m) :
    ∃ (xs : List (BitVec 32)) (rem : List UInt8),
      xs.length = k ∧ rem.length = tail.length - 4 * k ∧
      ((Done ⋆ array (t := i32) a xs) ⋆ bytesMem (a + BitVec.ofNat 64 (4 * k)) rem) m := by
  rw [bytesMem_split a tail hk, ← sep_assoc, sep_comm Done, sep_assoc] at hm
  obtain ⟨xs, hlen, hm'⟩ := bytesMem_to_array_i32_frame k
    (by simp [List.length_take, Nat.min_eq_left hk]) hfit hm
  rw [← sep_assoc, sep_comm (array (t := i32) a xs)] at hm'
  exact ⟨xs, tail.drop (4 * k), hlen, by simp, hm'⟩

private theorem push_bytes {Done : Mem 64 → Prop} {a : BitVec 64} {tail : List UInt8}
    (k : Nat) (hk : k ≤ tail.length) {m : Mem 64}
    (hm : (Done ⋆ bytesMem a tail) m) :
    ∃ (bs rem : List UInt8),
      bs.length = k ∧ rem.length = tail.length - k ∧
      ((Done ⋆ bytesMem a bs) ⋆ bytesMem (a + BitVec.ofNat 64 k) rem) m := by
  rw [bytesMem_split a tail hk] at hm
  refine ⟨tail.take k, tail.drop k, by simp [List.length_take, Nat.min_eq_left hk], by simp, ?_⟩
  rwa [← sep_assoc] at hm

private theorem split_arena_part1 (s : CecCtxState) {tailBs : List UInt8} {m : Mem 64}
    (hlen : 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
      4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat ≤ tailBs.length)
    (horig : s.orig_aig = s.work_base + BitVec.ofNat 64 cecCtxBytesNat)
    (hnew : s.new_aig = s.orig_aig + BitVec.ofNat 64 (8 * s.orig_len.toNat))
    (hsub : s.subst = s.new_aig + BitVec.ofNat 64 (8 * s.new_cap.toNat))
    (hht : s.ht = s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)))
    (hout : s.out_pairs = s.ht + BitVec.ofNat 64 (4 * s.ht_cap.toNat))
    (hn2l : s.node_to_local = s.out_pairs + BitVec.ofNat 64 (8 * s.n_out.toNat))
    (hm : (cecCtxMem s.work_base s ⋆
      bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs) m) :
    ∃ (origW newW : List (BitVec 64)) (sub : List (BitVec 32)) (subPad : List UInt8)
      (ht : List (BitVec 32)) (outW : List (BitVec 64)) (rem : List UInt8),
      origW.length = s.orig_len.toNat ∧
      newW.length = s.new_cap.toNat ∧
      sub.length = s.orig_len.toNat ∧
      subPad.length = 4 * (s.orig_len.toNat % 2) ∧
      ht.length = s.ht_cap.toNat ∧
      outW.length = s.n_out.toNat ∧
      rem.length = tailBs.length - (8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
        4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat +
        8 * s.n_out.toNat) ∧
      ((cecCtxMem s.work_base s ⋆ array64 s.orig_aig origW ⋆ array64 s.new_aig newW ⋆
        array (t := i32) s.subst sub ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) subPad ⋆
        array (t := i32) s.ht ht ⋆ array64 s.out_pairs outW) ⋆
        bytesMem s.node_to_local rem) m := by
  have h8 : ∀ x : BitVec 32, 8 * x.toNat ≤ 2 ^ 64 := fun x =>
    Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt x.isLt)) (by decide)
  have h4 : ∀ x : BitVec 32, 4 * x.toNat ≤ 2 ^ 64 := fun x =>
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt x.isLt)) (by decide)
  have hL5 := Nat.le_trans (Nat.le_add_right _ _) hlen
  have hL4 := Nat.le_trans (Nat.le_add_right _ _) hL5
  have hL3 := Nat.le_trans (Nat.le_add_right _ _) hL4
  have hL2 := Nat.le_trans (Nat.le_add_right _ _) hL3
  have hL1 := Nat.le_trans (Nat.le_add_right _ _) hL2
  rw [← horig] at hm
  obtain ⟨origW, t1, l1, lt1, hm⟩ := push_arr64 s.orig_len.toNat hL1 (h8 _) hm
  rw [← hnew] at hm
  obtain ⟨newW, t2, l2, lt2, hm⟩ :=
    push_arr64 s.new_cap.toNat (by rw [lt1]; exact Nat.le_sub_of_add_le' hL2) (h8 _) hm
  rw [← hsub] at hm
  obtain ⟨sub, t3, l3, lt3, hm⟩ :=
    push_arri32 s.orig_len.toNat
      (by rw [lt2, lt1, Nat.sub_sub]; exact Nat.le_sub_of_add_le' hL3) (h4 _) hm
  obtain ⟨subPad, t4, l4, lt4, hm⟩ :=
    push_bytes (4 * (s.orig_len.toNat % 2))
      (by rw [lt3, lt2, lt1]; simp only [Nat.sub_sub]; exact Nat.le_sub_of_add_le' hL4) hm
  rw [ptr_add_ofNat_assoc, ← hht] at hm
  obtain ⟨ht, t5, l5, lt5, hm⟩ :=
    push_arri32 s.ht_cap.toNat
      (by rw [lt4, lt3, lt2, lt1]; simp only [Nat.sub_sub]; exact Nat.le_sub_of_add_le' hL5)
      (h4 _) hm
  rw [← hout] at hm
  obtain ⟨outW, t6, l6, lt6, hm⟩ :=
    push_arr64 s.n_out.toNat
      (by rw [lt5, lt4, lt3, lt2, lt1]; simp only [Nat.sub_sub]; exact Nat.le_sub_of_add_le' hlen)
      (h8 _) hm
  rw [← hn2l] at hm
  exact ⟨origW, newW, sub, subPad, ht, outW, t6, l1, l2, l3, l4, l5, l6,
    by rw [lt6, lt5, lt4, lt3, lt2, lt1]; simp only [Nat.sub_sub], hm⟩

private theorem split_arena_part2 {Done : Mem 64 → Prop} (s : CecCtxState) {rem : List UInt8}
    {m : Mem 64}
    (hlen : 12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat ≤ rem.length)
    (hl2n : s.local_to_node = s.node_to_local + BitVec.ofNat 64 (4 * s.new_cap.toNat))
    (hcone : s.cone_buf = s.local_to_node + BitVec.ofNat 64 (4 * s.new_cap.toNat))
    (hlits : s.lits_buf = s.cone_buf + BitVec.ofNat 64 (4 * s.new_cap.toNat))
    (hdim : s.dimacs_buf = s.lits_buf + 16#64)
    (hsubw : s.sub_work = s.dimacs_buf + BitVec.ofNat 64 s.dimacs_cap.toNat)
    (hm : (Done ⋆ bytesMem s.node_to_local rem) m) :
    ∃ (n2l l2n cone lits : List (BitVec 32)) (dimBs rem2 : List UInt8),
      n2l.length = s.new_cap.toNat ∧ l2n.length = s.new_cap.toNat ∧
      cone.length = s.new_cap.toNat ∧ lits.length = 4 ∧ dimBs.length = s.dimacs_cap.toNat ∧
      rem2.length = rem.length - (12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat) ∧
      ((Done ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
        array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs) ⋆
        bytesMem s.sub_work rem2) m := by
  have h4 : 4 * s.new_cap.toNat ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt s.new_cap.isLt)) (by decide)
  have h12 : 4 * s.new_cap.toNat + 4 * s.new_cap.toNat + 4 * s.new_cap.toNat =
      12 * s.new_cap.toNat := by
    have : ∀ n : Nat, 4 * n + 4 * n + 4 * n = 12 * n := fun _ => by omega
    exact this _
  have hlen' : 4 * s.new_cap.toNat + 4 * s.new_cap.toNat + 4 * s.new_cap.toNat + 16 +
      s.dimacs_cap.toNat ≤ rem.length := by rwa [h12]
  have hL4 := Nat.le_trans (Nat.le_add_right _ _) hlen'
  have hL3 := Nat.le_trans (Nat.le_add_right _ _) hL4
  have hL2 := Nat.le_trans (Nat.le_add_right _ _) hL3
  have hL1 := Nat.le_trans (Nat.le_add_right _ _) hL2
  obtain ⟨n2l, t7, l7, lt7, hm⟩ := push_arri32 s.new_cap.toNat hL1 h4 hm
  rw [← hl2n] at hm
  obtain ⟨l2n, t8, l8, lt8, hm⟩ :=
    push_arri32 s.new_cap.toNat (by rw [lt7]; exact Nat.le_sub_of_add_le' hL2) h4 hm
  rw [← hcone] at hm
  obtain ⟨cone, t9, l9, lt9, hm⟩ :=
    push_arri32 s.new_cap.toNat
      (by rw [lt8, lt7, Nat.sub_sub]; exact Nat.le_sub_of_add_le' hL3) h4 hm
  rw [← hlits] at hm
  obtain ⟨lits, t10, l10, lt10, hm⟩ :=
    push_arri32 4
      (by rw [lt9, lt8, lt7]; simp only [Nat.sub_sub]; exact Nat.le_sub_of_add_le' hL4)
      (by decide) hm
  rw [show 4 * 4 = 16 by decide,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← hdim] at hm
  obtain ⟨dimBs, t11, l11, lt11, hm⟩ :=
    push_bytes s.dimacs_cap.toNat
      (by rw [lt10, lt9, lt8, lt7]; simp only [Nat.sub_sub]
          exact Nat.le_sub_of_add_le' hlen') hm
  rw [← hsubw] at hm
  exact ⟨n2l, l2n, cone, lits, dimBs, t11, l7, l8, l9, l10, l11,
    by rw [lt11, lt10, lt9, lt8, lt7]; simp only [Nat.sub_sub, h12], hm⟩

private theorem cecArenaMem_of_raw_tail_base {s : CecCtxState} {tailBs : List UInt8}
    {m : Mem 64}
    (hbase : s.work_base.toNat % 8 = 0)
    (hnewcap : s.new_cap.toNat % 2 = 0)
    (hhtcap : s.ht_cap.toNat % 2 = 0)
    (hdimcap : s.dimacs_cap.toNat % 8 = 0)
    (hkok : s.kitten_ok = 0#32)
    (hdim_lo : 64 ≤ s.dimacs_cap.toNat)
    (hdim_hi : s.dimacs_cap.toNat ≤ cecDimacsBoundNat)
    (horig : s.orig_aig = s.work_base + BitVec.ofNat 64 cecCtxBytesNat)
    (hnew : s.new_aig = s.orig_aig + BitVec.ofNat 64 (8 * s.orig_len.toNat))
    (hsub : s.subst = s.new_aig + BitVec.ofNat 64 (8 * s.new_cap.toNat))
    (hht : s.ht = s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)))
    (hout : s.out_pairs = s.ht + BitVec.ofNat 64 (4 * s.ht_cap.toNat))
    (hn2l : s.node_to_local = s.out_pairs + BitVec.ofNat 64 (8 * s.n_out.toNat))
    (hl2n : s.local_to_node = s.node_to_local + BitVec.ofNat 64 (4 * s.new_cap.toNat))
    (hcone : s.cone_buf = s.local_to_node + BitVec.ofNat 64 (4 * s.new_cap.toNat))
    (hlits : s.lits_buf = s.cone_buf + BitVec.ofNat 64 (4 * s.new_cap.toNat))
    (hdim : s.dimacs_buf = s.lits_buf + 16#64)
    (hsubw : s.sub_work = s.dimacs_buf + BitVec.ofNat 64 s.dimacs_cap.toNat)
    (hsubw_nat : s.sub_work.toNat = s.work_base.toNat + cecCtxBytesNat +
      8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
      4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat +
      12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat)
    (hsubw_lt : s.sub_work.toNat < s.work_end.toNat)
    (htail_len : s.work_base.toNat + cecCtxBytesNat + tailBs.length = s.work_end.toNat)
    (hm : (cecCtxMem s.work_base s ⋆
      bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs) m) :
    ∃ b : CecBufs, CecLayoutInv s b ∧ cecArenaMem s b m := by
  have htot_le : 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
      4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat +
      (12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat) ≤ tailBs.length := by
    have hlt' : s.work_base.toNat + cecCtxBytesNat +
        (8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat +
          (12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat)) ≤
        s.work_base.toNat + cecCtxBytesNat + tailBs.length := by
      rw [htail_len]
      have hsw' : s.work_base.toNat + cecCtxBytesNat +
          (8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
            4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat +
            (12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat)) < s.work_end.toNat := by
        rw [hsubw_nat] at hsubw_lt
        simpa only [Nat.add_assoc] using hsubw_lt
      exact Nat.le_of_lt hsw'
    exact Nat.le_of_add_le_add_left hlt'
  have hp1_le : 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
      4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat ≤ tailBs.length :=
    Nat.le_trans (Nat.le_add_right _ _) htot_le
  obtain ⟨origW, newW, sub, subPad, ht, outW, rem1, l1, l2, l3, l4, l5, l6, hrem1, hm1⟩ :=
    split_arena_part1 s hp1_le horig hnew hsub hht hout hn2l hm
  have hp2_le : 12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat ≤ rem1.length := by
    rw [hrem1]; exact Nat.le_sub_of_add_le' htot_le
  obtain ⟨n2l, l2n, cone, lits, dimBs, rem2, l7, l8, l9, l10, l11, hrem2, hm2⟩ :=
    split_arena_part2 s hp2_le hl2n hcone hlits hdim hsubw hm1
  have hrem2' : rem2.length = s.work_end.toNat - s.sub_work.toNat := by
    rw [hrem2, hrem1, Nat.sub_sub, ← htail_len, hsubw_nat]
    have hsubEq : ∀ a b c : Nat, b - c = a + b - (a + c) := fun _ _ _ => by omega
    simpa only [Nat.add_assoc] using
      hsubEq (s.work_base.toNat + cecCtxBytesNat) tailBs.length
        (8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat +
          (12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat))
  have hkokb : (s.kitten_ok != 0#32) = false := by simp [hkok]
  refine ⟨⟨origW, newW, sub, subPad, ht, outW, n2l, l2n, cone, lits, dimBs⟩, ?_, ?_⟩
  · exact ⟨hbase, hnewcap, hhtcap, hdimcap, l4, horig, hnew, hsub,
      by rw [l4]; exact hht, hout, hn2l, hl2n, hcone, hlits, hdim, hsubw,
      by rw [l4]; exact hsubw_nat, hsubw_lt, hdim_lo, hdim_hi,
      l1, l2, l3, l5, l6, l7, l8, l9, l10, l11⟩
  · unfold cecArenaMem cecSubWorkMem
    simp only [hkokb, Bool.false_eq_true, ↓reduceIte]
    exact sep_mono_r (fun _ hrem => ⟨rem2, hrem2', hrem⟩) hm2

public theorem cecArenaMem_of_raw_tail {s : CecCtxState} {tailBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hbase : s.work_base.toNat % 8 = 0)
    (hnewcap : s.new_cap.toNat % 2 = 0)
    (hhtcap : s.ht_cap.toNat % 2 = 0)
    (hdimcap : s.dimacs_cap.toNat % 8 = 0)
    (hkok : s.kitten_ok = 0#32)
    (hdim_lo : 64 ≤ s.dimacs_cap.toNat)
    (hdim_hi : s.dimacs_cap.toNat ≤ cecDimacsBoundNat)
    (horig : s.orig_aig = s.work_base + BitVec.ofNat 64 cecCtxBytesNat)
    (hnew : s.new_aig = s.orig_aig + BitVec.ofNat 64 (8 * s.orig_len.toNat))
    (hsub : s.subst = s.new_aig + BitVec.ofNat 64 (8 * s.new_cap.toNat))
    (hht : s.ht = s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat + 4 * (s.orig_len.toNat % 2)))
    (hout : s.out_pairs = s.ht + BitVec.ofNat 64 (4 * s.ht_cap.toNat))
    (hn2l : s.node_to_local = s.out_pairs + BitVec.ofNat 64 (8 * s.n_out.toNat))
    (hl2n : s.local_to_node = s.node_to_local + BitVec.ofNat 64 (4 * s.new_cap.toNat))
    (hcone : s.cone_buf = s.local_to_node + BitVec.ofNat 64 (4 * s.new_cap.toNat))
    (hlits : s.lits_buf = s.cone_buf + BitVec.ofNat 64 (4 * s.new_cap.toNat))
    (hdim : s.dimacs_buf = s.lits_buf + 16#64)
    (hsubw : s.sub_work = s.dimacs_buf + BitVec.ofNat 64 s.dimacs_cap.toNat)
    (hsubw_nat : s.sub_work.toNat = s.work_base.toNat + cecCtxBytesNat +
      8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
      4 * (s.orig_len.toNat % 2) + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat +
      12 * s.new_cap.toNat + 16 + s.dimacs_cap.toNat)
    (hsubw_lt : s.sub_work.toNat < s.work_end.toNat)
    (htail_len : s.work_base.toNat + cecCtxBytesNat + tailBs.length = s.work_end.toNat)
    (hm : (cecCtxMem s.work_base s ⋆
      bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m) :
    ∃ b : CecBufs, CecLayoutInv s b ∧ (cecArenaMem s b ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨b, hlay, hba⟩ := cecArenaMem_of_raw_tail_base hbase hnewcap hhtcap hdimcap hkok
    hdim_lo hdim_hi horig hnew hsub hht hout hn2l hl2n hcone hlits hdim hsubw hsubw_nat
    hsubw_lt htail_len hl
  exact ⟨b, hlay, sep_iff.mpr ⟨ml, mr, hun, hdisj, hba, hr⟩⟩

public theorem bytesMem_split_ctx_tail {workPtr : BitVec 64} {workBs : List UInt8}
    {R : Mem 64 → Prop} (hge : cecCtxBytesNat ≤ workBs.length) {m : Mem 64}
    (hm : (bytesMem workPtr workBs ⋆ R) m) :
    ∃ (s : CecCtxState) (tailBs : List UInt8),
      tailBs.length = workBs.length - cecCtxBytesNat ∧
      (cecCtxMem workPtr s ⋆
        bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m := by
  have h240 : 240 ≤ workBs.length := hge
  rw [bytesMem_split workPtr workBs hge, sep_assoc] at hm
  obtain ⟨s, hm'⟩ := bytesMem_to_cecCtxMem_frame
    (by simp [cecCtxBytesNat, List.length_take, Nat.min_eq_left h240]) hm
  exact ⟨s, workBs.drop cecCtxBytesNat, by simp, by rwa [← sep_assoc] at hm'⟩

/-! ## Footprint Focus Equalities (`strash*`, `cone*`, `Driver` Helpers) -/

public theorem cecArenaMem_eq_strashStateMem (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (strashStateMem s.work_base s b.newW b.ht ⋆
        array64 s.orig_aig b.origW ⋆
        array (t := i32) s.subst b.sub ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array64 s.out_pairs b.outW ⋆
        array (t := i32) s.node_to_local b.n2l ⋆
        array (t := i32) s.local_to_node b.l2n ⋆
        array (t := i32) s.cone_buf b.cone ⋆
        array (t := i32) s.lits_buf b.lits ⋆
        bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  unfold cecArenaMem strashStateMem
  ac_rfl

public theorem cecArenaMem_eq_strashStepMem (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (strashStepMem s.work_base s b.origW b.newW b.sub b.ht ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array64 s.out_pairs b.outW ⋆
        array (t := i32) s.node_to_local b.n2l ⋆
        array (t := i32) s.local_to_node b.l2n ⋆
        array (t := i32) s.cone_buf b.cone ⋆
        array (t := i32) s.lits_buf b.lits ⋆
        bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  unfold cecArenaMem strashStepMem
  ac_rfl

public theorem cecArenaMem_eq_coneMapMem (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (coneMapMem s.work_base s b.newW b.n2l b.l2n b.cone ⋆
        array64 s.orig_aig b.origW ⋆
        array (t := i32) s.subst b.sub ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array (t := i32) s.ht b.ht ⋆
        array64 s.out_pairs b.outW ⋆
        array (t := i32) s.lits_buf b.lits ⋆
        bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  unfold cecArenaMem coneMapMem
  ac_rfl

public theorem cecArenaMem_eq_coneSatMem (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (coneSatMem s b.newW b.n2l b.l2n b.cone b.lits b.dimBs ⋆
        array64 s.orig_aig b.origW ⋆
        array (t := i32) s.subst b.sub ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array (t := i32) s.ht b.ht ⋆
        array64 s.out_pairs b.outW) := by
  unfold cecArenaMem coneSatMem
  ac_rfl

public theorem coneSatMem_eq_coneMapMem (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone lits : List (BitVec 32)) (dimBs : List UInt8) :
    coneSatMem s newW n2l l2n cone lits dimBs =
      (coneMapMem s.work_base s newW n2l l2n cone ⋆
        array (t := i32) s.lits_buf lits ⋆
        bytesMem s.dimacs_buf dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  unfold coneSatMem coneMapMem
  simp only [sep_assoc]

public theorem coneSatMem_eq_initKitten (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone lits : List (BitVec 32)) (dimBs : List UInt8) :
    coneSatMem s newW n2l l2n cone lits dimBs =
      (cecCtxMem s.work_base s ⋆
        bytesMem s.dimacs_buf dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
        array64 s.new_aig newW ⋆
        array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆
        array (t := i32) s.cone_buf cone ⋆
        array (t := i32) s.lits_buf lits) := by
  unfold coneSatMem
  ac_rfl

public theorem cecArenaMem_eq_initTables (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (cecCtxMem s.work_base s ⋆
        array64 s.new_aig b.newW ⋆
        array (t := i32) s.subst b.sub ⋆
        array (t := i32) s.ht b.ht ⋆
        array (t := i32) s.node_to_local b.n2l ⋆
        array64 s.orig_aig b.origW ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array64 s.out_pairs b.outW ⋆
        array (t := i32) s.local_to_node b.l2n ⋆
        array (t := i32) s.cone_buf b.cone ⋆
        array (t := i32) s.lits_buf b.lits ⋆
        bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  unfold cecArenaMem
  ac_rfl

public theorem cecArenaMem_eq_parseGates (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (cecCtxMem s.work_base s ⋆
        array64 s.orig_aig b.origW ⋆
        array64 s.new_aig b.newW ⋆
        array (t := i32) s.subst b.sub ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array (t := i32) s.ht b.ht ⋆
        array64 s.out_pairs b.outW ⋆
        array (t := i32) s.node_to_local b.n2l ⋆
        array (t := i32) s.local_to_node b.l2n ⋆
        array (t := i32) s.cone_buf b.cone ⋆
        array (t := i32) s.lits_buf b.lits ⋆
        bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  unfold cecArenaMem
  ac_rfl

public theorem cecArenaMem_eq_parseOuts (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (cecCtxMem s.work_base s ⋆
        array64 s.out_pairs b.outW ⋆
        array64 s.orig_aig b.origW ⋆
        array64 s.new_aig b.newW ⋆
        array (t := i32) s.subst b.sub ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array (t := i32) s.ht b.ht ⋆
        array (t := i32) s.node_to_local b.n2l ⋆
        array (t := i32) s.local_to_node b.l2n ⋆
        array (t := i32) s.cone_buf b.cone ⋆
        array (t := i32) s.lits_buf b.lits ⋆
        bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  unfold cecArenaMem
  ac_rfl

public theorem cecArenaMem_eq_evalOrigCex (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (cecCtxMem s.work_base s ⋆
        array64 s.orig_aig b.origW ⋆
        array64 s.out_pairs b.outW ⋆
        array (t := i32) s.local_to_node b.l2n ⋆
        array64 s.new_aig b.newW ⋆
        array (t := i32) s.subst b.sub ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array (t := i32) s.ht b.ht ⋆
        array (t := i32) s.node_to_local b.n2l ⋆
        array (t := i32) s.cone_buf b.cone ⋆
        array (t := i32) s.lits_buf b.lits ⋆
        bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  unfold cecArenaMem
  ac_rfl

end LeanQbe.T.Examples.Cec.Proofs.Common
