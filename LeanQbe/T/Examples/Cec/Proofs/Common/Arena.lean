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
- `cecArenaMem_collapse_toNat_frame` & inverse `cecArenaMem_of_raw_tail`
- Exact AC focus equalities for `strashStepMem`, `coneMapMem`, `coneSatMem`, `cec_init_tables`,
  `cec_parse_gates`, `cec_parse_outs`, and `cec_init_kitten`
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

private theorem cecSubWorkMem_to_raw {subWork : BitVec 64} {subAvail : Nat} {kittenOk : Bool}
    {hp : BitVec 64} {maxV : Nat} {m : Mem 64}
    (hm : cecSubWorkMem subWork subAvail kittenOk hp maxV m) :
    cecSubWorkRaw subWork subAvail m := by
  cases kittenOk
  · exact hm
  · exact hm.1

private theorem cecSubWorkMem_to_region {subWork : BitVec 64} {subAvail : Nat} {kittenOk : Bool}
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
  have h12 : (region subWork 2304 ⋆
      (region hp 1152 ⋆ region (hp + 1152#64) (subAvail - 3456))) m := by
    sep_frame hm using [hreg_l, hreg_m]
  rw [region_merge_of_sum (rfl : hp + 1152#64 = hp + BitVec.ofNat 64 1152)
      (by omega : 1152 + (subAvail - 3456) = subAvail - 2304) (by omega),
    region_merge_of_sum (hhp : hp = subWork + BitVec.ofNat 64 2304)
      (by omega : 2304 + (subAvail - 2304) = subAvail) hfit] at h12
  exact ⟨region_to_cecSubWorkRaw hfit h12, h, ext, hmin, hhp, hbound, hext, hhdr, hm⟩

/-! ## `cecArenaMem_collapse_toNat_frame` via V2.9 Zero-Quotation Recipes -/

private theorem bytesMem_sep_join {a p : BitVec 64} {xs ys : List UInt8}
    (hp : p = a + BitVec.ofNat 64 xs.length) {m : Mem 64}
    (hm : (bytesMem a xs ⋆ bytesMem p ys) m) : bytesMem a (xs ++ ys) m := by
  rwa [bytesMem_join hp] at hm

private theorem join_step {a cur nxt : BitVec 64} {d k : Nat}
    {P2 R : Mem 64 → Prop} {m : Mem 64} {bs1 : List UInt8}
    (hbs1 : bs1.length = d) (hcur : cur = a + BitVec.ofNat 64 d)
    (hnxt : nxt = cur + BitVec.ofNat 64 k)
    (h2 : ∀ x, P2 x → ∃ bs2 : List UInt8, bs2.length = k ∧ bytesMem cur bs2 x)
    (hm : (bytesMem a bs1 ⋆ (P2 ⋆ R)) m) :
    ∃ bs : List UInt8,
      bs.length = d + k ∧ nxt = a + BitVec.ofNat 64 (d + k) ∧ (bytesMem a bs ⋆ R) m := by
  rw [← sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨m12, mr, hun, hdisj, h12, hrm⟩
  rcases sep_iff.mp h12 with ⟨m1, m2, hun1, hdisj1, hm1, hm2⟩
  obtain ⟨bs2, hbs2, hbm2⟩ := h2 m2 hm2
  have hp' : cur = a + BitVec.ofNat 64 bs1.length := hbs1 ▸ hcur
  refine ⟨bs1 ++ bs2, by simp [hbs1, hbs2], by rw [hnxt, hcur, ptr_add_ofNat_assoc],
    sep_iff.mpr ⟨m12, mr, hun, hdisj,
      bytesMem_sep_join hp' (sep_iff.mpr ⟨m1, m2, hun1, hdisj1, hm1, hbm2⟩), hrm⟩⟩

private theorem join_arr64 {a cur nxt : BitVec 64} {d n : Nat} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {bs1 : List UInt8}
    (hbs1 : bs1.length = d) (hcur : cur = a + BitVec.ofNat 64 d)
    (hnxt : nxt = cur + BitVec.ofNat 64 (8 * n)) (hl : ws.length = n)
    (hm : (bytesMem a bs1 ⋆ (array64 cur ws ⋆ R)) m) :
    ∃ bs : List UInt8,
      bs.length = d + 8 * n ∧ nxt = a + BitVec.ofNat 64 (d + 8 * n) ∧ (bytesMem a bs ⋆ R) m :=
  join_step hbs1 hcur hnxt (fun _ hx => by
    obtain ⟨xs, hxl, hxb⟩ := array64_to_bytesMem _ _ hx
    exact ⟨xs, hl ▸ hxl, hxb⟩) hm

private theorem join_arri32 {a cur nxt : BitVec 64} {d n : Nat} {ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {bs1 : List UInt8}
    (hbs1 : bs1.length = d) (hcur : cur = a + BitVec.ofNat 64 d)
    (hnxt : nxt = cur + BitVec.ofNat 64 (4 * n)) (hl : ws.length = n)
    (hm : (bytesMem a bs1 ⋆ (array (t := i32) cur ws ⋆ R)) m) :
    ∃ bs : List UInt8,
      bs.length = d + 4 * n ∧ nxt = a + BitVec.ofNat 64 (d + 4 * n) ∧ (bytesMem a bs ⋆ R) m :=
  join_step hbs1 hcur hnxt (fun _ hx => by
    obtain ⟨xs, hxl, hxb⟩ := array_i32_to_bytesMem _ _ hx
    exact ⟨xs, hl ▸ hxl, hxb⟩) hm

private theorem join_bytes {a cur nxt : BitVec 64} {d k : Nat} {xs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {bs1 : List UInt8}
    (hbs1 : bs1.length = d) (hcur : cur = a + BitVec.ofNat 64 d)
    (hnxt : nxt = cur + BitVec.ofNat 64 k) (hl : xs.length = k)
    (hm : (bytesMem a bs1 ⋆ (bytesMem cur xs ⋆ R)) m) :
    ∃ bs : List UInt8,
      bs.length = d + k ∧ nxt = a + BitVec.ofNat 64 (d + k) ∧ (bytesMem a bs ⋆ R) m :=
  join_step hbs1 hcur hnxt (fun _ hx => ⟨xs, hl, hx⟩) hm

local fc_recipe! step_join (lem hnxt hl) :=
  "obtain ⟨bs, hbs, hcur, hm⟩ := $lem hbs hcur $hnxt $hl hm"

private theorem cecArenaMem_collapse_toNat {s : CecCtxState} {b : CecBufs}
    (hlay : CecLayoutInv s b) {m : Mem 64} (hm : cecArenaMem s b m) :
    ∃ bs : List UInt8, bs.length = s.work_end.toNat - s.work_base.toNat ∧
      bytesMem s.work_base bs m := by
  rcases hlay with ⟨_, _, _, _, _, h_orig, h_new, h_sub, h_ht, h_out, h_n2l, h_l2n, h_cone,
    h_lits, h_dim, h_subw, h_subw_nat, h_subw_lt, _, _,
    hl_orig, hl_new, hl_sub, hl_ht, hl_out, hl_n2l, hl_l2n, hl_cone, hl_lits, hl_dim⟩
  unfold cecArenaMem at hm
  simp only [sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hctx, hrest⟩
  have h0 : ∃ bs : List UInt8, bs.length = 240 ∧ (bytesMem s.work_base bs ⋆ _) m :=
    ⟨(toCecCtx s).toBytes, toCecCtx_toBytes_len s,
      sep_iff.mpr ⟨ml, mr, hun, hdisj, cecCtxMem_to_bytesMem hctx, hrest⟩⟩
  clear hctx ml mr hun hdisj hrest hm
  obtain ⟨bs, hbs, hm⟩ := h0
  have hcur : s.orig_aig = s.work_base + BitVec.ofNat 64 240 := h_orig
  frecipe step_join join_arr64 h_new hl_orig
  frecipe step_join join_arr64 h_sub hl_new
  frecipe step_join join_arri32 (rfl) hl_sub
  have h_ht' : s.ht = (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) +
      BitVec.ofNat 64 b.subPad.length := by rw [h_ht, ptr_add_ofNat_assoc]
  frecipe step_join join_bytes h_ht' (rfl)
  frecipe step_join join_arri32 h_out hl_ht
  frecipe step_join join_arr64 h_n2l hl_out
  frecipe step_join join_arri32 h_l2n hl_n2l
  frecipe step_join join_arri32 h_cone hl_l2n
  frecipe step_join join_arri32 h_lits hl_cone
  have h_dim' : s.dimacs_buf = s.lits_buf + BitVec.ofNat 64 (4 * 4) := h_dim
  frecipe step_join join_arri32 h_dim' hl_lits
  frecipe step_join join_bytes h_subw hl_dim
  rcases sep_iff.mp hm with ⟨m1, m2, hun1, hdisj1, hm1, hm2⟩
  obtain ⟨bs2, hbs2, hbm2⟩ := cecSubWorkMem_to_raw hm2
  refine ⟨bs ++ bs2, ?_,
    bytesMem_sep_join (hbs ▸ hcur) (sep_iff.mpr ⟨m1, m2, hun1, hdisj1, hm1, hbm2⟩)⟩
  rw [List.length_append, hbs, hbs2]
  have hcb : cecCtxBytesNat = 240 := rfl
  have h12 : ∀ a b : Nat, a + 4 * b + 4 * b + 4 * b = a + 12 * b := fun _ _ => by omega
  have hsub : ∀ wp sw we d : Nat, sw = wp + d → sw < we → d + (we - sw) = we - wp :=
    fun _ _ _ _ h1 h2 => by omega
  rw [hcb] at h_subw_nat
  rw [h12]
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

/-! ## Inverse Build / Init Splits (`cec_compute_layout`, `cec_init_ctx`) -/

private theorem pop_arr64 {Done : Mem 64 → Prop} {a nxt : BitVec 64} {tail : List UInt8}
    {k rest : Nat} (hk : 8 * k + rest ≤ tail.length) (hfit : 8 * k ≤ 2 ^ 64)
    (hnxt : nxt = a + BitVec.ofNat 64 (8 * k)) {m : Mem 64}
    (hm : (Done ⋆ bytesMem a tail) m) :
    ∃ (xs : List (BitVec 64)) (rem : List UInt8),
      xs.length = k ∧ rest ≤ rem.length ∧ rem.length + 8 * k = tail.length ∧
      ((Done ⋆ array64 a xs) ⋆ bytesMem nxt rem) m := by
  have hk0 : 8 * k ≤ tail.length := by omega
  rw [bytesMem_split a tail hk0, ← sep_assoc, sep_comm Done, sep_assoc] at hm
  obtain ⟨xs, hlen, hm'⟩ := bytesMem_to_array64_frame k
    (by simp [List.length_take, Nat.min_eq_left hk0]) hfit hm
  rw [← sep_assoc, sep_comm (array64 a xs), ← hnxt] at hm'
  exact ⟨xs, tail.drop (8 * k), hlen, by simp; omega, by simp; omega, hm'⟩

private theorem pop_arri32 {Done : Mem 64 → Prop} {a nxt : BitVec 64} {tail : List UInt8}
    {k rest : Nat} (hk : 4 * k + rest ≤ tail.length) (hfit : 4 * k ≤ 2 ^ 64)
    (hnxt : nxt = a + BitVec.ofNat 64 (4 * k)) {m : Mem 64}
    (hm : (Done ⋆ bytesMem a tail) m) :
    ∃ (xs : List (BitVec 32)) (rem : List UInt8),
      xs.length = k ∧ rest ≤ rem.length ∧ rem.length + 4 * k = tail.length ∧
      ((Done ⋆ array (t := i32) a xs) ⋆ bytesMem nxt rem) m := by
  have hk0 : 4 * k ≤ tail.length := by omega
  rw [bytesMem_split a tail hk0, ← sep_assoc, sep_comm Done, sep_assoc] at hm
  obtain ⟨xs, hlen, hm'⟩ := bytesMem_to_array_i32_frame k
    (by simp [List.length_take, Nat.min_eq_left hk0]) hfit hm
  rw [← sep_assoc, sep_comm (array (t := i32) a xs), ← hnxt] at hm'
  exact ⟨xs, tail.drop (4 * k), hlen, by simp; omega, by simp; omega, hm'⟩

private theorem pop_bytes {Done : Mem 64 → Prop} {a nxt : BitVec 64} {tail : List UInt8}
    {k rest : Nat} (hk : k + rest ≤ tail.length)
    (hnxt : nxt = a + BitVec.ofNat 64 k) {m : Mem 64}
    (hm : (Done ⋆ bytesMem a tail) m) :
    ∃ (bs rem : List UInt8),
      bs.length = k ∧ rest ≤ rem.length ∧ rem.length + k = tail.length ∧
      ((Done ⋆ bytesMem a bs) ⋆ bytesMem nxt rem) m := by
  have hk0 : k ≤ tail.length := by omega
  rw [bytesMem_split a tail hk0, ← sep_assoc, ← hnxt] at hm
  exact ⟨tail.take k, tail.drop k, by simp [List.length_take, Nat.min_eq_left hk0],
    by simp; omega, by simp; omega, hm⟩

local fc_recipe! step_pop_w (lem xs rem lxs eId hfit hnxt) :=
  "obtain ⟨$xs, $rem, $lxs, hle, $eId, hm⟩ := $lem hle $hfit $hnxt hm"

local fc_recipe! step_pop_b (xs rem lxs eId hnxt) :=
  "obtain ⟨$xs, $rem, $lxs, hle, $eId, hm⟩ := pop_bytes hle $hnxt hm"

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
  have h8 : ∀ x : BitVec 32, 8 * x.toNat ≤ 2 ^ 64 := fun x =>
    Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt x.isLt)) (by decide)
  have h4 : ∀ x : BitVec 32, 4 * x.toNat ≤ 2 ^ 64 := fun x =>
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt x.isLt)) (by decide)
  have htot_le : 8 * s.orig_len.toNat + (8 * s.new_cap.toNat + (4 * s.orig_len.toNat +
      (4 * (s.orig_len.toNat % 2) + (4 * s.ht_cap.toNat + (8 * s.n_out.toNat +
      (4 * s.new_cap.toNat + (4 * s.new_cap.toNat + (4 * s.new_cap.toNat +
      (4 * 4 + (s.dimacs_cap.toNat + (s.work_end.toNat - s.sub_work.toNat))))))))))) =
      tailBs.length := by
    have hEq : ∀ wb ctx sw we t d : Nat,
        sw = wb + ctx + d → sw < we → wb + ctx + t = we → d + (we - sw) = t :=
      fun _ _ _ _ _ _ h1 h2 h3 => by omega
    have hd := hEq s.work_base.toNat cecCtxBytesNat s.sub_work.toNat s.work_end.toNat
      tailBs.length _ (by simpa only [Nat.add_assoc] using hsubw_nat) hsubw_lt htail_len
    omega
  have hle : 8 * s.orig_len.toNat + (8 * s.new_cap.toNat + (4 * s.orig_len.toNat +
      (4 * (s.orig_len.toNat % 2) + (4 * s.ht_cap.toNat + (8 * s.n_out.toNat +
      (4 * s.new_cap.toNat + (4 * s.new_cap.toNat + (4 * s.new_cap.toNat +
      (4 * 4 + (s.dimacs_cap.toNat + (s.work_end.toNat - s.sub_work.toNat))))))))))) ≤
      tailBs.length := Nat.le_of_eq htot_le
  have hht' : s.ht = (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) +
      BitVec.ofNat 64 (4 * (s.orig_len.toNat % 2)) := by rw [hht, ptr_add_ofNat_assoc]
  have hdim' : s.dimacs_buf = s.lits_buf + BitVec.ofNat 64 (4 * 4) := hdim
  rw [← horig] at hm
  frecipe step_pop_w pop_arr64 origW t1 l1 e1 (h8 _) hnew
  frecipe step_pop_w pop_arr64 newW t2 l2 e2 (h8 _) hsub
  frecipe step_pop_w pop_arri32 sub t3 l3 e3 (h4 _) (rfl)
  frecipe step_pop_b subPad t4 l4 e4 hht'
  frecipe step_pop_w pop_arri32 ht t5 l5 e5 (h4 _) hout
  frecipe step_pop_w pop_arr64 outW t6 l6 e6 (h8 _) hn2l
  frecipe step_pop_w pop_arri32 n2l t7 l7 e7 (h4 _) hl2n
  frecipe step_pop_w pop_arri32 l2n t8 l8 e8 (h4 _) hcone
  frecipe step_pop_w pop_arri32 cone t9 l9 e9 (h4 _) hlits
  frecipe step_pop_w pop_arri32 lits t10 l10 e10 (by decide) hdim'
  frecipe step_pop_b dimBs rem2 l11 e11 hsubw
  have hrem2' : rem2.length = s.work_end.toNat - s.sub_work.toNat := by
    rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11] at htot_le
    omega
  have hkokb : (s.kitten_ok != 0#32) = false := by simp [hkok]
  refine ⟨⟨origW, newW, sub, subPad, ht, outW, n2l, l2n, cone, lits, dimBs⟩,
    ⟨hbase, hnewcap, hhtcap, hdimcap, l4, horig, hnew, hsub,
      l4 ▸ hht, hout, hn2l, hl2n, hcone, hlits, hdim, hsubw,
      l4 ▸ hsubw_nat, hsubw_lt, hdim_lo, hdim_hi,
      l1, l2, l3, l5, l6, l7, l8, l9, l10, l11⟩, ?_⟩
  unfold cecArenaMem cecSubWorkMem
  simp only [hkokb, Bool.false_eq_true, ↓reduceIte]
  have hraw : ∀ x, bytesMem s.sub_work rem2 x →
      cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) x :=
    fun _ hrem => ⟨rem2, hrem2', hrem⟩
  sep_frame hm using [hraw]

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

/-! ## Footprint Focus Equalities (`strash*`, `cone*`, `Driver` Helpers) -/

local fc_recipe! arena_eq1 (d1) :=
  "unfold $d1; sep_perm"

local fc_recipe! arena_eq2 (d1 d2) :=
  "unfold $d1 $d2; sep_perm"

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
  frecipe arena_eq2 cecArenaMem strashStepMem

public theorem cecArenaMem_eq_coneSatMem (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (coneSatMem s b.newW b.n2l b.l2n b.cone b.lits b.dimBs ⋆
        array64 s.orig_aig b.origW ⋆
        array (t := i32) s.subst b.sub ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array (t := i32) s.ht b.ht ⋆
        array64 s.out_pairs b.outW) := by
  frecipe arena_eq2 cecArenaMem coneSatMem

public theorem coneSatMem_eq_coneMapMem (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone lits : List (BitVec 32)) (dimBs : List UInt8) :
    coneSatMem s newW n2l l2n cone lits dimBs =
      (coneMapMem s.work_base s newW n2l l2n cone ⋆
        array (t := i32) s.lits_buf lits ⋆
        bytesMem s.dimacs_buf dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  frecipe arena_eq2 coneSatMem coneMapMem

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
  frecipe arena_eq1 coneSatMem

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
  frecipe arena_eq1 cecArenaMem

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
  frecipe arena_eq1 cecArenaMem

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
  frecipe arena_eq1 cecArenaMem

end LeanQbe.T.Examples.Cec.Proofs.Common
