/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Logic.MemLemmas

/-!
# Header Framing, `AigInv`/`BVWorkspaceOk` Preservation & UNSAT Bridge (`Proofs.Lib.SpecsLemmas`)
-/

set_option autoImplicit false

open Std Std.Sat Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src

namespace LeanQbe.T.Examples.Bitblast.Spec

public theorem Modifies.refl (S : List HdrField) (h : BVHdrState) : Modifies S h h :=
  fun _ _ => rfl

public theorem Modifies.trans {S : List HdrField} {h1 h2 h3 : BVHdrState}
    (h12 : Modifies S h1 h2) (h23 : Modifies S h2 h3) : Modifies S h1 h3 :=
  fun f hf => (h23 f hf).trans (h12 f hf)

public theorem Modifies.trans_append {S T : List HdrField} {h1 h2 h3 : BVHdrState}
    (h12 : Modifies S h1 h2) (h23 : Modifies T h2 h3) : Modifies (S ++ T) h1 h3 :=
  fun f hf =>
    (h23 f fun h => hf (List.mem_append_right S h)).trans
      (h12 f fun h => hf (List.mem_append_left T h))

public theorem Modifies.mono {S T : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hsub : S ⊆ T := by decide) : Modifies T h1 h2 :=
  fun f hf => h f (fun hmem => hf (hsub hmem))

public theorem Modifies.get_eq {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (f : HdrField) (hf : f ∉ S := by decide) :
    h2.get f = h1.get f :=
  h f hf

public theorem Modifies.erase_of_eq {S : List HdrField} {x : HdrField} {h1 h2 : BVHdrState}
    (h : Modifies (x :: S) h1 h2) (heq : h2.get x = h1.get x) :
    Modifies S h1 h2 :=
  fun f hf => if hfx : f = x then hfx ▸ heq else h f fun hm =>
    match hm with
    | .head _ => hfx rfl
    | .tail _ hm' => hf hm'

public theorem Modifies.drop_lits_len {h1 h2 : BVHdrState}
    (h : Modifies [.aig_len, .lits_len, .oom] h1 h2) (hlen : h2.lits_len = h1.lits_len) :
    Modifies [.aig_len, .oom] h1 h2 :=
  (h.mono (T := [.lits_len, .aig_len, .oom]) (by decide)).erase_of_eq hlen

public theorem Modifies.work_base {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .work_base ∉ S := by decide) :
    h2.work_base = h1.work_base := h .work_base hf
public theorem Modifies.work_end {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .work_end ∉ S := by decide) :
    h2.work_end = h1.work_end := h .work_end hf
public theorem Modifies.prog_ptr {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .prog_ptr ∉ S := by decide) :
    h2.prog_ptr = h1.prog_ptr := h .prog_ptr hf
public theorem Modifies.aig_ptr {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .aig_ptr ∉ S := by decide) :
    h2.aig_ptr = h1.aig_ptr := h .aig_ptr hf
public theorem Modifies.ht_ptr {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .ht_ptr ∉ S := by decide) :
    h2.ht_ptr = h1.ht_ptr := h .ht_ptr hf
public theorem Modifies.atom_base_ptr {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .atom_base_ptr ∉ S := by decide) :
    h2.atom_base_ptr = h1.atom_base_ptr := h .atom_base_ptr hf
public theorem Modifies.slice_off_ptr {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .slice_off_ptr ∉ S := by decide) :
    h2.slice_off_ptr = h1.slice_off_ptr := h .slice_off_ptr hf
public theorem Modifies.lits_ptr {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .lits_ptr ∉ S := by decide) :
    h2.lits_ptr = h1.lits_ptr := h .lits_ptr hf
public theorem Modifies.marks_ptr {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .marks_ptr ∉ S := by decide) :
    h2.marks_ptr = h1.marks_ptr := h .marks_ptr hf
public theorem Modifies.dimacs_start {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .dimacs_start ∉ S := by decide) :
    h2.dimacs_start = h1.dimacs_start := h .dimacs_start hf
public theorem Modifies.n_vars {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .n_vars ∉ S := by decide) :
    h2.n_vars = h1.n_vars := h .n_vars hf
public theorem Modifies.n_nodes {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .n_nodes ∉ S := by decide) :
    h2.n_nodes = h1.n_nodes := h .n_nodes hf
public theorem Modifies.n_cwords {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .n_cwords ∉ S := by decide) :
    h2.n_cwords = h1.n_cwords := h .n_cwords hf
public theorem Modifies.root_node {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .root_node ∉ S := by decide) :
    h2.root_node = h1.root_node := h .root_node hf
public theorem Modifies.num_atoms {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .num_atoms ∉ S := by decide) :
    h2.num_atoms = h1.num_atoms := h .num_atoms hf
public theorem Modifies.aig_len {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .aig_len ∉ S := by decide) :
    h2.aig_len = h1.aig_len := h .aig_len hf
public theorem Modifies.aig_cap {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .aig_cap ∉ S := by decide) :
    h2.aig_cap = h1.aig_cap := h .aig_cap hf
public theorem Modifies.ht_mask {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .ht_mask ∉ S := by decide) :
    h2.ht_mask = h1.ht_mask := h .ht_mask hf
public theorem Modifies.lits_len {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .lits_len ∉ S := by decide) :
    h2.lits_len = h1.lits_len := h .lits_len hf
public theorem Modifies.lits_cap {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .lits_cap ∉ S := by decide) :
    h2.lits_cap = h1.lits_cap := h .lits_cap hf
public theorem Modifies.oom {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .oom ∉ S := by decide) :
    h2.oom = h1.oom := h .oom hf
public theorem Modifies.dimacs_len {S : List HdrField} {h1 h2 : BVHdrState}
    (h : Modifies S h1 h2) (hf : .dimacs_len ∉ S := by decide) :
    h2.dimacs_len = h1.dimacs_len := h .dimacs_len hf

public theorem BVHdrState.get_with_aig_len (h : BVHdrState) (v : BitVec 32) {f : HdrField}
    (hf : f ≠ .aig_len) : ({ h with aig_len := v } : BVHdrState).get f = h.get f := by
  cases f <;> first | exact absurd rfl hf | rfl

public theorem BVHdrState.get_with_lits_len (h : BVHdrState) (v : BitVec 32) {f : HdrField}
    (hf : f ≠ .lits_len) : ({ h with lits_len := v } : BVHdrState).get f = h.get f := by
  cases f <;> first | exact absurd rfl hf | rfl

public theorem BVHdrState.get_with_oom (h : BVHdrState) (v : BitVec 32) {f : HdrField}
    (hf : f ≠ .oom) : ({ h with oom := v } : BVHdrState).get f = h.get f := by
  cases f <;> first | exact absurd rfl hf | rfl

public theorem Modifies.with_aig_len {S : List HdrField} {h0 h1 : BVHdrState}
    (h : Modifies S h0 h1) (v : BitVec 32) (hf : .aig_len ∈ S := by decide) :
    Modifies S h0 { h1 with aig_len := v } :=
  fun f hfn => (h1.get_with_aig_len v (fun he : f = .aig_len => hfn (he ▸ hf))).trans (h f hfn)

public theorem Modifies.with_lits_len {S : List HdrField} {h0 h1 : BVHdrState}
    (h : Modifies S h0 h1) (v : BitVec 32) (hf : .lits_len ∈ S := by decide) :
    Modifies S h0 { h1 with lits_len := v } :=
  fun f hfn => (h1.get_with_lits_len v (fun he : f = .lits_len => hfn (he ▸ hf))).trans (h f hfn)

public theorem Modifies.with_oom {S : List HdrField} {h0 h1 : BVHdrState}
    (h : Modifies S h0 h1) (v : BitVec 32) (hf : .oom ∈ S := by decide) :
    Modifies S h0 { h1 with oom := v } :=
  fun f hfn => (h1.get_with_oom v (fun he : f = .oom => hfn (he ▸ hf))).trans (h f hfn)

public theorem Modifies.set_aig_len (S : List HdrField) (h : BVHdrState) (v : BitVec 32)
    (hf : .aig_len ∈ S := by decide) : Modifies S h { h with aig_len := v } :=
  (Modifies.refl S h).with_aig_len v hf

public theorem Modifies.set_lits_len (S : List HdrField) (h : BVHdrState) (v : BitVec 32)
    (hf : .lits_len ∈ S := by decide) : Modifies S h { h with lits_len := v } :=
  (Modifies.refl S h).with_lits_len v hf

public theorem Modifies.set_oom (S : List HdrField) (h : BVHdrState) (v : BitVec 32)
    (hf : .oom ∈ S := by decide) : Modifies S h { h with oom := v } :=
  (Modifies.refl S h).with_oom v hf

public theorem Modifies.with_lits_len_oom {S : List HdrField} {h0 h1 : BVHdrState}
    (h : Modifies S h0 h1) (l o : BitVec 32)
    (hl : .lits_len ∈ S := by decide) (ho : .oom ∈ S := by decide) :
    Modifies S h0 { h1 with lits_len := l, oom := o } :=
  (h.with_lits_len l hl).with_oom o ho

public theorem Modifies.set_lits_len_oom (S : List HdrField) (h : BVHdrState) (l o : BitVec 32)
    (hl : .lits_len ∈ S := by decide) (ho : .oom ∈ S := by decide) :
    Modifies S h { h with lits_len := l, oom := o } :=
  (Modifies.refl S h).with_lits_len_oom l o hl ho

public theorem AigInv.of_modifies {hdr hdr' : BVHdrState} {g : Aig}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)} {S : List HdrField}
    (hinv : AigInv hdr g aigWords htSlots) (hfr : Modifies S hdr hdr')
    (hal : hdr'.aig_len = hdr.aig_len)
    (hsub : S ⊆ [.aig_len, .lits_len, .oom] := by decide) :
    AigInv hdr' g aigWords htSlots :=
  have h := hfr.mono hsub
  { hinv with
    num_atoms_eq := by rw [h.num_atoms]; exact hinv.num_atoms_eq
    aig_len_eq := by rw [hal]; exact hinv.aig_len_eq
    aig_cap_eq := by rw [h.aig_cap]; exact hinv.aig_cap_eq
    ht_len := by rw [h.ht_mask]; exact hinv.ht_len
    ht_mask_lt := fun x => by rw [h.ht_mask]; exact hinv.ht_mask_lt x }

public theorem BVWorkspaceOkGen.of_modifies {pin : Bool} {cfg : BVWorkspaceCfg}
    {hdr hdr' : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords aigWords' : List (BitVec 64)}
    {htSlots htSlots' litsPool litsPool' : List (BitVec 32)} {S : List HdrField}
    (hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hfr : Modifies S hdr hdr')
    (haig' : aigWords'.length = cfg.aig_cap) (hht' : htSlots'.length = cfg.ht_slots)
    (hlits' : litsPool'.length = cfg.lits_cap)
    (hsub : S ⊆ [.aig_len, .lits_len, .oom] := by decide) :
    BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs aigWords' htSlots' litsPool' :=
  have h := hfr.mono hsub
  { hok with
    hdr_wb := by cases pin; exact trivial; exact h.work_base.trans hok.hdr_wb
    hdr_we := h.work_end.trans hok.hdr_we
    hdr_ab := h.atom_base_ptr.trans hok.hdr_ab
    hdr_so := h.slice_off_ptr.trans hok.hdr_so
    hdr_aig := h.aig_ptr.trans hok.hdr_aig
    hdr_ht := h.ht_ptr.trans hok.hdr_ht
    hdr_lits := h.lits_ptr.trans hok.hdr_lits
    hdr_nv := h.n_vars.trans hok.hdr_nv
    hdr_nn := h.n_nodes.trans hok.hdr_nn
    hdr_acap := h.aig_cap.trans hok.hdr_acap
    hdr_htmask := h.ht_mask.trans hok.hdr_htmask
    hdr_lcap := h.lits_cap.trans hok.hdr_lcap
    aig_len_eq := haig'
    ht_len := hht'
    lits_len := hlits' }

public theorem BVWorkspaceOk.of_modifies {cfg : BVWorkspaceCfg} {hdr hdr' : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords aigWords' : List (BitVec 64)}
    {htSlots htSlots' litsPool litsPool' : List (BitVec 32)} {S : List HdrField}
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hfr : Modifies S hdr hdr')
    (haig' : aigWords'.length = cfg.aig_cap) (hht' : htSlots'.length = cfg.ht_slots)
    (hlits' : litsPool'.length = cfg.lits_cap)
    (hsub : S ⊆ [.aig_len, .lits_len, .oom] := by decide) :
    BVWorkspaceOk cfg hdr' atomBases sliceOffs aigWords' htSlots' litsPool' :=
  BVWorkspaceOkGen.of_modifies hok hfr haig' hht' hlits' hsub

public theorem BVWorkspaceOkGen.of_modifies_aigInv {pin : Bool} {cfg : BVWorkspaceCfg}
    {hdr hdr' : BVHdrState} {g' : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords aigWords' : List (BitVec 64)}
    {htSlots htSlots' litsPool litsPool' : List (BitVec 32)} {S : List HdrField}
    (hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hfr : Modifies S hdr hdr') (haig' : AigInv hdr' g' aigWords' htSlots')
    (hlp : litsPool'.length = litsPool.length)
    (hsub : S ⊆ [.aig_len, .lits_len, .oom] := by decide) :
    BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs aigWords' htSlots' litsPool' :=
  have h := hfr.mono hsub
  BVWorkspaceOkGen.of_modifies hok hfr
    (by rw [← haig'.aig_cap_eq, h.aig_cap, hok.hdr_acap, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have := hok.acap_lt; omega))
    (by rw [haig'.ht_len, h.ht_mask, hok.hdr_htmask, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := hok.ht_lt; omega)]
        have := hok.ht_pos; omega)
    (hlp.trans hok.lits_len)
    hsub

public theorem BVWorkspaceOk.of_modifies_aigInv {cfg : BVWorkspaceCfg} {hdr hdr' : BVHdrState}
    {g' : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords aigWords' : List (BitVec 64)}
    {htSlots htSlots' litsPool litsPool' : List (BitVec 32)} {S : List HdrField}
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hfr : Modifies S hdr hdr') (haig' : AigInv hdr' g' aigWords' htSlots')
    (hlp : litsPool'.length = litsPool.length)
    (hsub : S ⊆ [.aig_len, .lits_len, .oom] := by decide) :
    BVWorkspaceOk cfg hdr' atomBases sliceOffs aigWords' htSlots' litsPool' :=
  BVWorkspaceOkGen.of_modifies_aigInv hok hfr haig' hlp hsub

public theorem BVWorkspaceOkGen.of_aigFrame {pin : Bool} {cfg : BVWorkspaceCfg}
    {hdr hdr' : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords aigWords' : List (BitVec 64)}
    {htSlots htSlots' litsPool : List (BitVec 32)}
    (hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hfr : hdr.AigFrame hdr')
    (haig' : aigWords'.length = cfg.aig_cap) (hht' : htSlots'.length = cfg.ht_slots) :
    BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs aigWords' htSlots' litsPool :=
  BVWorkspaceOkGen.of_modifies hok hfr haig' hht' hok.lits_len

public theorem BVWorkspaceOk.of_aigFrame {cfg : BVWorkspaceCfg} {hdr hdr' : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords aigWords' : List (BitVec 64)}
    {htSlots htSlots' litsPool : List (BitVec 32)}
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hfr : hdr.AigFrame hdr')
    (haig' : aigWords'.length = cfg.aig_cap) (hht' : htSlots'.length = cfg.ht_slots) :
    BVWorkspaceOk cfg hdr' atomBases sliceOffs aigWords' htSlots' litsPool :=
  BVWorkspaceOkGen.of_aigFrame hok hfr haig' hht'

end LeanQbe.T.Examples.Bitblast.Spec

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

public theorem litsSlice_length {litsPool : List (BitVec 32)} {off w : Nat}
    (hle : off + w ≤ litsPool.length) :
    (litsSlice litsPool off w).length = w := by
  unfold litsSlice
  simp only [List.length_map, List.length_take, List.length_drop]
  omega

public theorem litsSlice_getD {litsPool : List (BitVec 32)} {off w j : Nat}
    (hle : off + w ≤ litsPool.length) (hj : j < w) :
    (litsSlice litsPool off w).getD j 0 = UInt32.ofBitVec (litsPool.getD (off + j) 0#32) := by
  unfold litsSlice
  have h1 : j < ((litsPool.drop off).take w).length := by
    simp only [List.length_take, List.length_drop]; omega
  have h2 : off + j < litsPool.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
    List.getElem?_drop, hj, ↓reduceIte, List.getElem?_eq_getElem h2, Option.map_some,
    Option.getD_some]

end LeanQbe.T.Examples.Bitblast.Proofs.Lib

namespace LeanQbe.T.Examples.Bitblast.Spec

public theorem NodeDenotes.extend_aig {bs : List UInt8} {nodes : BinTree ProgNode} {g g' : Aig}
    {sliceOffs litsPool : List (BitVec 32)} {litsLen i : Nat}
    (hext : g ≤ g') (hlits : litsLen ≤ litsPool.length)
    (h : NodeDenotes bs nodes g sliceOffs litsPool litsLen i) :
    NodeDenotes bs nodes g' sliceOffs litsPool litsLen i := by
  have hsz : g.A + 1 + g.nodes.size ≤ g'.A + 1 + g'.nodes.size := by
    have := hext.1; have := hext.2.1; omega
  unfold NodeDenotes at h ⊢
  cases hnd : nodes.get? i with
  | none => rw [hnd] at h; exact h
  | some nd =>
    rw [hnd] at h
    cases nd with
    | bv w e =>
      obtain ⟨hle, hbd, hsd⟩ := h
      refine ⟨hle, fun j hj => Nat.lt_of_lt_of_le (hbd j hj) hsz, fun assign => ?_⟩
      refine SliceDenotes.extend hext (fun l hl => ?_) (hsd assign)
      unfold litsSlice at hl
      rw [List.mem_map] at hl
      obtain ⟨bv, hbv, rfl⟩ := hl
      rw [List.mem_iff_getElem] at hbv
      obtain ⟨j, hj_len, rfl⟩ := hbv
      have hj_w : j < w := by simp at hj_len; omega
      let off := (sliceOffs.getD i 0#32).toNat
      have hj_p : off + j < litsPool.length := by omega
      have hget : ((litsPool.drop off).take w)[j]'hj_len = litsPool.getD (off + j) 0#32 := by
        simp only [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj_p, Option.getD_some]
      change (((litsPool.drop off).take w)[j]'hj_len >>> 1).toNat < _
      rw [hget]
      exact hbd j hj_w
    | bool e =>
      obtain ⟨hbd, hev⟩ := h
      refine ⟨Nat.lt_of_lt_of_le hbd hsz, fun assign => ?_⟩
      rw [Aig.evalLit_extend_node (l := UInt32.ofBitVec (sliceOffs.getD i 0#32)) hext hbd]
      exact hev assign

public theorem NodeDenotes.extend_lits {bs : List UInt8} {nodes : BinTree ProgNode} {g : Aig}
    {sliceOffs litsPool litsPool' : List (BitVec 32)} {litsLen litsLen' i : Nat}
    (hlen : litsLen ≤ litsLen') (hpl : litsLen ≤ litsPool.length)
    (hpl' : litsLen' ≤ litsPool'.length)
    (hagree : ∀ p < litsLen, litsPool'.getD p 0#32 = litsPool.getD p 0#32)
    (h : NodeDenotes bs nodes g sliceOffs litsPool litsLen i) :
    NodeDenotes bs nodes g sliceOffs litsPool' litsLen' i := by
  unfold NodeDenotes at h ⊢
  cases hnd : nodes.get? i with
  | none => rw [hnd] at h; exact h
  | some nd =>
    rw [hnd] at h
    cases nd with
    | bv w e =>
      obtain ⟨hle, hbd, hsd⟩ := h
      let off := (sliceOffs.getD i 0#32).toNat
      have hslice : litsSlice litsPool' off w = litsSlice litsPool off w := by
        apply List.ext_getElem
        · rw [litsSlice_length (by omega), litsSlice_length (by omega)]
        · intro j hj1 hj2
          have hjw : j < w := by rw [litsSlice_length (by omega)] at hj1; exact hj1
          have h1 := litsSlice_getD (litsPool := litsPool') (off := off) (by omega) hjw
          have h2 := litsSlice_getD (litsPool := litsPool) (off := off) (by omega) hjw
          have hg1 : (litsSlice litsPool' off w)[j]'hj1 =
              (litsSlice litsPool' off w).getD j 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
          have hg2 : (litsSlice litsPool off w)[j]'hj2 =
              (litsSlice litsPool off w).getD j 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
          rw [hg1, hg2, h1, h2, hagree _ (by omega)]
      refine ⟨by omega, fun j hj => ?_, fun assign => ?_⟩
      · rw [hagree _ (by omega)]; exact hbd j hj
      · rw [hslice]; exact hsd assign
    | bool e => exact h

public theorem NodeDenotes.extend_slice {bs : List UInt8} {nodes : BinTree ProgNode} {g : Aig}
    {sliceOffs sliceOffs' litsPool : List (BitVec 32)} {litsLen i : Nat}
    (hagree : sliceOffs'.getD i 0#32 = sliceOffs.getD i 0#32)
    (h : NodeDenotes bs nodes g sliceOffs litsPool litsLen i) :
    NodeDenotes bs nodes g sliceOffs' litsPool litsLen i := by
  unfold NodeDenotes at h ⊢
  cases hnd : nodes.get? i with
  | none => rw [hnd] at h; exact h
  | some nd =>
    rw [hnd] at h
    cases nd with
    | bv w e => simpa only [hagree] using h
    | bool e => simpa only [hagree] using h

end LeanQbe.T.Examples.Bitblast.Spec

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

private theorem foldl_cnf_clauses_list (cls : List (CNF.Clause Nat)) (init : CNF Nat) :
    (cls.foldl CNF.add init).clauses.toList = init.clauses.toList ++ cls := by
  induction cls generalizing init with
  | nil => simp
  | cons cl cls ih => simp [CNF.add, ih]

/-- `ValidDimacsCnf` directly from the dynamic `max_var < dimacsBound` and `clauses.size <
dimacsBound` checks performed in `bv_dimacs_write` (even when `g.nodes.size = bvMaxGates`). -/
public theorem validDimacs_tseitin_of_counts {g : Aig} (marks : Array Bool) {root : UInt32}
    (hvar : cnfMaxVar (tseitin g marks root) < dimacsBound)
    (hcls : (tseitin g marks root).clauses.size < dimacsBound) :
    ValidDimacsCnf (tseitin g marks root) := by
  refine ⟨hvar, hcls, ?_⟩
  unfold tseitin
  by_cases h0 : root == 0
  · simp only [h0, ↓reduceIte]
    intro cl hcl l hl
    simp only [CNF.add, CNF.empty, Array.toList_push, List.nil_append,
      List.mem_singleton] at hcl
    subst hcl
    simp at hl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    intro cl hcl l hl
    have hlist : (((tseitinClauses g marks).foldl CNF.add CNF.empty).add
        (CNF.Clause.ofLiterals [litToDimacs root])).clauses.toList =
        tseitinClauses g marks ++ [CNF.Clause.ofLiterals [litToDimacs root]] := by
      simp [CNF.add, CNF.empty, foldl_cnf_clauses_list]
    rw [hlist, List.mem_append] at hcl
    rcases hcl with hcl | hcl
    · unfold tseitinClauses at hcl
      rw [List.mem_flatMap] at hcl
      rcases hcl with ⟨i, hi_mem, hcl_i⟩
      rw [List.mem_range] at hi_mem
      simp only [hi_mem, ↓reduceDIte] at hcl_i
      split at hcl_i
      · unfold gateClauses at hcl_i
        cases hd : detectIte g i hi_mem with
        | none =>
          rw [hd] at hcl_i
          unfold andClauses at hcl_i
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_i
          rcases hcl_i with rfl | rfl | rfl <;>
            simp only [CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil,
              or_false] at hl <;>
            rcases hl with rfl | rfl | rfl <;>
            simp [litToDimacs]
        | some ctf =>
          rcases ctf with ⟨c, t, f⟩
          rw [hd] at hcl_i
          unfold iteClauses at hcl_i
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_i
          rcases hcl_i with rfl | rfl | rfl | rfl <;>
            simp only [CNF.Clause.literals_ofLiterals, List.mem_cons, List.not_mem_nil,
              or_false] at hl <;>
            rcases hl with rfl | rfl | rfl <;>
            simp [litToDimacs]
      · cases hcl_i
    · rw [List.mem_singleton] at hcl
      subst hcl
      simp only [CNF.Clause.literals_ofLiterals, List.mem_singleton] at hl
      subst hl
      simp [litToDimacs]

/-- End-to-end semantic UNSAT bridge: if `root` denotes `prog` in `g` and `g.evalLit ρ root = false`
for every `ρ`, then every `prog'` parsed from `progBytes` satisfies `prog'.Unsat`. -/
public theorem prog_unsat_of_root_false {progBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {g : Aig}
    {sliceOffs litsPool : List (BitVec 32)} {litsLen : Nat}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hroot : NodeDenotes progBytes nodes g sliceOffs litsPool litsLen (u32At progBytes 5))
    (hfalse : ∀ ρ : Nat → Bool,
      g.evalLit ρ (UInt32.ofBitVec (sliceOffs.getD (u32At progBytes 5) 0#32)) = false) :
    ∀ prog' : BVLogicalExpr, BVProg.parse progBytes = some prog' → prog'.Unsat := by
  intro prog' hp'
  rw [hp.parse_eq] at hp'
  injection hp' with heq
  subst heq
  unfold NodeDenotes at hroot
  rw [hp.root_get] at hroot
  intro assign
  rw [← hroot.2 assign]
  exact hfalse (atomAssign progBytes assign)

/-- End-to-end Tseitin-to-`BVLogicalExpr.Unsat` bridge composing `parseDimacs_encodeDimacs`,
`tseitin_sound`, and `prog_unsat_of_root_false`. -/
public theorem prog_unsat_of_dimacs_unsat {progBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {g : Aig}
    {sliceOffs litsPool : List (BitVec 32)} {litsLen : Nat} {marks : Array Bool}
    (hwf : g.Wf)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hroot : NodeDenotes progBytes nodes g sliceOffs litsPool litsLen (u32At progBytes 5))
    (hvalid : ValidDimacsCnf (tseitin g marks
      (UInt32.ofBitVec (sliceOffs.getD (u32At progBytes 5) 0#32))))
    (hkissat : ∃ cnf : CNF Nat,
      parseDimacs (encodeDimacs (tseitin g marks
        (UInt32.ofBitVec (sliceOffs.getD (u32At progBytes 5) 0#32)))) = some cnf ∧ cnf.Unsat) :
    ∀ prog' : BVLogicalExpr, BVProg.parse progBytes = some prog' → prog'.Unsat := by
  obtain ⟨cnf, hparse, hunsat⟩ := hkissat
  have hrt : parseDimacs (encodeDimacs (tseitin g marks
      (UInt32.ofBitVec (sliceOffs.getD (u32At progBytes 5) 0#32)))) =
      some (tseitin g marks (UInt32.ofBitVec (sliceOffs.getD (u32At progBytes 5) 0#32))) :=
    Dimacs.parseDimacs_encodeDimacs hvalid
  rw [hrt] at hparse
  injection hparse with heq
  subst heq
  exact prog_unsat_of_root_false hp hroot (tseitin_sound g hwf marks _ hunsat)

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
