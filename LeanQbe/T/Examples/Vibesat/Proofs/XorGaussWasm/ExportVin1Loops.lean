/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Framing, Arithmetic & Loop Helpers for `vibesat_export_vin1`
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
open Std.Internal.Sat LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
  LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
  LeanQbe.T.Examples.Kissat.Spec.Search LeanQbe.T.Examples.Kissat.Proofs.Dense
  LeanQbe.T.Examples.Vibesat.Spec LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

/-! ## 1. Carved `SearchPrepMem` & `WasmMem` Framing Helpers -/

public def ExportRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆ swpSchedRegion h

public def ExportHdrRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.toBytes.At hp) ⋆ ExportRestMem hp h ext vs

@[expose] public def ExportCarvedMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
    ExportHdrRestMem hp h ext vs
fc_unfold ExportCarvedMem

public theorem exportCarvedMem_hdr_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    ExportCarvedMem hp h ext vs =
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ ExportRestMem hp h ext vs) := by
  unfold ExportCarvedMem ExportHdrRestMem
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

private theorem exportCarvedMem_eq (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : SearchPrepMem hp h ext vs = ExportCarvedMem hp h ext vs := by
  unfold SearchPrepMem ExportCarvedMem ExportHdrRestMem ExportRestMem
  rw [ArrSet.carve hasTernaryArrs preprocessArrs_has_hasTernary (by decide) (by decide)]
  simp only [hasTernaryArrs, ArrSet.cons, ArrSet.nil, arrset_simp]
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

@[expose] public def ExportMemInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (memBase memCap : BitVec 64) (R : Mem 64 → Prop)
    (w : List UInt8) (m : Mem 64) : Prop :=
  w.length = memCap.toNat ∧ (ExportCarvedMem hp h ext vs ⋆ bytes memBase w ⋆ R) m

public theorem exportMemInv_of_region {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memBase memCap : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m) :
    ∃ w : List UInt8, ExportMemInv hp h ext vs memBase memCap R w m := by
  rw [exportCarvedMem_eq] at hm
  obtain ⟨bs, hbs, hm2⟩ := region_sep_elim
    (by fperm hm : (region memBase memCap.toNat ⋆ (ExportCarvedMem hp h ext vs ⋆ R)) m)
  change (bytes memBase bs ⋆ (ExportCarvedMem hp h ext vs ⋆ R)) m at hm2
  exact ⟨bs, hbs, by fperm hm2⟩

public theorem exportMemInv_to_region {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memBase memCap : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8}
    {m : Mem 64} (hm : ExportMemInv hp h ext vs memBase memCap R w m) :
    (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m := by
  rw [exportCarvedMem_eq]
  exact by fperm (bytes_to_region hm.1 (by unfold wasmMemBytes; fperm hm.2))

public theorem export_vg_wr32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase memCap off : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop} {w : List UInt8}
    {m' : Mem 64} (hWr32 : Γ.Has "vg_wr32" vgWr32Spec) (hoff : off.toNat + 4 ≤ memCap.toNat)
    (hm : ExportMemInv hp h ext vs memBase memCap R w m') {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ w' m'', ExportMemInv hp h ext vs memBase memCap R w' m'' → wp Γ Q X (k ()) m'') :
    wp Γ Q X (.call (as := [i64, i64, i32]) "vg_wr32"
      (Arg.var memBase, Arg.var off, Arg.var v, ()) k) m' :=
  wp_call_of_spec _ _ (hWr32 (memBase, off, v, ()) m' _ X
    ⟨w, ExportCarvedMem hp h ext vs ⋆ R, hm.1.symm ▸ hoff, hm.1.symm ▸ memCap.isLt,
      by unfold wasmMemBytes; fperm hm.2, fun w' m'' hlen' _ _ hm'' =>
        hk w' m'' ⟨hlen'.trans hm.1, by unfold wasmMemBytes at hm''; fperm hm''⟩⟩)

public theorem export_vg_wr16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase memCap off : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop} {w : List UInt8}
    {m' : Mem 64} (hWr16 : Γ.Has "vg_wr16" vgWr16Spec) (hoff : off.toNat + 2 ≤ memCap.toNat)
    (hm : ExportMemInv hp h ext vs memBase memCap R w m') {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ w' m'', ExportMemInv hp h ext vs memBase memCap R w' m'' → wp Γ Q X (k ()) m'') :
    wp Γ Q X (.call (as := [i64, i64, i32]) "vg_wr16"
      (Arg.var memBase, Arg.var off, Arg.var v, ()) k) m' :=
  wp_call_of_spec _ _ (hWr16 (memBase, off, v, ()) m' _ X
    ⟨w, ExportCarvedMem hp h ext vs ⋆ R, hm.1.symm ▸ hoff, hm.1.symm ▸ memCap.isLt,
      by unfold wasmMemBytes; fperm hm.2, fun w' m'' hlen' _ _ hm'' =>
        hk w' m'' ⟨hlen'.trans hm.1, by unfold wasmMemBytes at hm''; fperm hm''⟩⟩)

public theorem export_arena_next {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase memCap : BitVec 64} {cref : BitVec 32} {R : Mem 64 → Prop} {w : List UInt8}
    {m' : Mem 64} (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hm : ExportMemInv hp h ext vs memBase memCap R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cref, ()) k) m' :=
  wp_call_of_spec _ _ (hNext (hp, cref, ()) m' _ X ⟨h, vs.arena,
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ ExportRestMem hp h ext vs ⋆ bytes memBase w ⋆ R,
    arenaOk_of_bounds hb hl, by
      have hm2 := hm.2; unfold ExportCarvedMem ExportHdrRestMem at hm2; fperm hm2, hk⟩)

/-! ## 2. Pure Arithmetic & Arena Helpers -/

public theorem bv64_mask_bounds (x msk : BitVec 64) (hfit : x.toNat + msk.toNat < 2 ^ 64) :
    (x &&& ~~~msk).toNat ≤ x.toNat ∧ x.toNat ≤ (x &&& ~~~msk).toNat + msk.toNat := by
  have hle1 : (x &&& ~~~msk).toNat ≤ x.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hle2 : (x &&& msk).toNat ≤ msk.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  have h1 : x = (x &&& ~~~msk) ||| (x &&& msk) := BitVec.eq_of_getLsbD_eq fun k hk => by
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true,
      Bool.true_and]; cases x.getLsbD k <;> cases msk.getLsbD k <;> rfl
  have h2 : (x &&& ~~~msk) &&& (x &&& msk) = 0#64 := BitVec.eq_of_getLsbD_eq fun k hk => by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
      Bool.true_and]; cases x.getLsbD k <;> cases msk.getLsbD k <;> rfl
  have h4 := congrArg BitVec.toNat (h1.trans (BitVec.add_eq_or_of_and_eq_zero _ _ h2).symm)
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hle1 hle2) hfit)] at h4
  exact ⟨hle1, h4 ▸ Nat.add_le_add_left hle2 _⟩

private theorem bv64_mask_range {x msk : BitVec 64} {lo hi : Nat}
    (hfit : x.toNat + msk.toNat < 2 ^ 64) (hlo : lo + msk.toNat ≤ x.toNat) (hhi : x.toNat ≤ hi) :
    lo ≤ (x &&& ~~~msk).toNat ∧ (x &&& ~~~msk).toNat ≤ hi :=
  have hb := bv64_mask_bounds x msk hfit
  ⟨Nat.le_of_add_le_add_right (Nat.le_trans hlo hb.2), Nat.le_trans hb.1 hhi⟩

public theorem vin1_align4_bounds (n : Nat) (hn : 2 * n + 6 < 2 ^ 64) :
    2 * n ≤ (BitVec.ofNat 64 n * 2#64 + 3#64 &&& ~~~3#64).toNat ∧
    (BitVec.ofNat 64 n * 2#64 + 3#64 &&& ~~~3#64).toNat ≤ 2 * n + 3 := by
  have h2n : 2 * n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 6) hn
  have hx : (BitVec.ofNat 64 n * 2#64 + 3#64).toNat = 2 * n + 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n (by decide)) h2n),
      show (2#64 : BitVec 64).toNat = 2 from rfl, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mul_comm, Nat.mod_eq_of_lt h2n,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hn)]
  exact bv64_mask_range (by rw [hx]; exact hn) (hx ▸ Nat.le_refl _) (Nat.le_of_eq hx)

public theorem vin1_v19_bounds (v12 memBytes : BitVec 64)
    (hle : v12.toNat + 21 ≤ memBytes.toNat) (hlt : memBytes.toNat + 7 < 2 ^ 64) :
    v12.toNat ≤ (v12 + (memBytes - v12) / 3#64 &&& ~~~7#64).toNat ∧
    (v12 + (memBytes - v12) / 3#64 &&& ~~~7#64).toNat ≤ memBytes.toNat := by
  have hle0 : v12.toNat ≤ memBytes.toNat := Nat.le_trans (Nat.le_add_right _ 21) hle
  have hq : ((memBytes - v12) / 3#64).toNat = (memBytes.toNat - v12.toNat) / 3 := by
    rw [Kissat.Proofs.Common.bv64_udiv3_toNat, Kissat.Proofs.Common.bv64_sub_toNat hle0]
  have hx_le : v12.toNat + (memBytes.toNat - v12.toNat) / 3 ≤ memBytes.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.div_le_self _ 3) _)
      (Nat.le_of_eq (Nat.add_sub_of_le hle0))
  have hx : (v12 + (memBytes - v12) / 3#64).toNat =
      v12.toNat + (memBytes.toNat - v12.toNat) / 3 := by
    rw [bv64_add_nat _ _ (hq ▸ Nat.lt_of_le_of_lt hx_le
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) hlt)), hq]
  exact bv64_mask_range (hx ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hx_le 7) hlt)
    (hx ▸ Nat.add_le_add_left ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
      (Nat.le_sub_of_add_le' hle)) _) (hx ▸ hx_le)

public theorem vin1_v559_bounds (out_w : Nat) (hlo : 16416 ≤ out_w) (hhi : out_w + 30 < 2 ^ 64) :
    16384 ≤ (BitVec.ofNat 64 out_w + 15#64 &&& ~~~15#64).toNat ∧
    (BitVec.ofNat 64 out_w + 15#64 &&& ~~~15#64).toNat ≤ out_w + 15 := by
  have hx : (BitVec.ofNat 64 out_w + 15#64).toNat = out_w + 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ 30) hhi),
      show (15#64 : BitVec 64).toNat = 15 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hhi)]
  exact bv64_mask_range (by rw [hx]; exact hhi)
    (hx ▸ Nat.add_le_add_right (Nat.le_trans (by decide) hlo) 15) (Nat.le_of_eq hx)

public theorem vin1_watch_bounds {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    (_hLen : ArrLensOk h preprocessArrs vs) (hSp : SearchSparseInv F0 h vs)
    {l : Nat} (hl_lt : l < 2 * h.cur_vars.toNat)
    (h2l : 2 * l < vs.watch_vec.length) (h2l1 : 2 * l + 1 < vs.watch_vec.length) :
    (vs.watch_vec[2 * l]'h2l).toNat + (vs.watch_vec[2 * l + 1]'h2l1).toNat ≤ h.wlen.toNat := by
  obtain ⟨_, hSpW⟩ := hSp; have hwat := hSpW.witness.watches
  unfold ModeWatchesInv at hwat; rw [ite_eq_left hSpW.dense_zero] at hwat
  have hb := hwat.layout.bounds l hl_lt; unfold watchOff watchSize at hb
  rwa [List.getElem?_eq_getElem h2l, List.getElem?_eq_getElem h2l1,
    Option.getD_some, Option.getD_some] at hb

public theorem vin1_next_off_cast (ar : List (BitVec 32)) (alen cref : Nat)
    (h1 : cref + 3 ≤ alen) (h2 : alen < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 cref)).toNat = cref ∧ cref < arenaNextOff ar alen cref ∧
    arenaNextOff ar alen cref ≤ alen ∧
    BitVec.setWidth 64 (BitVec.ofNat 32 (arenaNextOff ar alen cref)) =
      BitVec.ofNat 64 (arenaNextOff ar alen cref) := by
  have hB := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := cref) h1
  have hCref : cref < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h1) h2
  have hNext : arenaNextOff ar alen cref < 2 ^ 32 := Nat.lt_of_le_of_lt hB.2 h2
  refine ⟨by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hCref (by decide)), Nat.mod_eq_of_lt hCref],
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hB.1, hB.2, BitVec.eq_of_toNat_eq ?_⟩
  rw [bv_sw64_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNext,
    Nat.mod_eq_of_lt (Nat.lt_trans hNext (by decide))]

public theorem bv64_add_c_le {x : BitVec 64} {c : Nat} (hc : x.toNat + c < 2 ^ 64) :
    (x + BitVec.ofNat 64 c).toNat = x.toNat + c :=
  bv64_add_c x (BitVec.ofNat 64 c) c
    (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hc)) hc

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
