/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_export_vin1
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr16
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Framing, Arithmetic & Loop Helpers for `vibesat_export_vin1`
(`Vibesat.Proofs.XorGaussWasm.ExportVin1Loops`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

/-! ## 1. Carved `SearchPrepMem` & `WasmMem` Framing Helpers -/

public abbrev ExportCarvedMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆ swpSchedRegion h

fc_unfold ExportCarvedMem

public theorem exportCarvedMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs = ExportCarvedMem hp h ext vs := by
  unfold SearchPrepMem
  rw [ArrSet.carve hasTernaryArrs preprocessArrs_has_hasTernary preprocessArrs_nodup (by decide)]
  simp only [hasTernaryArrs, ArrSet.cons, ArrSet.nil, arrset_simp]
  funext m; apply propext
  exact ⟨fun hm => by dsimp only [ExportCarvedMem]; exact sep_cast hm (by ac_rfl),
    fun hm => by dsimp only [ExportCarvedMem] at hm; exact sep_cast hm (by ac_rfl)⟩

@[expose] public def ExportMemInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (memBase memCap : BitVec 64) (R : Mem 64 → Prop)
    (w : List UInt8) (m : Mem 64) : Prop :=
  w.length = memCap.toNat ∧ (ExportCarvedMem hp h ext vs ⋆ bytes memBase w ⋆ R) m

public theorem exportMemInv_of_region {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {memBase memCap : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m) :
    ∃ w : List UInt8, ExportMemInv hp h ext vs memBase memCap R w m := by
  rw [exportCarvedMem_eq] at hm
  have hm1 : (region memBase memCap.toNat ⋆ (ExportCarvedMem hp h ext vs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨bs, hbs, hm2⟩ := region_sep_elim hm1
  exact ⟨bs, hbs, sep_cast hm2 (by ac_rfl)⟩

public theorem exportMemInv_to_region {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {memBase memCap : BitVec 64}
    {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64}
    (hm : ExportMemInv hp h ext vs memBase memCap R w m) :
    (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m := by
  rw [exportCarvedMem_eq]
  have h1 : (wasmMemBytes memBase w ⋆ (ExportCarvedMem hp h ext vs ⋆ R)) m := by
    unfold wasmMemBytes; exact sep_cast hm.2 (by ac_rfl)
  have h2 := bytes_to_region hm.1 h1
  exact sep_cast h2 (by ac_rfl)

public theorem export_vg_wr32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase memCap off : BitVec 64} {v : BitVec 32}
    {R : Mem 64 → Prop} {w : List UInt8} {m' : Mem 64}
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    (hoff : off.toNat + 4 ≤ memCap.toNat)
    (hm : ExportMemInv hp h ext vs memBase memCap R w m')
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ w' m'', ExportMemInv hp h ext vs memBase memCap R w' m'' →
      wp Γ Q X (k ()) m'') :
    wp Γ Q X (.call (as := [i64, i64, i32]) "vg_wr32"
      (Arg.var memBase, Arg.var off, Arg.var v, ()) k) m' := by
  refine wp_call_of_spec _ _ (hWr32 (memBase, off, v, ()) m' _ X ?_)
  refine ⟨w, ExportCarvedMem hp h ext vs ⋆ R, by have := hm.1; omega,
    by rw [hm.1]; exact memCap.isLt, ?_, fun w' m'' hlen' _ _ hm'' => ?_⟩
  · unfold wasmMemBytes; exact sep_cast hm.2 (by ac_rfl)
  · refine hk w' m'' ⟨hlen'.trans hm.1, ?_⟩
    unfold wasmMemBytes at hm''; exact sep_cast hm'' (by ac_rfl)

public theorem export_vg_wr16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase memCap off : BitVec 64} {v : BitVec 32}
    {R : Mem 64 → Prop} {w : List UInt8} {m' : Mem 64}
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    (hoff : off.toNat + 2 ≤ memCap.toNat)
    (hm : ExportMemInv hp h ext vs memBase memCap R w m')
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ w' m'', ExportMemInv hp h ext vs memBase memCap R w' m'' →
      wp Γ Q X (k ()) m'') :
    wp Γ Q X (.call (as := [i64, i64, i32]) "vg_wr16"
      (Arg.var memBase, Arg.var off, Arg.var v, ()) k) m' := by
  refine wp_call_of_spec _ _ (hWr16 (memBase, off, v, ()) m' _ X ?_)
  refine ⟨w, ExportCarvedMem hp h ext vs ⋆ R, by have := hm.1; omega,
    by rw [hm.1]; exact memCap.isLt, ?_, fun w' m'' hlen' _ _ hm'' => ?_⟩
  · unfold wasmMemBytes; exact sep_cast hm.2 (by ac_rfl)
  · refine hk w' m'' ⟨hlen'.trans hm.1, ?_⟩
    unfold wasmMemBytes at hm''; exact sep_cast hm'' (by ac_rfl)

public theorem export_arena_next {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase memCap : BitVec 64} {cref : BitVec 32} {R : Mem 64 → Prop}
    {w : List UInt8} {m' : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hm : ExportMemInv hp h ext vs memBase memCap R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cref, ()) k) m' := by
  have haOk : ArenaOk h vs.arena :=
    { len_le := hb.dense.arena_len_le
      cap := hl .arena (by decide)
      cap_lt := by have hlt := hb.dense.arena_cap_lt; unfold dimacsBound at hlt; omega }
  refine wp_call_of_spec _ _ (hNext (hp, cref, ()) m' _ X ⟨h, vs.arena,
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆
      swpSchedRegion h ⋆ bytes memBase w ⋆ R,
    haOk, by
      have hm2 := hm.2; dsimp only [ExportCarvedMem] at hm2
      exact sep_cast hm2 (by ac_rfl), hk⟩)

/-! ## 2. Pure Arithmetic & Arena Helpers -/

public theorem bv64_mask_bounds (x msk : BitVec 64)
    (hfit : x.toNat + msk.toNat < 2 ^ 64) :
    (x &&& ~~~msk).toNat ≤ x.toNat ∧ x.toNat ≤ (x &&& ~~~msk).toNat + msk.toNat := by
  have hle1 : (x &&& ~~~msk).toNat ≤ x.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hle2 : (x &&& msk).toNat ≤ msk.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have h1 : x = (x &&& ~~~msk) ||| (x &&& msk) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk]; cases x[k] <;> cases msk[k] <;> simp
  have h2 : (x &&& ~~~msk) &&& (x &&& msk) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk]; cases x[k] <;> cases msk[k] <;> simp
  have h3 := BitVec.add_eq_or_of_and_eq_zero (x &&& ~~~msk) (x &&& msk) h2
  have h4 : x.toNat = (x &&& ~~~msk).toNat + (x &&& msk).toNat := by
    have := congrArg BitVec.toNat (h1.trans h3.symm)
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  exact ⟨hle1, by omega⟩

public theorem vin1_align4_bounds (n : Nat) (hn : 2 * n + 6 < 2 ^ 64) :
    2 * n ≤ (BitVec.ofNat 64 n * 2#64 + 3#64 &&& ~~~3#64).toNat ∧
    (BitVec.ofNat 64 n * 2#64 + 3#64 &&& ~~~3#64).toNat ≤ 2 * n + 3 := by wnf_omega

public theorem vin1_v19_bounds (v12 memBytes : BitVec 64)
    (hle : v12.toNat + 21 ≤ memBytes.toNat) (hlt : memBytes.toNat + 7 < 2 ^ 64) :
    v12.toNat ≤ (v12 + (memBytes - v12) / 3#64 &&& ~~~7#64).toNat ∧
    (v12 + (memBytes - v12) / 3#64 &&& ~~~7#64).toNat ≤ memBytes.toNat := by wnf_omega

public theorem vin1_v559_bounds (out_w : Nat) (hlo : 16416 ≤ out_w)
    (hhi : out_w + 30 < 2 ^ 64) :
    16384 ≤ (BitVec.ofNat 64 out_w + 15#64 &&& ~~~15#64).toNat ∧
    (BitVec.ofNat 64 out_w + 15#64 &&& ~~~15#64).toNat ≤ out_w + 15 := by wnf_omega

public theorem vin1_watch_bounds {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    (_hLen : ArrLensOk h preprocessArrs vs) (hSp : SearchSparseInv F0 h vs)
    {l : Nat} (hl_lt : l < 2 * h.cur_vars.toNat)
    (h2l : 2 * l < vs.watch_vec.length) (h2l1 : 2 * l + 1 < vs.watch_vec.length) :
    (vs.watch_vec[2 * l]'h2l).toNat + (vs.watch_vec[2 * l + 1]'h2l1).toNat ≤ h.wlen.toNat := by
  obtain ⟨_, hSpW⟩ := hSp
  have hwat := hSpW.witness.watches
  unfold ModeWatchesInv at hwat
  rw [ite_eq_left hSpW.dense_zero] at hwat
  have hb := hwat.layout.bounds l hl_lt
  unfold watchOff watchSize at hb
  flist at hb
  exact hb

public theorem vin1_next_off_cast (ar : List (BitVec 32)) (alen cref : Nat)
    (h1 : cref + 3 ≤ alen) (h2 : alen < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 cref)).toNat = cref ∧
    cref < arenaNextOff ar alen cref ∧
    arenaNextOff ar alen cref ≤ alen ∧
    BitVec.setWidth 64 (BitVec.ofNat 32 (arenaNextOff ar alen cref)) =
      BitVec.ofNat 64 (arenaNextOff ar alen cref) := by
  have hB := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := cref) (by omega)
  have hNext_lt : arenaNextOff ar alen cref < 2 ^ 32 := Nat.lt_of_le_of_lt hB.2 h2
  exact ⟨by wnf_omega, by omega, hB.2, by wnf_omega⟩

public theorem lt_of_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

public theorem le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat :=
  Nat.not_lt.mp (by simpa only [BitVec.ult, decide_eq_false_iff_not] using h)

public theorem le_of_ule_true {a b : BitVec 64} (h : a.ule b = true) : a.toNat ≤ b.toNat := by
  simpa only [BitVec.ule, decide_eq_true_eq] using h

public theorem lt_of_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat :=
  Nat.not_le.mp (by simpa only [BitVec.ule, decide_eq_false_iff_not] using h)

public theorem bv64_add_c_le {x : BitVec 64} {c : Nat} (hc : x.toNat + c < 2 ^ 64) :
    (x + BitVec.ofNat 64 c).toNat = x.toNat + c :=
  bv64_add_c x (BitVec.ofNat 64 c) c
    (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hc)) hc

public theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq x

public theorem bv64_mul4_addr (a idx : BitVec 64) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mul_comm]

public theorem bv64_mul2_mul4_addr (a l0 : BitVec 64) (hl : 2 * l0.toNat + 1 < 2 ^ 61) :
    a + l0 * 2#64 * 4#64 = a + BitVec.ofNat 64 (4 * (2 * l0.toNat)) := by
  have hl2 : (l0 * 2#64).toNat = 2 * l0.toNat :=
    bv64_mul2_nat l0 (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_succ _) hl) (by decide))
  rw [bv64_mul4_addr, hl2]

public theorem bv64_mul2_add1_mul4_addr (a l0 : BitVec 64) (hl : 2 * l0.toNat + 1 < 2 ^ 61) :
    a + (l0 * 2#64 + 1#64) * 4#64 = a + BitVec.ofNat 64 (4 * (2 * l0.toNat + 1)) := by
  have hl2 : (l0 * 2#64).toNat = 2 * l0.toNat :=
    bv64_mul2_nat l0 (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_succ _) hl) (by decide))
  have hl21 : (l0 * 2#64 + 1#64).toNat = 2 * l0.toNat + 1 := by
    rw [bv64_add_c_le (by rw [hl2]; exact Nat.lt_trans hl (by decide)), hl2]
  rw [bv64_mul4_addr, hl21]

public theorem export_load_values_step {hp memBase memCap p : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {w : List UInt8}
    {m : Mem 64} {Q : BitVec 8 → Prop} (i : Nat)
    (hi : i < vs.values.length) (hm : ExportMemInv hp h ext vs memBase memCap R w m)
    (heq : p = h.values + BitVec.ofNat 64 i) (hk : Q vs.values[i]) :
    ∃ x, loadVal m i8 p = some x ∧ Q x := by
  have hm1 : (array (t := i8) h.values vs.values ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
        array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆
        swpSchedRegion h ⋆ bytes memBase w ⋆ R)) m := by
    have h2 := hm.2; dsimp only [ExportCarvedMem] at h2; exact sep_cast h2 (by ac_rfl)
  exact load_array_step (t := i8) h.values i (by decide) hi hm1
    (by rw [heq, show i8.bytes * i = i from Nat.one_mul i]) hk

public theorem export_load_watch_vec_step {hp memBase memCap p : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {w : List UInt8}
    {m : Mem 64} {Q : BitVec 32 → Prop} (i : Nat)
    (hi : i < vs.watch_vec.length) (hm : ExportMemInv hp h ext vs memBase memCap R w m)
    (heq : p = h.watch_vec + BitVec.ofNat 64 (4 * i)) (hk : Q vs.watch_vec[i]) :
    ∃ x, loadVal m i32 p = some x ∧ Q x := by
  have hm1 : (array (t := i32) h.watch_vec vs.watch_vec ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
        array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆
        swpSchedRegion h ⋆ bytes memBase w ⋆ R)) m := by
    have h2 := hm.2; dsimp only [ExportCarvedMem] at h2; exact sep_cast h2 (by ac_rfl)
  exact load_array_step (t := i32) h.watch_vec i (by decide) hi hm1
    (by rw [heq]; rfl) hk

public theorem export_load_watch_stk_step {hp memBase memCap p : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {w : List UInt8}
    {m : Mem 64} {Q : BitVec 32 → Prop} (i : Nat)
    (hi : i < vs.watch_stk.length) (hm : ExportMemInv hp h ext vs memBase memCap R w m)
    (heq : p = h.watch_stk + BitVec.ofNat 64 (4 * i)) (hk : Q vs.watch_stk[i]) :
    ∃ x, loadVal m i32 p = some x ∧ Q x := by
  have hm1 : (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
        array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆
        swpSchedRegion h ⋆ bytes memBase w ⋆ R)) m := by
    have h2 := hm.2; dsimp only [ExportCarvedMem] at h2; exact sep_cast h2 (by ac_rfl)
  exact load_array_step (t := i32) h.watch_stk i (by decide) hi hm1
    (by rw [heq]; rfl) hk

public theorem export_load_arena_step {hp memBase memCap p : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {w : List UInt8}
    {m : Mem 64} {Q : BitVec 32 → Prop} (i : Nat)
    (hi : i < vs.arena.length) (hm : ExportMemInv hp h ext vs memBase memCap R w m)
    (heq : p = h.arena + BitVec.ofNat 64 (4 * i)) (hk : Q vs.arena[i]) :
    ∃ x, loadVal m i32 p = some x ∧ Q x := by
  have hm1 : (array (t := i32) h.arena vs.arena ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
        array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆
        swpSchedRegion h ⋆ bytes memBase w ⋆ R)) m := by
    have h2 := hm.2; dsimp only [ExportCarvedMem] at h2; exact sep_cast h2 (by ac_rfl)
  exact load_array_step (t := i32) h.arena i (by decide) hi hm1
    (by rw [heq]; rfl) hk

public theorem export_store_wmem_u8 {hp memBase memCap p : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {w : List UInt8}
    {m : Mem 64} {Q : Mem 64 → Prop} (off : BitVec 64) (v : BitVec 8)
    (hoff : off.toNat < w.length) (hm : ExportMemInv hp h ext vs memBase memCap R w m)
    (heq : p = memBase + off)
    (hk : ∀ w' m', ExportMemInv hp h ext vs memBase memCap R w' m' → Q m') :
    storeOk m i8 p ∧ Q (storeMem m i8 p v) := by
  have hm1 : (bytes memBase w ⋆ (ExportCarvedMem hp h ext vs ⋆ R)) m :=
    sep_cast hm.2 (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_bytes_u8_bv (off := off) v (by omega)
    (by rw [hm.1]; exact Nat.le_of_lt memCap.isLt) hm1
  rw [list_splice1_eq_set _ _ _ hoff] at hm'
  rw [heq]
  exact ⟨hok, hk (w.set off.toNat (UInt8.ofBitVec v)) _
    ⟨by rw [List.length_set]; exact hm.1, sep_cast hm' (by ac_rfl)⟩⟩

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
