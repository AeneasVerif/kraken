/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Search.Base
public import LeanQbe.T.Examples.Vibesat.Spec.Lib.Wasm
public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Framing, Carving & Postcondition Bridges (`Vibesat.Proofs.Search.Basic`)

Provides:
1. `WasmMemInv` / `wasmOptFrame` separation framing helpers (`wasmMemInv_pack`,
   `wasmMemInv_unpack`, `wasmOptFrame_pull`).
2. `BitVec` / `region` / `KissatDimacs` helpers (`bv_and_not_mask_le`, `bv64_ugt_sub_allOnes_false`,
   `base_mod8_eq0`, `region24_to_cells3`, `cells3_to_region24`, `kissatDimacs_to_region32`).
3. `CarveInv`, `vibesatUnitUnsatForced` <-> `UnitUnsatForced` bridges, and
   `solve_bytes_dual_satisfies_post`.
4. `SearchPrepMem` / `SearchMem` header-update and `ArrSet` carving/merging helpers
   (`0` legacy `Kissat` Proof imports, `0` hub imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search

/-! ## 1. `WasmMemInv` / `wasmOptFrame` Framing Helpers -/

public theorem wasmMemInv_pack {vmCtx memBase memLen memCap : BitVec 64}
    {A R : Mem 64 → Prop} {m : Mem 64}
    (h : WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap (A ⋆ R) m) :
    (vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat) ∧
      (A ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m := by
  by_cases h0 : vmCtx = 0#64
  · subst h0
    have hb : ((0#64 : BitVec 64) != 0#64) = false := rfl
    rw [hb] at h
    dsimp only [WasmMemInv] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp only [wasmOptFrame, ↓reduceIte]
    exact ⟨fun hc => absurd rfl hc, h⟩
  · have hb : (vmCtx != 0#64) = true := bne_iff_ne.mpr h0
    rw [hb] at h
    dsimp only [WasmMemInv] at h
    simp only [↓reduceIte] at h
    rcases h with ⟨hle, hm⟩
    refine ⟨fun _ => hle, ?_⟩
    simp only [wasmOptFrame, h0, ↓reduceIte, WasmVmCellMem]
    framecalc using hm

public theorem wasmMemInv_unpack {vmCtx memBase memLen memCap : BitVec 64}
    (hle : vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat)
    {A R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m) :
    WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap (A ⋆ R) m := by
  by_cases h0 : vmCtx = 0#64
  · subst h0
    have hb : ((0#64 : BitVec 64) != 0#64) = false := rfl
    rw [hb]
    simp only [wasmOptFrame, ↓reduceIte] at h
    exact h
  · have hb : (vmCtx != 0#64) = true := bne_iff_ne.mpr h0
    rw [hb]
    dsimp only [WasmMemInv]
    simp only [↓reduceIte, wasmOptFrame, h0, WasmVmCellMem] at h ⊢
    refine ⟨hle h0, ?_⟩
    framecalc using h

public theorem wasmOptFrame_pull (vmCtx memBase memLen memCap : BitVec 64)
    (B R : Mem 64 → Prop) :
    wasmOptFrame vmCtx memBase memLen memCap (B ⋆ R) =
      (B ⋆ wasmOptFrame vmCtx memBase memLen memCap R) := by
  funext m
  apply propext
  by_cases h : vmCtx = 0#64
  · simp [wasmOptFrame, h]
  · simp only [wasmOptFrame, h, ↓reduceIte]
    exact ⟨fun hm => by framecalc, fun hm => by framecalc⟩

/-! ## 2. `BitVec 64`, `region`, and `KissatDimacs` Helpers -/

public theorem bv_and_not_mask_le (x mask : BitVec 64) {k : Nat}
    (hk : k < 64) (hm : mask = -(BitVec.ofNat 64 (2 ^ k))) :
    (x &&& mask).toNat ≤ x.toNat ∧ x.toNat - (2 ^ k - 1) ≤ (x &&& mask).toNat := by
  have hx : BitVec.ofNat 64 x.toNat = x := by apply BitVec.eq_of_toNat_eq; simp
  have h1 := bv_align_pow2 (x := x.toNat) hk x.isLt
  rw [hx, ← hm] at h1
  rw [h1]
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlt : (x.toNat / 2 ^ k) * 2 ^ k < 2 ^ 64 := by
    have := Nat.div_mul_le_self x.toNat (2 ^ k)
    have := x.isLt
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdm : (x.toNat / 2 ^ k) * 2 ^ k + x.toNat % 2 ^ k = x.toNat := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod x.toNat (2 ^ k)
  have hmod := Nat.mod_lt x.toNat hpow
  generalize (x.toNat / 2 ^ k) * 2 ^ k = d at *
  generalize x.toNat % 2 ^ k = r at *
  generalize 2 ^ k = q at *
  omega

public theorem bv64_ugt_sub_allOnes_false (a b : BitVec 64)
    (hfit : a.toNat + b.toNat < 2 ^ 64) :
    (~~~0#64 - a).ult b = false := by
  have hle : a ≤ ~~~0#64 := by
    rw [BitVec.le_def]
    have hlt := a.isLt
    have h1 : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  have hsub : (~~~0#64 - a).toNat = 2 ^ 64 - 1 - a.toNat := by
    rw [BitVec.toNat_sub_of_le hle]
    have h1 : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  change decide ((~~~0#64 - a) < b) = false
  rw [decide_eq_false_iff_not, BitVec.lt_def, hsub]
  omega

public theorem base_mod8_eq0 {work_ptr : BitVec 64} {wlen : Nat}
    (hfit : alignPad work_ptr + m6HdrTotalBytes ≤ wlen)
    (hfit_w : work_ptr.toNat + wlen < 2 ^ 64) :
    (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat % 8 = 0 := by
  have hpad : alignPad work_ptr < 8 := alignPad_lt8 work_ptr
  have htotal : m6HdrTotalBytes = 3456 := rfl
  have hbase : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat =
      work_ptr.toNat + alignPad work_ptr := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hbase]
  unfold alignPad
  omega

public theorem region24_to_cells3 {a : BitVec 64} {m : Mem 64} (h : region a 24 m) :
    ∃ v0 v1 v2 : BitVec 64,
      (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2) m := by
  obtain ⟨xs, hlen, ha⟩ := region_to_array64 3 (by decide) h
  rcases xs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | xs'⟩⟩⟩ <;> simp at hlen
  rw [array64_cons, array64_cons, array64_cons, array64_nil] at ha
  have h8 : (a + 8 : BitVec 64) = a + 8#64 := rfl
  have h16 : (a + 8 + 8 : BitVec 64) = a + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16, h8] at ha
  have ha' : (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2) m := by
    simpa [sep_emp, sep_assoc] using ha
  exact ⟨v0, v1, v2, ha'⟩

public theorem cells3_to_region24 {a v0 v1 v2 : BitVec 64} {m : Mem 64}
    (h : (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2) m) :
    region a 24 m := by
  have ha : array64 a [v0, v1, v2] m := by
    rw [array64_cons, array64_cons, array64_cons, array64_nil]
    have h8 : (a + 8 : BitVec 64) = a + 8#64 := rfl
    have h16 : (a + 8 + 8 : BitVec 64) = a + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [h16, h8]
    simpa [sep_emp, sep_assoc] using (by framecalc :
      (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆ emp) m)
  exact array64_to_region (xs := [v0, v1, v2]) (by simp) ha

public theorem kissatDimacs_to_region32 {a : BitVec 64} {d : KissatDimacs} {m : Mem 64}
    (hm : Eq (d.At a) m) : region a 32 m := by
  have hr := bytes_to_region hm
  simpa only [KissatDimacs.toBytes_length] using hr

/-! ## 3. `CarveInv` & `vibesatUnitUnsatForced` <-> `UnitUnsatForced` Bridges -/

/-- Workspace-carving join invariant produced by `vibesat_solve_bytes`'s carving preamble
before calling `vibesat_solve_bytes_wasm(cnf_ptr, cnf_len, work_base, kissat_avail, fuel, vm_ctx)`.
-/
@[expose] public def CarveInv (cnf_ptr work_ptr : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (R : Mem 64 → Prop) (avail' vm' : BitVec 64) (m : Mem 64) : Prop :=
  let pad := alignPad work_ptr
  let base := work_ptr + BitVec.ofNat 64 pad
  if vm' = 0#64 then
    avail' = BitVec.ofNat 64 (wlen - pad) ∧ pad + m6HdrTotalBytes ≤ wlen ∧
    base.toNat + (wlen - pad) < 2 ^ 64 ∧
    (bytes cnf_ptr cnfBytes ⋆ region base (wlen - pad) ⋆ region work_ptr pad ⋆ R) m
  else
    ∃ (memBase memLen : BitVec 64) (gap1 tailRem : Nat),
      base.toNat % 8 = 0 ∧
      base.toNat + avail'.toNat < 2 ^ 64 ∧
      pad + avail'.toNat + memLen.toNat + gap1 + 24 + tailRem = wlen ∧
      memBase = base + avail' ∧
      vm' = memBase + memLen + BitVec.ofNat 64 gap1 ∧
      3456 ≤ avail'.toNat ∧
      (∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
        fullM6ExtBytes + fullFixedBytes mv + nc * 40 + 136 ≤ avail'.toNat) ∧
      WasmMemInv true vm' memBase memLen memLen
        (bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
          (region work_ptr pad ⋆ region (memBase + memLen) gap1 ⋆
            region (vm' + 24#64) tailRem ⋆ R)) m

public theorem unitUnsatForced_to_vibesat {cnfBytes : List UInt8}
    {cnf_ptr work_ptr fuel : BitVec 64} {wlen : Nat}
    (hu : Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen) :
    vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen := by
  rcases hu with ⟨mv, nc, i0, hc, hw, hf, hneed, hi0, hph, hut⟩
  have hpad : (8 - work_ptr.toNat % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  exact ⟨mv, nc, i0, hc, hw, hf, by omega, hi0, hph, hut⟩

public theorem vibesatUnitUnsatForced_of_aligned_base {cnfBytes : List UInt8}
    {cnf_ptr work_ptr fuel : BitVec 64} {wlen avail' : Nat}
    (hfit_pad : work_ptr.toNat + alignPad work_ptr < 2 ^ 64)
    (hbase_mod : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat % 8 = 0)
    (hav : ∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
      fullM6ExtBytes + fullFixedBytes mv + nc * 40 + 136 ≤ avail')
    (hu : Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen) :
    vibesatUnitUnsatForced cnfBytes cnf_ptr
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) fuel avail' := by
  rcases hu with ⟨mv, nc, i0, hcn, hwn, hfn, _, hi0, hph, hut⟩
  let base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  have hbn0 : base ≠ 0#64 := by
    intro hz
    have hlt0 : 0 < base.toNat := by
      have hwpos : 0 < work_ptr.toNat :=
        Nat.pos_of_ne_zero fun h0 => hwn (BitVec.eq_of_toNat_eq (by simp [h0]))
      have hpad : alignPad work_ptr < 8 := alignPad_lt8 work_ptr
      dsimp only [base]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hz] at hlt0
    simp at hlt0
  have hmod : (8 - base.toNat % 8) % 8 = 0 := by rw [hbase_mod]
  exact ⟨mv, nc, i0, hcn, hbn0, hfn, by rw [hmod]; exact hav mv nc (cnfBytes.drop i0) hph,
    hi0, hph, hut⟩

public theorem solve_bytes_dual_satisfies_post {cnfBytes : List UInt8}
    {cnf_ptr work_ptr fuel : BitVec 64} {wlen avail' : Nat} {r : BitVec 64}
    (hfit_pad : work_ptr.toNat + alignPad work_ptr < 2 ^ 64)
    (hbase_mod : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat % 8 = 0)
    (hav : ∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
      fullM6ExtBytes + fullFixedBytes mv + nc * 40 + 136 ≤ avail')
    (hpost : vibesatSolveBytesWasmPost cnfBytes cnf_ptr
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) fuel avail' r) :
    Solver.SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r := by
  rcases hpost with ⟨hr, h20, h10, huf⟩
  refine ⟨⟨hr, h20, fun hu =>
    huf (vibesatUnitUnsatForced_of_aligned_base hfit_pad hbase_mod hav hu)⟩, h10⟩

/-! ## 4. `SearchPrepMem` / `SearchMem` Framing & `ArrSet` Merging Helpers -/

public theorem prepFrame_set_hdr
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    {hp : BitVec 64} (h h' : FullHdr) {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hc : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h preprocessArrs vs ⋆
      swpSchedRegion h ⋆ F hp h ⋆ R) m) :
    (SearchPrepMem hp h' ext vs ⋆ F hp h' ⋆ R) m := by
  have hm1 : (SearchPrepMem hp h' ext vs ⋆ (F hp h ⋆ R)) m := by
    unfold SearchPrepMem
    rw [← ArrSet.congr_hdr hc, swpSchedRegion_cfgEq hc]
    framecalc
  have hm2 : (SearchPrepMem hp h' ext vs ⋆ (F hp h' ⋆ R)) m :=
    sep_mono_r (P := SearchPrepMem hp h' ext vs) (Q := F hp h ⋆ R)
      (Q' := F hp h' ⋆ R) (fun _ hx => sep_mono (fun _ hy => hF hp h h' (.of_cfgEq hc) _ hy) hx)
      hm1
  simpa [sep_assoc] using hm2

public theorem prepAll_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h ArrayFieldTag.all vs ⋆
      swpSchedRegion h ⋆ R) m) :
    (SearchPrepMem hp h ext vs ⋆
      ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs ⋆ R) m := by
  have hsub : preprocessArrs ⊆ ArrayFieldTag.all := by decide
  rw [ArrSet.carve preprocessArrs hsub ArrayFieldTag.all_nodup preprocessArrs_nodup] at hm
  unfold SearchPrepMem
  framecalc using hm

public theorem prepAll_merge {hp : BitVec 64} {h h' : FullHdr} {ext' : List (BitVec 64)}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hc : CompactCfgCompat h h')
    (hl : ArrLensOk h ArrayFieldTag.all vs) (hl' : ArrLensOk h' preprocessArrs vs')
    (hm' : (SearchPrepMem hp h' ext' vs' ⋆
      ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs ⋆ R) m') :
    let vs'' := ArrVals.ofFn fun a => if a ∈ preprocessArrs then vs' a else vs a
    (∀ a ∈ preprocessArrs, vs'' a = vs' a) ∧
    ArrLensOk h' ArrayFieldTag.all vs'' ∧
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' ArrayFieldTag.all vs'' ⋆
      swpSchedRegion h' ⋆ R) m' := by
  intro vs''
  have hsub : preprocessArrs ⊆ ArrayFieldTag.all := by decide
  have heq_in : ∀ a ∈ preprocessArrs, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ preprocessArrs, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' preprocessArrs vs' = ArrSet h' preprocessArrs vs'' :=
    ArrSet.congr_vals fun a ha => (heq_in a ha).symm
  have hset_rest : ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs =
      ArrSet h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs'' := by
    rw [hc.arrSet_congr]
    refine ArrSet.congr_vals fun a ha => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact (heq_out a ha.2).symm
  refine ⟨heq_in, ?_, ?_⟩
  · intro a ha
    by_cases hp_m : a ∈ preprocessArrs
    · rw [heq_in a hp_m]; exact hl' a hp_m
    · rw [heq_out a hp_m, hc.expectedArrLen_eq a]; exact hl a ha
  · unfold SearchPrepMem at hm'
    rw [hset_in, hset_rest] at hm'
    rw [ArrSet.carve preprocessArrs hsub ArrayFieldTag.all_nodup preprocessArrs_nodup]
    framecalc using hm'

public theorem searchAll_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h ArrayFieldTag.all vs ⋆
      swpSchedRegion h ⋆ R) m) :
    (SearchMem hp h ext vs ⋆
      ArrSet h (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs ⋆ R) m := by
  have hsub : searchArrs ⊆ ArrayFieldTag.all := by decide
  rw [ArrSet.carve searchArrs hsub ArrayFieldTag.all_nodup searchArrs_nodup] at hm
  unfold SearchMem
  framecalc using hm

public theorem searchAll_merge {hp : BitVec 64} {h h' : FullHdr} {ext' : List (BitVec 64)}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hc : CompactCfgCompat h h')
    (hl : ArrLensOk h ArrayFieldTag.all vs) (hl' : ArrLensOk h' searchArrs vs')
    (hm' : (SearchMem hp h' ext' vs' ⋆
      ArrSet h (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs ⋆ R) m') :
    let vs'' := ArrVals.ofFn fun a => if a ∈ searchArrs then vs' a else vs a
    ArrLensOk h' ArrayFieldTag.all vs'' ∧
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' ArrayFieldTag.all vs'' ⋆
      swpSchedRegion h' ⋆ R) m' := by
  intro vs''
  have hsub : searchArrs ⊆ ArrayFieldTag.all := by decide
  have heq_in : ∀ a ∈ searchArrs, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ searchArrs, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' searchArrs vs' = ArrSet h' searchArrs vs'' :=
    ArrSet.congr_vals fun a ha => (heq_in a ha).symm
  have hset_rest : ArrSet h (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs =
      ArrSet h' (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs'' := by
    rw [hc.arrSet_congr]
    refine ArrSet.congr_vals fun a ha => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact (heq_out a ha.2).symm
  refine ⟨?_, ?_⟩
  · intro a ha
    by_cases hs_m : a ∈ searchArrs
    · rw [heq_in a hs_m]; exact hl' a hs_m
    · rw [heq_out a hs_m, hc.expectedArrLen_eq a]; exact hl a ha
  · unfold SearchMem at hm'
    rw [hset_in, hset_rest] at hm'
    rw [ArrSet.carve searchArrs hsub ArrayFieldTag.all_nodup searchArrs_nodup]
    framecalc using hm'

public theorem searchSparseInv_congr_prep {F0 : CNF Nat} {h : FullHdr} {vs vs' : ArrVals}
    (heq : ∀ a ∈ preprocessArrs, vs' a = vs a) (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h vs' := by
  obtain ⟨F_cur, hw⟩ := hsp
  have hsub : compactArrs ⊆ preprocessArrs := by decide
  have hc : ∀ a ∈ compactArrs, vs' a = vs a := fun a ha => heq a (hsub ha)
  have hfd : vs'.frame_dec = vs.frame_dec := heq .frame_dec (by decide)
  have hmk : vs'.mark = vs.mark := heq .mark (by decide)
  have hlm : vs'.lit_mark = vs.lit_mark := heq .lit_mark (by decide)
  have har : vs'.arena = vs.arena := heq .arena (by decide)
  have hll : vs'.last_learned = vs.last_learned := heq .last_learned (by decide)
  have hgu : vs'.glue_used = vs.glue_used := heq .glue_used (by decide)
  exact ⟨F_cur,
    { witness := coreWitnessInv_congr_compact hc hw.witness
      watch_ok := LeanQbe.T.Examples.Kissat.Proofs.Dense.denseWatchLargeOk_congr
        hw.watch_ok rfl rfl rfl rfl har (heq .watch_vec (by decide)) (heq .watch_stk (by decide))
      frame_dec_ok := hfd ▸ hw.frame_dec_ok
      marks_clear := ⟨hmk ▸ hw.marks_clear.1, hlm ▸ hw.marks_clear.2⟩
      arena_nodup := har ▸ hw.arena_nodup
      last_learned := har ▸ hll ▸ hw.last_learned
      extend_len_le := hw.extend_len_le
      dense_zero := hw.dense_zero
      swp_sched_len_le := hgu ▸ hw.swp_sched_len_le }⟩

end LeanQbe.T.Examples.Vibesat.Proofs.Search
