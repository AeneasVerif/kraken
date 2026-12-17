/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 & Pure Sponge Lemmas for Keccak (`Proofs.Crypto.Fipsmodule.Keccak.Basic`)

Shared zero-`public section` (`<= std3`, `framecalc.check true`) helpers for all `9` Keccak proofs:
1. `array64` / `cell` / `.rodata` load & store helpers (`load_array64_at`, `store_array64_at`,
   `keccak_ro_load_{rc,pi_idx,rho_rot}`).
2. Control-flow combinators (`wpRoInd_call_m`, `wpRoInd_group1`).
3. Pure streaming Keccak sponge algebraic lemmas linking `keccakXorBytes`, `keccakReadBytes`,
   `keccakStreamAbsorbState`, `keccakFinalizeState`, and `keccakSqueezeStream` directly to
   `Ref.MlKem768.{keccakF1600, keccakSponge}`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

/-! ## 1. Control-Flow & FrameCalc `array64` / `.rodata` Helpers -/

public theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wpRoInd ro Γ Ψ Q X (b (J, ()) xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun Js => .cons (b Js) .nil) entry) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  exact hentry J fun xs m' hi => hJ xs m' (hbody J xs m' hi)

public theorem load_array64_at (ro : RoState) {p : BitVec 64} {st : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < st.length)
    (hm : (array64 p st ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (p + BitVec.ofNat 64 (8 * k)) = some st[k] := by
  rw [array64_isArray.split_mul p st k hk] at hm
  exact loadVal_roLoadMem_of_mem (loadVal_cell64 (by fperm hm))

public theorem store_array64_at {p : BitVec 64} {st : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (k : Nat) (v : BitVec 64) (hk : k < st.length)
    (hm : (array64 p st ⋆ R) m) :
    storeOk m i64 (p + BitVec.ofNat 64 (8 * k)) ∧
      (array64 p (st.set k v) ⋆ R) (storeMem m i64 (p + BitVec.ofNat 64 (8 * k)) v) := by
  rw [array64_isArray.split_mul p st k hk] at hm
  obtain ⟨hst, hm'⟩ := store_cell64 v (by fperm hm)
  refine ⟨hst, ?_⟩
  rw [array64_isArray.split_replace_mul p st v k hk]
  fperm hm'

public theorem load_cell_ro (ro : RoState) {t : Ty} {a : BitVec 64} {v : Val t}
    {R : Mem 64 → Prop} {m : Mem 64} (ht : t.bytes ≤ 2 ^ 64)
    (hm : (cell (t := t) a v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) t a = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell ht hm)

public theorem load_cell64_ro (ro : RoState) {a v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell64 a v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 a = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell64 hm)

public theorem store_cell64_inter {ro : RoState} {a v0 v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hd : m.inter ro.mem = ∅)
    (hm : (cell64 a v0 ⋆ R) m) :
    storeOk m i64 a ∧ (cell64 a v ⋆ R) (storeMem m i64 a v) ∧
      (storeMem m i64 a v).inter ro.mem = ∅ := by
  obtain ⟨hst, hm'⟩ := store_cell64 v hm
  exact ⟨hst, hm', storeMem_inter_eq_empty_of_disjoint hd hst⟩

public theorem store_cell32_inter {ro : RoState} {a : BitVec 64} {v0 v : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hd : m.inter ro.mem = ∅)
    (hm : (cell (t := i32) a v0 ⋆ R) m) :
    storeOk m i32 a ∧ (cell (t := i32) a v ⋆ R) (storeMem m i32 a v) ∧
      (storeMem m i32 a v).inter ro.mem = ∅ := by
  obtain ⟨hst, hm'⟩ := store_cell (t := i32) v (by decide) hm
  exact ⟨hst, hm', storeMem_inter_eq_empty_of_disjoint hd hst⟩

public theorem keccakRcBytes_len : keccakRcBytes.length = 192 := by decide +kernel
public theorem keccakPiIdxBytes_len : keccakPiIdxBytes.length = 24 := by decide +kernel
public theorem keccakRhoRotBytes_len : keccakRhoRotBytes.length = 24 := by decide +kernel

private theorem keccakRcBytes_slice_fin :
    ∀ r : Fin 24,
      (keccakRcBytes.drop (8 * r.val)).take 8 =
        Int.toBytes 8 (keccakRC.getD r.val 0).toBitVec.toInt := by
  decide +kernel

public theorem keccak_ro_load_rc (ro : RoState) (hro : KeccakRoMem ro) {m : Mem 64}
    (hd : m.inter ro.mem = ∅) (r : Nat) (hr : r < 24) :
    ∃ p, ro.addr "k_keccak_rc" = some p ∧
      loadVal (roLoadMem ro.mem m) i64 (p + BitVec.ofNat 64 (8 * r)) =
        some (keccakRC.getD r 0).toBitVec := by
  obtain ⟨⟨p, R_ro, haddr, hmem⟩, _, _⟩ := hro
  refine ⟨p, haddr, ?_⟩
  have hslice := keccakRcBytes_slice_fin ⟨r, hr⟩
  have hfit : 8 * r + (Ty.bits 64).bytes ≤ 192 := by
    have : (Ty.bits 64).bytes = 8 := rfl; omega
  have hld := loadVal_bits_ro_off ro p keccakRcBytes 192 (8 * r) 64
    (keccakRC.getD r 0).toBitVec R_ro m hd keccakRcBytes_len hfit
    (by decide) hslice hmem
  rwa [bv64_ofInt_eq_ofNat (by omega)] at hld

public theorem keccak_ro_load_pi_idx (ro : RoState) (hro : KeccakRoMem ro) {m : Mem 64}
    (hd : m.inter ro.mem = ∅) (s : Nat) (hs : s < 24) :
    ∃ p, ro.addr "k_keccak_pi_idx" = some p ∧
      loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 s) =
        some (BitVec.ofNat 8 (keccakPiIdx.getD s 0)) := by
  obtain ⟨_, ⟨p, R_ro, haddr, hmem⟩, _⟩ := hro
  refine ⟨p, haddr, ?_⟩
  have hld := load_byte_off_ro_mem ro p keccakPiIdxBytes 24 s R_ro m hd keccakPiIdxBytes_len hs
    (by decide) hmem
  have hget : keccakPiIdxBytes[s]'(by rw [keccakPiIdxBytes_len]; exact hs) =
      UInt8.ofNat (keccakPiIdx.getD s 0) := by
    simp only [keccakPiIdxBytes, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by
        have : keccakPiIdx.length = 24 := rfl; omega : s < keccakPiIdx.length),
      Option.getD_some]
  rw [hget] at hld
  exact hld

public theorem keccak_ro_load_rho_rot (ro : RoState) (hro : KeccakRoMem ro) {m : Mem 64}
    (hd : m.inter ro.mem = ∅) (s : Nat) (hs : s < 24) :
    ∃ p, ro.addr "k_keccak_rho_rot" = some p ∧
      loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 s) =
        some (BitVec.ofNat 8 (keccakRhoRot.getD s 0)) := by
  obtain ⟨_, _, ⟨p, R_ro, haddr, hmem⟩⟩ := hro
  refine ⟨p, haddr, ?_⟩
  have hld := load_byte_off_ro_mem ro p keccakRhoRotBytes 24 s R_ro m hd keccakRhoRotBytes_len hs
    (by decide) hmem
  have hget : keccakRhoRotBytes[s]'(by rw [keccakRhoRotBytes_len]; exact hs) =
      UInt8.ofNat (keccakRhoRot.getD s 0) := by
    simp only [keccakRhoRotBytes, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by
        have : keccakRhoRot.length = 24 := rfl; omega : s < keccakRhoRot.length),
      Option.getD_some]
  rw [hget] at hld
  exact hld

/-! ## 2. Pure BitVec Rotation, Byte-Lane XOR/Read, & Sponge Equivalences -/

public theorem rotl64_bv_eq (x : BitVec 64) (r : BitVec 32)
    (hr1 : 1 ≤ r.toNat) (hr2 : r.toNat < 64) :
    ((x <<< ((BitVec.setWidth 64 r).toNat % 64)) |||
      (x >>> ((BitVec.setWidth 64 (64#32 - r)).toNat % 64))) =
      (rotl64 (UInt64.ofBitVec x) r.toNat).toBitVec := by
  have hz1 : (BitVec.setWidth 64 r).toNat = r.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsub : (64#32 - r).toNat = 64 - r.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hz2 : (BitVec.setWidth 64 (64#32 - r)).toNat = 64 - r.toNat := by
    rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt (by omega)]
  rw [hz1, hz2, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt (by omega : 64 - r.toNat < 64)]
  simp only [rotl64, Nat.mod_eq_of_lt hr2, show (r.toNat == 0) = false from by
    simp [beq_eq_false_iff_ne]; omega, Bool.false_eq_true, ↓reduceIte,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  simp [Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt (by omega : 64 - r.toNat < 64)]

public theorem keccakConfigValid_props {cfg : Nat} (hv : keccakConfigValid cfg = true) :
    cfg < 5 ∧ 0 < keccakRateBytes cfg ∧ keccakRateBytes cfg ≤ 168 ∧
    keccakRateBytes cfg % 8 = 0 ∧ keccakReqOutLen cfg ≤ 64 := by
  unfold keccakConfigValid at hv
  simp only [decide_eq_true_eq] at hv
  match cfg, hv with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide

public theorem keccakXorByteAt_length (st : List (BitVec 64)) (pos : Nat) (b : UInt8) :
    (keccakXorByteAt st pos b).length = st.length := by
  simp [keccakXorByteAt]

public theorem keccakXorBytes_length (st : List (BitVec 64)) (off : Nat) (bs : List UInt8) :
    (keccakXorBytes st off bs).length = st.length := by
  unfold keccakXorBytes
  suffices ∀ (ks : List Nat) (s : List (BitVec 64)),
      (ks.foldl (fun acc i => keccakXorByteAt acc (off + i) (bs.getD i 0)) s).length = s.length
    from this (List.range bs.length) st
  intro ks
  induction ks with
  | nil => intro _; rfl
  | cons k rest ih => intro s; simp only [List.foldl_cons, ih, keccakXorByteAt_length]

public theorem keccakXorBytes_nil (st : List (BitVec 64)) (off : Nat) :
    keccakXorBytes st off [] = st := rfl

public theorem keccakXorBytes_append (st : List (BitVec 64)) (off : Nat) (a b : List UInt8) :
    keccakXorBytes st off (a ++ b) =
      keccakXorBytes (keccakXorBytes st off a) (off + a.length) b := by
  unfold keccakXorBytes
  rw [List.length_append, List.range_add, List.foldl_append]
  have h1 : (List.range a.length).foldl
      (fun acc i => keccakXorByteAt acc (off + i) ((a ++ b).getD i 0)) st =
      (List.range a.length).foldl
      (fun acc i => keccakXorByteAt acc (off + i) (a.getD i 0)) st := by
    have hgo : ∀ (ks : List Nat) (s : List (BitVec 64)),
        (∀ i ∈ ks, i < a.length) →
        ks.foldl (fun acc i => keccakXorByteAt acc (off + i) ((a ++ b).getD i 0)) s =
        ks.foldl (fun acc i => keccakXorByteAt acc (off + i) (a.getD i 0)) s := by
      intro ks
      induction ks with
      | nil => intro _ _; rfl
      | cons k rest ih =>
        intro s hmem
        have hk : k < a.length := hmem k (by simp)
        have hget : (a ++ b).getD k 0 = a.getD k 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
        simp only [List.foldl_cons, hget]
        exact ih _ (fun i hi => hmem i (by simp [hi]))
    exact hgo (List.range a.length) st (fun i hi => List.mem_range.mp hi)
  rw [h1, List.foldl_map]
  have hgo2 : ∀ (ks : List Nat) (s : List (BitVec 64)),
      ks.foldl (fun acc x => keccakXorByteAt acc (off + (a.length + x))
        ((a ++ b).getD (a.length + x) 0)) s =
      ks.foldl (fun acc i => keccakXorByteAt acc (off + a.length + i) (b.getD i 0)) s := by
    intro ks
    induction ks with
    | nil => intro _; rfl
    | cons k rest ih =>
      intro s
      have hget : (a ++ b).getD (a.length + k) 0 = b.getD k 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right a.length k)]
      rw [List.foldl_cons, List.foldl_cons, hget, Nat.add_assoc]
      exact ih _
  exact hgo2 (List.range b.length) _

public theorem keccakXorBytes_snoc (st : List (BitVec 64)) (off : Nat) (bs : List UInt8)
    (b : UInt8) :
    keccakXorBytes st off (bs ++ [b]) =
      keccakXorByteAt (keccakXorBytes st off bs) (off + bs.length) b := by
  rw [keccakXorBytes_append]; rfl

public theorem keccakF1600Bv_length (st : List (BitVec 64)) (hl : st.length = 25) :
    (keccakF1600Bv st).length = 25 := by
  unfold keccakF1600Bv u64ToBv64List bv64ToU64List
  rw [List.length_map, keccakF1600_length _ (by simpa using hl)]

public theorem keccakIterF1600_length : ∀ (n : Nat) (st : List (BitVec 64)),
    st.length = 25 → (keccakIterF1600 n st).length = 25
  | 0, _, hl => hl
  | n + 1, st, hl => keccakIterF1600_length n _ (keccakF1600Bv_length st hl)

public theorem keccakIterF1600_succ_right : ∀ (n : Nat) (st : List (BitVec 64)),
    keccakIterF1600 (n + 1) st = keccakF1600Bv (keccakIterF1600 n st)
  | 0, _ => rfl
  | n + 1, st => by
    unfold keccakIterF1600
    exact keccakIterF1600_succ_right n (keccakF1600Bv st)

public theorem keccakAbsorbBlocksAux_length (rate : Nat) :
    ∀ (fuel : Nat) (st : List (BitVec 64)) (bs : List UInt8),
      st.length = 25 → (keccakAbsorbBlocksAux rate fuel st bs).length = 25
  | 0, _, _, hl => hl
  | fuel + 1, st, bs, hl => by
    unfold keccakAbsorbBlocksAux
    split
    · exact hl
    · exact keccakAbsorbBlocksAux_length rate fuel _ _
        (keccakF1600Bv_length _ (by rw [keccakXorBytes_length, hl]))

public theorem keccakStreamAbsorbState_length (rate : Nat) (acc : List UInt8) :
    (keccakStreamAbsorbState rate acc).length = 25 := by
  unfold keccakStreamAbsorbState
  rw [keccakXorBytes_length]
  exact keccakAbsorbBlocksAux_length rate _ _ _ (by simp)

public theorem keccakFinalizeState_length (cfg : Nat) (acc : List UInt8) :
    (keccakFinalizeState cfg acc).length = 25 := by
  unfold keccakFinalizeState
  exact keccakF1600Bv_length _ (by
    rw [keccakXorByteAt_length, keccakXorByteAt_length, keccakStreamAbsorbState_length])

public theorem keccakReadBytes_length (st : List (BitVec 64)) (off n : Nat) :
    (keccakReadBytes st off n).length = n := by
  simp [keccakReadBytes]

public theorem keccakReadBytes_append (st : List (BitVec 64)) (off n1 n2 : Nat) :
    keccakReadBytes st off (n1 + n2) =
      keccakReadBytes st off n1 ++ keccakReadBytes st (off + n1) n2 := by
  unfold keccakReadBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp]
  rw [Nat.add_assoc]

/-! ### Streaming Absorb Commutativity & Squeeze Chunks -/

private theorem keccakAbsorbBlocksAux_append_exact (rate : Nat) (hr : 0 < rate) :
    ∀ (n : Nat) (st : List (BitVec 64)) (a b : List UInt8),
      a.length = n * rate →
      keccakAbsorbBlocksAux rate (n + b.length / rate) st (a ++ b) =
        keccakAbsorbBlocksAux rate (b.length / rate)
          (keccakAbsorbBlocksAux rate n st a) b
  | 0, st, a, b, ha => by
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by simpa using ha)
    subst ha0; simp [keccakAbsorbBlocksAux]
  | n + 1, st, a, b, ha => by
    have hrle : rate ≤ (n + 1) * rate := by rw [Nat.succ_mul]; omega
    have hge : ¬ ((a ++ b).length < rate) := by rw [List.length_append, ha]; omega
    have hgea : ¬ (a.length < rate) := by rw [ha]; omega
    have htake : (a ++ b).take rate = a.take rate :=
      List.take_append_of_le_length (by rw [ha]; omega)
    have hdrop : (a ++ b).drop rate = a.drop rate ++ b :=
      List.drop_append_of_le_length (by rw [ha]; omega)
    have hdl : (a.drop rate).length = n * rate := by
      rw [List.length_drop, ha, Nat.succ_mul]; omega
    rw [show n + 1 + b.length / rate = (n + b.length / rate) + 1 by omega]
    conv => lhs; unfold keccakAbsorbBlocksAux
    conv => rhs; arg 3; unfold keccakAbsorbBlocksAux
    simp only [hge, hgea, ↓reduceIte, htake, hdrop]
    exact keccakAbsorbBlocksAux_append_exact rate hr n _ (a.drop rate) b hdl

private theorem keccakAbsorbBlocksAux_tail_noop (rate : Nat) :
    ∀ (n : Nat) (st : List (BitVec 64)) (a tail : List UInt8),
      a.length = n * rate →
      keccakAbsorbBlocksAux rate n st (a ++ tail) = keccakAbsorbBlocksAux rate n st a
  | 0, _, _, _, _ => rfl
  | n + 1, st, a, tail, ha => by
    have hrle : rate ≤ (n + 1) * rate := by rw [Nat.succ_mul]; omega
    have hge : ¬ ((a ++ tail).length < rate) := by rw [List.length_append, ha]; omega
    have hgea : ¬ (a.length < rate) := by rw [ha]; omega
    have htake : (a ++ tail).take rate = a.take rate :=
      List.take_append_of_le_length (by rw [ha]; omega)
    have hdrop : (a ++ tail).drop rate = a.drop rate ++ tail :=
      List.drop_append_of_le_length (by rw [ha]; omega)
    have hdl : (a.drop rate).length = n * rate := by
      rw [List.length_drop, ha, Nat.succ_mul]; omega
    unfold keccakAbsorbBlocksAux
    simp only [hge, hgea, ↓reduceIte, htake, hdrop]
    exact keccakAbsorbBlocksAux_tail_noop rate n _ (a.drop rate) tail hdl

/-- Absorbing `inBs` that does not cross a `rate` boundary just XORs at `acc.length % rate`. -/
public theorem keccakStreamAbsorbState_append_lt {rate : Nat} (hr : 0 < rate)
    (acc inBs : List UInt8) (hlt : acc.length % rate + inBs.length < rate) :
    keccakXorBytes (keccakStreamAbsorbState rate acc) (acc.length % rate) inBs =
      keccakStreamAbsorbState rate (acc ++ inBs) := by
  have hdiv : (acc ++ inBs).length / rate = acc.length / rate := by
    rw [List.length_append]
    have hdm := Nat.div_add_mod acc.length rate
    have hre : acc.length + inBs.length =
        (acc.length % rate + inBs.length) + (acc.length / rate) * rate := by
      rw [Nat.mul_comm (acc.length / rate)]; omega
    rw [hre, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hsplit : acc = acc.take (acc.length / rate * rate) ++ acc.drop (acc.length / rate * rate) :=
    (List.take_append_drop _ _).symm
  have hle_mul : acc.length / rate * rate ≤ acc.length := Nat.div_mul_le_self acc.length rate
  have htk : (acc.take (acc.length / rate * rate)).length = acc.length / rate * rate :=
    List.length_take_of_le hle_mul
  have hdp : (acc.drop (acc.length / rate * rate)).length = acc.length % rate := by
    rw [List.length_drop]
    have := Nat.div_add_mod acc.length rate
    rw [Nat.mul_comm rate] at this; omega
  have h1 : keccakAbsorbBlocksAux rate (acc.length / rate) (List.replicate 25 0#64) (acc ++ inBs) =
      keccakAbsorbBlocksAux rate (acc.length / rate) (List.replicate 25 0#64) acc := by
    conv => lhs; arg 4; rw [hsplit, List.append_assoc]
    conv => rhs; arg 4; rw [hsplit]
    rw [keccakAbsorbBlocksAux_tail_noop rate _ _ _ _ htk,
        keccakAbsorbBlocksAux_tail_noop rate _ _ _ _ htk]
  have h2 : (acc ++ inBs).drop (acc.length / rate * rate) =
      acc.drop (acc.length / rate * rate) ++ inBs :=
    List.drop_append_of_le_length hle_mul
  simp only [keccakStreamAbsorbState, hdiv, h1, h2]
  rw [keccakXorBytes_append, Nat.zero_add, hdp]

/-- Completing a partial block (`acc.length % rate + blk.length = rate`) and permuting yields
`keccakStreamAbsorbState rate (acc ++ blk)` (which now has `0` trailing bytes). -/
public theorem keccakStreamAbsorbState_append_complete {rate : Nat} (hr : 0 < rate)
    (acc blk : List UInt8) (heq : acc.length % rate + blk.length = rate) :
    keccakF1600Bv (keccakXorBytes (keccakStreamAbsorbState rate acc) (acc.length % rate) blk) =
      keccakStreamAbsorbState rate (acc ++ blk) := by
  have hdm := Nat.div_add_mod acc.length rate
  rw [Nat.mul_comm rate] at hdm
  have hle_mul : acc.length / rate * rate ≤ acc.length := Nat.div_mul_le_self acc.length rate
  have hfull_len : (acc ++ blk).length = (acc.length / rate + 1) * rate := by
    rw [List.length_append, Nat.add_mul, Nat.one_mul]; omega
  have hdiv : (acc ++ blk).length / rate = acc.length / rate + 1 := by
    rw [hfull_len, Nat.mul_div_cancel _ hr]
  have hsplit : acc = acc.take (acc.length / rate * rate) ++ acc.drop (acc.length / rate * rate) :=
    (List.take_append_drop _ _).symm
  have htk : (acc.take (acc.length / rate * rate)).length = acc.length / rate * rate :=
    List.length_take_of_le hle_mul
  have hdp : (acc.drop (acc.length / rate * rate)).length = acc.length % rate := by
    rw [List.length_drop]; omega
  have hrem_len : (acc.drop (acc.length / rate * rate) ++ blk).length = rate := by
    rw [List.length_append, hdp, heq]
  have hdrop_nil : (acc ++ blk).drop ((acc.length / rate + 1) * rate) = [] :=
    List.drop_eq_nil_of_le (by omega)
  simp only [keccakStreamAbsorbState, hdiv, hdrop_nil, keccakXorBytes_nil]
  conv => rhs; arg 4; rw [hsplit, List.append_assoc]
  have hdiv1 : (acc.drop (acc.length / rate * rate) ++ blk).length / rate = 1 := by
    rw [hrem_len, Nat.div_self hr]
  rw [show acc.length / rate + 1 =
      acc.length / rate + (acc.drop (acc.length / rate * rate) ++ blk).length / rate by omega]
  rw [keccakAbsorbBlocksAux_append_exact rate hr (acc.length / rate) _ _ _ htk, hdiv1]
  have hstep1 : keccakAbsorbBlocksAux rate 1
      (keccakAbsorbBlocksAux rate (acc.length / rate) (List.replicate 25 0#64)
        (acc.take (acc.length / rate * rate)))
      (acc.drop (acc.length / rate * rate) ++ blk) =
      keccakF1600Bv (keccakXorBytes
        (keccakAbsorbBlocksAux rate (acc.length / rate) (List.replicate 25 0#64)
          (acc.take (acc.length / rate * rate))) 0
        (acc.drop (acc.length / rate * rate) ++ blk)) := by
    conv => lhs; unfold keccakAbsorbBlocksAux
    simp only [hrem_len, Nat.lt_irrefl, ↓reduceIte,
      List.take_of_length_le
        (by omega : (acc.drop (acc.length / rate * rate) ++ blk).length ≤ rate)]
    rfl
  rw [hstep1, keccakXorBytes_append, Nat.zero_add, hdp]
  conv => lhs; arg 1; arg 1; arg 1; arg 4; rw [hsplit]
  rw [keccakAbsorbBlocksAux_tail_noop rate (acc.length / rate) _ _ _ htk]

/-- Absorbing a full `rate`-byte block into a block-aligned state (`acc.length % rate = 0`). -/
public theorem keccakStreamAbsorbState_append_full {rate : Nat} (hr : 0 < rate)
    (acc blk : List UInt8) (hal : acc.length % rate = 0) (hbl : blk.length = rate) :
    keccakF1600Bv (keccakXorBytes (keccakStreamAbsorbState rate acc) 0 blk) =
      keccakStreamAbsorbState rate (acc ++ blk) := by
  have h := keccakStreamAbsorbState_append_complete hr acc blk (by omega)
  rwa [hal] at h

/-! ### Exact Byte-Level Bridge to `Ref.MlKem768.keccakSponge` -/

private theorem nat_testBit_of_lt_two_pow {n k : Nat} (h : n < 2 ^ k) : n.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

private theorem bv64_byte_shift_bit_false (b : UInt8) (j i : Nat) (h : i < 8 * j ∨ 8 * j + 8 ≤ i) :
    (BitVec.ofNat 64 b.toNat <<< (8 * j)).getLsbD i = false := by
  by_cases hi : i < 64
  · rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < 8 * j
    · simp [hlt]
    · simp only [hi, decide_true, Bool.true_and, show ¬ (i < 8 * j) from hlt, decide_false,
        Bool.not_false, BitVec.getLsbD_ofNat, show i - 8 * j < 64 by omega, decide_true,
        Bool.true_and]
      have hge : 8 ≤ i - 8 * j := by omega
      have hlt256 : b.toNat < 2 ^ (i - 8 * j) :=
        Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hge)
      exact nat_testBit_of_lt_two_pow hlt256
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

private theorem u64_shift_byte_toBitVec (b : UInt8) (k : Nat) (hk : k < 8) :
    (UInt64.ofNat b.toNat <<< UInt64.ofNat (8 * k)).toBitVec =
      BitVec.ofNat 64 b.toNat <<< (8 * k) := by
  rw [UInt64.toBitVec_shiftLeft]
  change BitVec.ofNat 64 b.toNat <<< (BitVec.ofNat 64 (8 * k) % 64#64) = _
  rw [BitVec.shiftLeft_eq']
  congr 1
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, show (64#64 : BitVec 64).toNat = 64 from rfl,
    Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * k < 64)]

private theorem bv64_xor_8bytes_eq_loadU64LE (w : BitVec 64) (bs : List UInt8) (off : Nat) :
    ((((((((w ^^^ (BitVec.ofNat 64 (bs.getD off 0).toNat <<< 0)) ^^^
      (BitVec.ofNat 64 (bs.getD (off + 1) 0).toNat <<< 8)) ^^^
      (BitVec.ofNat 64 (bs.getD (off + 2) 0).toNat <<< 16)) ^^^
      (BitVec.ofNat 64 (bs.getD (off + 3) 0).toNat <<< 24)) ^^^
      (BitVec.ofNat 64 (bs.getD (off + 4) 0).toNat <<< 32)) ^^^
      (BitVec.ofNat 64 (bs.getD (off + 5) 0).toNat <<< 40)) ^^^
      (BitVec.ofNat 64 (bs.getD (off + 6) 0).toNat <<< 48)) ^^^
      (BitVec.ofNat 64 (bs.getD (off + 7) 0).toNat <<< 56)) =
      w ^^^ (loadU64LE bs off).toBitVec := by
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold loadU64LE
  rw [hr8]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, UInt64.toBitVec_or,
    u64_shift_byte_toBitVec _ 0 (by decide), u64_shift_byte_toBitVec _ 1 (by decide),
    u64_shift_byte_toBitVec _ 2 (by decide), u64_shift_byte_toBitVec _ 3 (by decide),
    u64_shift_byte_toBitVec _ 4 (by decide), u64_shift_byte_toBitVec _ 5 (by decide),
    u64_shift_byte_toBitVec _ 6 (by decide), u64_shift_byte_toBitVec _ 7 (by decide),
    show (8 : Nat) * 0 = 0 from rfl, show (8 : Nat) * 1 = 8 from rfl,
    show (8 : Nat) * 2 = 16 from rfl, show (8 : Nat) * 3 = 24 from rfl,
    show (8 : Nat) * 4 = 32 from rfl, show (8 : Nat) * 5 = 40 from rfl,
    show (8 : Nat) * 6 = 48 from rfl, show (8 : Nat) * 7 = 56 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, show (0 : UInt64).toBitVec = 0#64 from rfl,
    BitVec.getLsbD_zero, Bool.false_or]
  have h0 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases h0 with h | h | h | h | h | h | h | h
  · simp only [bv64_byte_shift_bit_false _ 1 i (by omega),
      bv64_byte_shift_bit_false _ 2 i (by omega),
      bv64_byte_shift_bit_false _ 3 i (by omega), bv64_byte_shift_bit_false _ 4 i (by omega),
      bv64_byte_shift_bit_false _ 5 i (by omega), bv64_byte_shift_bit_false _ 6 i (by omega),
      bv64_byte_shift_bit_false _ 7 i (by omega), Bool.xor_false, Bool.or_false]
  · simp only [bv64_byte_shift_bit_false _ 0 i (by omega),
      bv64_byte_shift_bit_false _ 2 i (by omega),
      bv64_byte_shift_bit_false _ 3 i (by omega), bv64_byte_shift_bit_false _ 4 i (by omega),
      bv64_byte_shift_bit_false _ 5 i (by omega), bv64_byte_shift_bit_false _ 6 i (by omega),
      bv64_byte_shift_bit_false _ 7 i (by omega), Bool.xor_false, Bool.or_false, Bool.false_or]
  · simp only [bv64_byte_shift_bit_false _ 0 i (by omega),
      bv64_byte_shift_bit_false _ 1 i (by omega),
      bv64_byte_shift_bit_false _ 3 i (by omega), bv64_byte_shift_bit_false _ 4 i (by omega),
      bv64_byte_shift_bit_false _ 5 i (by omega), bv64_byte_shift_bit_false _ 6 i (by omega),
      bv64_byte_shift_bit_false _ 7 i (by omega), Bool.xor_false, Bool.or_false, Bool.false_or]
  · simp only [bv64_byte_shift_bit_false _ 0 i (by omega),
      bv64_byte_shift_bit_false _ 1 i (by omega),
      bv64_byte_shift_bit_false _ 2 i (by omega), bv64_byte_shift_bit_false _ 4 i (by omega),
      bv64_byte_shift_bit_false _ 5 i (by omega), bv64_byte_shift_bit_false _ 6 i (by omega),
      bv64_byte_shift_bit_false _ 7 i (by omega), Bool.xor_false, Bool.or_false, Bool.false_or]
  · simp only [bv64_byte_shift_bit_false _ 0 i (by omega),
      bv64_byte_shift_bit_false _ 1 i (by omega),
      bv64_byte_shift_bit_false _ 2 i (by omega), bv64_byte_shift_bit_false _ 3 i (by omega),
      bv64_byte_shift_bit_false _ 5 i (by omega), bv64_byte_shift_bit_false _ 6 i (by omega),
      bv64_byte_shift_bit_false _ 7 i (by omega), Bool.xor_false, Bool.or_false, Bool.false_or]
  · simp only [bv64_byte_shift_bit_false _ 0 i (by omega),
      bv64_byte_shift_bit_false _ 1 i (by omega),
      bv64_byte_shift_bit_false _ 2 i (by omega), bv64_byte_shift_bit_false _ 3 i (by omega),
      bv64_byte_shift_bit_false _ 4 i (by omega), bv64_byte_shift_bit_false _ 6 i (by omega),
      bv64_byte_shift_bit_false _ 7 i (by omega), Bool.xor_false, Bool.or_false, Bool.false_or]
  · simp only [bv64_byte_shift_bit_false _ 0 i (by omega),
      bv64_byte_shift_bit_false _ 1 i (by omega),
      bv64_byte_shift_bit_false _ 2 i (by omega), bv64_byte_shift_bit_false _ 3 i (by omega),
      bv64_byte_shift_bit_false _ 4 i (by omega), bv64_byte_shift_bit_false _ 5 i (by omega),
      bv64_byte_shift_bit_false _ 7 i (by omega), Bool.xor_false, Bool.or_false, Bool.false_or]
  · simp only [bv64_byte_shift_bit_false _ 0 i (by omega),
      bv64_byte_shift_bit_false _ 1 i (by omega),
      bv64_byte_shift_bit_false _ 2 i (by omega), bv64_byte_shift_bit_false _ 3 i (by omega),
      bv64_byte_shift_bit_false _ 4 i (by omega), bv64_byte_shift_bit_false _ 5 i (by omega),
      bv64_byte_shift_bit_false _ 6 i (by omega), Bool.xor_false, Bool.false_or]

private theorem keccakXorByteAt_zero_noop (st : List (BitVec 64)) (pos : Nat) :
    keccakXorByteAt st pos 0 = st := by
  have h0 : BitVec.ofNat 64 (0 : UInt8).toNat <<< ((pos % 8) * 8) = 0#64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [keccakXorByteAt, h0, BitVec.xor_zero]
  apply List.ext_getElem
  · simp
  · intro i h1 _
    rw [List.length_set] at h1
    by_cases h : i = pos / 8
    · subst h
      rw [List.getElem_set_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
    · rw [List.getElem_set_ne (Ne.symm h)]

private theorem map_u64_bv64_id (l : List (BitVec 64)) :
    u64ToBv64List (bv64ToU64List l) = l := by
  unfold u64ToBv64List bv64ToU64List
  rw [List.map_map]
  have h : (UInt64.toBitVec ∘ UInt64.ofBitVec) = id := funext fun _ => rfl
  rw [h, List.map_id]

private theorem map_bv64_u64_id (l : List UInt64) :
    bv64ToU64List (u64ToBv64List l) = l := by
  unfold bv64ToU64List u64ToBv64List
  rw [List.map_map]
  have h : (UInt64.ofBitVec ∘ UInt64.toBitVec) = id := funext fun _ => rfl
  rw [h, List.map_id]

public theorem keccakXorBytes_zero_block_eq_xorRateBlock (st : List (BitVec 64)) (blk : List UInt8)
    (rate : Nat) (hl : st.length = 25) (hbl : blk.length = rate)
    (hr8 : rate % 8 = 0) (hrle : rate ≤ 200) :
    keccakXorBytes st 0 blk = u64ToBv64List (xorRateBlock (bv64ToU64List st) blk rate) := by
  have hlane : ∀ (m : Nat), 8 * m ≤ rate →
      keccakXorBytes st 0 (blk.take (8 * m)) =
        (List.range 25).map fun i =>
          if i < m then st.getD i 0#64 ^^^ (loadU64LE blk (8 * i)).toBitVec
          else st.getD i 0#64 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.mul_zero, List.take_zero, keccakXorBytes_nil, Nat.not_lt_zero, ↓reduceIte]
      apply List.ext_getElem
      · simp [hl]
      · intro i h1 _
        simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, Option.getD_some]
    | succ m ih =>
      intro hm
      have htake : blk.take (8 * (m + 1)) = blk.take (8 * m) ++ (blk.drop (8 * m)).take 8 := by
        rw [Nat.mul_succ, ← List.take_append_drop (8 * m) (blk.take (8 * m + 8)),
          List.take_take, Nat.min_eq_left (by omega), List.drop_take,
          show 8 * m + 8 - 8 * m = 8 by omega]
      rw [htake, keccakXorBytes_append, Nat.zero_add,
        List.length_take_of_le (by omega : 8 * m ≤ blk.length), ih (by omega)]
      have hsublen : ((blk.drop (8 * m)).take 8).length = 8 :=
        List.length_take_of_le (by rw [List.length_drop]; omega)
      have hget : ∀ j < 8, ((blk.drop (8 * m)).take 8).getD j 0 = blk.getD (8 * m + j) 0 := by
        intro j hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
      unfold keccakXorBytes
      rw [hsublen, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
      simp only [List.foldl_cons, List.foldl_nil, hget 0 (by decide), hget 1 (by decide),
        hget 2 (by decide), hget 3 (by decide), hget 4 (by decide), hget 5 (by decide),
        hget 6 (by decide), hget 7 (by decide), Nat.add_zero]
      apply List.ext_getElem
      · simp [keccakXorByteAt]
      · intro i h1 _
        have hi25 : i < 25 := by simp [keccakXorByteAt] at h1; exact h1
        have hset_hit : ∀ (s : List (BitVec 64)) (j : Nat), s.length = 25 → j < 8 →
            (keccakXorByteAt s (8 * m + j) (blk.getD (8 * m + j) 0)).getD m 0#64 =
              s.getD m 0#64 ^^^ (BitVec.ofNat 64 (blk.getD (8 * m + j) 0).toNat <<< (8 * j)) := by
          intro s j hsl hj
          have hdiv : (8 * m + j) / 8 = m := by omega
          have hmod : (8 * m + j) % 8 = j := by omega
          simp only [keccakXorByteAt, hdiv, hmod, Nat.mul_comm j 8, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by omega : m < s.length), Option.getD_some]
        have hset_miss : ∀ (s : List (BitVec 64)) (j : Nat), i ≠ m → j < 8 →
            (keccakXorByteAt s (8 * m + j) (blk.getD (8 * m + j) 0)).getD i 0#64 =
              s.getD i 0#64 := by
          intro s j hne hj
          have hdiv : (8 * m + j) / 8 = m := by omega
          simp only [keccakXorByteAt, hdiv, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hne)]
        have hlhs : ∀ (s : List (BitVec 64)) (hsl : s.length = 25),
            s[i]'(by omega) = s.getD i 0#64 := fun s hsl => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [hlhs _ (by simp [keccakXorByteAt_length])]
        simp only [List.getElem_map, List.getElem_range]
        by_cases him : i = m
        · subst him
          have h0 := hset_hit ((List.range 25).map fun k =>
              if k < i then st.getD k 0#64 ^^^ (loadU64LE blk (8 * k)).toBitVec
              else st.getD k 0#64) 0 (by simp) (by decide)
          simp only [Nat.add_zero, Nat.mul_zero] at h0
          rw [hset_hit _ 7 (by simp [keccakXorByteAt_length]) (by decide),
              hset_hit _ 6 (by simp [keccakXorByteAt_length]) (by decide),
              hset_hit _ 5 (by simp [keccakXorByteAt_length]) (by decide),
              hset_hit _ 4 (by simp [keccakXorByteAt_length]) (by decide),
              hset_hit _ 3 (by simp [keccakXorByteAt_length]) (by decide),
              hset_hit _ 2 (by simp [keccakXorByteAt_length]) (by decide),
              hset_hit _ 1 (by simp [keccakXorByteAt_length]) (by decide), h0]
          have hbase : ((List.range 25).map fun k =>
              if k < i then st.getD k 0#64 ^^^ (loadU64LE blk (8 * k)).toBitVec
              else st.getD k 0#64).getD i 0#64 = st.getD i 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi25]
            simp
          simp only [Nat.lt_succ_self, ↓reduceIte, hbase, show (8 : Nat) * 1 = 8 from rfl,
            show (8 : Nat) * 2 = 16 from rfl, show (8 : Nat) * 3 = 24 from rfl,
            show (8 : Nat) * 4 = 32 from rfl, show (8 : Nat) * 5 = 40 from rfl,
            show (8 : Nat) * 6 = 48 from rfl, show (8 : Nat) * 7 = 56 from rfl]
          exact bv64_xor_8bytes_eq_loadU64LE (st.getD i 0#64) blk (8 * i)
        · have h0 := hset_miss ((List.range 25).map fun k =>
              if k < m then st.getD k 0#64 ^^^ (loadU64LE blk (8 * k)).toBitVec
              else st.getD k 0#64) 0 him (by decide)
          simp only [Nat.add_zero] at h0
          rw [hset_miss _ 7 him (by decide), hset_miss _ 6 him (by decide),
              hset_miss _ 5 him (by decide), hset_miss _ 4 him (by decide),
              hset_miss _ 3 him (by decide), hset_miss _ 2 him (by decide),
              hset_miss _ 1 him (by decide), h0]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi25]
          simp only [Option.map_some, Option.getD_some]
          by_cases hlt : i < m
          · simp [hlt, show i < m + 1 by omega]
          · simp [hlt, show ¬ (i < m + 1) by omega]
  have h8 : 8 * (rate / 8) = rate := by omega
  have htk : blk.take (8 * (rate / 8)) = blk := by rw [h8, ← hbl, List.take_length]
  have hres := hlane (rate / 8) (by omega)
  rw [htk] at hres
  rw [hres]
  unfold u64ToBv64List xorRateBlock bv64ToU64List
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  dsimp only [Function.comp]
  have hget : (st.map UInt64.ofBitVec).getD i 0 = UInt64.ofBitVec (st.getD i 0#64) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : i < st.length)]; rfl
  split
  · rw [hget]; simp [UInt64.toBitVec_xor]
  · rw [hget]

public theorem keccakReadBytes_zero_rate_eq_storeU64LE (st : List (BitVec 64)) (rate : Nat)
    (_hl : st.length = 25) (hr8 : rate % 8 = 0) (hrle : rate ≤ 200) :
    keccakReadBytes st 0 rate =
      ((List.range (rate / 8)).map fun i =>
        storeU64LE (UInt64.ofBitVec (st.getD i 0#64))).flatten := by
  have hlane : ∀ (m : Nat), 8 * m ≤ 200 →
      keccakReadBytes st 0 (8 * m) =
        ((List.range m).map fun i => storeU64LE (UInt64.ofBitVec (st.getD i 0#64))).flatten := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [Nat.mul_succ, keccakReadBytes_append, Nat.zero_add, ih (by omega),
        List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
      congr 1
      unfold keccakReadBytes storeU64LE
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range]
        have hdiv : (8 * m + j) / 8 = m := by omega
        have hmod : (8 * m + j) % 8 = j := by omega
        rw [hdiv, hmod, Nat.mul_comm j 8]
        apply congrArg UInt8.ofNat
        have hsh : (UInt64.ofNat (8 * j)).toNat % 64 = 8 * j := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * j < 64)]
        simp only [UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec, hsh,
          BitVec.toNat_and, BitVec.toNat_ushiftRight, show (0xff#64 : BitVec 64).toNat =
            255 from rfl,
          show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftRight_eq_div_pow]
  have h8 : 8 * (rate / 8) = rate := by omega
  simpa [h8] using hlane (rate / 8) (by omega)

private theorem keccakXorByteAt_domain_pad (st : List (BitVec 64)) (rate off : Nat)
    (dom : UInt8) (hl : st.length = 25) (hr : 0 < rate) (hrle : rate ≤ 200) (hoff : off < rate)
    (hdom_hi : dom.toNat < 128) :
    keccakXorByteAt (keccakXorByteAt st off dom) (rate - 1) 0x80 =
      keccakXorBytes st off
        (if rate - off == 1 then [dom ||| 0x80]
         else [dom] ++ List.replicate (rate - off - 2) 0 ++ [0x80]) := by
  by_cases h1 : rate - off = 1
  · have hoff_eq : off = rate - 1 := by omega
    subst hoff_eq
    simp only [h1, beq_self_eq_true, ↓reduceIte, keccakXorBytes, List.length_singleton,
      show List.range 1 = [0] from rfl, List.foldl_cons, List.foldl_nil, Nat.add_zero,
      List.getD_cons_zero]
    simp only [keccakXorByteAt]
    rw [List.set_set, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by omega : (rate - 1) / 8 < st.length), Option.getD_some,
      BitVec.xor_assoc]
    congr 2
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hb, decide_true, Bool.true_and]
    by_cases hlt : b < (rate - 1) % 8 * 8
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_ofNat,
        show b - (rate - 1) % 8 * 8 < 64 by omega, decide_true, UInt8.toNat_or]
      have h128 : (0x80 : UInt8).toNat = 128 := rfl
      rw [h128, Nat.testBit_or]
      by_cases hk : b - (rate - 1) % 8 * 8 = 7
      · rw [hk]
        have hd7 : dom.toNat.testBit 7 = false := nat_testBit_of_lt_two_pow (by simpa using hdom_hi)
        simp [hd7]
      · have h80 : (128 : Nat).testBit (b - (rate - 1) % 8 * 8) = false := by
          have : (128 : Nat) = 2 ^ 7 := rfl
          rw [this, Nat.testBit_two_pow]; simp [Ne.symm hk]
        simp [h80]
  · have hne : (rate - off == 1) = false := by simp [beq_eq_false_iff_ne, h1]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [keccakXorBytes_append, keccakXorBytes_append]
    have hfirst : keccakXorBytes st off [dom] = keccakXorByteAt st off dom := rfl
    have hzeros : ∀ (s : List (BitVec 64)) (o n : Nat),
        keccakXorBytes s o (List.replicate n 0) = s := by
      intro s o n
      induction n generalizing s o with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, show (0 : UInt8) :: List.replicate n 0 = [0] ++ List.replicate n 0
          from rfl, keccakXorBytes_append]
        have hstep : keccakXorBytes s o [0] = keccakXorByteAt s o 0 := rfl
        rw [hstep, keccakXorByteAt_zero_noop s o]
        exact ih s (o + 1)
    rw [hfirst, List.length_singleton, hzeros,
      List.length_append, List.length_singleton, List.length_replicate,
      show off + (1 + (rate - off - 2)) = rate - 1 by omega]
    rfl

private theorem keccakAbsorbAux_eq_blocks (rate : Nat) (hr : 0 < rate) (hr8 : rate % 8 = 0)
    (hrle : rate ≤ 200) :
    ∀ (n : Nat) (st : List (BitVec 64)) (bs : List UInt8),
      st.length = 25 → bs.length = n * rate →
      u64ToBv64List (keccakAbsorbAux rate n (bv64ToU64List st) bs) =
        keccakAbsorbBlocksAux rate n st bs
  | 0, st, _, _, _ => map_u64_bv64_id st
  | n + 1, st, bs, hl, hbl => by
    have hrle' : rate ≤ (n + 1) * rate := by rw [Nat.succ_mul]; omega
    have hne : bs.isEmpty = false := by
      cases bs with
      | nil => simp at hbl; omega
      | cons _ _ => rfl
    have hge : ¬ (bs.length < rate) := by rw [hbl]; omega
    unfold keccakAbsorbAux keccakAbsorbBlocksAux
    simp only [hne, hge, Bool.false_eq_true, ↓reduceIte]
    have htk : (bs.take rate).length = rate := List.length_take_of_le (by rw [hbl]; omega)
    have hxor := keccakXorBytes_zero_block_eq_xorRateBlock st (bs.take rate) rate hl htk hr8 hrle
    have hst' : bv64ToU64List (keccakF1600Bv (keccakXorBytes st 0 (bs.take rate))) =
        keccakF1600 (xorRateBlock (bv64ToU64List st) (bs.take rate) rate) := by
      rw [hxor]
      unfold keccakF1600Bv
      rw [map_bv64_u64_id, map_bv64_u64_id]
    rw [← hst']
    exact keccakAbsorbAux_eq_blocks rate hr hr8 hrle n _ (bs.drop rate)
      (keccakF1600Bv_length _ (by rw [keccakXorBytes_length, hl]))
      (by rw [List.length_drop, hbl, Nat.succ_mul]; omega)

public theorem keccakFinalizeState_eq_sponge_state {cfg : Nat} (hv : keccakConfigValid cfg = true)
    (acc : List UInt8) :
    let rate := keccakRateBytes cfg
    let dom := keccakDomainSep cfg
    let padded := keccakPad rate dom acc
    keccakFinalizeState cfg acc =
      u64ToBv64List (keccakAbsorbAux rate (padded.length / rate) keccakZeroState padded) := by
  obtain ⟨_, hr, hrle, hr8, _⟩ := keccakConfigValid_props hv
  dsimp only
  let padTail := if keccakRateBytes cfg - acc.length % keccakRateBytes cfg == 1
    then [keccakDomainSep cfg ||| 0x80]
    else [keccakDomainSep cfg] ++
      List.replicate (keccakRateBytes cfg - acc.length % keccakRateBytes cfg - 2) 0 ++ [0x80]
  have hpad_eq : keccakPad (keccakRateBytes cfg) (keccakDomainSep cfg) acc = acc ++ padTail := by
    simp only [keccakPad, padTail]
    split <;> simp [List.append_assoc]
  have hpt_len : padTail.length = keccakRateBytes cfg - acc.length % keccakRateBytes cfg := by
    dsimp only [padTail]
    by_cases h1 : keccakRateBytes cfg - acc.length % keccakRateBytes cfg = 1
    · simp [h1]
    · have hne : (keccakRateBytes cfg - acc.length % keccakRateBytes cfg == 1) = false := by
        simp [beq_eq_false_iff_ne, h1]
      have hlt : acc.length % keccakRateBytes cfg < keccakRateBytes cfg := Nat.mod_lt _ hr
      simp [hne]; omega
  have hpad_len : (acc ++ padTail).length =
    (acc.length / keccakRateBytes cfg + 1) * keccakRateBytes cfg := by
    rw [List.length_append, hpt_len]
    have hdm := Nat.div_add_mod acc.length (keccakRateBytes cfg)
    have hlt := Nat.mod_lt acc.length hr
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (acc.length / keccakRateBytes cfg)]; omega
  have hpad_div : (acc ++ padTail).length / keccakRateBytes cfg =
      acc.length / keccakRateBytes cfg + 1 := by
    rw [hpad_len, Nat.mul_div_cancel _ hr]
  have hzero : keccakZeroState = bv64ToU64List (List.replicate 25 0#64) := rfl
  rw [hpad_eq, hpad_div, hzero,
    keccakAbsorbAux_eq_blocks (keccakRateBytes cfg) hr hr8 (by omega) _ _ _ (by simp) hpad_len]
  have hdom_hi : (keccakDomainSep cfg).toNat < 128 := by
    unfold keccakDomainSep; split <;> decide
  simp only [keccakFinalizeState]
  rw [keccakXorByteAt_domain_pad _ (keccakRateBytes cfg) (acc.length % keccakRateBytes cfg)
    (keccakDomainSep cfg) (keccakStreamAbsorbState_length _ acc) hr (by omega) (Nat.mod_lt _ hr)
    hdom_hi]
  have hcomp := keccakStreamAbsorbState_append_complete hr acc padTail
    (by rw [hpt_len]; have := Nat.mod_lt acc.length hr; omega)
  change keccakF1600Bv (keccakXorBytes (keccakStreamAbsorbState (keccakRateBytes cfg) acc)
      (acc.length % keccakRateBytes cfg) padTail) = _
  rw [hcomp]
  have hdrop : (acc ++ padTail).drop ((acc.length / keccakRateBytes cfg +
    1) * keccakRateBytes cfg) =
      [] := List.drop_eq_nil_of_le (by omega)
  simp only [keccakStreamAbsorbState, hpad_div, hdrop, keccakXorBytes_nil]

private theorem keccakSqueezeBlocksBv_eq_aux (rate : Nat) (hr8 : rate % 8 = 0) (hrle : rate ≤ 200) :
    ∀ (n : Nat) (st : List (BitVec 64)), st.length = 25 →
      keccakSqueezeBlocksBv rate n st = keccakSqueezeAux rate n (bv64ToU64List st)
  | 0, _, _ => rfl
  | n + 1, st, hl => by
    unfold keccakSqueezeBlocksBv keccakSqueezeAux
    rw [keccakReadBytes_zero_rate_eq_storeU64LE st rate hl hr8 hrle]
    have hst' : keccakF1600 (bv64ToU64List st) = bv64ToU64List (keccakF1600Bv st) := by
      unfold keccakF1600Bv; rw [map_bv64_u64_id]
    rw [hst', keccakSqueezeBlocksBv_eq_aux rate hr8 hrle n _ (keccakF1600Bv_length st hl)]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hget : (bv64ToU64List st).getD i 0 = UInt64.ofBitVec (st.getD i 0#64) := by
      unfold bv64ToU64List
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < st.length)]; rfl
    rw [hget]

/-- Exact equivalence between streaming `keccakSqueezeStream` and `Ref.MlKem768.keccakSponge`. -/
public theorem keccakSqueezeStream_eq_keccakSponge {cfg : Nat} (hv : keccakConfigValid cfg = true)
    (acc : List UInt8) (outLen : Nat) :
    keccakSqueezeStream cfg acc outLen =
      keccakSponge (keccakRateBytes cfg) (keccakDomainSep cfg) outLen acc := by
  obtain ⟨_, _, hrle, hr8, _⟩ := keccakConfigValid_props hv
  simp only [keccakSqueezeStream, keccakSponge]
  rw [keccakSqueezeBlocksBv_eq_aux _ hr8 (by omega) _ _ (keccakFinalizeState_length cfg acc),
    keccakFinalizeState_eq_sponge_state hv acc, map_bv64_u64_id]

private theorem keccakSqueezeBlocksBv_length (rate : Nat) :
    ∀ (n : Nat) (st : List (BitVec 64)), (keccakSqueezeBlocksBv rate n st).length = n * rate
  | 0, _ => by simp [keccakSqueezeBlocksBv]
  | n + 1, st => by
    simp [keccakSqueezeBlocksBv, keccakReadBytes_length, keccakSqueezeBlocksBv_length rate n,
      Nat.succ_mul, Nat.add_comm]

private theorem keccakSqueezeBlocksBv_drop_blocks (rate : Nat) :
    ∀ (k m : Nat) (st : List (BitVec 64)),
      (keccakSqueezeBlocksBv rate (k + m) st).drop (k * rate) =
        keccakSqueezeBlocksBv rate m (keccakIterF1600 k st)
  | 0, m, st => by simp [keccakIterF1600]
  | k + 1, m, st => by
    rw [Nat.succ_add, keccakSqueezeBlocksBv, Nat.succ_mul, Nat.add_comm (k * rate) rate,
      ← List.drop_drop, List.drop_append_of_le_length (by rw [keccakReadBytes_length]; omega)]
    have hnil : (keccakReadBytes st 0 rate).drop rate = [] :=
      List.drop_eq_nil_of_le (by rw [keccakReadBytes_length]; omega)
    rw [hnil, List.nil_append]
    exact keccakSqueezeBlocksBv_drop_blocks rate k m (keccakF1600Bv st)

private theorem keccakSqueezeBlocksBv_take_mono (rate : Nat) :
    ∀ (n1 n2 len : Nat) (st : List (BitVec 64)),
      n1 ≤ n2 → len ≤ n1 * rate →
      (keccakSqueezeBlocksBv rate n1 st).take len = (keccakSqueezeBlocksBv rate n2 st).take len :=
        by
  intro n1 n2 len st hle hlen
  have hex : ∃ d, n2 = n1 + d := ⟨n2 - n1, by omega⟩
  rcases hex with ⟨d, rfl⟩
  have happ : ∀ (a b : Nat) (s : List (BitVec 64)),
      keccakSqueezeBlocksBv rate (a + b) s =
        keccakSqueezeBlocksBv rate a s ++ keccakSqueezeBlocksBv rate b (keccakIterF1600 a s) := by
    intro a
    induction a with
    | zero => intro b s; simp [keccakSqueezeBlocksBv, keccakIterF1600]
    | succ a ih =>
      intro b s
      rw [Nat.succ_add, keccakSqueezeBlocksBv, keccakSqueezeBlocksBv, keccakIterF1600,
        ih b (keccakF1600Bv s), List.append_assoc]
  rw [happ n1 d st, List.take_append_of_le_length
    (by rw [keccakSqueezeBlocksBv_length]; exact hlen)]

/-- Single-chunk step theorem for `bssl_keccak_squeeze`'s loop. -/
public theorem keccakSqueeze_chunk {cfg : Nat} (hv : keccakConfigValid cfg = true)
    (acc : List UInt8) (squeezed todo : Nat) (hpos : 0 < todo)
    (hfit : (if keccakSqueezeOff (keccakRateBytes cfg) squeezed == keccakRateBytes cfg then 0
             else keccakSqueezeOff (keccakRateBytes cfg) squeezed) + todo ≤ keccakRateBytes cfg) :
    let rate := keccakRateBytes cfg
    let stCur := keccakIterF1600 (keccakSqueezePerms rate squeezed) (keccakFinalizeState cfg acc)
    let stNext := if keccakSqueezeOff rate squeezed == rate then keccakF1600Bv stCur else stCur
    let off0 := if keccakSqueezeOff rate squeezed == rate then 0 else keccakSqueezeOff rate squeezed
    keccakSqueezeStream cfg acc (squeezed + todo) =
      keccakSqueezeStream cfg acc squeezed ++ keccakReadBytes stNext off0 todo := by
  obtain ⟨_, hr, _, _, _⟩ := keccakConfigValid_props hv
  dsimp only
  have hceil_mul : ∀ a : Nat, a ≤ (a + keccakRateBytes cfg - 1) / keccakRateBytes cfg *
      keccakRateBytes cfg := by
    intro a
    have hdm := Nat.div_add_mod (a + keccakRateBytes cfg - 1) (keccakRateBytes cfg)
    have hmlt := Nat.mod_lt (a + keccakRateBytes cfg - 1) hr
    rw [Nat.mul_comm] at hdm; omega
  have hstream_prefix : ∀ (a b : Nat),
      keccakSqueezeStream cfg acc a = (keccakSqueezeStream cfg acc (a + b)).take a := by
    intro a b
    simp only [keccakSqueezeStream]
    have hnb1 : (a + keccakRateBytes cfg - 1) / keccakRateBytes cfg ≤
        (a + b + keccakRateBytes cfg - 1) / keccakRateBytes cfg :=
      Nat.div_le_div_right (by omega)
    rw [List.take_take, Nat.min_eq_left (by omega),
      keccakSqueezeBlocksBv_take_mono (keccakRateBytes cfg) _ _ a (keccakFinalizeState cfg acc)
        hnb1 (hceil_mul a)]
  rw [hstream_prefix squeezed todo]
  conv => lhs; rw [← List.take_append_drop squeezed (keccakSqueezeStream cfg acc (squeezed + todo))]
  congr 1
  simp only [keccakSqueezeStream]
  have hnb_mul := hceil_mul (squeezed + todo)
  let k := if keccakSqueezeOff (keccakRateBytes cfg) squeezed == keccakRateBytes cfg
    then keccakSqueezePerms (keccakRateBytes cfg) squeezed + 1
    else keccakSqueezePerms (keccakRateBytes cfg) squeezed
  let off0 := if keccakSqueezeOff (keccakRateBytes cfg) squeezed == keccakRateBytes cfg then 0
    else keccakSqueezeOff (keccakRateBytes cfg) squeezed
  have hsqz_eq : squeezed = k * keccakRateBytes cfg + off0 := by
    dsimp only [k, off0, keccakSqueezeOff, keccakSqueezePerms]
    by_cases h0 : squeezed = 0
    · subst h0
      simp [show (0 == keccakRateBytes cfg) = false by simp [beq_eq_false_iff_ne]; omega]
    · have h0b : (squeezed == 0) = false := by simp [beq_eq_false_iff_ne, h0]
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hdm := Nat.div_add_mod (squeezed - 1) (keccakRateBytes cfg)
      rw [Nat.mul_comm (keccakRateBytes cfg)] at hdm
      by_cases hfull : (squeezed - 1) % keccakRateBytes cfg + 1 = keccakRateBytes cfg
      · simp only [hfull, beq_self_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_mul, Nat.one_mul]
        omega
      · have hfb : ((squeezed - 1) % keccakRateBytes cfg + 1 == keccakRateBytes cfg) = false := by
          simp [beq_eq_false_iff_ne, hfull]
        simp only [hfb, Bool.false_eq_true, ↓reduceIte]; omega
  have hnb_ge : k + 1 ≤ (squeezed + todo + keccakRateBytes cfg - 1) / keccakRateBytes cfg := by
    have h1 : k * keccakRateBytes cfg < squeezed + todo := by omega
    have h2 : k * keccakRateBytes cfg <
        (squeezed + todo + keccakRateBytes cfg - 1) / keccakRateBytes cfg * keccakRateBytes cfg :=
      Nat.lt_of_lt_of_le h1 hnb_mul
    have h3 : k < (squeezed + todo + keccakRateBytes cfg - 1) / keccakRateBytes cfg :=
      Nat.lt_of_mul_lt_mul_right h2
    omega
  have hfit_k : squeezed + todo ≤ (k + 1) * keccakRateBytes cfg := by
    rw [hsqz_eq, Nat.add_mul, Nat.one_mul]
    have : off0 + todo ≤ keccakRateBytes cfg := hfit
    omega
  rw [← keccakSqueezeBlocksBv_take_mono (keccakRateBytes cfg) (k + 1) _ (squeezed + todo)
      (keccakFinalizeState cfg acc) hnb_ge hfit_k,
    List.drop_take, show squeezed + todo - squeezed = todo by omega]
  conv => lhs; rw [hsqz_eq]
  rw [← List.drop_drop, keccakSqueezeBlocksBv_drop_blocks (keccakRateBytes cfg) k 1]
  have hst_eq : keccakIterF1600 k (keccakFinalizeState cfg acc) =
      if keccakSqueezeOff (keccakRateBytes cfg) squeezed == keccakRateBytes cfg then
        keccakF1600Bv (keccakIterF1600 (keccakSqueezePerms (keccakRateBytes cfg) squeezed)
          (keccakFinalizeState cfg acc))
      else keccakIterF1600 (keccakSqueezePerms (keccakRateBytes cfg) squeezed)
        (keccakFinalizeState cfg acc) := by
    dsimp only [k]; split
    · exact keccakIterF1600_succ_right _ _
    · rfl
  rw [hst_eq]
  change List.take todo (List.drop off0 (keccakReadBytes _ 0 (keccakRateBytes cfg) ++ [])) = _
  rw [List.append_nil]
  have hdt : ∀ (st : List (BitVec 64)) (o t r : Nat), o + t ≤ r →
      List.take t (List.drop o (keccakReadBytes st 0 r)) = keccakReadBytes st o t := by
    intro st o t r hot
    have hsp : keccakReadBytes st 0 r =
        keccakReadBytes st 0 o ++
          (keccakReadBytes st o t ++ keccakReadBytes st (o + t) (r - (o + t))) := by
      have h1 : keccakReadBytes st 0 r = keccakReadBytes st 0 (o + (t + (r - (o + t)))) := by
        congr 1; omega
      rw [h1, keccakReadBytes_append, Nat.zero_add, keccakReadBytes_append]
    rw [hsp, List.drop_append_of_le_length (by rw [keccakReadBytes_length]; omega)]
    have hdn : (keccakReadBytes st 0 o).drop o = [] :=
      List.drop_eq_nil_of_le (by rw [keccakReadBytes_length]; omega)
    rw [hdn, List.nil_append,
      List.take_append_of_le_length (by rw [keccakReadBytes_length]; omega),
      List.take_of_length_le (by rw [keccakReadBytes_length]; omega)]
  exact hdt _ off0 todo (keccakRateBytes cfg) hfit

/-! ## 5. Separation-Logic Disjointness, Sub-Slice Readability & Stack Reclaim Helpers -/

public theorem sep_inter_empty_split {P Q : Mem 64 → Prop} {m d : Mem 64}
    (hm : (P ⋆ Q) m) (hd : m.inter d = ∅) :
    ((fun m1 => P m1 ∧ m1.inter d = ∅) ⋆ (fun m2 => Q m2 ∧ m2.inter d = ∅)) m := by
  rw [sep_iff] at hm ⊢
  obtain ⟨m1, m2, rfl, hdj, hP, hQ⟩ := hm
  have h1 : m1.inter d = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    have h := ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at h
    exact h ⟨Or.inl hk.1, hk.2⟩
  have h2 : m2.inter d = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    have h := ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at h
    exact h ⟨Or.inr hk.1, hk.2⟩
  exact ⟨m1, m2, rfl, hdj, ⟨hP, h1⟩, ⟨hQ, h2⟩⟩

public theorem sep_inter_empty_join {P Q : Mem 64 → Prop} {m d : Mem 64}
    (hm : ((fun m1 => P m1 ∧ m1.inter d = ∅) ⋆ (fun m2 => Q m2 ∧ m2.inter d = ∅)) m) :
    (P ⋆ Q) m ∧ m.inter d = ∅ := by
  rw [sep_iff] at hm
  obtain ⟨m1, m2, rfl, hdj, ⟨hP, h1⟩, ⟨hQ, h2⟩⟩ := hm
  refine ⟨sep_iff.mpr ⟨m1, m2, rfl, hdj, hP, hQ⟩, ?_⟩
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff] at hk
  rcases hk.1 with hm1 | hm2
  · have h := ExtHashMap.eq_empty_iff_forall_not_mem.mp h1 k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h
    exact h ⟨hm1, hk.2⟩
  · have h := ExtHashMap.eq_empty_iff_forall_not_mem.mp h2 k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h
    exact h ⟨hm2, hk.2⟩

public theorem At_inter_empty_of_len {p : BitVec 64} {bs0 bs1 : List UInt8} {d : Mem 64}
    (hd : (bs0.At p).inter d = ∅) (hl : bs1.length = bs0.length) :
    (bs1.At p).inter d = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff] at hk
  obtain ⟨⟨i, hi, rfl⟩, hkd⟩ := hk
  have h := ExtHashMap.eq_empty_iff_forall_not_mem.mp hd (p + BitVec.ofNat 64 i)
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff] at h
  exact h ⟨⟨i, by omega, rfl⟩, hkd⟩

public theorem region_to_At_preserve_inter {p : BitVec 64} {n : Nat} {bs : List UInt8}
    {R : Mem 64 → Prop} {m m' d : Mem 64}
    (hm : (region p n ⋆ R) m) (hd : m.inter d = ∅) (hl : bs.length = n)
    (hm' : (Eq (bs.At p) ⋆ (fun mr => R mr ∧ mr.inter d = ∅)) m') :
    (Eq (bs.At p) ⋆ R) m' ∧ m'.inter d = ∅ := by
  have hs := sep_inter_empty_split hm hd
  rw [sep_iff] at hs
  obtain ⟨_, _, _, _, ⟨⟨bs0, h0L, rfl⟩, hd0⟩, _⟩ := hs
  have hd1 : (bs.At p).inter d = ∅ := At_inter_empty_of_len hd0 (by omega)
  exact sep_inter_empty_join (sep_mono (fun _ h => ⟨h, h ▸ hd1⟩) hm')

public theorem keccak_readable_slice (ro : RoState) {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {off n : Nat} (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hread : (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
      (∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)) :
    (∀ mr, R mr → ∃ R', (Eq (((bs.drop off).take n).At (p + BitVec.ofNat 64 off)) ⋆ R') mr) ∨
      (∃ R_ro, (Eq (((bs.drop off).take n).At (p + BitVec.ofNat 64 off)) ⋆ R_ro) ro.mem) := by
  rcases hread with hram | ⟨R_ro, hro⟩
  · left; intro mr hmr
    obtain ⟨R', h'⟩ := hram mr hmr
    exact ⟨_, sep_slice_focus p bs bs.length off n R' mr rfl hfit hmax h'⟩
  · right
    exact ⟨_, sep_slice_focus p bs bs.length off n R_ro ro.mem rfl hfit hmax hro⟩

public theorem keccak_ctx_raw_to_region240 (p : BitVec 64) (st : List (BitVec 64))
    (cfg ph : BitVec 32) (req rt ab sq : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hstL : st.length = 25)
    (hm : (BsslKeccakCtxRawMem p st cfg ph req rt ab sq ⋆ R) m) :
    (region p bsslKeccakCtxBytes ⋆ R) m := by
  dsimp only [BsslKeccakCtxRawMem] at hm
  have h1 : (region p 200 ⋆ (cell (t := i32) (p + 200#64) cfg ⋆ cell (t := i32) (p + 204#64) ph ⋆
      cell64 (p + 208#64) req ⋆ cell64 (p + 216#64) rt ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (fun _ (h : array64 p st _) => by
      have hr := array64_to_region (by rw [hstL]; decide) h
      rwa [hstL] at hr) (by fperm hm)
  have hc64 : ∀ a v m0, cell64 a v m0 → region a 8 m0 := fun _ _ _ h =>
    cell_to_region (b := 8) h
  have h2a : (region (p + 200#64) 4 ⋆ (region p 200 ⋆ cell (t := i32) (p + 204#64) ph ⋆
      cell64 (p + 208#64) req ⋆ cell64 (p + 216#64) rt ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (fun _ (h : cell (t := .bits 32) (p + 200#64) cfg _) => cell_to_region (b := 4) h)
      (by fperm h1)
  have h2b : (region (p + 204#64) 4 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      cell64 (p + 208#64) req ⋆ cell64 (p + 216#64) rt ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (fun _ (h : cell (t := .bits 32) (p + 204#64) ph _) => cell_to_region (b := 4) h)
      (by fperm h2a)
  have h2c : (region (p + 208#64) 8 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      region (p + 204#64) 4 ⋆ cell64 (p + 216#64) rt ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (hc64 (p + 208#64) req) (by fperm h2b)
  have h2d : (region (p + 216#64) 8 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      region (p + 204#64) 4 ⋆ region (p + 208#64) 8 ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (hc64 (p + 216#64) rt) (by fperm h2c)
  have h2e : (region (p + 224#64) 8 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      region (p + 204#64) 4 ⋆ region (p + 208#64) 8 ⋆ region (p + 216#64) 8 ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (hc64 (p + 224#64) ab) (by fperm h2d)
  have h2f : (region (p + 232#64) 8 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      region (p + 204#64) 4 ⋆ region (p + 208#64) 8 ⋆ region (p + 216#64) 8 ⋆
      region (p + 224#64) 8 ⋆ R)) m :=
    sep_mono (hc64 (p + 232#64) sq) (by fperm h2e)
  have hsp : region p bsslKeccakCtxBytes =
      (region p 200 ⋆ region (p + 200#64) 4 ⋆ region (p + 204#64) 4 ⋆
        region (p + 208#64) 8 ⋆ region (p + 216#64) 8 ⋆
        region (p + 224#64) 8 ⋆ region (p + 232#64) 8) := by
    dsimp only [bsslKeccakCtxBytes]
    rw [show (240 : Nat) = 200 + (4 + (4 + (8 + (8 + (8 + 8))))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide)]
    simp only [BitVec.add_assoc]
    rw [show (200#64 : BitVec 64) + 4#64 = 204#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + 4#64) = 208#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + (4#64 + 8#64)) = 216#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + (4#64 + (8#64 + 8#64))) = 224#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + (4#64 + (8#64 + (8#64 + 8#64)))) = 232#64 from rfl]
    simp only [sep_assoc]
  rw [hsp]; fperm h2f

#assert_std3 keccakRcBytes_len
#assert_std3 keccakPiIdxBytes_len
#assert_std3 keccakRhoRotBytes_len
#assert_std3 keccakXorByteAt_length
#assert_std3 keccakXorBytes_length
#assert_std3 keccakXorBytes_nil
#assert_std3 keccakF1600Bv_length
#assert_std3 keccakIterF1600_length
#assert_std3 keccakIterF1600_succ_right
#assert_std3 keccakAbsorbBlocksAux_length
#assert_std3 keccakStreamAbsorbState_length
#assert_std3 keccakFinalizeState_length
#assert_std3 keccakReadBytes_length
#assert_std3 keccakReadBytes_append
#assert_std3 wpRoInd_call_m
#assert_std3 wpRoInd_group1
#assert_std3 load_array64_at
#assert_std3 store_array64_at
#assert_std3 load_cell_ro
#assert_std3 load_cell64_ro
#assert_std3 store_cell64_inter
#assert_std3 store_cell32_inter
#assert_std3 keccak_ro_load_rc
#assert_std3 keccak_ro_load_pi_idx
#assert_std3 keccak_ro_load_rho_rot
#assert_std3 rotl64_bv_eq
#assert_std3 keccakConfigValid_props
#assert_std3 keccakXorBytes_append
#assert_std3 keccakXorBytes_snoc
#assert_std3 keccakStreamAbsorbState_append_lt
#assert_std3 keccakStreamAbsorbState_append_complete
#assert_std3 keccakStreamAbsorbState_append_full
#assert_std3 keccakXorBytes_zero_block_eq_xorRateBlock
#assert_std3 keccakReadBytes_zero_rate_eq_storeU64LE
#assert_std3 keccakFinalizeState_eq_sponge_state
#assert_std3 keccakSqueezeStream_eq_keccakSponge
#assert_std3 keccakSqueeze_chunk
#assert_std3 sep_inter_empty_split
#assert_std3 sep_inter_empty_join
#assert_std3 At_inter_empty_of_len
#assert_std3 region_to_At_preserve_inter
#assert_std3 keccak_readable_slice
#assert_std3 keccak_ctx_raw_to_region240

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
