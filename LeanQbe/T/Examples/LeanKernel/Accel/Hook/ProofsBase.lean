/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import Kraken.Separation

/-!
# Shared Read-Only Snapshot, Determinism, & Callee `wp` Helpers (`Accel/Hook/ProofsBase`)

Shared foundation imported by `Hook/Proofs`, `Hook/ProofsEnvCore`, `Hook/ProofsEnvLookup`,
`Hook/ProofsEnvVerify`, and `Hook/ProofsDispatch`:
1. `ro_lift` & read-only element extraction from `RoArray64` / `RoBytes` / `RoMpz` over a fixed
   read-only snapshot `m_ro : Mem 64`.
2. Functional determinism (`Ro*_det`) for `RoNat`, `RoString`, `RoName`, `RoListName`, `RoLevel`,
   `RoListLevel`, `RoLit`, `RoExpr`, `RoConstValRep`, `RoRecRulesRep` (discharging all
   pointer-equality short-circuits `a == b`).
3. Pure `limbsVal` / `topSentinelRem?` / `sizedBytesLen?` / `encodeBytesU8` bridges.
4. Direct `wp_call_ro_*` callee discharge helpers eliminating boilerplate across all 5 proof files.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec

public section

/-! ## 1. Read-Only Snapshot Lifting & Cell Focusing (`Eq m_ro`) -/

theorem ro_lift {P Q : Mem 64 → Prop} {m_ro m : Mem 64}
    (hP : P m_ro) (hm : (Eq m_ro ⋆ Q) m) : (P ⋆ Q) m :=
  sep_mono (fun _ heq => heq ▸ hP) hm

theorem roCell64_lift {m_ro m : Mem 64} {p v : BitVec 64} {Q : Mem 64 → Prop}
    (h : RoCell64 m_ro p v) (hm : (Eq m_ro ⋆ Q) m) :
    ∃ R', (cell64 p v ⋆ R') m := by
  obtain ⟨R0, h0⟩ := h
  have h1 := ro_lift h0 hm
  exact ⟨R0 ⋆ Q, by sep_ac h1⟩

theorem roCell32_lift {m_ro m : Mem 64} {p : BitVec 64} {v : BitVec 32} {Q : Mem 64 → Prop}
    (h : RoCell32 m_ro p v) (hm : (Eq m_ro ⋆ Q) m) :
    ∃ R', (cell (t := i32) p v ⋆ R') m := by
  obtain ⟨R0, h0⟩ := h
  have h1 := ro_lift h0 hm
  exact ⟨R0 ⋆ Q, by sep_ac h1⟩

theorem roCell8_lift {m_ro m : Mem 64} {p : BitVec 64} {b : BitVec 8} {Q : Mem 64 → Prop}
    (h : RoCell8 m_ro p b) (hm : (Eq m_ro ⋆ Q) m) :
    ∃ R', (cell (t := i8) p b ⋆ R') m := by
  obtain ⟨R0, h0⟩ := h
  have h1 := ro_lift h0 hm
  exact ⟨R0 ⋆ Q, by sep_ac h1⟩

theorem roMpz_lift {m_ro m : Mem 64} {p hdr : BitVec 64} {mpAlloc mpSize : BitVec 32}
    {mpD : BitVec 64} {Q : Mem 64 → Prop}
    (h : RoMpz m_ro p hdr mpAlloc mpSize mpD) (hm : (Eq m_ro ⋆ Q) m) :
    ∃ R', (lkMpzCell p hdr mpAlloc mpSize mpD ⋆ R') m := by
  obtain ⟨R0, h0⟩ := h
  have h1 := ro_lift h0 hm
  exact ⟨R0 ⋆ Q, by sep_ac h1⟩

theorem roArray64_cell64 {m_ro : Mem 64} {p : BitVec 64} {ws : List (BitVec 64)}
    (h : RoArray64 m_ro p ws) {i : Nat} (hi : i < ws.length) :
    RoCell64 m_ro (p + BitVec.ofNat 64 (i * 8)) (ws[i]'hi) := by
  obtain ⟨R0, h0⟩ := h
  rw [array64_slice_focus p ws (off := i) (len := 1) (by omega)] at h0
  rw [List.take_succ_eq_append_getElem (i := 0) (by simp; omega)] at h0
  simp only [List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero] at h0
  have hmid : array64 (p + BitVec.ofNat 64 (8 * i)) [ws[i]'hi] =
      (cell64 (p + BitVec.ofNat 64 (8 * i)) (ws[i]'hi) ⋆ emp) := rfl
  rw [hmid, sep_emp, Nat.mul_comm 8 i] at h0
  exact ⟨array64 p (ws.take i) ⋆
    array64 (p + BitVec.ofNat 64 (8 * (i + 1))) (ws.drop (i + 1)) ⋆ R0, by sep_ac h0⟩

theorem toBytes_1_u8 (b : UInt8) : Int.toBytes 1 b.toBitVec.toInt = [b] := by
  have hbv : b.toBitVec = BitVec.ofNat 8 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [UInt8.toNat_toBitVec]
  rw [hbv, ← FC.int_toBytes_1_intOfNat_eq b.toNat]
  exact toBytes_u8 b

theorem roBytes_cell8 {m_ro : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (h : RoBytes m_ro p bs) {i : Nat} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    RoCell8 m_ro (p + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec := by
  obtain ⟨R0, h0⟩ := h
  let b : UInt8 := bs[i]'hi
  have hsplit : bs = bs.take i ++ (b :: bs.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [hsplit] at h0
  have hlen1 : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hlenAll : (bs.take i).length + (b :: bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← hsplit]; exact hfit
  have hsep1 := Mem.At_append_sep (bs.take i) (b :: bs.drop (i + 1)) p hlenAll
  rw [hlen1] at hsep1
  rw [hsep1] at h0
  have hlen2 : ([b].length) + (bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    simp only [List.length_singleton, List.length_drop]; omega
  have hsep2 := Mem.At_append_sep [b] (bs.drop (i + 1)) (p + BitVec.ofNat 64 i) hlen2
  rw [List.singleton_append] at hsep2
  rw [hsep2] at h0
  have hcell : Eq ([b].At (p + BitVec.ofNat 64 i)) =
      cell (t := i8) (p + BitVec.ofNat 64 i) b.toBitVec := by
    change Eq ([b].At _) = Eq ((Int.toBytes 1 b.toBitVec.toInt).At _)
    rw [toBytes_1_u8]
  rw [hcell] at h0
  exact ⟨Eq ((bs.take i).At p) ⋆
    Eq ((bs.drop (i + 1)).At (p + BitVec.ofNat 64 i + BitVec.ofNat 64 [b].length)) ⋆ R0,
    by sep_ac h0⟩

theorem roMpz_hdr {m_ro : Mem 64} {p hdr : BitVec 64} {mpAlloc mpSize : BitVec 32}
    {mpD : BitVec 64} (h : RoMpz m_ro p hdr mpAlloc mpSize mpD) :
    RoCell64 m_ro p hdr := by
  obtain ⟨R0, h0⟩ := h; unfold lkMpzCell at h0
  exact ⟨cell (t := i32) (p + 8#64) mpAlloc ⋆ cell (t := i32) (p + 12#64) mpSize ⋆
    cell64 (p + 16#64) mpD ⋆ R0, by sep_ac h0⟩

theorem roMpz_alloc {m_ro : Mem 64} {p hdr : BitVec 64} {mpAlloc mpSize : BitVec 32}
    {mpD : BitVec 64} (h : RoMpz m_ro p hdr mpAlloc mpSize mpD) :
    RoCell32 m_ro (p + 8#64) mpAlloc := by
  obtain ⟨R0, h0⟩ := h; unfold lkMpzCell at h0
  exact ⟨cell64 p hdr ⋆ cell (t := i32) (p + 12#64) mpSize ⋆
    cell64 (p + 16#64) mpD ⋆ R0, by sep_ac h0⟩

theorem roMpz_size {m_ro : Mem 64} {p hdr : BitVec 64} {mpAlloc mpSize : BitVec 32}
    {mpD : BitVec 64} (h : RoMpz m_ro p hdr mpAlloc mpSize mpD) :
    RoCell32 m_ro (p + 12#64) mpSize := by
  obtain ⟨R0, h0⟩ := h; unfold lkMpzCell at h0
  exact ⟨cell64 p hdr ⋆ cell (t := i32) (p + 8#64) mpAlloc ⋆
    cell64 (p + 16#64) mpD ⋆ R0, by sep_ac h0⟩

theorem roMpz_d {m_ro : Mem 64} {p hdr : BitVec 64} {mpAlloc mpSize : BitVec 32}
    {mpD : BitVec 64} (h : RoMpz m_ro p hdr mpAlloc mpSize mpD) :
    RoCell64 m_ro (p + 16#64) mpD := by
  obtain ⟨R0, h0⟩ := h; unfold lkMpzCell at h0
  exact ⟨cell64 p hdr ⋆ cell (t := i32) (p + 8#64) mpAlloc ⋆
    cell (t := i32) (p + 12#64) mpSize ⋆ R0, by sep_ac h0⟩

/-! ## 2. Cell & Read-Only Value Determinism on Fixed `m_ro` -/

theorem cell_sep_det {t : Ty} {m : Mem 64} {p : BitVec 64} {v1 v2 : Val t}
    {R1 R2 : Mem 64 → Prop} (hb : t.bytes ≤ 2 ^ 64)
    (h1 : (cell (t := t) p v1 ⋆ R1) m)
    (h2 : (cell (t := t) p v2 ⋆ R2) m) : v1 = v2 := by
  have hl1 := loadVal_cell hb h1
  have hl2 := loadVal_cell hb h2
  rw [hl1] at hl2
  exact Option.some.inj hl2

theorem roCell64_det {m_ro : Mem 64} {p v1 v2 : BitVec 64}
    (h1 : RoCell64 m_ro p v1) (h2 : RoCell64 m_ro p v2) : v1 = v2 := by
  obtain ⟨R1, h1⟩ := h1; obtain ⟨R2, h2⟩ := h2
  exact cell_sep_det (t := i64) (by decide) h1 h2

theorem roCell32_det {m_ro : Mem 64} {p : BitVec 64} {v1 v2 : BitVec 32}
    (h1 : RoCell32 m_ro p v1) (h2 : RoCell32 m_ro p v2) : v1 = v2 := by
  obtain ⟨R1, h1⟩ := h1; obtain ⟨R2, h2⟩ := h2
  exact cell_sep_det (t := i32) (by decide) h1 h2

theorem roCell8_det {m_ro : Mem 64} {p : BitVec 64} {b1 b2 : BitVec 8}
    (h1 : RoCell8 m_ro p b1) (h2 : RoCell8 m_ro p b2) : b1 = b2 := by
  obtain ⟨R1, h1⟩ := h1; obtain ⟨R2, h2⟩ := h2
  exact cell_sep_det (t := i8) (by decide) h1 h2

theorem roBytes_det {m_ro : Mem 64} {p : BitVec 64} {bs1 bs2 : List UInt8}
    (h1 : RoBytes m_ro p bs1) (h2 : RoBytes m_ro p bs2)
    (hlen : bs1.length = bs2.length) (hfit : bs1.length ≤ 2 ^ 64) : bs1 = bs2 := by
  obtain ⟨R1, h1⟩ := h1; obtain ⟨R2, h2⟩ := h2
  have hl1 := loadBytes_sep_At hfit h1
  have hl2 := loadBytes_sep_At (hlen ▸ hfit) h2
  rw [← hlen, hl1] at hl2
  exact Option.some.inj hl2

theorem roArray64_det {m_ro : Mem 64} {p : BitVec 64} {ws1 ws2 : List (BitVec 64)}
    (h1 : RoArray64 m_ro p ws1) (h2 : RoArray64 m_ro p ws2)
    (hlen : ws1.length = ws2.length) : ws1 = ws2 := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  exact roCell64_det (roArray64_cell64 h1 hi1) (roArray64_cell64 h2 hi2)

theorem roNat_det {m_ro : Mem 64} {o : BitVec 64} {n1 n2 : Nat}
    (h1 : RoNat m_ro o n1) (h2 : RoNat m_ro o n2) : n1 = n2 := by
  rcases h1 with ⟨hs1, rfl⟩ | ⟨hdr1, a1, s1, d1, l1, hne1, hev1, _, _, _, _, hl1, _, _, _,
      hm1, ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, hev2, _⟩
    · rfl
    · rw [hs1] at hev2; exact absurd hev2 (by decide)
  · rcases h2 with ⟨hs2, _⟩ | ⟨hdr2, a2, s2, d2, l2, _, _, _, _, _, _, hl2, _, _, _,
      hm2, ha2, rfl⟩
    · rw [hs2] at hev1; exact absurd hev1 (by decide)
    · have hsEq : s1 = s2 := roCell32_det (roMpz_size hm1) (roMpz_size hm2)
      have hdEq : d1 = d2 := roCell64_det (roMpz_d hm1) (roMpz_d hm2)
      subst hsEq; subst hdEq
      have hlEq : l1 = l2 := roArray64_det ha1 ha2 (by omega)
      rw [hlEq]

theorem roString_det {m_ro : Mem 64} {o : BitVec 64} {s1 s2 : List UInt8}
    (h1 : RoString m_ro o s1) (h2 : RoString m_ro o s2) : s1 = s2 := by
  obtain ⟨_, _, _, _, hlt1, _, hsz1, hb1⟩ := h1
  obtain ⟨_, _, _, _, hlt2, _, hsz2, hb2⟩ := h2
  have hbv := roCell64_det hsz1 hsz2
  have hlen : s1.length = s2.length := by
    have ht := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at ht
    exact ht
  exact roBytes_det hb1 hb2 hlen (Nat.le_of_lt hlt1)

theorem roName_det {m_ro : Mem 64} {o : BitVec 64} {n1 n2 : RoNameVal}
    (h1 : RoName m_ro o n1) (h2 : RoName m_ro o n2) : n1 = n2 := by
  induction n1 generalizing o n2 with
  | anon =>
    cases n2 with
    | anon => rfl
    | str _ _ _ =>
      obtain ⟨_, _, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
    | num _ _ _ =>
      obtain ⟨_, _, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
  | str p1 s1 hh1 ih =>
    obtain ⟨hdr1, pp1, sp1, _, hev1, ht1, hc1, hp1, hs1, hhh1, hpn1, hsn1⟩ := h1
    cases n2 with
    | anon => rw [h2] at hev1; exact absurd hev1 (by decide)
    | num _ _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | str p2 s2 hh2 =>
      obtain ⟨hdr2, pp2, sp2, _, _, _, _, hp2, hs2, hhh2, hpn2, hsn2⟩ := h2
      have hpp := roCell64_det hp1 hp2; subst hpp
      have hsp := roCell64_det hs1 hs2; subst hsp
      have hhh := roCell64_det hhh1 hhh2; subst hhh
      rw [ih hpn1 hpn2, roString_det hsn1 hsn2]
  | num p1 k1 hh1 ih =>
    obtain ⟨hdr1, pp1, np1, _, hev1, ht1, hc1, hp1, hn1, hhh1, hpn1, hnn1⟩ := h1
    cases n2 with
    | anon => rw [h2] at hev1; exact absurd hev1 (by decide)
    | str _ _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | num p2 k2 hh2 =>
      obtain ⟨hdr2, pp2, np2, _, _, _, _, hp2, hn2, hhh2, hpn2, hnn2⟩ := h2
      have hpp := roCell64_det hp1 hp2; subst hpp
      have hnp := roCell64_det hn1 hn2; subst hnp
      have hhh := roCell64_det hhh1 hhh2; subst hhh
      rw [ih hpn1 hpn2, roNat_det hnn1 hnn2]

theorem roListName_det {m_ro : Mem 64} {o : BitVec 64} {l1 l2 : List RoNameVal}
    (h1 : RoListName m_ro o l1) (h2 : RoListName m_ro o l2) : l1 = l2 := by
  induction l1 generalizing o l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => obtain ⟨_, _, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
  | cons x xs ih =>
    obtain ⟨_, hp1, tp1, _, hev1, _, _, hh1, ht1, hxn1, hxs1⟩ := h1
    cases l2 with
    | nil => rw [h2] at hev1; exact absurd hev1 (by decide)
    | cons y ys =>
      obtain ⟨_, hp2, tp2, _, _, _, _, hh2, ht2, hyn2, hys2⟩ := h2
      have := roCell64_det hh1 hh2; subst this
      have := roCell64_det ht1 ht2; subst this
      rw [roName_det hxn1 hyn2, ih hxs1 hys2]

theorem roLevel_det {m_ro : Mem 64} {o : BitVec 64} {l1 l2 : RoLevelVal}
    (h1 : RoLevel m_ro o l1) (h2 : RoLevel m_ro o l2) : l1 = l2 := by
  induction l1 generalizing o l2 with
  | zero =>
    cases l2 with
    | zero => rfl
    | succ _ => obtain ⟨_, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
    | max _ _ => obtain ⟨_, _, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
    | imax _ _ => obtain ⟨_, _, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
    | param _ => obtain ⟨_, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
    | mvar _ => obtain ⟨_, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
  | succ u1 ih =>
    obtain ⟨hdr1, up1, _, hev1, ht1, hc1, hu1, hru1⟩ := h1
    cases l2 with
    | zero => rw [h2] at hev1; exact absurd hev1 (by decide)
    | succ u2 =>
      obtain ⟨_, up2, _, _, _, _, hu2, hru2⟩ := h2
      have := roCell64_det hu1 hu2; subst this; rw [ih hru1 hru2]
    | max _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | imax _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | param _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | mvar _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
  | max u1 v1 ihu ihv =>
    obtain ⟨hdr1, up1, vp1, _, hev1, ht1, hc1, hu1, hv1, hru1, hrv1⟩ := h1
    cases l2 with
    | zero => rw [h2] at hev1; exact absurd hev1 (by decide)
    | max u2 v2 =>
      obtain ⟨_, up2, vp2, _, _, _, _, hu2, hv2, hru2, hrv2⟩ := h2
      have := roCell64_det hu1 hu2; subst this
      have := roCell64_det hv1 hv2; subst this
      rw [ihu hru1 hru2, ihv hrv1 hrv2]
    | succ _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | imax _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | param _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | mvar _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
  | imax u1 v1 ihu ihv =>
    obtain ⟨hdr1, up1, vp1, _, hev1, ht1, hc1, hu1, hv1, hru1, hrv1⟩ := h1
    cases l2 with
    | zero => rw [h2] at hev1; exact absurd hev1 (by decide)
    | imax u2 v2 =>
      obtain ⟨_, up2, vp2, _, _, _, _, hu2, hv2, hru2, hrv2⟩ := h2
      have := roCell64_det hu1 hu2; subst this
      have := roCell64_det hv1 hv2; subst this
      rw [ihu hru1 hru2, ihv hrv1 hrv2]
    | succ _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | max _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | param _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | mvar _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
  | param n1 =>
    obtain ⟨hdr1, np1, _, hev1, ht1, hc1, hn1, hrn1⟩ := h1
    cases l2 with
    | zero => rw [h2] at hev1; exact absurd hev1 (by decide)
    | param n2 =>
      obtain ⟨_, np2, _, _, _, _, hn2, hrn2⟩ := h2
      have := roCell64_det hn1 hn2; subst this; rw [roName_det hrn1 hrn2]
    | succ _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | max _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | imax _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | mvar _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
  | mvar n1 =>
    obtain ⟨hdr1, np1, _, hev1, ht1, hc1, hn1, hrn1⟩ := h1
    cases l2 with
    | zero => rw [h2] at hev1; exact absurd hev1 (by decide)
    | mvar n2 =>
      obtain ⟨_, np2, _, _, _, _, hn2, hrn2⟩ := h2
      have := roCell64_det hn1 hn2; subst this; rw [roName_det hrn1 hrn2]
    | succ _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | max _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | imax _ _ =>
      obtain ⟨hdr2, _, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
    | param _ =>
      obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
      have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)

theorem roListLevel_det {m_ro : Mem 64} {o : BitVec 64} {l1 l2 : List RoLevelVal}
    (h1 : RoListLevel m_ro o l1) (h2 : RoListLevel m_ro o l2) : l1 = l2 := by
  induction l1 generalizing o l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => obtain ⟨_, _, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
  | cons x xs ih =>
    obtain ⟨_, hp1, tp1, _, hev1, _, _, hh1, ht1, hxl1, hxs1⟩ := h1
    cases l2 with
    | nil => rw [h2] at hev1; exact absurd hev1 (by decide)
    | cons y ys =>
      obtain ⟨_, hp2, tp2, _, _, _, _, hh2, ht2, hyl2, hys2⟩ := h2
      have := roCell64_det hh1 hh2; subst this
      have := roCell64_det ht1 ht2; subst this
      rw [roLevel_det hxl1 hyl2, ih hxs1 hys2]

theorem roLit_det {m_ro : Mem 64} {o : BitVec 64} {l1 l2 : RoLitVal}
    (h1 : RoLit m_ro o l1) (h2 : RoLit m_ro o l2) : l1 = l2 := by
  cases l1 <;> cases l2
  · obtain ⟨_, p1, _, _, _, _, hc1, hr1⟩ := h1
    obtain ⟨_, p2, _, _, _, _, hc2, hr2⟩ := h2
    have := roCell64_det hc1 hc2; subst this; rw [roNat_det hr1 hr2]
  · obtain ⟨hdr1, _, _, _, ht1, hc1, _⟩ := h1
    obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
    have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
  · obtain ⟨hdr1, _, _, _, ht1, hc1, _⟩ := h1
    obtain ⟨hdr2, _, _, _, ht2, hc2, _⟩ := h2
    have := roCell64_det hc1 hc2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
  · obtain ⟨_, p1, _, _, _, _, hc1, hr1⟩ := h1
    obtain ⟨_, p2, _, _, _, _, hc2, hr2⟩ := h2
    have := roCell64_det hc1 hc2; subst this; rw [roString_det hr1 hr2]

theorem roExprHdr_det {m_ro : Mem 64} {o : BitVec 64} {t1 t2 n1 n2 : BitVec 32} {d1 d2 : BitVec 64}
    (h1 : RoExprHdr m_ro o t1 n1 d1) (h2 : RoExprHdr m_ro o t2 n2 d2) :
    t1 = t2 ∧ n1 = n2 ∧ d1 = d2 := by
  obtain ⟨hdr1, _, _, ht1, hn1, hc1, hd1⟩ := h1
  obtain ⟨hdr2, _, _, ht2, hn2, hc2, hd2⟩ := h2
  have hh := roCell64_det hc1 hc2; subst hh
  have ht : t1 = t2 := ht1.symm.trans ht2
  have hn : n1 = n2 := hn1.symm.trans hn2
  subst hn
  exact ⟨ht, rfl, roCell64_det hd1 hd2⟩

def roExprValTag : RoExprVal → BitVec 32
  | .bvar _ _ => 0#32 | .fvar _ _ => 1#32 | .mvar _ _ => 2#32 | .sort _ _ => 3#32
  | .const _ _ _ => 4#32 | .app _ _ _ => 5#32 | .lam _ _ _ _ _ => 6#32
  | .forallE _ _ _ _ _ => 7#32 | .letE _ _ _ _ _ _ => 8#32 | .lit _ _ => 9#32
  | .mdata _ _ => 10#32 | .proj _ _ _ _ => 11#32

theorem roExpr_hdr_any {m_ro : Mem 64} {o : BitVec 64} {e : RoExprVal}
    (h : RoExpr m_ro o e) : ∃ numObjs, RoExprHdr m_ro o (roExprValTag e) numObjs e.data := by
  cases e with
  | bvar _ _ => obtain ⟨_, hh, _⟩ := h; exact ⟨_, hh⟩
  | fvar _ _ => obtain ⟨_, hh, _⟩ := h; exact ⟨_, hh⟩
  | mvar _ _ => obtain ⟨_, hh, _⟩ := h; exact ⟨_, hh⟩
  | sort _ _ => obtain ⟨_, hh, _⟩ := h; exact ⟨_, hh⟩
  | const _ _ _ => obtain ⟨_, _, hh, _⟩ := h; exact ⟨_, hh⟩
  | app _ _ _ => obtain ⟨_, _, hh, _⟩ := h; exact ⟨_, hh⟩
  | lam _ _ _ _ _ => obtain ⟨_, _, _, hh, _⟩ := h; exact ⟨_, hh⟩
  | forallE _ _ _ _ _ => obtain ⟨_, _, _, hh, _⟩ := h; exact ⟨_, hh⟩
  | letE _ _ _ _ _ _ => obtain ⟨_, _, _, _, hh, _⟩ := h; exact ⟨_, hh⟩
  | lit _ _ => obtain ⟨_, hh, _⟩ := h; exact ⟨_, hh⟩
  | mdata _ _ => obtain ⟨_, _, hh, _⟩ := h; exact ⟨_, hh⟩
  | proj _ _ _ _ => obtain ⟨_, _, _, hh, _⟩ := h; exact ⟨_, hh⟩

theorem roExpr_det {m_ro : Mem 64} {o : BitVec 64} {e1 e2 : RoExprVal}
    (h1 : RoExpr m_ro o e1) (h2 : RoExpr m_ro o e2) : e1 = e2 := by
  induction e1 generalizing o e2 with
  | bvar d1 i1 =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p1, _, hc1, hr1⟩ := h1; obtain ⟨p2, _, hc2, hr2⟩ := h2
    have := roCell64_det hc1 hc2; subst this
    simp [RoExprVal.data] at hdata; subst hdata; rw [roNat_det hr1 hr2]
  | fvar d1 i1 =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p1, _, hc1, hr1⟩ := h1; obtain ⟨p2, _, hc2, hr2⟩ := h2
    have := roCell64_det hc1 hc2; subst this
    simp [RoExprVal.data] at hdata; subst hdata; rw [roName_det hr1 hr2]
  | mvar d1 i1 =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p1, _, hc1, hr1⟩ := h1; obtain ⟨p2, _, hc2, hr2⟩ := h2
    have := roCell64_det hc1 hc2; subst this
    simp [RoExprVal.data] at hdata; subst hdata; rw [roName_det hr1 hr2]
  | sort d1 u1 =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p1, _, hc1, hr1⟩ := h1; obtain ⟨p2, _, hc2, hr2⟩ := h2
    have := roCell64_det hc1 hc2; subst this
    simp [RoExprVal.data] at hdata; subst hdata; rw [roLevel_det hr1 hr2]
  | const d1 nm1 us1 =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p0, p1, _, hc0, hc1, hr0, hr1⟩ := h1
    obtain ⟨q0, q1, _, hq0, hq1, hqr0, hqr1⟩ := h2
    have := roCell64_det hc0 hq0; subst this; have := roCell64_det hc1 hq1; subst this
    simp [RoExprVal.data] at hdata; subst hdata
    rw [roName_det hr0 hqr0, roListLevel_det hr1 hqr1]
  | app d1 f1 a1 ihf iha =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p0, p1, _, hc0, hc1, hr0, hr1⟩ := h1
    obtain ⟨q0, q1, _, hq0, hq1, hqr0, hqr1⟩ := h2
    have := roCell64_det hc0 hq0; subst this; have := roCell64_det hc1 hq1; subst this
    simp [RoExprVal.data] at hdata; subst hdata
    rw [ihf hr0 hqr0, iha hr1 hqr1]
  | lam d1 bi1 nm1 ty1 b1 iht ihb =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p0, p1, p2, _, hc0, hc1, hc2, hbi1, hr0, hr1, hr2⟩ := h1
    obtain ⟨q0, q1, q2, _, hq0, hq1, hq2, hbi2, hqr0, hqr1, hqr2⟩ := h2
    have := roCell8_det hbi1 hbi2; subst this
    have := roCell64_det hc0 hq0; subst this; have := roCell64_det hc1 hq1; subst this
    have := roCell64_det hc2 hq2; subst this
    simp [RoExprVal.data] at hdata; subst hdata
    rw [roName_det hr0 hqr0, iht hr1 hqr1, ihb hr2 hqr2]
  | forallE d1 bi1 nm1 ty1 b1 iht ihb =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p0, p1, p2, _, hc0, hc1, hc2, hbi1, hr0, hr1, hr2⟩ := h1
    obtain ⟨q0, q1, q2, _, hq0, hq1, hq2, hbi2, hqr0, hqr1, hqr2⟩ := h2
    have := roCell8_det hbi1 hbi2; subst this
    have := roCell64_det hc0 hq0; subst this; have := roCell64_det hc1 hq1; subst this
    have := roCell64_det hc2 hq2; subst this
    simp [RoExprVal.data] at hdata; subst hdata
    rw [roName_det hr0 hqr0, iht hr1 hqr1, ihb hr2 hqr2]
  | letE d1 nd1 nm1 ty1 v1 b1 iht ihv ihb =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p0, p1, p2, p3, _, hc0, hc1, hc2, hc3, hnd1, hr0, hr1, hr2, hr3⟩ := h1
    obtain ⟨q0, q1, q2, q3, _, hq0, hq1, hq2, hq3, hnd2, hqr0, hqr1, hqr2, hqr3⟩ := h2
    have := roCell8_det hnd1 hnd2; subst this
    have := roCell64_det hc0 hq0; subst this; have := roCell64_det hc1 hq1; subst this
    have := roCell64_det hc2 hq2; subst this; have := roCell64_det hc3 hq3; subst this
    simp [RoExprVal.data] at hdata; subst hdata
    rw [roName_det hr0 hqr0, iht hr1 hqr1, ihv hr2 hqr2, ihb hr3 hqr3]
  | lit d1 l1 =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p1, _, hc1, hr1⟩ := h1; obtain ⟨p2, _, hc2, hr2⟩ := h2
    have := roCell64_det hc1 hc2; subst this
    simp [RoExprVal.data] at hdata; subst hdata; rw [roLit_det hr1 hr2]
  | mdata d1 in1 ih =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p1, _, _, _, hc1, hr1⟩ := h1; obtain ⟨q1, _, _, _, hq1, hqr1⟩ := h2
    have := roCell64_det hc1 hq1; subst this
    simp [RoExprVal.data] at hdata; subst hdata
    rw [ih hr1 hqr1]
  | proj d1 nm1 i1 s1 ih =>
    obtain ⟨_, hh1⟩ := roExpr_hdr_any h1; obtain ⟨_, hh2⟩ := roExpr_hdr_any h2
    obtain ⟨htag, _, hdata⟩ := roExprHdr_det hh1 hh2
    cases e2 <;> simp [roExprValTag] at htag
    obtain ⟨p0, p1, p2, _, hc0, hc1, hc2, hr0, hr1, hr2⟩ := h1
    obtain ⟨q0, q1, q2, _, hq0, hq1, hq2, hqr0, hqr1, hqr2⟩ := h2
    have := roCell64_det hc0 hq0; subst this; have := roCell64_det hc1 hq1; subst this
    have := roCell64_det hc2 hq2; subst this
    simp [RoExprVal.data] at hdata; subst hdata
    rw [roName_det hr0 hqr0, roNat_det hr1 hqr1, ih hr2 hqr2]

theorem roConstVal_det {m_ro : Mem 64} {o : BitVec 64} {c1 c2 : RoConstVal}
    (h1 : RoConstValRep m_ro o c1) (h2 : RoConstValRep m_ro o c2) : c1 = c2 := by
  obtain ⟨p0, p1, p2, _, _, hc0, hc1, hc2, hr0, hr1, hr2⟩ := h1
  obtain ⟨q0, q1, q2, _, _, hq0, hq1, hq2, hqr0, hqr1, hqr2⟩ := h2
  have := roCell64_det hc0 hq0; subst this
  have := roCell64_det hc1 hq1; subst this
  have := roCell64_det hc2 hq2; subst this
  rcases c1 with ⟨n1, l1, t1⟩; rcases c2 with ⟨n2, l2, t2⟩
  dsimp only at hr0 hr1 hr2 hqr0 hqr1 hqr2
  rw [roName_det hr0 hqr0, roListName_det hr1 hqr1, roExpr_det hr2 hqr2]

theorem roRecRule_det {m_ro : Mem 64} {o : BitVec 64} {r1 r2 : RoRecRuleVal}
    (h1 : RoRecRuleRep m_ro o r1) (h2 : RoRecRuleRep m_ro o r2) : r1 = r2 := by
  obtain ⟨p0, p1, p2, _, _, hc0, hc1, hc2, hr0, hr1, hr2⟩ := h1
  obtain ⟨q0, q1, q2, _, _, hq0, hq1, hq2, hqr0, hqr1, hqr2⟩ := h2
  have := roCell64_det hc0 hq0; subst this
  have := roCell64_det hc1 hq1; subst this
  have := roCell64_det hc2 hq2; subst this
  rcases r1 with ⟨c1, f1, e1⟩; rcases r2 with ⟨c2, f2, e2⟩
  dsimp only at hr0 hr1 hr2 hqr0 hqr1 hqr2
  rw [roName_det hr0 hqr0, roNat_det hr1 hqr1, roExpr_det hr2 hqr2]

theorem roRecRules_det {m_ro : Mem 64} {o : BitVec 64} {l1 l2 : List RoRecRuleVal}
    (h1 : RoRecRulesRep m_ro o l1) (h2 : RoRecRulesRep m_ro o l2) : l1 = l2 := by
  induction l1 generalizing o l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => obtain ⟨_, _, _, _, hev, _⟩ := h2; rw [h1] at hev; exact absurd hev (by decide)
  | cons x xs ih =>
    obtain ⟨_, hp1, tp1, _, hev1, _, _, hh1, ht1, hxr1, hxs1⟩ := h1
    cases l2 with
    | nil => rw [h2] at hev1; exact absurd hev1 (by decide)
    | cons y ys =>
      obtain ⟨_, hp2, tp2, _, _, _, _, hh2, ht2, hyr2, hys2⟩ := h2
      have := roCell64_det hh1 hh2; subst this
      have := roCell64_det ht1 ht2; subst this
      rw [roRecRule_det hxr1 hyr2, ih hxs1 hys2]

theorem roName_eq_of_parent_hash_lastPart {a b : RoNameVal}
    (hp : a.parent = b.parent) (hh : a.hash = b.hash) (hl : a.lastPartEq b = true) :
    a = b := by
  cases a <;> cases b <;> simp [RoNameVal.lastPartEq] at hl
  · rfl
  · simp only [RoNameVal.parent] at hp
    simp only [RoNameVal.hash] at hh
    subst hp; subst hh; subst hl; rfl
  · simp only [RoNameVal.parent] at hp
    simp only [RoNameVal.hash] at hh
    subst hp; subst hh; subst hl; rfl

theorem roName_hash_cell {m_ro : Mem 64} {o : BitVec 64} {nm : RoNameVal}
    (h : RoName m_ro o nm) :
    (nm = .anon ∧ o = 1#64) ∨
    (o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ RoCell64 m_ro (o + 24#64) nm.hash) := by
  cases nm with
  | anon => exact .inl ⟨rfl, h⟩
  | str _ _ _ =>
    obtain ⟨_, _, _, hne, hev, _, _, _, _, hh, _, _⟩ := h
    exact .inr ⟨hne, hev, hh⟩
  | num _ _ _ =>
    obtain ⟨_, _, _, hne, hev, _, _, _, _, hh, _, _⟩ := h
    exact .inr ⟨hne, hev, hh⟩

/-! ## 3. Pure `limbsVal` / `topSentinelRem?` / `sizedBytesLen?` / `encodeBytesU8` Bridges -/

theorem limbsVal_ge_of_last_ne_zero :
    ∀ {xs : List (BitVec 64)}, xs ≠ [] → xs.getLast? ≠ some 0#64 →
      2 ^ (64 * (xs.length - 1)) ≤ limbsVal xs
  | [], hne, _ => absurd rfl hne
  | [x], _, hlast => by
    simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast
    have hxpos : 1 ≤ x.toNat := by
      by_cases h0 : x.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hlast
      · omega
    simp only [limbsVal_cons, limbsVal_nil, List.length_singleton, Nat.sub_self, Nat.mul_zero,
      Nat.pow_zero, Nat.add_zero]
    exact hxpos
  | x :: y :: rest, _, hlast => by
    have hlast' : (y :: rest).getLast? ≠ some 0#64 := by
      simpa [List.getLast?_cons_cons] using hlast
    have ih := limbsVal_ge_of_last_ne_zero (xs := y :: rest) (List.cons_ne_nil _ _) hlast'
    simp only [limbsVal_cons, List.length_cons, Nat.add_sub_cancel]
    have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have hmul : 2 ^ 64 * 2 ^ (64 * rest.length) ≤ 2 ^ 64 * limbsVal (y :: rest) :=
      Nat.mul_le_mul_left _ (by simpa using ih)
    exact Nat.le_trans hmul (Nat.le_add_left _ _)

theorem limbsVal_inj {xs ys : List (BitVec 64)}
    (hx : xs.getLast? ≠ some 0#64) (hy : ys.getLast? ≠ some 0#64)
    (heq : limbsVal xs = limbsVal ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y rest =>
      have hge := limbsVal_ge_of_last_ne_zero (xs := y :: rest) (List.cons_ne_nil _ _) hy
      have hpos : 0 < 2 ^ (64 * ((y :: rest).length - 1)) := Nat.two_pow_pos _
      simp only [limbsVal_nil] at heq; omega
  | cons x xrest ih =>
    cases ys with
    | nil =>
      have hge := limbsVal_ge_of_last_ne_zero (xs := x :: xrest) (List.cons_ne_nil _ _) hx
      have hpos : 0 < 2 ^ (64 * ((x :: xrest).length - 1)) := Nat.two_pow_pos _
      simp only [limbsVal_nil] at heq; omega
    | cons y yrest =>
      simp only [limbsVal_cons] at heq
      have hxlt := x.isLt
      have hylt := y.isLt
      have hmod : x.toNat = y.toNat := by
        have h1 := congrArg (· % 2 ^ 64) heq
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at h1
        exact h1
      have hxy : x = y := BitVec.eq_of_toNat_eq hmod
      have hdiv : limbsVal xrest = limbsVal yrest := by
        have h2 := congrArg (· / 2 ^ 64) heq
        have hpos64 : 0 < 2 ^ 64 := by decide
        rw [Nat.add_mul_div_left _ _ hpos64, Nat.add_mul_div_left _ _ hpos64,
          Nat.div_eq_of_lt hxlt, Nat.div_eq_of_lt hylt, Nat.zero_add, Nat.zero_add] at h2
        exact h2
      have hx' : xrest.getLast? ≠ some 0#64 := by
        cases xrest with
        | nil => simp
        | cons _ _ => simpa [List.getLast?_cons_cons] using hx
      have hy' : yrest.getLast? ≠ some 0#64 := by
        cases yrest with
        | nil => simp
        | cons _ _ => simpa [List.getLast?_cons_cons] using hy
      rw [hxy, ih hx' hy' hdiv]

theorem roNat_scalar_lt {m_ro : Mem 64} {o : BitVec 64} {n : Nat}
    (h : RoNat m_ro o n) (hs : (o &&& 1#64) = 1#64) : n < 2 ^ 63 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, hev, _⟩
  · rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
    have hlt := o.isLt
    change o.toNat >>> 1 < 2 ^ 63
    rw [Nat.shiftRight_eq_div_pow]; omega
  · rw [hs] at hev; exact absurd hev (by decide)

theorem roNat_mpz_ge {m_ro : Mem 64} {o : BitVec 64} {n : Nat}
    (h : RoNat m_ro o n) (he : (o &&& 1#64) = 0#64) : 2 ^ 63 ≤ n := by
  rcases h with ⟨hs, _⟩ | ⟨_, _, s, _, l, _, _, _, hspos, _, _, hlen, _, hlast, h1, _, _, rfl⟩
  · rw [hs] at he; exact absurd he (by decide)
  · have hsge1 : 1 ≤ s.toNat := by
      unfold BitVec.sle at hspos; simp at hspos
      have hti := s.toInt_eq_toNat_cond
      by_cases hlt : 2 * s.toNat < 2 ^ 32
      · simp [hlt] at hti; omega
      · simp [hlt] at hti; have := s.isLt; omega
    by_cases hlen1 : l.length = 1
    · rcases l with _ | ⟨w, _ | _⟩
      · simp at hlen1
      · have hgt := h1 hlen1
        simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.ule, decide_eq_false_iff_not,
          Nat.not_le] at hgt
        simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
        have : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := rfl
        omega
      · simp at hlen1
    · have hge2 : 2 ≤ l.length := by omega
      have hge := limbsVal_ge_of_last_ne_zero (xs := l)
        (by intro heq; rw [heq] at hge2; simp at hge2) hlast
      have hpow : 2 ^ 63 ≤ 2 ^ (64 * (l.length - 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega

theorem topSentinelRemAux_spec (top : BitVec 64) :
    ∀ k rem, k ≤ 7 → topSentinelRemAux top k = some rem →
      rem ≤ k ∧ top.toNat >>> (8 * rem) = 1 := by
  intro k
  induction k with
  | zero =>
    intro rem _ h
    simp only [topSentinelRemAux] at h
    split at h
    · next heq =>
      cases h
      have h1 : top = 1#64 := beq_iff_eq.mp heq
      rw [h1]; exact ⟨Nat.le_refl 0, rfl⟩
    · cases h
  | succ k ih =>
    intro rem hkle h
    simp only [topSentinelRemAux] at h
    split at h
    · next hne =>
      split at h
      · next heq =>
        cases h
        have hbv : top >>> (BitVec.ofNat 64 ((k + 1) * 8)) = 1#64 := beq_iff_eq.mp heq
        have htn := congrArg BitVec.toNat hbv
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (k + 1) * 8 < 2 ^ 64)] at htn
        exact ⟨Nat.le_refl _, by rw [Nat.mul_comm]; exact htn⟩
      · cases h
    · obtain ⟨h1, h2⟩ := ih rem (by omega) h
      exact ⟨by omega, h2⟩

theorem topSentinelRem_spec {top : BitVec 64} {rem : Nat}
    (h : topSentinelRem? top = some rem) :
    rem < 8 ∧ top.toNat >>> (8 * rem) = 1 := by
  unfold topSentinelRem? at h
  split at h
  · cases h
  · obtain ⟨hle, hsh⟩ := topSentinelRemAux_spec top 7 rem (by omega) h
    exact ⟨by omega, hsh⟩

theorem sizedBytesLen?_eq_of_shift {n blen : Nat}
    (hblen : blen < maxArenaLen) (hsh : n >>> (8 * blen) = 1) :
    sizedBytesLen? n = some blen := by
  have h1 := sizedBytesLen?_iff_native (n := n) (L := blen)
  apply h1.mpr
  have hpos : 0 < 2 ^ (8 * blen) := Nat.two_pow_pos _
  have hdiv : n / 2 ^ (8 * blen) = 1 := by rwa [← Nat.shiftRight_eq_div_pow]
  have hge : 2 ^ (8 * blen) ≤ n := by
    have := Nat.div_mul_le_self n (2 ^ (8 * blen)); rw [hdiv, Nat.one_mul] at this; exact this
  have hlt : n < 2 * 2 ^ (8 * blen) := by
    have := Nat.lt_mul_div_succ n hpos; rw [hdiv] at this; omega
  have hlog : Nat.log2 n = 8 * blen := by
    rw [Nat.log2_eq_iff (by omega)]
    exact ⟨hge, by rw [Nat.pow_succ]; omega⟩
  refine ⟨hblen, ⟨by omega, by rw [hlog]; exact Nat.mul_mod_right 8 blen⟩, ?_⟩
  unfold LeanQbe.T.Native.byteLen
  rw [hlog]; omega

theorem nat_shiftRight_eq_one_of_sizedBytesLen? {n blen : Nat}
    (h : sizedBytesLen? n = some blen) :
    blen < maxArenaLen ∧ n >>> (8 * blen) = 1 := by
  obtain ⟨hlt, henc, hdiv⟩ := (sizedBytesLen?_iff_native (n := n) (L := blen)).mp h
  refine ⟨hlt, ?_⟩
  rcases henc with ⟨hnpos, hmod8⟩
  unfold LeanQbe.T.Native.byteLen at hdiv
  have hlog : Nat.log2 n = 8 * blen := by omega
  have hbounds := (Nat.log2_eq_iff (Nat.ne_of_gt hnpos)).mp hlog
  rw [Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ (8 * blen) := Nat.two_pow_pos _
  have hlt2 : n < 2 * 2 ^ (8 * blen) := by rw [Nat.pow_succ] at hbounds; omega
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem limbsVal_shiftRight_prefix {ws : List (BitVec 64)} {top : BitVec 64} :
    limbsVal (ws ++ [top]) >>> (64 * ws.length) = top.toNat := by
  rw [limbsVal_append, Nat.shiftRight_eq_div_pow]
  have hlt := limbsVal_lt_pow ws
  have hpos : 0 < 2 ^ (64 * ws.length) := Nat.two_pow_pos _
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]

theorem littleEndianNat_bytesToNats_append (a b : List UInt8) :
    littleEndianNat (bytesToNats (a ++ b)) =
      littleEndianNat (bytesToNats a) + (littleEndianNat (bytesToNats b) <<< (8 * a.length)) := by
  induction a with
  | nil => simp [bytesToNats, littleEndianNat]
  | cons x rest ih =>
    simp only [List.cons_append, bytesToNats, List.map_cons, littleEndianNat,
      List.length_cons] at ih ⊢
    rw [ih, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have hmul : 256 * (littleEndianNat (rest.map UInt8.toNat) +
        littleEndianNat (b.map UInt8.toNat) * 2 ^ (8 * rest.length)) =
      256 * littleEndianNat (rest.map UInt8.toNat) +
        littleEndianNat (b.map UInt8.toNat) * (256 * 2 ^ (8 * rest.length)) := by
      rw [Nat.mul_add]; congr 1; ac_rfl
    omega

/-- Extract `k` little-endian bytes (`0 ≤ k ≤ 8`) from a 64-bit word. -/
def wordLeBytes (w : BitVec 64) (k : Nat) : List UInt8 :=
  (List.range k).map fun i => UInt8.ofNat (((w >>> (BitVec.ofNat 64 (i * 8))) &&& 255#64).toNat)

theorem wordLeBytes_zero (w : BitVec 64) : wordLeBytes w 0 = [] := by rfl

theorem wordLeBytes_length (w : BitVec 64) (k : Nat) : (wordLeBytes w k).length = k := by
  simp [wordLeBytes]

theorem wordLeBytes_succ (w : BitVec 64) (k : Nat) :
    wordLeBytes w (k + 1) =
      wordLeBytes w k ++ [UInt8.ofNat (((w >>> (BitVec.ofNat 64 (k * 8))) &&& 255#64).toNat)] := by
  simp [wordLeBytes, List.range_succ]

theorem littleEndianNat_wordLeBytes (w : BitVec 64) :
    ∀ k, k ≤ 8 → littleEndianNat (bytesToNats (wordLeBytes w k)) = w.toNat % 2 ^ (8 * k) := by
  intro k
  induction k with
  | zero => intro _; simp [wordLeBytes, bytesToNats, littleEndianNat, Nat.mod_one]
  | succ k ih =>
    intro hk
    rw [wordLeBytes_succ, littleEndianNat_bytesToNats_append, wordLeBytes_length, ih (by omega)]
    simp only [bytesToNats, List.map_cons, List.map_nil, littleEndianNat, Nat.mul_zero,
      Nat.add_zero, Nat.shiftLeft_eq]
    have hsh : ((w >>> (BitVec.ofNat 64 (k * 8))) &&& 255#64).toNat =
        (w.toNat / 2 ^ (8 * k)) % 256 := by
      rw [BitVec.toNat_and, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64),
        show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
    have hbyte : (UInt8.ofNat (((w >>> (BitVec.ofNat 64 (k * 8))) &&& 255#64).toNat)).toNat =
        (w.toNat / 2 ^ (8 * k)) % 256 := by
      rw [hsh]
      change ((w.toNat / 2 ^ (8 * k)) % 256) % 256 = _
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [hbyte, show (256 : Nat) = 2 ^ 8 from rfl, Nat.mod_mod]
    have hmod : w.toNat % 2 ^ (8 * (k + 1)) =
        w.toNat % 2 ^ (8 * k) + ((w.toNat / 2 ^ (8 * k)) % 2 ^ 8) * 2 ^ (8 * k) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.mod_mul, Nat.mul_comm (2 ^ (8 * k))]
    exact hmod.symm

theorem littleEndianNat_wordLeBytes8 (w : BitVec 64) :
    littleEndianNat (bytesToNats (wordLeBytes w 8)) = w.toNat := by
  rw [littleEndianNat_wordLeBytes w 8 (Nat.le_refl 8), Nat.mod_eq_of_lt w.isLt]

theorem encodeBytesU8_wordLeBytes {w : BitVec 64} {rem : Nat}
    (hrem : rem < 8) (hsh : w.toNat >>> (8 * rem) = 1) :
    encodeBytesU8 (wordLeBytes w rem) = w.toNat := by
  unfold encodeBytesU8 encodeBytesNat
  rw [littleEndianNat_wordLeBytes w rem (by omega), bytesToNats_length, wordLeBytes_length]
  change w.toNat % 2 ^ (8 * rem) + (1 <<< (8 * rem)) = w.toNat
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hdiv : w.toNat / 2 ^ (8 * rem) = 1 := by rwa [← Nat.shiftRight_eq_div_pow]
  have hdm := Nat.div_add_mod w.toNat (2 ^ (8 * rem))
  rw [hdiv, Nat.mul_one] at hdm
  omega

/-- Flatten a list of 64-bit limbs into `8 * ws.length` little-endian bytes. -/
def wordsLeBytes : List (BitVec 64) → List UInt8
  | [] => []
  | w :: ws => wordLeBytes w 8 ++ wordsLeBytes ws

theorem wordsLeBytes_nil : wordsLeBytes [] = [] := by rfl

theorem wordsLeBytes_cons (w : BitVec 64) (ws : List (BitVec 64)) :
    wordsLeBytes (w :: ws) = wordLeBytes w 8 ++ wordsLeBytes ws := by rfl

theorem wordsLeBytes_length (ws : List (BitVec 64)) : (wordsLeBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => simp [wordsLeBytes]
  | cons w rest ih =>
    simp only [wordsLeBytes, List.length_append, wordLeBytes_length, ih, List.length_cons]
    omega

theorem wordsLeBytes_append (a b : List (BitVec 64)) :
    wordsLeBytes (a ++ b) = wordsLeBytes a ++ wordsLeBytes b := by
  induction a with
  | nil => rfl
  | cons x rest ih => simp [wordsLeBytes, ih, List.append_assoc]

theorem littleEndianNat_wordsLeBytes (ws : List (BitVec 64)) :
    littleEndianNat (bytesToNats (wordsLeBytes ws)) = limbsVal ws := by
  induction ws with
  | nil => simp [wordsLeBytes, bytesToNats, littleEndianNat, limbsVal_nil]
  | cons w rest ih =>
    simp only [wordsLeBytes, limbsVal_cons]
    rw [littleEndianNat_bytesToNats_append, littleEndianNat_wordLeBytes8, ih, wordLeBytes_length,
      Nat.shiftLeft_eq, Nat.mul_comm]

theorem encodeBytesU8_limbs {ws : List (BitVec 64)} {top : BitVec 64} {rem : Nat}
    (hrem : rem < 8) (hsh : top.toNat >>> (8 * rem) = 1) :
    encodeBytesU8 (wordsLeBytes ws ++ wordLeBytes top rem) = limbsVal (ws ++ [top]) := by
  unfold encodeBytesU8 encodeBytesNat
  rw [littleEndianNat_bytesToNats_append, littleEndianNat_wordsLeBytes,
    littleEndianNat_wordLeBytes top rem (by omega), bytesToNats_length, List.length_append,
    wordsLeBytes_length, wordLeBytes_length, limbsVal_append]
  simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
  have htop : top.toNat % 2 ^ (8 * rem) + 2 ^ (8 * rem) = top.toNat := by
    have hdiv : top.toNat / 2 ^ (8 * rem) = 1 := by rwa [← Nat.shiftRight_eq_div_pow]
    have hdm := Nat.div_add_mod top.toNat (2 ^ (8 * rem))
    rw [hdiv, Nat.mul_one] at hdm; omega
  have hmul : 8 * (8 * ws.length + rem) = 8 * rem + 64 * ws.length := by omega
  change limbsVal ws + ((top.toNat % 2 ^ (8 * rem)) <<< (8 * (8 * ws.length))) +
      (1 <<< (8 * (8 * ws.length + rem))) =
    limbsVal ws + 2 ^ (64 * ws.length) * top.toNat
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hmul, Nat.pow_add, Nat.one_mul,
    show 8 * (8 * ws.length) = 64 * ws.length by omega,
    Nat.add_assoc, ← Nat.add_mul, htop, Nat.mul_comm]

theorem list_dropLast_append_getLast {α : Type} :
    ∀ (l : List α) (h : l ≠ []), l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: rest, _ => by
    have ih := list_dropLast_append_getLast (y :: rest) (List.cons_ne_nil _ _)
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_append,
      List.getLast_cons_cons]
    exact congrArg (x :: ·) ih

theorem sep_eq_target_m2 {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {A B R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ Eq (bs₁.At p) ⋆ B ⋆ R) m) (heq : bs₁ = bs₂) :
    (A ⋆ Eq (bs₂.At p) ⋆ B ⋆ R) m := heq ▸ hm

theorem sizedBytesLen?_limbs_decomp {limbs : List (BitVec 64)} {blen : Nat}
    (hne : limbs ≠ []) (hlast : limbs.getLast? ≠ some 0#64)
    (hlen : sizedBytesLen? (limbsVal limbs) = some blen) :
    blen / 8 = limbs.length - 1 ∧
    (limbs.getLast hne).toNat >>> (8 * (blen % 8)) = 1 := by
  obtain ⟨_, hsh⟩ := nat_shiftRight_eq_one_of_sizedBytesLen? hlen
  have hge := limbsVal_ge_of_last_ne_zero hne hlast
  have hlt := limbsVal_lt_pow limbs
  have hpos : 0 < 2 ^ (8 * blen) := Nat.two_pow_pos _
  have hdiv : limbsVal limbs / 2 ^ (8 * blen) = 1 := by rwa [← Nat.shiftRight_eq_div_pow]
  have hlo : 2 ^ (8 * blen) ≤ limbsVal limbs := by
    have := Nat.div_mul_le_self (limbsVal limbs) (2 ^ (8 * blen))
    rw [hdiv, Nat.one_mul] at this; exact this
  have hhi : limbsVal limbs < 2 ^ (8 * blen + 1) := by
    have h1 := Nat.lt_mul_div_succ (limbsVal limbs) hpos
    rw [hdiv] at h1
    rw [Nat.pow_succ]; omega
  have hpowLt1 : 8 * blen < 64 * limbs.length := by
    by_cases hc : 8 * blen < 64 * limbs.length
    · exact hc
    · have hle : 2 ^ (64 * limbs.length) ≤ 2 ^ (8 * blen) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hpowLt2 : 64 * (limbs.length - 1) < 8 * blen + 1 := by
    by_cases hc : 64 * (limbs.length - 1) < 8 * blen + 1
    · exact hc
    · have hle : 2 ^ (8 * blen + 1) ≤ 2 ^ (64 * (limbs.length - 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hq : blen / 8 = limbs.length - 1 := by omega
  refine ⟨hq, ?_⟩
  have hdecomp : limbs = limbs.dropLast ++ [limbs.getLast hne] :=
    (list_dropLast_append_getLast limbs hne).symm
  have hdlLen : limbs.dropLast.length = limbs.length - 1 := List.length_dropLast
  have h8 : 8 * blen = 64 * limbs.dropLast.length + 8 * (blen % 8) := by omega
  rw [hdecomp, h8, Nat.shiftRight_add, limbsVal_shiftRight_prefix] at hsh
  exact hsh

/-! ## 4. Direct `wp` Callee Helpers for Read-Only Hook Functions -/

theorem roCell64_disjoint_pair {m_ro : Mem 64} {a off v1 v2 : BitVec 64}
    (h1 : RoCell64 m_ro a v1) (h2 : RoCell64 m_ro (a + off) v2)
    (hoffLo : 8 ≤ off.toNat) (hoffHi : off.toNat + 8 ≤ 2 ^ 64) :
    ∃ R0, (cell64 a v1 ⋆ cell64 (a + off) v2 ⋆ R0) m_ro := by
  obtain ⟨R1, h1'⟩ := h1
  obtain ⟨R2, h2'⟩ := h2
  rw [sep_iff] at h1' h2'
  obtain ⟨m1, mr1, hu1, hd1, hm1, _⟩ := h1'
  obtain ⟨m2, mr2, hu2, hd2, hm2, _⟩ := h2'
  have hm1Eq : m1 = (Int.toBytes 8 v1.toInt).At a := hm1.symm
  have hm2Eq : m2 = (Int.toBytes 8 v2.toInt).At (a + off) := hm2.symm
  have hdisj12 : m1.inter m2 = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
    intro addr hmem
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hmem
    obtain ⟨ha, hb⟩ := hmem
    rw [hm1Eq] at ha; rw [hm2Eq] at hb
    have h1m := (mem_At_iff _ _ _).mp ha
    have h2m := (mem_At_iff _ _ _).mp hb
    rw [Int.toBytes_length] at h1m h2m
    obtain ⟨k1, hk1, heq1⟩ := h1m
    obtain ⟨k2, hk2, heq2⟩ := h2m
    have hd1' : addr - a = BitVec.ofNat 64 k1 := by
      rw [heq1, BitVec.add_comm, BitVec.add_sub_cancel]
    have hd2' : addr - a = off + BitVec.ofNat 64 k2 := by
      rw [heq2, BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel]
    rw [hd1'] at hd2'
    have htn := congrArg BitVec.toNat hd2'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
    omega
  have hsub : ∀ (addr : BitVec 64) (v : UInt8), m2[addr]? = some v → mr1[addr]? = some v := by
    intro addr v hv
    have hmem2 : addr ∈ m2 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hv]; rfl)
    have hnotmr2 : addr ∉ mr2 := by
      intro hin
      have hmemI : addr ∈ m2.inter mr2 := by
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem2, hin⟩
      rw [hd2] at hmemI; exact Std.ExtHashMap.not_mem_empty hmemI
    have hmr2None : mr2[addr]? = none := Std.ExtHashMap.getElem?_eq_none hnotmr2
    have hget : (m1.union mr1)[addr]? = some v := by
      rw [hu1, ← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, hmr2None, hv]; rfl
    have hnotm1 : addr ∉ m1 := by
      intro hin
      have hmemI : addr ∈ m1.inter m2 := by
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hin, hmem2⟩
      rw [hdisj12] at hmemI
      exact Std.ExtHashMap.not_mem_empty hmemI
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union_of_not_mem_left hnotm1] at hget
    exact hget
  let mrRem : Mem 64 := mr1.filter (fun addr _ => !m2.contains addr)
  have hdm2Rem : m2.inter mrRem = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
    intro addr hmem
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hmem
    obtain ⟨ha, hb⟩ := hmem
    have hca : m2.contains addr = true := Std.ExtHashMap.contains_iff_mem.mpr ha
    have hfb : mrRem[addr]? = none := by simp [mrRem, hca]
    have hsome := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hb
    rw [hfb] at hsome; cases hsome
  have hmr1Eq : m2.union mrRem = mr1 := by
    apply Std.ExtHashMap.ext_getElem?
    intro addr
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    cases hv : m2[addr]? with
    | some v =>
      have hca : m2.contains addr = true :=
        Std.ExtHashMap.contains_iff_mem.mpr
          (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hv]; rfl))
      have hfb : mrRem[addr]? = none := by simp [mrRem, hca]
      rw [hfb]; exact (hsub addr v hv).symm
    | none =>
      have hca : m2.contains addr = false := by
        cases hc : m2.contains addr with
        | false => rfl
        | true =>
          have hmem := Std.ExtHashMap.contains_iff_mem.mp hc
          have hsome := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem
          rw [hv] at hsome; cases hsome
      have hfb : mrRem[addr]? = mr1[addr]? := by
        have h1 : mrRem[addr]? = Option.filter (fun _ => true) mr1[addr]? := by simp [mrRem, hca]
        rw [h1]; cases mr1[addr]? <;> rfl
      rw [hfb]; cases mr1[addr]? <;> rfl
  refine ⟨Eq mrRem, ?_⟩
  rw [sep_assoc]
  exact sep_iff.mpr ⟨m1, mr1, hu1, hd1, hm1,
    sep_iff.mpr ⟨m2, mrRem, hmr1Eq, hdm2Rem, hm2, rfl⟩⟩

theorem wp_call_ro_is_scalar {Γ : Env} (h : Γ.Has "lk_ro_is_scalar" lkRoIsScalarSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (if (a.val &&& 1#64) == 1#64 then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_is_scalar" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  apply wp_call_of_spec; apply h; exact hk

theorem wp_call_ro_is_ptr {Γ : Env} (h : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (if a.val != 0#64 && (a.val &&& 1#64) == 0#64 then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  apply wp_call_of_spec; apply h; exact hk

theorem wp_call_ro_obj_tag_ptr {Γ : Env} (h : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {hdr : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hne : a.val ≠ 0#64) (hev : (a.val &&& 1#64) = 0#64)
    (hc : RoCell64 m_ro a.val hdr) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (hdrTag hdr, ())) m) :
    wp Γ Q X (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  obtain ⟨R', hR'⟩ := roCell64_lift hc hm
  apply wp_call_of_spec; apply h
  exact .inr (.inr ⟨hdr, R', hne, hev, hR', hk⟩)

theorem wp_call_ro_obj_tag_scalar {Γ : Env} (h : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hs : (a.val &&& 1#64) = 1#64)
    (hk : wp Γ Q X (k ((a.val >>> (1 : BitVec 64)).setWidth 32, ())) m) :
    wp Γ Q X (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact .inl ⟨hs, hk⟩

theorem wp_call_ro_ctor_get {Γ : Env} (h : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {idx : Arg Val i32} {v : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : RoCell64 m_ro (a.val + 8#64 + (idx.val.setWidth 64 <<< (3 : BitVec 64))) v)
    (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64]) (a, idx, ()) k) m := by
  obtain ⟨R', hR'⟩ := roCell64_lift hc hm
  apply wp_call_of_spec; apply h
  exact ⟨v, R', hR', hk⟩

theorem wp_call_ro_ctor_get_u8 {Γ : Env} (h : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {off : Arg Val i32} {b : BitVec 8}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hc : RoCell8 m_ro (a.val + 8#64 + off.val.setWidth 64) b)
    (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k (b.setWidth 32, ())) m) :
    wp Γ Q X (.call "lk_ro_ctor_get_u8" (as := [i64, i32]) (bs := [i32]) (a, off, ()) k) m := by
  obtain ⟨R', hR'⟩ := roCell8_lift hc hm
  apply wp_call_of_spec; apply h
  exact ⟨b, R', hR', hk⟩

theorem wp_call_ro_name_hash {Γ : Env} (h : Γ.Has "lk_ro_name_hash" lkRoNameHashSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {nm : RoNameVal} {k : Tup Val [i64] → Expr Val Cont rs}
    (hnm : RoName m_ro a.val nm) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (nm.hash, ())) m) :
    wp Γ Q X (.call "lk_ro_name_hash" (as := [i64]) (bs := [i64]) (a, ()) k) m := by
  rcases roName_hash_cell hnm with ⟨rfl, ha1⟩ | ⟨hne, hev, hc⟩
  · apply wp_call_of_spec; apply h
    exact .inl ⟨ha1, hk⟩
  · obtain ⟨R', hR'⟩ := roCell64_lift hc hm
    apply wp_call_of_spec; apply h
    exact .inr (.inr ⟨nm.hash, R', hne, hev, hR', hk⟩)

theorem wp_call_ro_expr_data {Γ : Env} (h : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {tag numObjs : BitVec 32} {d : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hh : RoExprHdr m_ro a.val tag numObjs d) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (d, ())) m) :
    wp Γ Q X (.call "lk_ro_expr_data" (as := [i64]) (bs := [i64]) (a, ()) k) m := by
  obtain ⟨hdr, hne, hev, _, hno, hc1, hc2⟩ := hh
  let off : BitVec 64 := 8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64))
  have hsh : (numObjs.setWidth 64 <<< (3 : BitVec 64)).toNat = numObjs.toNat * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have := numObjs.isLt
    have h3 : (3 : BitVec 64).toNat = 3 := rfl
    rw [h3, Nat.mod_eq_of_lt (by omega : numObjs.toNat < 2 ^ 64), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hoffNat : off.toNat = 8 + numObjs.toNat * 8 := by
    change (8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64))).toNat = _
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, hsh]
    have := numObjs.isLt; exact Nat.mod_eq_of_lt (by omega)
  have hc2' : RoCell64 m_ro (a.val + off) d := by
    change RoCell64 m_ro (a.val + (8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64)))) d
    rwa [← BitVec.add_assoc]
  obtain ⟨R0, hR0⟩ := roCell64_disjoint_pair hc1 hc2' (by omega) (by have := numObjs.isLt; omega)
  have hR0' : (cell64 a.val hdr ⋆
      cell64 (a.val + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) d ⋆ R0) m_ro := by
    rw [hno, BitVec.add_assoc]; exact hR0
  have hlift := ro_lift hR0' hm
  apply wp_call_of_spec; apply h
  exact ⟨hdr, d, R0 ⋆ F, hne, hev, by sep_ac hlift, hk⟩

theorem wp_load_ro64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m_ro m : Mem 64} {F : Mem 64 → Prop} {a : Arg Val i64} {v : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hc : RoCell64 m_ro a.val v) (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := by
  obtain ⟨R', hR'⟩ := roCell64_lift hc hm
  exact wp_load_cell64 hR' hk

theorem wp_load_ro32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m_ro m : Mem 64} {F : Mem 64 → Prop} {a : Arg Val i64} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont rs}
    (hc : RoCell32 m_ro a.val v) (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  obtain ⟨R', hR'⟩ := roCell32_lift hc hm
  exact wp_load_cell (t := i32) (by decide) hR' hk

theorem wp_load_ro8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m_ro m : Mem 64} {F : Mem 64 → Prop} {a : Arg Val i64} {v : BitVec 8}
    {k : BitVec 8 → Expr Val Cont rs}
    (hc : RoCell8 m_ro a.val v) (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i8 a k) m := by
  obtain ⟨R', hR'⟩ := roCell8_lift hc hm
  exact wp_load_cell (t := i8) (by decide) hR' hk

theorem mpz_size_pos_props {mpSize : BitVec 32} (hpos : mpSize.sle 0#32 = false) :
    1 ≤ mpSize.toNat ∧ mpSize.toNat < 2 ^ 31 ∧
    mpSize.signExtend 64 = mpSize.setWidth 64 ∧
    (mpSize - 1#32).setWidth 64 <<< (3 : BitVec 64) =
      BitVec.ofNat 64 ((mpSize.toNat - 1) * 8) := by
  have hgt : 0 < mpSize.toInt := by unfold BitVec.sle at hpos; simp at hpos; exact hpos
  have hlt : mpSize.toNat < 2 ^ 31 := by
    have hti := mpSize.toInt_eq_toNat_cond
    by_cases h : 2 * mpSize.toNat < 2 ^ 32
    · omega
    · simp [h] at hti; have := mpSize.isLt; omega
  have hge1 : 1 ≤ mpSize.toNat := by
    have hti := mpSize.toInt_eq_toNat_cond
    have h : 2 * mpSize.toNat < 2 ^ 32 := by omega
    simp [h] at hti; omega
  have hse : mpSize.signExtend 64 = mpSize.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
    have hmsb : mpSize.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
    simp [hmsb]
  have hsub : (mpSize - 1#32).toNat = mpSize.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hge1)]; rfl
  have hsh : (mpSize - 1#32).setWidth 64 <<< (3 : BitVec 64) =
      BitVec.ofNat 64 ((mpSize.toNat - 1) * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hsub,
      BitVec.toNat_ofNat, show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : mpSize.toNat - 1 < 2 ^ 64)]
  exact ⟨hge1, hlt, hse, hsh⟩

theorem wp_call_ro_mpz_valid_roNat {Γ : Env} (h : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {hdr : BitVec 64} {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64}
    {limbs : List (BitVec 64)} {k : Tup Val [i32] → Expr Val Cont rs}
    (hne : a.val ≠ 0#64) (hev : (a.val &&& 1#64) = 0#64)
    (htag : hdrTag hdr = 250#32) (hpos : mpSize.sle 0#32 = false)
    (hall : mpAlloc.slt mpSize = false) (hdne : mpD ≠ 0#64)
    (hlen : limbs.length = mpSize.toNat) (hlast : limbs.getLast? ≠ some 0#64)
    (hmpz : RoMpz m_ro a.val hdr mpAlloc mpSize mpD)
    (harr : RoArray64 m_ro mpD limbs)
    (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (1#32, ())) m) :
    wp Γ Q X (.call "lk_ro_mpz_valid" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  obtain ⟨hge1, _, _, hsh⟩ := mpz_size_pos_props hpos
  have hi : mpSize.toNat - 1 < limbs.length := by omega
  let top := limbs[mpSize.toNat - 1]'hi
  have htopNe : top ≠ 0#64 := by
    intro h0
    have hgl : limbs.getLast? = some top := by
      rw [List.getLast?_eq_getElem?]
      simp [top, hlen]
    rw [h0] at hgl; exact hlast hgl
  have hcell : RoCell64 m_ro (mpD + ((mpSize - 1#32).setWidth 64 <<< (3 : BitVec 64))) top := by
    rw [hsh]; exact roArray64_cell64 harr hi
  apply wp_call_of_spec; apply h
  refine .inr (.inr (.inr (.inr ⟨m_ro, hdr, mpAlloc, mpSize, mpD, top, F,
    hne, hev, hm, hmpz, hcell, htag, hpos, hall, hdne, ?_⟩)))
  simp only [beq_false_of_ne htopNe, Bool.false_eq_true, ↓reduceIte]
  exact hk

theorem wp_call_ro_nat_eq {Γ : Env} (h : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b : Arg Val i64} {na nb : Nat} {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoNat m_ro a.val na) (hb : RoNat m_ro b.val nb) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (if na == nb then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_nat_eq" (as := [i64, i64]) (bs := [i32]) (a, b, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, na, nb, F, ha, hb, hm, hk⟩

theorem wp_call_ro_string_eq {Γ : Env} (h : Γ.Has "lk_ro_string_eq" lkRoStringEqSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b : Arg Val i64} {sa sb : List UInt8} {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoString m_ro a.val sa) (hb : RoString m_ro b.val sb) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (if sa == sb then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_string_eq" (as := [i64, i64]) (bs := [i32]) (a, b, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, sa, sb, F, ha, hb, hm, hk⟩

theorem wp_call_ro_name_eq {Γ : Env} (h : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b : Arg Val i64} {na nb : RoNameVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoName m_ro a.val na) (hb : RoName m_ro b.val nb) (hm : (Eq m_ro ⋆ F) m)
    (hk : ∀ r : BitVec 32, (r = 1#32 → na = nb) →
      (na.depth ≤ 64 → nb.depth ≤ 64 → (r = 1#32 ↔ na = nb)) →
      (r = 0#32 ∨ r = 1#32) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call "lk_ro_name_eq" (as := [i64, i64]) (bs := [i32]) (a, b, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, na, nb, F, ha, hb, hm, hk⟩

theorem wp_call_ro_list_name_eq {Γ : Env} (h : Γ.Has "lk_ro_list_name_eq" lkRoListNameEqSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b : Arg Val i64} {la lb : List RoNameVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoListName m_ro a.val la) (hb : RoListName m_ro b.val lb) (hm : (Eq m_ro ⋆ F) m)
    (hk : ∀ r : BitVec 32, (r = 1#32 → la = lb) → (r = 0#32 ∨ r = 1#32) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call "lk_ro_list_name_eq" (as := [i64, i64]) (bs := [i32]) (a, b, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, la, lb, F, ha, hb, hm, hk⟩

theorem wp_call_ro_lit_eq {Γ : Env} (h : Γ.Has "lk_ro_lit_eq" lkRoLitEqSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b : Arg Val i64} {la lb : RoLitVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoLit m_ro a.val la) (hb : RoLit m_ro b.val lb) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (if la == lb then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_lit_eq" (as := [i64, i64]) (bs := [i32]) (a, b, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, la, lb, F, ha, hb, hm, hk⟩

theorem wp_call_ro_expr_eq {Γ : Env} (h : Γ.Has "lk_ro_expr_eq" lkRoExprEqSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b wl : Arg Val i64} {ea eb : RoExprVal}
    {pairsPtr capPairs maxSteps : BitVec 64} {ws : List (BitVec 64)}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoExpr m_ro a.val ea) (hb : RoExpr m_ro b.val eb)
    (hwl : wl.val ≠ 0#64) (hwsL : ws.length = 2 * capPairs.toNat)
    (hcap : 16 * capPairs.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ worklistMem wl.val pairsPtr capPairs maxSteps ws ⋆ F) m)
    (hk : ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length → (r = 1#32 → ea = eb) → (r = 0#32 ∨ r = 1#32) →
      (Eq m_ro ⋆ worklistMem wl.val pairsPtr capPairs maxSteps ws' ⋆ F) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_expr_eq" (as := [i64, i64, i64]) (bs := [i32]) (a, b, wl, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, ea, eb, pairsPtr, capPairs, maxSteps, ws, F, ha, hb,
    fun h0 => absurd h0 hwl, fun _ => ⟨hwsL, hcap, hm, hk⟩⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
