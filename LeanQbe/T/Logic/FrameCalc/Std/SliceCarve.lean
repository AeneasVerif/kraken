/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
public import LeanQbe.T.Wasm.Contract
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `framecalc` standard module: `SliceCarve`

Generic N-slice fixed-stride `region` carving/collapsing and `WasmMemInv` linear-memory window
focus/re-merge combinators (`<= std3`):
* `array32Slices` / `array64Slices` with `region_carve_array32_n`, `array32Slices_collapse_region`,
  `region_carve_array64_n`, `array64Slices_collapse_region`, plus concrete 7-slice / 6-slice+tail
  workspace helpers (`region_carve_array32_7`, `region_collapse_array32_6_tail`,
  `region_collapse_array32_7`).
* Generic 3-way `region` window carve/merge (`region_carve_window_bytes`,
  `region_merge_window_bytes`).
* `WasmMemInv` window carving and re-merging for `bytes`, `array (t := i32)`, and `array64`
  (`wasmMemInv_carve_bytes`, `wasmMemInv_merge_bytes`, `wasmMemInv_carve_array32`,
  `wasmMemInv_merge_array32`, `wasmMemInv_carve_array64`, `wasmMemInv_merge_array64`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.FC.SliceCarve

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Wasm

/-! ## 1. Generic N-Slice Fixed-Stride `array (t := i32)` & `array64` Carve / Collapse -/

/-- Sep-star of `k` contiguous `cnt`-word `i32` slices starting at `base`. -/
@[expose] public def array32Slices (base : BitVec 64) (cnt : Nat) :
    List (List (BitVec 32)) → Mem 64 → Prop
  | [] => emp
  | ws :: rest =>
    array (t := i32) base ws ⋆ array32Slices (base + BitVec.ofNat 64 (4 * cnt)) cnt rest

@[simp] public theorem array32Slices_nil (base : BitVec 64) (cnt : Nat) :
    array32Slices base cnt [] = emp := rfl

@[simp] public theorem array32Slices_cons (base : BitVec 64) (cnt : Nat)
    (ws : List (BitVec 32)) (rest : List (List (BitVec 32))) :
    array32Slices base cnt (ws :: rest) =
      (array (t := i32) base ws ⋆
        array32Slices (base + BitVec.ofNat 64 (4 * cnt)) cnt rest) := rfl

public theorem region_carve_array32_n {p : BitVec 64} {k cnt rem : Nat}
    (h : k * (4 * cnt) ≤ rem) (hrem : rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ wss : List (List (BitVec 32)),
      wss.length = k ∧ (∀ ws ∈ wss, ws.length = cnt) ∧
      (array32Slices p cnt wss ⋆
        region (p + BitVec.ofNat 64 (k * (4 * cnt))) (rem - k * (4 * cnt)) ⋆ R) m := by
  induction k generalizing p rem R with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    simp only [array32Slices_nil, Nat.zero_mul, Nat.sub_zero, ptr_add_zero]
    rw [emp_sep]
    exact hm
  | succ k ih =>
    have hmul : (k + 1) * (4 * cnt) = 4 * cnt + k * (4 * cnt) := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hstep : 4 * cnt ≤ rem := by omega
    obtain ⟨ws, hws, hm1⟩ := region_carve_array32_frame hstep hrem hm
    have hk_rem : k * (4 * cnt) ≤ rem - 4 * cnt := by omega
    obtain ⟨rest, hrest_len, hrest_mem, hm2⟩ := ih hk_rem (by omega) hm1
    refine ⟨ws :: rest, by simp [hrest_len], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | htail
      · exact hws
      · exact hrest_mem w htail
    · have hptr : p + BitVec.ofNat 64 (4 * cnt) + BitVec.ofNat 64 (k * (4 * cnt)) =
          p + BitVec.ofNat 64 ((k + 1) * (4 * cnt)) := by
        rw [ptr_add_ofNat_assoc, hmul]
      have hsub : rem - 4 * cnt - k * (4 * cnt) = rem - (k + 1) * (4 * cnt) := by
        rw [Nat.sub_sub, hmul]
      rw [hptr, hsub] at hm2
      simp only [array32Slices_cons]
      framecalc using hm2

public theorem array32Slices_collapse_region {p : BitVec 64} {cnt rem : Nat}
    {wss : List (List (BitVec 32))}
    (hlens : ∀ ws ∈ wss, ws.length = cnt)
    (hfit : wss.length * (4 * cnt) + rem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array32Slices p cnt wss ⋆
      region (p + BitVec.ofNat 64 (wss.length * (4 * cnt))) rem ⋆ R) m) :
    (region p (wss.length * (4 * cnt) + rem) ⋆ R) m := by
  induction wss generalizing p R with
  | nil =>
    simp only [array32Slices_nil, List.length_nil, Nat.zero_mul, Nat.zero_add, ptr_add_zero] at hm ⊢
    rwa [emp_sep] at hm
  | cons ws rest ih =>
    simp only [array32Slices_cons, List.length_cons] at hm hfit ⊢
    have hws_len : ws.length = cnt := hlens ws (.head _)
    have hrest_lens : ∀ w ∈ rest, w.length = cnt := fun w hw => hlens w (.tail _ hw)
    have hmul : (rest.length + 1) * (4 * cnt) = 4 * cnt + rest.length * (4 * cnt) := by
      rw [Nat.succ_mul]; omega
    have hptr : p + BitVec.ofNat 64 ((rest.length + 1) * (4 * cnt)) =
        p + BitVec.ofNat 64 (4 * cnt) + BitVec.ofNat 64 (rest.length * (4 * cnt)) := by
      rw [hmul, ← ptr_add_ofNat_assoc]
    rw [hptr] at hm
    have hmA : (array (t := i32) p ws ⋆
        (array32Slices (p + BitVec.ofNat 64 (4 * cnt)) cnt rest ⋆
          region (p + BitVec.ofNat 64 (4 * cnt) + BitVec.ofNat 64 (rest.length * (4 * cnt))) rem ⋆
          R)) m := by
      framecalc using hm
    have hmB : (region p (4 * cnt) ⋆
        (array32Slices (p + BitVec.ofNat 64 (4 * cnt)) cnt rest ⋆
          region (p + BitVec.ofNat 64 (4 * cnt) + BitVec.ofNat 64 (rest.length * (4 * cnt))) rem ⋆
          R)) m :=
      sep_mono (fun _ h => array_i32_to_region_len hws_len (by omega) h) hmA
    have hmC : (array32Slices (p + BitVec.ofNat 64 (4 * cnt)) cnt rest ⋆
        region (p + BitVec.ofNat 64 (4 * cnt) + BitVec.ofNat 64 (rest.length * (4 * cnt))) rem ⋆
        (region p (4 * cnt) ⋆ R)) m := by
      framecalc using hmB
    have hmD := ih hrest_lens (by omega) hmC
    have hmE : ((region p (4 * cnt) ⋆
        region (p + BitVec.ofNat 64 (4 * cnt)) (rest.length * (4 * cnt) + rem)) ⋆ R) m := by
      framecalc using hmD
    rw [region_merge_of_sum rfl (by omega : 4 * cnt + (rest.length * (4 * cnt) + rem) =
      (rest.length + 1) * (4 * cnt) + rem) (by omega)] at hmE
    exact hmE

/-- Sep-star of `k` contiguous `cnt`-word `i64` slices starting at `base`. -/
@[expose] public def array64Slices (base : BitVec 64) (cnt : Nat) :
    List (List (BitVec 64)) → Mem 64 → Prop
  | [] => emp
  | ws :: rest =>
    array64 base ws ⋆ array64Slices (base + BitVec.ofNat 64 (8 * cnt)) cnt rest

@[simp] public theorem array64Slices_nil (base : BitVec 64) (cnt : Nat) :
    array64Slices base cnt [] = emp := rfl

@[simp] public theorem array64Slices_cons (base : BitVec 64) (cnt : Nat)
    (ws : List (BitVec 64)) (rest : List (List (BitVec 64))) :
    array64Slices base cnt (ws :: rest) =
      (array64 base ws ⋆ array64Slices (base + BitVec.ofNat 64 (8 * cnt)) cnt rest) := rfl

public theorem region_carve_array64_n {p : BitVec 64} {k cnt rem : Nat}
    (h : k * (8 * cnt) ≤ rem) (hrem : rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ wss : List (List (BitVec 64)),
      wss.length = k ∧ (∀ ws ∈ wss, ws.length = cnt) ∧
      (array64Slices p cnt wss ⋆
        region (p + BitVec.ofNat 64 (k * (8 * cnt))) (rem - k * (8 * cnt)) ⋆ R) m := by
  induction k generalizing p rem R with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    simp only [array64Slices_nil, Nat.zero_mul, Nat.sub_zero, ptr_add_zero]
    rw [emp_sep]
    exact hm
  | succ k ih =>
    have hmul : (k + 1) * (8 * cnt) = 8 * cnt + k * (8 * cnt) := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hstep : 8 * cnt ≤ rem := by omega
    obtain ⟨ws, hws, hm1⟩ := region_carve_array64_frame hstep hrem hm
    have hk_rem : k * (8 * cnt) ≤ rem - 8 * cnt := by omega
    obtain ⟨rest, hrest_len, hrest_mem, hm2⟩ := ih hk_rem (by omega) hm1
    refine ⟨ws :: rest, by simp [hrest_len], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | htail
      · exact hws
      · exact hrest_mem w htail
    · have hptr : p + BitVec.ofNat 64 (8 * cnt) + BitVec.ofNat 64 (k * (8 * cnt)) =
          p + BitVec.ofNat 64 ((k + 1) * (8 * cnt)) := by
        rw [ptr_add_ofNat_assoc, hmul]
      have hsub : rem - 8 * cnt - k * (8 * cnt) = rem - (k + 1) * (8 * cnt) := by
        rw [Nat.sub_sub, hmul]
      rw [hptr, hsub] at hm2
      simp only [array64Slices_cons]
      framecalc using hm2

public theorem array64Slices_collapse_region {p : BitVec 64} {cnt rem : Nat}
    {wss : List (List (BitVec 64))}
    (hlens : ∀ ws ∈ wss, ws.length = cnt)
    (hfit : wss.length * (8 * cnt) + rem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64Slices p cnt wss ⋆
      region (p + BitVec.ofNat 64 (wss.length * (8 * cnt))) rem ⋆ R) m) :
    (region p (wss.length * (8 * cnt) + rem) ⋆ R) m := by
  induction wss generalizing p R with
  | nil =>
    simp only [array64Slices_nil, List.length_nil, Nat.zero_mul, Nat.zero_add, ptr_add_zero] at hm ⊢
    rwa [emp_sep] at hm
  | cons ws rest ih =>
    simp only [array64Slices_cons, List.length_cons] at hm hfit ⊢
    have hws_len : ws.length = cnt := hlens ws (.head _)
    have hrest_lens : ∀ w ∈ rest, w.length = cnt := fun w hw => hlens w (.tail _ hw)
    have hmul : (rest.length + 1) * (8 * cnt) = 8 * cnt + rest.length * (8 * cnt) := by
      rw [Nat.succ_mul]; omega
    have hptr : p + BitVec.ofNat 64 ((rest.length + 1) * (8 * cnt)) =
        p + BitVec.ofNat 64 (8 * cnt) + BitVec.ofNat 64 (rest.length * (8 * cnt)) := by
      rw [hmul, ← ptr_add_ofNat_assoc]
    rw [hptr] at hm
    have hmA : (array64 p ws ⋆
        (array64Slices (p + BitVec.ofNat 64 (8 * cnt)) cnt rest ⋆
          region (p + BitVec.ofNat 64 (8 * cnt) + BitVec.ofNat 64 (rest.length * (8 * cnt))) rem ⋆
          R)) m := by
      framecalc using hm
    have hmB : (region p (8 * cnt) ⋆
        (array64Slices (p + BitVec.ofNat 64 (8 * cnt)) cnt rest ⋆
          region (p + BitVec.ofNat 64 (8 * cnt) + BitVec.ofNat 64 (rest.length * (8 * cnt))) rem ⋆
          R)) m :=
      sep_mono (fun _ h => array64_to_region_len hws_len (by omega) h) hmA
    have hmC : (array64Slices (p + BitVec.ofNat 64 (8 * cnt)) cnt rest ⋆
        region (p + BitVec.ofNat 64 (8 * cnt) + BitVec.ofNat 64 (rest.length * (8 * cnt))) rem ⋆
        (region p (8 * cnt) ⋆ R)) m := by
      framecalc using hmB
    have hmD := ih hrest_lens (by omega) hmC
    have hmE : ((region p (8 * cnt) ⋆
        region (p + BitVec.ofNat 64 (8 * cnt)) (rest.length * (8 * cnt) + rem)) ⋆ R) m := by
      framecalc using hmD
    rw [region_merge_of_sum rfl (by omega : 8 * cnt + (rest.length * (8 * cnt) + rem) =
      (rest.length + 1) * (8 * cnt) + rem) (by omega)] at hmE
    exact hmE

/-! ## 2. Concrete 7-Slice Workspace Carve & 6-Slice+Tail / 7-Slice Collapse Helpers -/

public theorem region_carve_array32_7 {p : BitVec 64} {cnt rem : Nat}
    (h : 7 * (4 * cnt) ≤ rem) (hrem : rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 w5 w6 : List (BitVec 32),
      w0.length = cnt ∧ w1.length = cnt ∧ w2.length = cnt ∧ w3.length = cnt ∧
      w4.length = cnt ∧ w5.length = cnt ∧ w6.length = cnt ∧
      (array (t := i32) p w0 ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * cnt)) w1 ⋆
        array (t := i32) (p + BitVec.ofNat 64 (2 * (4 * cnt))) w2 ⋆
        array (t := i32) (p + BitVec.ofNat 64 (3 * (4 * cnt))) w3 ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (4 * cnt))) w4 ⋆
        array (t := i32) (p + BitVec.ofNat 64 (5 * (4 * cnt))) w5 ⋆
        array (t := i32) (p + BitVec.ofNat 64 (6 * (4 * cnt))) w6 ⋆
        region (p + BitVec.ofNat 64 (7 * (4 * cnt))) (rem - 7 * (4 * cnt)) ⋆ R) m := by
  obtain ⟨wss, hlen, hmem, hmS⟩ := region_carve_array32_n (k := 7) h hrem hm
  rcases wss with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  refine ⟨w0, w1, w2, w3, w4, w5, w6,
    hmem w0 (by simp), hmem w1 (by simp), hmem w2 (by simp), hmem w3 (by simp),
    hmem w4 (by simp), hmem w5 (by simp), hmem w6 (by simp), ?_⟩
  simp only [array32Slices_cons, array32Slices_nil, ptr_add_ofNat_assoc] at hmS
  have hp2 : 4 * cnt + 4 * cnt = 2 * (4 * cnt) := by omega
  have hp3 : 2 * (4 * cnt) + 4 * cnt = 3 * (4 * cnt) := by omega
  have hp4 : 3 * (4 * cnt) + 4 * cnt = 4 * (4 * cnt) := by omega
  have hp5 : 4 * (4 * cnt) + 4 * cnt = 5 * (4 * cnt) := by omega
  have hp6 : 5 * (4 * cnt) + 4 * cnt = 6 * (4 * cnt) := by omega
  rw [hp2, hp3, hp4, hp5, hp6] at hmS
  framecalc using hmS

public theorem region_collapse_array32_6_tail {p : BitVec 64} {cnt tailRem : Nat}
    {w1 w2 w3 w4 w5 w6 : List (BitVec 32)}
    (h1 : w1.length = cnt) (h2 : w2.length = cnt) (h3 : w3.length = cnt)
    (h4 : w4.length = cnt) (h5 : w5.length = cnt) (h6 : w6.length = cnt)
    (hfit : 6 * (4 * cnt) + tailRem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) (p + BitVec.ofNat 64 (4 * cnt)) w1 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (2 * (4 * cnt))) w2 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (3 * (4 * cnt))) w3 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (4 * (4 * cnt))) w4 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (5 * (4 * cnt))) w5 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (6 * (4 * cnt))) w6 ⋆
      region (p + BitVec.ofNat 64 (7 * (4 * cnt))) tailRem ⋆ R) m) :
    (region (p + BitVec.ofNat 64 (4 * cnt)) (6 * (4 * cnt) + tailRem) ⋆ R) m := by
  let q := p + BitVec.ofNat 64 (4 * cnt)
  have hlens : ∀ ws ∈ [w1, w2, w3, w4, w5, w6], ws.length = cnt := by
    intro ws hws
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hws
    rcases hws with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hmS : (array32Slices q cnt [w1, w2, w3, w4, w5, w6] ⋆
      region (q + BitVec.ofNat 64 (6 * (4 * cnt))) tailRem ⋆ R) m := by
    simp only [q, array32Slices_cons, array32Slices_nil, ptr_add_ofNat_assoc]
    have hp2 : 4 * cnt + 4 * cnt = 2 * (4 * cnt) := by omega
    have hp3 : 2 * (4 * cnt) + 4 * cnt = 3 * (4 * cnt) := by omega
    have hp4 : 3 * (4 * cnt) + 4 * cnt = 4 * (4 * cnt) := by omega
    have hp5 : 4 * (4 * cnt) + 4 * cnt = 5 * (4 * cnt) := by omega
    have hp6 : 5 * (4 * cnt) + 4 * cnt = 6 * (4 * cnt) := by omega
    have hp7 : 4 * cnt + 6 * (4 * cnt) = 7 * (4 * cnt) := by omega
    rw [hp2, hp3, hp4, hp5, hp6, hp7]
    framecalc using hm
  exact array32Slices_collapse_region (wss := [w1, w2, w3, w4, w5, w6]) hlens hfit hmS

public theorem region_collapse_array32_7 {p : BitVec 64} {cnt tailRem : Nat}
    {w0 w1 w2 w3 w4 w5 w6 : List (BitVec 32)}
    (h0 : w0.length = cnt) (h1 : w1.length = cnt) (h2 : w2.length = cnt) (h3 : w3.length = cnt)
    (h4 : w4.length = cnt) (h5 : w5.length = cnt) (h6 : w6.length = cnt)
    (hfit : 7 * (4 * cnt) + tailRem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) p w0 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (4 * cnt)) w1 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (2 * (4 * cnt))) w2 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (3 * (4 * cnt))) w3 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (4 * (4 * cnt))) w4 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (5 * (4 * cnt))) w5 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (6 * (4 * cnt))) w6 ⋆
      region (p + BitVec.ofNat 64 (7 * (4 * cnt))) tailRem ⋆ R) m) :
    (region p (7 * (4 * cnt) + tailRem) ⋆ R) m := by
  have hlens : ∀ ws ∈ [w0, w1, w2, w3, w4, w5, w6], ws.length = cnt := by
    intro ws hws
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hws
    rcases hws with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hmS : (array32Slices p cnt [w0, w1, w2, w3, w4, w5, w6] ⋆
      region (p + BitVec.ofNat 64 (7 * (4 * cnt))) tailRem ⋆ R) m := by
    simp only [array32Slices_cons, array32Slices_nil, ptr_add_ofNat_assoc]
    have hp2 : 4 * cnt + 4 * cnt = 2 * (4 * cnt) := by omega
    have hp3 : 2 * (4 * cnt) + 4 * cnt = 3 * (4 * cnt) := by omega
    have hp4 : 3 * (4 * cnt) + 4 * cnt = 4 * (4 * cnt) := by omega
    have hp5 : 4 * (4 * cnt) + 4 * cnt = 5 * (4 * cnt) := by omega
    have hp6 : 5 * (4 * cnt) + 4 * cnt = 6 * (4 * cnt) := by omega
    rw [hp2, hp3, hp4, hp5, hp6]
    framecalc using hm
  exact array32Slices_collapse_region (wss := [w0, w1, w2, w3, w4, w5, w6]) hlens hfit hmS

/-! ## 3. Generic 3-Way `region` & `WasmMemInv` Window Carving / Re-Merging -/

/-- Carve a `[off, off + len)` `region` window out of `(region base cap ⋆ R) m`. -/
public theorem region_carve_window {base : BitVec 64} {off len cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + len ≤ cap) (hcap : cap ≤ 2 ^ 64)
    (hm : (region base cap ⋆ R) m) :
    (region (base + BitVec.ofNat 64 off) len ⋆
      (region base off ⋆
        region (base + BitVec.ofNat 64 (off + len)) (cap - (off + len)) ⋆ R)) m := by
  rw [region_split_eq (n1 := off) (n2 := cap - off) (by omega) hcap,
    region_split_eq (a := base + BitVec.ofNat 64 off) (n1 := len)
      (n2 := cap - (off + len)) (by omega) (by omega),
    ptr_add_ofNat_assoc] at hm
  framecalc using hm

/-- Re-merge a `[off, off + len)` `region` window back into `(region base cap ⋆ R) m`. -/
public theorem region_merge_window {base : BitVec 64} {off len cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + len ≤ cap) (hcap : cap ≤ 2 ^ 64)
    (hm : (region (base + BitVec.ofNat 64 off) len ⋆
      (region base off ⋆
        region (base + BitVec.ofNat 64 (off + len)) (cap - (off + len)) ⋆ R)) m) :
    (region base cap ⋆ R) m := by
  have hm1 : ((region (base + BitVec.ofNat 64 off) len ⋆
      region (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) (cap - (off + len))) ⋆
      (region base off ⋆ R)) m := by
    rw [ptr_add_ofNat_assoc]
    framecalc using hm
  rw [region_merge_of_sum rfl (by omega : len + (cap - (off + len)) = cap - off) (by omega)] at hm1
  have hm2 : ((region base off ⋆ region (base + BitVec.ofNat 64 off) (cap - off)) ⋆ R) m := by
    framecalc using hm1
  rwa [region_merge_of_sum rfl (by omega : off + (cap - off) = cap) hcap] at hm2

/-- Carve a `[off, off + len)` `bytes` window out of
`WasmMemInv true vmCtx memBase memLen memCap R`. -/
public theorem wasmMemInv_carve_bytes {vmCtx memBase memLen memCap : BitVec 64}
    {off len : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + len ≤ memCap.toNat)
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m) :
    memLen.toNat ≤ memCap.toNat ∧
    ∃ bs : List UInt8, bs.length = len ∧
      (bytes (memBase + BitVec.ofNat 64 off) bs ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + len)) (memCap.toNat - (off + len)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m := by
  have hcap : memCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt memCap.isLt
  rcases hm with ⟨hLenCap, hmSep⟩
  have hmF : (region memBase memCap.toNat ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
       cell64 (vmCtx + 16#64) memCap ⋆ R)) m := by
    framecalc using hmSep
  have hmW := region_carve_window hfit hcap hmF
  rcases sep_iff.mp hmW with ⟨mL, mR, hun, hd, hReg, hRest⟩
  obtain ⟨bs, hbs, hb⟩ := hReg
  refine ⟨hLenCap, bs, hbs, ?_⟩
  have hmJ := sep_iff.mpr ⟨mL, mR, hun, hd, hb.symm, hRest⟩
  framecalc using hmJ

/-- Carve a `[off, off + 4 * words)` `array (t := i32)` window out of `WasmMemInv true ...`. -/
public theorem wasmMemInv_carve_array32 {vmCtx memBase memLen memCap : BitVec 64}
    {off words : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + 4 * words ≤ memCap.toNat)
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m) :
    memLen.toNat ≤ memCap.toNat ∧
    ∃ ws : List (BitVec 32), ws.length = words ∧
      (array (t := i32) (memBase + BitVec.ofNat 64 off) ws ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + 4 * words)) (memCap.toNat - (off + 4 * words)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m := by
  have hcap : memCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt memCap.isLt
  rcases hm with ⟨hLenCap, hmSep⟩
  have hmF : (region memBase memCap.toNat ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
       cell64 (vmCtx + 16#64) memCap ⋆ R)) m := by
    framecalc using hmSep
  have hmW := region_carve_window hfit hcap hmF
  rcases sep_iff.mp hmW with ⟨mL, mR, hun, hd, hReg, hRest⟩
  obtain ⟨ws, hws, hArr⟩ := region_to_array_i32 words (by omega) hReg
  refine ⟨hLenCap, ws, hws, ?_⟩
  have hmJ := sep_iff.mpr ⟨mL, mR, hun, hd, hArr, hRest⟩
  framecalc using hmJ

/-- Carve a `[off, off + 8 * words)` `array64` window out of `WasmMemInv true ...`. -/
public theorem wasmMemInv_carve_array64 {vmCtx memBase memLen memCap : BitVec 64}
    {off words : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + 8 * words ≤ memCap.toNat)
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m) :
    memLen.toNat ≤ memCap.toNat ∧
    ∃ ws : List (BitVec 64), ws.length = words ∧
      (array64 (memBase + BitVec.ofNat 64 off) ws ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + 8 * words)) (memCap.toNat - (off + 8 * words)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m := by
  have hcap : memCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt memCap.isLt
  rcases hm with ⟨hLenCap, hmSep⟩
  have hmF : (region memBase memCap.toNat ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
       cell64 (vmCtx + 16#64) memCap ⋆ R)) m := by
    framecalc using hmSep
  have hmW := region_carve_window hfit hcap hmF
  rcases sep_iff.mp hmW with ⟨mL, mR, hun, hd, hReg, hRest⟩
  obtain ⟨ws, hws, hArr⟩ := region_to_array64_len words (by omega) hReg
  refine ⟨hLenCap, ws, hws, ?_⟩
  have hmJ := sep_iff.mpr ⟨mL, mR, hun, hd, hArr, hRest⟩
  framecalc using hmJ

/-- Re-merge a `bytes` window back into `WasmMemInv true ...`. -/
public theorem wasmMemInv_merge_bytes {vmCtx memBase memLen memCap : BitVec 64}
    {off len : Nat} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hLenCap : memLen.toNat ≤ memCap.toNat)
    (hfit : off + len ≤ memCap.toNat) (hbs : bs.length = len)
    (hm : (bytes (memBase + BitVec.ofNat 64 off) bs ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + len)) (memCap.toNat - (off + len)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m) :
    WasmMemInv true vmCtx memBase memLen memCap R m := by
  have hcap : memCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt memCap.isLt
  have hmReg : (region (memBase + BitVec.ofNat 64 off) len ⋆
      (region memBase off ⋆
       region (memBase + BitVec.ofNat 64 (off + len)) (memCap.toNat - (off + len)) ⋆
       (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ R))) m := by
    have hm' := sep_mono (fun _ h => hbs ▸ bytes_to_region h) hm
    framecalc using hm'
  have hmM := region_merge_window hfit hcap hmReg
  exact ⟨hLenCap, by framecalc using hmM⟩

/-- Re-merge an `array (t := i32)` window back into `WasmMemInv true ...`. -/
public theorem wasmMemInv_merge_array32 {vmCtx memBase memLen memCap : BitVec 64}
    {off words : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hLenCap : memLen.toNat ≤ memCap.toNat)
    (hfit : off + 4 * words ≤ memCap.toNat) (hws : ws.length = words)
    (hm : (array (t := i32) (memBase + BitVec.ofNat 64 off) ws ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + 4 * words)) (memCap.toNat - (off + 4 * words)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m) :
    WasmMemInv true vmCtx memBase memLen memCap R m := by
  have hcap : memCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt memCap.isLt
  have hmReg : (region (memBase + BitVec.ofNat 64 off) (4 * words) ⋆
      (region memBase off ⋆
       region (memBase + BitVec.ofNat 64 (off + 4 * words)) (memCap.toNat - (off + 4 * words)) ⋆
       (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ R))) m := by
    simpa only [sep_assoc] using
      sep_mono (fun _ h => array_i32_to_region_len hws (by omega) h) hm
  have hmM := region_merge_window hfit hcap hmReg
  exact ⟨hLenCap, by framecalc using hmM⟩

/-- Re-merge an `array64` window back into `WasmMemInv true ...`. -/
public theorem wasmMemInv_merge_array64 {vmCtx memBase memLen memCap : BitVec 64}
    {off words : Nat} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hLenCap : memLen.toNat ≤ memCap.toNat)
    (hfit : off + 8 * words ≤ memCap.toNat) (hws : ws.length = words)
    (hm : (array64 (memBase + BitVec.ofNat 64 off) ws ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + 8 * words)) (memCap.toNat - (off + 8 * words)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m) :
    WasmMemInv true vmCtx memBase memLen memCap R m := by
  have hcap : memCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt memCap.isLt
  have hmReg : (region (memBase + BitVec.ofNat 64 off) (8 * words) ⋆
      (region memBase off ⋆
       region (memBase + BitVec.ofNat 64 (off + 8 * words)) (memCap.toNat - (off + 8 * words)) ⋆
       (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ R))) m := by
    simpa only [sep_assoc] using
      sep_mono (fun _ h => array64_to_region_len hws (by omega) h) hm
  have hmM := region_merge_window hfit hcap hmReg
  exact ⟨hLenCap, by framecalc using hmM⟩

/-! ## 4. Variable-Stride Contiguous `regionSeq` Splitting & Merging -/

/-- Sep-star of a variable-stride list of `(addr, byteLen)` regions. -/
@[expose] public def regionSeq : List (BitVec 64 × Nat) → Mem 64 → Prop
  | [] => emp
  | (a, n) :: rs => region a n ⋆ regionSeq rs

@[simp] public theorem regionSeq_nil : regionSeq [] = emp := rfl

@[simp] public theorem regionSeq_cons (a : BitVec 64) (n : Nat)
    (rs : List (BitVec 64 × Nat)) :
    regionSeq ((a, n) :: rs) = (region a n ⋆ regionSeq rs) := rfl

/-- Contiguity predicate stating that `rs` partitions `[a, a + sum)` without gaps. -/
@[expose] public def Contig (a : BitVec 64) : List (BitVec 64 × Nat) → Prop
  | [] => True
  | (b, n) :: rs => b = a ∧ Contig (b + BitVec.ofNat 64 n) rs

@[simp] public theorem Contig_nil (a : BitVec 64) : Contig a [] = True := rfl

@[simp] public theorem Contig_cons (a b : BitVec 64) (n : Nat)
    (rs : List (BitVec 64 × Nat)) :
    Contig a ((b, n) :: rs) = (b = a ∧ Contig (b + BitVec.ofNat 64 n) rs) := rfl

private theorem emp_eq_region_zero (a : BitVec 64) : (emp : Mem 64 → Prop) = region a 0 :=
  funext fun m => propext ⟨region_zero_of_emp a 0 rfl m, region_len0 a 0 rfl m⟩

/-- Exact propositional equality between a contiguous `regionSeq` and a single merged `region`. -/
public theorem regionSeq_eq_region {a : BitVec 64} {rs : List (BitVec 64 × Nat)} {total : Nat}
    (hcon : Contig a rs) (hsum : (rs.map Prod.snd).sum = total) (hfit : total ≤ 2 ^ 64) :
    regionSeq rs = region a total := by
  subst hsum
  induction rs generalizing a with
  | nil => exact emp_eq_region_zero a
  | cons p rest ih =>
    rcases p with ⟨b, n⟩
    rcases hcon with ⟨rfl, hrest⟩
    simp only [regionSeq_cons, List.map_cons, List.sum_cons] at hfit ⊢
    rw [ih hrest (by omega)]
    exact region_merge_eq rfl hfit

/-- Split `(region a total ⋆ R) m` into a variable-stride contiguous `(regionSeq rs ⋆ R) m`. -/
public theorem region_split_many {a : BitVec 64} {rs : List (BitVec 64 × Nat)} {total : Nat}
    (hcon : Contig a rs) (hsum : (rs.map Prod.snd).sum = total) (hfit : total ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a total ⋆ R) m) :
    (regionSeq rs ⋆ R) m := by
  rwa [regionSeq_eq_region hcon hsum hfit]

/-- Merge a variable-stride contiguous `(regionSeq rs ⋆ R) m` back into `(region a total ⋆ R) m`. -/
public theorem region_merge_many {a : BitVec 64} {rs : List (BitVec 64 × Nat)} {total : Nat}
    (hcon : Contig a rs) (hsum : (rs.map Prod.snd).sum = total) (hfit : total ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (regionSeq rs ⋆ R) m) :
    (region a total ⋆ R) m := by
  rwa [← regionSeq_eq_region hcon hsum hfit]

/-- Unframed collapse of a contiguous `regionSeq` into `region a (rs.map Prod.snd).sum`. -/
public theorem regionSeq_to_region (a : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hcon : Contig a rs) (hfit : (rs.map Prod.snd).sum ≤ 2 ^ 64) {m : Mem 64}
    (hm : regionSeq rs m) : region a (rs.map Prod.snd).sum m := by
  rwa [← regionSeq_eq_region hcon rfl hfit]

end LeanQbe.T.FC.SliceCarve
