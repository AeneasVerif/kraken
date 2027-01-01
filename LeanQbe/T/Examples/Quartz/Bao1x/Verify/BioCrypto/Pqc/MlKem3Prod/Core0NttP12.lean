/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Radix8
import Kraken.RISCV.Regs

/-!
# Core 0 `.L_ntt_poly_a` Pre-Bias, Pass 1, & Pass 2 (`MlKem3Prod.Core0NttP12`)

Verified directly on `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`), `KrakenKit.ByteCtStep`,
`Kraken.SeparationMem`, and `Kraken.tailrec_loop`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Shared Address, Length, & Leakage Helpers -/

theorem nttPass1_length (ws : List (BitVec 32)) : (nttPass1 ws).length = 128 := by
  simp [nttPass1, swarCtLayer_length]

theorem nttPass2_length (ws : List (BitVec 32)) : (nttPass2 ws).length = 128 := by
  simp [nttPass2, swarCtLayer_length]

theorem nttPass3_length (ws : List (BitVec 32)) : (nttPass3 ws).length = 128 := by
  simp [nttPass3, swarCtLayer_length]

theorem c0PolyA_off_bv (j offW : Nat) (offB : BitVec 32) (h : offB = BitVec.ofNat 32 (4 * offW)) :
    (c0PolyABase + BitVec.ofNat 32 (4 * j)) + offB =
      c0PolyABase + BitVec.ofNat 32 (4 * (j + offW)) := by
  rw [h, c0PolyA_step_bv]

theorem polyA_off_aligned_bv (j offW : Nat) (offB : BitVec 32)
    (h : offB = BitVec.ofNat 32 (4 * offW)) (hbound : j + offW < 128) :
    isAligned .W32 ((c0PolyABase + BitVec.ofNat 32 (4 * j)) + offB) = true := by
  rw [c0PolyA_off_bv j offW offB h]
  exact c0PolyA_aligned (j + offW) hbound

theorem c0ZetaPtr_step_bv (k d : Nat) (offB : BitVec 32) (h : offB = BitVec.ofNat 32 (2 * d)) :
    c0ZetaPtr k + offB = c0ZetaPtr (k + d) := by
  rw [h]
  unfold c0ZetaPtr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

theorem getElem_eq_getD_of_lt {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l[i]'hi = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem sep3_pull_3rd {A B C R : Mem 32 → Prop} {m : Mem 32}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ R)) m := by ecancel

theorem sep3_assoc_lr {A B C R : Mem 32 → Prop} {m : Mem 32}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (A ⋆ B ⋆ (C ⋆ R)) m := by ecancel

theorem sep3_assoc_rl {A B C R : Mem 32 → Prop} {m : Mem 32}
    (h : (A ⋆ B ⋆ (C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by ecancel

private theorem getElem_idx_eq {α : Type} {l : List α} {i j : Nat}
    {hi : i < l.length} {hj : j < l.length} (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h
  rfl

private theorem list_set8_getElem {α : Type} (l : List α) (base stride : Nat)
    (v : Fin 8 → α) (k : Fin 8) (hl : l.length = 128) (hs : 0 < stride)
    (hhi : base + 7 * stride < 128) :
    ((((((((l.set base (v ⟨0, by decide⟩)).set (base + stride) (v ⟨1, by decide⟩)).set
      (base + 2 * stride) (v ⟨2, by decide⟩)).set (base + 3 * stride) (v ⟨3, by decide⟩)).set
      (base + 4 * stride) (v ⟨4, by decide⟩)).set (base + 5 * stride) (v ⟨5, by decide⟩)).set
      (base + 6 * stride) (v ⟨6, by decide⟩)).set (base + 7 * stride) (v ⟨7, by decide⟩))[
        base + k.val * stride]'(by
          simp only [List.length_set, hl]
          have : k.val * stride ≤ 7 * stride := Nat.mul_le_mul_right stride (by omega)
          omega) = v k := by
  rcases k with ⟨kv, hkv⟩
  have hne : ∀ a b : Nat, a ≠ b → base + a * stride ≠ base + b * stride := fun _ _ h heq =>
    h (Nat.eq_of_mul_eq_mul_right hs (by omega))
  have h8 : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 ∨ kv = 6 ∨ kv = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, List.getElem_set] <;>
    grind

/-- Fast `LW` from 2nd region (`st`) of `ro ⋆ st ⋆ poly ⋆ R`. -/
theorem words32_load32_2nd {d : MachineData 32} {ro st poly : List (BitVec 32)}
    {bRo bSt bPoly addr : BitVec 32} (i : Nat) {R : Mem 32 → Prop}
    {ret : BitVec 32 → MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hi : i < st.length) (hfit : 4 * st.length ≤ 2 ^ 32)
    (haddr : addr = bSt + BitVec.ofNat 32 (4 * i)) (hal : isAligned .W32 addr = true)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ro).At bRo) ⋆ Eq ((words32ToBytes st).At bSt) ⋆
      Eq ((words32ToBytes poly).At bPoly) ⋆ R) :
    (MachineData.load d addr .W32 ret).All post = (ret st[i] d).All post :=
  words32_load32_sep hi hfit haddr hal (by ecancel)

/-- Fast `LW` from 3rd region (`poly`) of `ro ⋆ st ⋆ poly ⋆ R`. -/
theorem words32_load32_3rd {d : MachineData 32} {ro st poly : List (BitVec 32)}
    {bRo bSt bPoly addr : BitVec 32} (i : Nat) {R : Mem 32 → Prop}
    {ret : BitVec 32 → MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hi : i < poly.length) (hfit : 4 * poly.length ≤ 2 ^ 32)
    (haddr : addr = bPoly + BitVec.ofNat 32 (4 * i)) (hal : isAligned .W32 addr = true)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ro).At bRo) ⋆ Eq ((words32ToBytes st).At bSt) ⋆
      Eq ((words32ToBytes poly).At bPoly) ⋆ R) :
    (MachineData.load d addr .W32 ret).All post = (ret poly[i] d).All post :=
  words32_load32_sep hi hfit haddr hal (by ecancel)

/-- Fast `SW` into 2nd region (`st`) of `ro ⋆ st ⋆ poly ⋆ R`. -/
theorem words32_store32_2nd_cont {d : MachineData 32} {ro st poly : List (BitVec 32)}
    {bRo bSt bPoly addr v : BitVec 32} (i : Nat) {R : Mem 32 → Prop}
    {ret : MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hi : i < st.length) (hfit : 4 * st.length ≤ 2 ^ 32)
    (haddr : addr = bSt + BitVec.ofNat 32 (4 * i)) (hal : isAligned .W32 addr = true)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ro).At bRo) ⋆ Eq ((words32ToBytes st).At bSt) ⋆
      Eq ((words32ToBytes poly).At bPoly) ⋆ R)
    (hk : ∀ dm', (dm' =⋆ Eq ((words32ToBytes ro).At bRo) ⋆
      Eq ((words32ToBytes (st.set i v)).At bSt) ⋆ Eq ((words32ToBytes poly).At bPoly) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d addr (mw := .W32) v ret).All post :=
  words32_store32_sep_cont hi hfit haddr hal (by ecancel) fun dm' hdm' => hk dm' (by ecancel)

/-- Fast `SW` into 3rd region (`poly`) of `ro ⋆ st ⋆ poly ⋆ R`. -/
theorem words32_store32_3rd_cont {d : MachineData 32} {ro st poly : List (BitVec 32)}
    {bRo bSt bPoly addr v : BitVec 32} (i : Nat) {R : Mem 32 → Prop}
    {ret : MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hi : i < poly.length) (hfit : 4 * poly.length ≤ 2 ^ 32)
    (haddr : addr = bPoly + BitVec.ofNat 32 (4 * i)) (hal : isAligned .W32 addr = true)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ro).At bRo) ⋆ Eq ((words32ToBytes st).At bSt) ⋆
      Eq ((words32ToBytes poly).At bPoly) ⋆ R)
    (hk : ∀ dm', (dm' =⋆ Eq ((words32ToBytes ro).At bRo) ⋆ Eq ((words32ToBytes st).At bSt) ⋆
      Eq ((words32ToBytes (poly.set i v)).At bPoly) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d addr (mw := .W32) v ret).All post :=
  words32_store32_sep_cont hi hfit haddr hal (by ecancel) fun dm' hdm' => hk dm' (by ecancel)

def nttPbIterLeak (i : Nat) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (4 * i)
  [ .fetch 0x30c#32 2, .load a .W32, .fetch 0x30e#32 2, .fetch 0x310#32 2, .store a .W32
  , .fetch 0x312#32 2, .fetch 0x314#32 4, .branch (i + 1 != 64) ]

def nttP1IterLeak (j : Nat) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (4 * j)
  [ .fetch 0x334#32 2, .load a .W32, .fetch 0x336#32 2, .load (a + 64#32) .W32
  , .fetch 0x338#32 4, .load (a + 128#32) .W32, .fetch 0x33c#32 4, .load (a + 192#32) .W32
  , .fetch 0x340#32 4, .load (a + 256#32) .W32, .fetch 0x344#32 4, .load (a + 320#32) .W32
  , .fetch 0x348#32 4, .load (a + 384#32) .W32, .fetch 0x34c#32 4, .load (a + 448#32) .W32
  , .fetch 0x350#32 4, .jump ] ++
  radix8Leak 0x354#32 (c0ZetaPtr 1) (c0ZetaPtr 2) (c0ZetaPtr 4) ++
  [ .fetch 0x354#32 2, .store a .W32, .fetch 0x356#32 2, .store (a + 64#32) .W32
  , .fetch 0x358#32 4, .store (a + 128#32) .W32, .fetch 0x35c#32 4, .store (a + 192#32) .W32
  , .fetch 0x360#32 4, .store (a + 256#32) .W32, .fetch 0x364#32 4, .store (a + 320#32) .W32
  , .fetch 0x368#32 4, .store (a + 384#32) .W32, .fetch 0x36c#32 4, .store (a + 448#32) .W32
  , .fetch 0x370#32 2, .fetch 0x372#32 2, .load (c0StackBase + 44#32) .W32
  , .fetch 0x374#32 4, .branch (j + 1 != 16) ]

def nttP2InnerLeak (b j : Nat) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + j))
  [ .fetch 0x39c#32 2, .load a .W32, .fetch 0x39e#32 2, .load (a + 8#32) .W32
  , .fetch 0x3a0#32 2, .load (a + 16#32) .W32, .fetch 0x3a2#32 2, .load (a + 24#32) .W32
  , .fetch 0x3a4#32 4, .load (a + 32#32) .W32, .fetch 0x3a8#32 4, .load (a + 40#32) .W32
  , .fetch 0x3ac#32 4, .load (a + 48#32) .W32, .fetch 0x3b0#32 4, .load (a + 56#32) .W32
  , .fetch 0x3b4#32 4, .jump ] ++
  radix8Leak 0x3b8#32 (c0ZetaPtr (8 + b)) (c0ZetaPtr (16 + 2 * b)) (c0ZetaPtr (32 + 4 * b)) ++
  [ .fetch 0x3b8#32 2, .store a .W32, .fetch 0x3ba#32 2, .store (a + 8#32) .W32
  , .fetch 0x3bc#32 2, .store (a + 16#32) .W32, .fetch 0x3be#32 2, .store (a + 24#32) .W32
  , .fetch 0x3c0#32 4, .store (a + 32#32) .W32, .fetch 0x3c4#32 4, .store (a + 40#32) .W32
  , .fetch 0x3c8#32 4, .store (a + 48#32) .W32, .fetch 0x3cc#32 4, .store (a + 56#32) .W32
  , .fetch 0x3d0#32 2, .fetch 0x3d2#32 2, .load (c0StackBase + 44#32) .W32
  , .fetch 0x3d4#32 4, .branch (j + 1 != 2) ]

def nttP2OuterLeak (b : Nat) : LeakTrace 32 :=
  [ .fetch 0x394#32 4, .fetch 0x398#32 4, .store (c0StackBase + 44#32) .W32 ] ++
  nttP2InnerLeak b 0 ++ nttP2InnerLeak b 1 ++
  [ .fetch 0x3d8#32 4
  , .fetch 0x3dc#32 2, .load (c0StackBase + 32#32) .W32, .fetch 0x3de#32 2
  , .fetch 0x3e0#32 2, .store (c0StackBase + 32#32) .W32
  , .fetch 0x3e2#32 2, .load (c0StackBase + 36#32) .W32, .fetch 0x3e4#32 2
  , .fetch 0x3e6#32 2, .store (c0StackBase + 36#32) .W32
  , .fetch 0x3e8#32 2, .load (c0StackBase + 40#32) .W32, .fetch 0x3ea#32 2
  , .fetch 0x3ec#32 2, .store (c0StackBase + 40#32) .W32
  , .fetch 0x3ee#32 2, .fetch 0x3f0#32 4, .branch (b + 1 != 8) ]

local macro "rf_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
    not_false_eq_true])

local macro "lw_pa " rd:term:max offI:term:max offBv:term:max idx0:term:max offW:term:max
    hx10:term:max poly:term:max : tactic =>
  `(tactic| (
    bct_step ⟨.LW $rd ⟨.x10, .int64 $offI⟩⟩
    rw [$hx10:term, show BitVec.setWidth 32 (Int64.toBitVec $offI) = $offBv by decide,
      words32_load32_sep (ws := $poly) (base := c0PolyABase) (i := $idx0 + $offW)
        (by omega) (by omega) (c0PolyA_off_bv $idx0 $offW $offBv (by decide))
        (polyA_off_aligned_bv $idx0 $offW $offBv (by decide) (by omega)) (by ecancel)]))

local macro "sw_pa " r:term:max o:term:max b:term:max i:term:max w:term:max
    h:term:max v:term:max hm:term:max m':ident hm':ident : tactic =>
  `(tactic| (
    bct_step ⟨.SW $r ⟨.x10, .int64 $o⟩⟩
    rw [$h:term, $v:term, show BitVec.setWidth 32 (Int64.toBitVec $o) = $b by decide]
    refine words32_store32_3rd_cont ($i + $w) (by (try simp only [List.length_set]); omega)
      (by (try simp only [List.length_set]); omega) (c0PolyA_off_bv $i $w $b (by decide))
      (polyA_off_aligned_bv $i $w $b (by decide) (by omega)) $hm fun $m' $hm' => ?_))

/-! ## 2. Pre-Bias Loop (`0x30c..0x318`) -/

private def pbPartial (poly : List (BitVec 32)) (k : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    if idx < k then poly.getD idx 0#32 + c0QQ7 else poly.getD idx 0#32

private theorem ntt_pb_iter_ct (d : MachineData 32) (poly : List (BitVec 32)) (i : Nat)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hp : poly.length = 128) (hi : i < 64)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * i))
    (hx11 : d.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (4 * 64))
    (hx27 : d.regs.get .x27 = c0QQ7)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = (if (i + 1 != 64) then Int64.ofNat 0x30c else Int64.ofNat 0x318) ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes (poly.set i (poly[i]'(by omega) + c0QQ7))).At c0PolyABase) ⋆ R) ∧
        (∀ r, r ≠ .x10 → r ≠ .x12 → st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (i + 1)) ∧
        st'.leak = k₀ ++ nttPbIterLeak i)
      ⟨⟨d, Int64.ofNat 0x30c⟩, k₀⟩ := by
  bct_step ⟨.LW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10, words32_load32_sep (ws := poly) (base := c0PolyABase) (i := i)
    (by omega) (by omega) rfl (c0PolyA_aligned i (by omega)) hmem]
  bct_step ⟨.ADD .x12 .x12 .x27⟩
  rw [hx27]
  bct_step ⟨.SW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10]
  refine words32_store32_sep_cont (ws := poly) (base := c0PolyABase) (i := i)
    (by omega) (by omega) rfl (c0PolyA_aligned i (by omega)) hmem fun dm1 hdm1 => ?_
  bct_step ⟨.ADDI .x10 .x10 (.int64 4)⟩
  rw [hx10, c0PolyA_off_bv i 1 4#32 (by decide)]
  bct_step ⟨.BNE .x10 .x11 (.int64 (-8))⟩
  rw [hx11, bne_polyA_eq (i + 1) 64 (by omega) (by decide)]
  cases hmore : (i + 1 != 64) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] <;>
    (try bct_jmp 0x314 0x318 (-8) 0x30c) <;>
    exact .done _ ⟨rfl, hdm1,
      fun r h10 h12 => by
        dsimp only
        rw [RegFile.get_set_of_ne _ (Ne.symm h10), RegFile.get_set_of_ne _ (Ne.symm h12)],
      by rf_simp,
      by simp only [nttPbIterLeak, hmore, List.append_assoc, List.cons_append, List.nil_append]⟩

theorem ntt_pb_loop_ct (d : MachineData 32) (poly : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hp : poly.length = 128)
    (hx10 : d.regs.get .x10 = c0PolyABase) (hx11 : d.regs.get .x11 = c0PolyABase + 256#32)
    (hx27 : d.regs.get .x27 = c0QQ7)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x318 ∧
        (st'.ms.data.dmem =⋆ Eq ((words32ToBytes (nttPreBias poly)).At c0PolyABase) ⋆ R) ∧
        (∀ r, r ≠ .x10 → r ≠ .x12 → st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.leak = k₀ ++ ((List.range 64).map nttPbIterLeak).flatten)
      ⟨⟨d, Int64.ofNat 0x30c⟩, k₀⟩ := by
  let onLoop (rem : Nat) (st : MachineStateCT 32) : Prop :=
    rem ≤ 64 ∧ 0 < rem ∧ st.ms.pc = Int64.ofNat 0x30c ∧
    (∀ r, r ≠ .x10 → r ≠ .x12 → st.ms.data.regs.get r = d.regs.get r) ∧
    st.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (64 - rem)) ∧
    (st.ms.data.dmem =⋆ Eq ((words32ToBytes (pbPartial poly (64 - rem))).At c0PolyABase) ⋆ R) ∧
    st.leak = k₀ ++ ((List.range (64 - rem)).map nttPbIterLeak).flatten
  let onExit (_ : Nat) (st : MachineStateCT 32) : Prop :=
    st.ms.pc = Int64.ofNat 0x318 ∧
    (st.ms.data.dmem =⋆ Eq ((words32ToBytes (nttPreBias poly)).At c0PolyABase) ⋆ R) ∧
    (∀ r, r ≠ .x10 → r ≠ .x12 → st.ms.data.regs.get r = d.regs.get r) ∧
    st.leak = k₀ ++ ((List.range 64).map nttPbIterLeak).flatten
  refine tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf 64 ?_ ?_ fun _ h => h
  · have hz : pbPartial poly 0 = poly := by
      apply List.ext_getElem (by simp [pbPartial, hp])
      intro idx hi _
      simp only [pbPartial, List.length_map, List.length_range] at hi
      simp [pbPartial, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : idx < poly.length)]
    exact ⟨Nat.le_refl _, by decide, rfl, fun _ _ _ => rfl, by simpa using hx10,
      by simpa [hz] using hmem, by simp⟩
  · intro rem ⟨⟨ds, pc⟩, tr⟩ ⟨hremLe, hremPos, hpc, hreg, hs10, hdm, htr⟩
    subst hpc
    dsimp only at hreg hs10 hdm htr
    let i := 64 - rem
    have hi : i < 64 := by omega
    have hcurLen : (pbPartial poly i).length = 128 := by simp [pbPartial]
    have hset : (pbPartial poly i).set i ((pbPartial poly i)[i]'(by omega) + c0QQ7) =
        pbPartial poly (i + 1) := by
      apply List.ext_getElem (by simp [pbPartial])
      intro k hk _
      simp only [List.length_set, hcurLen] at hk
      by_cases hki : k = i
      · subst hki
        rw [List.getElem_set_self (by omega)]
        simp [pbPartial]
      · rw [List.getElem_set_ne (Ne.symm hki)]
        simp only [pbPartial, List.getElem_map, List.getElem_range]
        by_cases hlt : k < i <;> simp [hlt, show (k < i + 1) ↔ k < i by omega]
    refine eventually_weaken _ _ _ _ ?_
      (ntt_pb_iter_ct ds (pbPartial poly i) i R tr hcurLen hi hs10
        (by rw [hreg .x11 (by decide) (by decide), hx11])
        (by rw [hreg .x27 (by decide) (by decide), hx27]) hdm)
    rintro st' ⟨hpc', hdm', hreg', hs10', htr'⟩
    have htrApp : st'.leak = k₀ ++ ((List.range (i + 1)).map nttPbIterLeak).flatten := by
      rw [htr', htr, List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
      rfl
    rw [hset] at hdm'
    by_cases hmore : (i + 1 != 64) = true
    · have hne := bne_iff_ne.mp hmore
      have hi1 : 64 - (rem - 1) = i + 1 := by omega
      rw [ite_eq_left hmore] at hpc'
      refine .loop (rem - 1) ⟨by omega, by omega, hpc',
        fun r h1 h2 => (hreg' r h1 h2).trans (hreg r h1 h2),
        by rwa [hi1], by rwa [hi1], by rwa [hi1]⟩ (by omega) fun _ h => h
    · have hi64 : i + 1 = 64 := by
        have : ¬(i + 1 ≠ 64) := fun h => hmore (bne_iff_ne.mpr h)
        omega
      rw [ite_eq_right hmore] at hpc'
      exact .break ⟨hpc', by rwa [hi64] at hdm',
        fun r h1 h2 => (hreg' r h1 h2).trans (hreg r h1 h2), by rwa [hi64] at htrApp⟩

/-! ## 3. Pass 1 (`0x334..0x378`, Stride 16 × 16 Iters) -/

private def p1Partial (w0 : List (BitVec 32)) (j : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    if idx % 16 < j then (nttPass1 w0).getD idx 0#32 else w0.getD idx 0#32

private theorem ntt_p1_loads_ct (d : MachineData 32) (poly : List (BitVec 32)) (j : Nat)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hp : poly.length = 128) (hj : j < 16)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * j))
    (hmem : d.dmem =⋆ Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x350 ∧ st'.ms.data.dmem = d.dmem ∧
        st'.ms.data.regs.get .x2 = d.regs.get .x2 ∧ st'.ms.data.regs.get .x3 = d.regs.get .x3 ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * j) ∧
        st'.ms.data.regs.get .x11 = d.regs.get .x11 ∧
        st'.ms.data.regs.get .x12 = poly[j]'(by omega) ∧
        st'.ms.data.regs.get .x13 = poly[j + 16]'(by omega) ∧
        st'.ms.data.regs.get .x14 = poly[j + 32]'(by omega) ∧
        st'.ms.data.regs.get .x15 = poly[j + 48]'(by omega) ∧
        st'.ms.data.regs.get .x5 = poly[j + 64]'(by omega) ∧
        st'.ms.data.regs.get .x6 = poly[j + 80]'(by omega) ∧
        st'.ms.data.regs.get .x7 = poly[j + 96]'(by omega) ∧
        st'.ms.data.regs.get .x26 = poly[j + 112]'(by omega) ∧
        st'.leak = k₀ ++
          let a := c0PolyABase + BitVec.ofNat 32 (4 * j)
          [ .fetch 0x334#32 2, .load a .W32, .fetch 0x336#32 2, .load (a + 64#32) .W32
          , .fetch 0x338#32 4, .load (a + 128#32) .W32, .fetch 0x33c#32 4, .load (a + 192#32) .W32
          , .fetch 0x340#32 4, .load (a + 256#32) .W32, .fetch 0x344#32 4, .load (a + 320#32) .W32
          , .fetch 0x348#32 4, .load (a + 384#32) .W32, .fetch 0x34c#32 4,
            .load (a + 448#32) .W32 ])
      ⟨⟨d, Int64.ofNat 0x334⟩, k₀⟩ := by
  bct_step ⟨.LW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10, words32_load32_sep (ws := poly) (base := c0PolyABase) (i := j)
    (by omega) (by omega) rfl (c0PolyA_aligned j (by omega)) (by ecancel)]
  lw_pa .x13 64 64#32 j 16 hx10 poly
  lw_pa .x14 128 128#32 j 32 hx10 poly
  lw_pa .x15 192 192#32 j 48 hx10 poly
  lw_pa .x5 256 256#32 j 64 hx10 poly
  lw_pa .x6 320 320#32 j 80 hx10 poly
  lw_pa .x7 384 384#32 j 96 hx10 poly
  lw_pa .x26 448 448#32 j 112 hx10 poly
  exact .done _ ⟨rfl, rfl, by rf_simp, by rf_simp, by rf_simp; exact hx10, by rf_simp,
    by rf_simp, by rf_simp, by rf_simp, by rf_simp, by rf_simp, by rf_simp, by rf_simp, by rf_simp,
    by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

private theorem ntt_p1_stores_ct (d : MachineData 32) (st poly : List (BitVec 32)) (j : Nat)
    (out : Fin 8 → BitVec 32) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hp : poly.length = 128) (hj : j < 16)
    (hst11 : st[11]'(by omega) = c0PolyABase + BitVec.ofNat 32 (4 * 16))
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * j))
    (hx11 : d.regs.get .x11 = c0Mask16)
    (hx12 : d.regs.get .x12 = out ⟨0, by decide⟩) (hx13 : d.regs.get .x13 = out ⟨1, by decide⟩)
    (hx14 : d.regs.get .x14 = out ⟨2, by decide⟩) (hx15 : d.regs.get .x15 = out ⟨3, by decide⟩)
    (hx5 : d.regs.get .x5 = out ⟨4, by decide⟩) (hx6 : d.regs.get .x6 = out ⟨5, by decide⟩)
    (hx7 : d.regs.get .x7 = out ⟨6, by decide⟩) (hx26 : d.regs.get .x26 = out ⟨7, by decide⟩)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    let poly' := (((((((poly.set j (out ⟨0, by decide⟩)).set (j + 16) (out ⟨1, by decide⟩)).set
      (j + 32) (out ⟨2, by decide⟩)).set (j + 48) (out ⟨3, by decide⟩)).set
      (j + 64) (out ⟨4, by decide⟩)).set (j + 80) (out ⟨5, by decide⟩)).set
      (j + 96) (out ⟨6, by decide⟩)).set (j + 112) (out ⟨7, by decide⟩)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = (if (j + 1 != 16) then Int64.ofNat 0x334 else Int64.ofNat 0x378) ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes st).At c0StackBase) ⋆
          Eq ((words32ToBytes poly').At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (j + 1)) ∧
        st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.leak = k₀ ++
          let a := c0PolyABase + BitVec.ofNat 32 (4 * j)
          [ .fetch 0x354#32 2, .store a .W32, .fetch 0x356#32 2, .store (a + 64#32) .W32
          , .fetch 0x358#32 4, .store (a + 128#32) .W32, .fetch 0x35c#32 4, .store (a + 192#32) .W32
          , .fetch 0x360#32 4, .store (a + 256#32) .W32, .fetch 0x364#32 4, .store (a + 320#32) .W32
          , .fetch 0x368#32 4, .store (a + 384#32) .W32, .fetch 0x36c#32 4, .store (a + 448#32) .W32
          , .fetch 0x370#32 2, .fetch 0x372#32 2, .load (c0StackBase + 44#32) .W32
          , .fetch 0x374#32 4, .branch (j + 1 != 16) ])
      ⟨⟨d, Int64.ofNat 0x354⟩, k₀⟩ := by
  bct_step ⟨.SW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10, hx12]
  refine words32_store32_3rd_cont j (by omega) (by omega) rfl (c0PolyA_aligned j (by omega)) hmem
    fun m1 hm1 => ?_
  sw_pa .x13 64 64#32 j 16 hx10 hx13 hm1 m2 hm2
  sw_pa .x14 128 128#32 j 32 hx10 hx14 hm2 m3 hm3
  sw_pa .x15 192 192#32 j 48 hx10 hx15 hm3 m4 hm4
  sw_pa .x5 256 256#32 j 64 hx10 hx5 hm4 m5 hm5
  sw_pa .x6 320 320#32 j 80 hx10 hx6 hm5 m6 hm6
  sw_pa .x7 384 384#32 j 96 hx10 hx7 hm6 m7 hm7
  bct_step ⟨.SW .x26 ⟨.x10, .int64 448⟩⟩
  rw [hx10, hx26, show BitVec.setWidth 32 (Int64.toBitVec 448) = 448#32 by decide]
  have h448 := c0PolyA_off_bv j 112 448#32 (by decide)
  have h448Al := polyA_off_aligned_bv j 112 448#32 (by decide) (by omega)
  generalize (448#32 : BitVec 32) = off448 at h448 h448Al ⊢
  refine words32_store32_3rd_cont (j + 112) (by simp only [List.length_set]; omega)
    (by simp only [List.length_set]; omega) h448 h448Al hm7 fun m8 hm8 => ?_
  bct_step ⟨.ADDI .x10 .x10 (.int64 4)⟩
  rw [hx10, c0PolyA_off_bv j 1 4#32 (by decide)]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 44⟩⟩
  rw [hx2, words32_load32_2nd 11 (by omega) (by omega) (by decide) (by decide) hm8, hst11]
  bct_step ⟨.BNE .x10 .x8 (.int64 (-64))⟩
  rw [bne_polyA_eq (j + 1) 16 (by omega) (by decide)]
  cases hmore : (j + 1 != 16) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] <;>
    (try bct_jmp 0x374 0x378 (-64) 0x334) <;>
    exact .done _ ⟨rfl, hm8, by rf_simp; exact hx2, by rf_simp; exact hx3, by rf_simp,
      by rf_simp; exact hx11,
      by simp only [show BitVec.setWidth 32 (Int64.toBitVec 44) = 44#32 by decide,
        List.append_assoc, List.cons_append, List.nil_append]⟩

theorem ntt_p1_loop_ct (d : MachineData 32) (st w0 : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hstLen : st.length = 16) (hw0 : w0.length = 128)
    (hst8 : st[8]'(by omega) = c0ZetaPtr 1) (hst9 : st[9]'(by omega) = c0ZetaPtr 2)
    (hst10 : st[10]'(by omega) = c0ZetaPtr 4)
    (hst11 : st[11]'(by omega) = c0PolyABase + BitVec.ofNat 32 (4 * 16))
    (hst12 : st[12]'(by omega) = c0QInv)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx10 : d.regs.get .x10 = c0PolyABase) (hx11 : d.regs.get .x11 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes w0).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x378 ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes (st.set 7 0x354#32)).At c0StackBase) ⋆
          Eq ((words32ToBytes (nttPass1 w0)).At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.leak = k₀ ++ ((List.range 16).map nttP1IterLeak).flatten)
      ⟨⟨d, Int64.ofNat 0x334⟩, k₀⟩ := by
  let stAt (j : Nat) := if j = 0 then st else st.set 7 0x354#32
  let onLoop (rem : Nat) (stS : MachineStateCT 32) : Prop :=
    rem ≤ 16 ∧ 0 < rem ∧ stS.ms.pc = Int64.ofNat 0x334 ∧
    stS.ms.data.regs.get .x2 = c0StackBase ∧ stS.ms.data.regs.get .x3 = c0Q ∧
    stS.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 - rem)) ∧
    stS.ms.data.regs.get .x11 = c0Mask16 ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes (stAt (16 - rem))).At c0StackBase) ⋆
      Eq ((words32ToBytes (p1Partial w0 (16 - rem))).At c0PolyABase) ⋆ R) ∧
    stS.leak = k₀ ++ ((List.range (16 - rem)).map nttP1IterLeak).flatten
  let onExit (_ : Nat) (stS : MachineStateCT 32) : Prop :=
    stS.ms.pc = Int64.ofNat 0x378 ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes (st.set 7 0x354#32)).At c0StackBase) ⋆
      Eq ((words32ToBytes (nttPass1 w0)).At c0PolyABase) ⋆ R) ∧
    stS.ms.data.regs.get .x2 = c0StackBase ∧ stS.ms.data.regs.get .x3 = c0Q ∧
    stS.ms.data.regs.get .x11 = c0Mask16 ∧
    stS.leak = k₀ ++ ((List.range 16).map nttP1IterLeak).flatten
  refine tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf 16 ?_ ?_ fun _ h => h
  · have hz : p1Partial w0 0 = w0 := by
      apply List.ext_getElem (by simp [p1Partial, hw0])
      intro idx hi _
      simp only [p1Partial, List.length_map, List.length_range] at hi
      simp [p1Partial, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : idx < w0.length)]
    exact ⟨Nat.le_refl _, by decide, rfl, hx2, hx3, by simpa using hx10, hx11,
      by simpa [stAt, hz] using hmem, by simp⟩
  · intro rem ⟨⟨ds, pc⟩, tr⟩ ⟨hremLe, hremPos, hpc, hs2, hs3, hs10, hs11, hdm, htr⟩
    subst hpc
    dsimp only at hs2 hs3 hs10 hs11 hdm htr
    let j := 16 - rem
    have hj : j < 16 := by omega
    have hcurLen : (p1Partial w0 j).length = 128 := by simp [p1Partial]
    have hstCurLen : (stAt j).length = 16 := by
      unfold stAt
      split <;> simp [hstLen]
    have hstSet : (stAt j).set 7 0x354#32 = st.set 7 0x354#32 := by
      unfold stAt
      split <;> simp [List.set_set]
    have hcurRead : ∀ k (hk : k < 8), (p1Partial w0 j)[j + 16 * k]'(by rw [hcurLen]; omega) =
        w0.getD (j + 16 * k) 0#32 := fun k hk => by
      simp [p1Partial, show (j + 16 * k) % 16 = j by omega]
    change ds.dmem =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes (stAt j)).At c0StackBase) ⋆
        Eq ((words32ToBytes (p1Partial w0 j)).At c0PolyABase) ⋆ R at hdm
    refine eventually_trans _ _ _ _
      (ntt_p1_loads_ct ds (p1Partial w0 j) j
        (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes (stAt j)).At c0StackBase) ⋆ R)
        tr hcurLen hj hs10 (sep3_pull_3rd hdm)) ?_
    rintro ⟨⟨d1, _⟩, tr1⟩ ⟨rfl, hdmEq1, h1x2, h1x3, h1x10, h1x11, h1x12, h1x13, h1x14, h1x15,
      h1x5, h1x6, h1x7, h1x26, htr1⟩
    dsimp only at hdmEq1 h1x2 h1x3 h1x10 h1x11 h1x12 h1x13 h1x14 h1x15 h1x5 h1x6 h1x7 h1x26 htr1
    bct_step ⟨.JAL .x1 (.int64 (-320))⟩
    bct_jmp 0x350 0x354 (-320) 0x210
    refine eventually_trans _ _ _ _ (radix8_ct_spec _ (stAt j) 1 2 4 0x354#32
      (w0.getD j 0#32) (w0.getD (j + 16) 0#32) (w0.getD (j + 32) 0#32) (w0.getD (j + 48) 0#32)
      (w0.getD (j + 64) 0#32) (w0.getD (j + 80) 0#32) (w0.getD (j + 96) 0#32)
      (w0.getD (j + 112) 0#32) (Eq ((words32ToBytes (p1Partial w0 j)).At c0PolyABase) ⋆ R) _
      hstCurLen (by decide) (by decide) (by decide) (by decide)
      (by unfold stAt; split <;> simp [hst8]) (by unfold stAt; split <;> simp [hst9])
      (by unfold stAt; split <;> simp [hst10]) (by unfold stAt; split <;> simp [hst12])
      (by rf_simp; decide) (by rf_simp; exact h1x2.trans hs2) (by rf_simp; exact h1x3.trans hs3)
      (by rf_simp; exact h1x11.trans hs11)
      (by rf_simp; rw [h1x12]; simpa using hcurRead 0 (by decide))
      (by rf_simp; rw [h1x13]; exact hcurRead 1 (by decide))
      (by rf_simp; rw [h1x14]; exact hcurRead 2 (by decide))
      (by rf_simp; rw [h1x15]; exact hcurRead 3 (by decide))
      (by rf_simp; rw [h1x5]; exact hcurRead 4 (by decide))
      (by rf_simp; rw [h1x6]; exact hcurRead 5 (by decide))
      (by rf_simp; rw [h1x7]; exact hcurRead 6 (by decide))
      (by rf_simp; rw [h1x26]; exact hcurRead 7 (by decide))
      (by dsimp only; rw [hdmEq1]; exact sep3_assoc_lr hdm)) ?_
    rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hdm2, h2x2, h2x3, h2x10, h2x11, h2x12, h2x13, h2x14, h2x15,
      h2x5, h2x6, h2x7, h2x26, htr2⟩
    dsimp only at hpc2 hdm2 h2x2 h2x3 h2x10 h2x11 h2x12 h2x13 h2x14 h2x15 h2x5 h2x6 h2x7 h2x26 htr2
    rw [ofBitVec_ofNat32_eq 0x354 (by decide)] at hpc2
    subst hpc2
    rw [hstSet] at hdm2
    let out := swarRadix8 (w0.getD j 0#32) (w0.getD (j + 16) 0#32) (w0.getD (j + 32) 0#32)
      (w0.getD (j + 48) 0#32) (w0.getD (j + 64) 0#32) (w0.getD (j + 80) 0#32)
      (w0.getD (j + 96) 0#32) (w0.getD (j + 112) 0#32)
      (zZu 1) (zZu 2) (zZu 3) (zZu 4) (zZu 5) (zZu 6) (zZu 7)
    refine eventually_weaken _ _ _ _ ?_
      (ntt_p1_stores_ct d2 (st.set 7 0x354#32) (p1Partial w0 j) j out R tr2
        (by simp [hstLen]) hcurLen hj (by simp [hst11]) h2x2 h2x3
        (by rw [h2x10]; rf_simp; exact h1x10) h2x11
        h2x12 h2x13 h2x14 h2x15 h2x5 h2x6 h2x7 h2x26 (sep3_assoc_rl hdm2))
    rintro st' ⟨hpc', hdm', hx2', hx3', hx10', hx11', htr'⟩
    have hpolyEq : ((((((((p1Partial w0 j).set j (out ⟨0, by decide⟩)).set
        (j + 16) (out ⟨1, by decide⟩)).set (j + 32) (out ⟨2, by decide⟩)).set
        (j + 48) (out ⟨3, by decide⟩)).set (j + 64) (out ⟨4, by decide⟩)).set
        (j + 80) (out ⟨5, by decide⟩)).set (j + 96) (out ⟨6, by decide⟩)).set
        (j + 112) (out ⟨7, by decide⟩) = p1Partial w0 (j + 1) := by
      apply List.ext_getElem (by simp [p1Partial])
      intro idx hi _
      simp only [List.length_set, hcurLen] at hi
      by_cases hmod : idx % 16 = j
      · have hq : idx / 16 < 8 := by omega
        have hr8 := (nttPass1_eq_radix8 w0 j hj ⟨idx / 16, hq⟩).symm
        have hrhs : (p1Partial w0 (j + 1))[idx]'(by simp [p1Partial]; omega) =
            (nttPass1 w0)[idx]'(by rw [nttPass1_length]; omega) := by
          simp only [p1Partial, List.getElem_map, List.getElem_range,
            show idx % 16 < j + 1 by omega,
            ↓reduceIte]
          exact (getElem_eq_getD_of_lt (nttPass1 w0) _ 0#32 (by rw [nttPass1_length]; omega)).symm
        rw [hrhs]
        have hlhs := list_set8_getElem (p1Partial w0 j) j 16 out ⟨idx / 16, hq⟩ hcurLen
          (by decide) (by omega)
        have hidxEq : idx = j + (idx / 16) * 16 := by omega
        have hidxEq' : j + 16 * (idx / 16) = idx := by omega
        exact ((getElem_idx_eq hidxEq).trans hlhs).trans (hr8.trans (getElem_idx_eq hidxEq'))
      · have hne : ∀ k < 8, j + 16 * k ≠ idx := fun k _ heq => hmod (by omega)
        simp only [List.getElem_set_ne (hne 7 (by decide)), List.getElem_set_ne (hne 6 (by decide)),
          List.getElem_set_ne (hne 5 (by decide)), List.getElem_set_ne (hne 4 (by decide)),
          List.getElem_set_ne (hne 3 (by decide)), List.getElem_set_ne (hne 2 (by decide)),
          List.getElem_set_ne (hne 1 (by decide)),
          List.getElem_set_ne (by simpa using hne 0 (by decide)),
          p1Partial, List.getElem_map, List.getElem_range]
        by_cases hlt : idx % 16 < j <;> simp [hlt, show (idx % 16 < j + 1) ↔ idx % 16 < j by omega]
    rw [hpolyEq] at hdm'
    have htrApp : st'.leak = k₀ ++ ((List.range (j + 1)).map nttP1IterLeak).flatten := by
      rw [htr', htr2, htr1, htr, List.range_succ, List.map_append, List.flatten_append]
      unfold nttP1IterLeak
      simp only [List.map_singleton, List.flatten_singleton,
        List.append_assoc, List.cons_append, List.nil_append]
      rfl
    by_cases hmore : (j + 1 != 16) = true
    · have hne := bne_iff_ne.mp hmore
      have hj1 : 16 - (rem - 1) = j + 1 := by omega
      rw [ite_eq_left hmore] at hpc'
      refine .loop (rem - 1) ⟨by omega, by omega, hpc', hx2', hx3', by rwa [hj1], hx11',
        by rw [hj1]; simp only [stAt, show j + 1 ≠ 0 by omega, ↓reduceIte]; exact hdm',
        by rwa [hj1]⟩ (by omega) fun _ h => h
    · have hj16 : j + 1 = 16 := by
        have : ¬(j + 1 ≠ 16) := fun h => hmore (bne_iff_ne.mpr h)
        omega
      have hp16 : p1Partial w0 16 = nttPass1 w0 := by
        apply List.ext_getElem (by simp [p1Partial, nttPass1_length])
        intro idx hi _
        simp only [p1Partial, List.length_map, List.length_range] at hi
        simp only [p1Partial, List.getElem_map, List.getElem_range,
          Nat.mod_lt idx (by decide : 0 < 16), ↓reduceIte]
        exact (getElem_eq_getD_of_lt (nttPass1 w0) idx 0#32
          (by rw [nttPass1_length]; exact hi)).symm
      rw [ite_eq_right hmore] at hpc'
      exact .break ⟨hpc', by rwa [hj16, hp16] at hdm', hx2', hx3', hx11', by rwa [hj16] at htrApp⟩

/-! ## 4. Pass 2 (`0x394..0x3f4`, 8 Outer Blocks × 2 Inner Stride-2 Iters) -/

private def p2Partial (w1 : List (BitVec 32)) (b j : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    if idx / 16 < b ∨ (idx / 16 = b ∧ idx % 2 < j) then (nttPass2 w1).getD idx 0#32
    else w1.getD idx 0#32

private theorem ntt_p2_loads_ct (d : MachineData 32) (poly : List (BitVec 32)) (b j : Nat)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hp : poly.length = 128) (hb : b < 8) (hj : j < 2)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + j)))
    (hmem : d.dmem =⋆ Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    let idx0 := 16 * b + j
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x3b4 ∧ st'.ms.data.dmem = d.dmem ∧
        st'.ms.data.regs.get .x2 = d.regs.get .x2 ∧ st'.ms.data.regs.get .x3 = d.regs.get .x3 ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * idx0) ∧
        st'.ms.data.regs.get .x11 = d.regs.get .x11 ∧
        st'.ms.data.regs.get .x12 = poly[idx0]'(by omega) ∧
        st'.ms.data.regs.get .x13 = poly[idx0 + 2]'(by omega) ∧
        st'.ms.data.regs.get .x14 = poly[idx0 + 4]'(by omega) ∧
        st'.ms.data.regs.get .x15 = poly[idx0 + 6]'(by omega) ∧
        st'.ms.data.regs.get .x5 = poly[idx0 + 8]'(by omega) ∧
        st'.ms.data.regs.get .x6 = poly[idx0 + 10]'(by omega) ∧
        st'.ms.data.regs.get .x7 = poly[idx0 + 12]'(by omega) ∧
        st'.ms.data.regs.get .x26 = poly[idx0 + 14]'(by omega) ∧
        st'.leak = k₀ ++
          let a := c0PolyABase + BitVec.ofNat 32 (4 * idx0)
          [ .fetch 0x39c#32 2, .load a .W32, .fetch 0x39e#32 2, .load (a + 8#32) .W32
          , .fetch 0x3a0#32 2, .load (a + 16#32) .W32, .fetch 0x3a2#32 2, .load (a + 24#32) .W32
          , .fetch 0x3a4#32 4, .load (a + 32#32) .W32, .fetch 0x3a8#32 4, .load (a + 40#32) .W32
          , .fetch 0x3ac#32 4, .load (a + 48#32) .W32, .fetch 0x3b0#32 4, .load (a + 56#32) .W32 ])
      ⟨⟨d, Int64.ofNat 0x39c⟩, k₀⟩ := by
  dsimp only
  let idx0 := 16 * b + j
  bct_step ⟨.LW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10, words32_load32_sep (ws := poly) (base := c0PolyABase) (i := idx0)
    (by omega) (by omega) rfl (c0PolyA_aligned idx0 (by omega)) (by ecancel)]
  lw_pa .x13 8 8#32 idx0 2 hx10 poly
  lw_pa .x14 16 16#32 idx0 4 hx10 poly
  lw_pa .x15 24 24#32 idx0 6 hx10 poly
  lw_pa .x5 32 32#32 idx0 8 hx10 poly
  lw_pa .x6 40 40#32 idx0 10 hx10 poly
  lw_pa .x7 48 48#32 idx0 12 hx10 poly
  lw_pa .x26 56 56#32 idx0 14 hx10 poly
  exact .done _ ⟨rfl, rfl, by rf_simp, by rf_simp, by rf_simp; exact hx10, by rf_simp,
    by rf_simp; rfl, by rf_simp; rfl, by rf_simp; rfl, by rf_simp; rfl,
    by rf_simp; rfl, by rf_simp; rfl, by rf_simp; rfl, by rf_simp; rfl,
    by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

private theorem ntt_p2_stores_ct (d : MachineData 32) (st poly : List (BitVec 32)) (b j : Nat)
    (out : Fin 8 → BitVec 32) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hp : poly.length = 128) (hb : b < 8) (hj : j < 2)
    (hst11 : st[11]'(by omega) = c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + 2)))
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + j)))
    (hx11 : d.regs.get .x11 = c0Mask16)
    (hx12 : d.regs.get .x12 = out ⟨0, by decide⟩) (hx13 : d.regs.get .x13 = out ⟨1, by decide⟩)
    (hx14 : d.regs.get .x14 = out ⟨2, by decide⟩) (hx15 : d.regs.get .x15 = out ⟨3, by decide⟩)
    (hx5 : d.regs.get .x5 = out ⟨4, by decide⟩) (hx6 : d.regs.get .x6 = out ⟨5, by decide⟩)
    (hx7 : d.regs.get .x7 = out ⟨6, by decide⟩) (hx26 : d.regs.get .x26 = out ⟨7, by decide⟩)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    let idx0 := 16 * b + j
    let poly' := (((((((poly.set idx0 (out ⟨0, by decide⟩)).set (idx0 + 2) (out ⟨1, by decide⟩)).set
      (idx0 + 4) (out ⟨2, by decide⟩)).set (idx0 + 6) (out ⟨3, by decide⟩)).set
      (idx0 + 8) (out ⟨4, by decide⟩)).set (idx0 + 10) (out ⟨5, by decide⟩)).set
      (idx0 + 12) (out ⟨6, by decide⟩)).set (idx0 + 14) (out ⟨7, by decide⟩)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = (if (j + 1 != 2) then Int64.ofNat 0x39c else Int64.ofNat 0x3d8) ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes st).At c0StackBase) ⋆
          Eq ((words32ToBytes poly').At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + (j + 1))) ∧
        st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.leak = k₀ ++
          let a := c0PolyABase + BitVec.ofNat 32 (4 * idx0)
          [ .fetch 0x3b8#32 2, .store a .W32, .fetch 0x3ba#32 2, .store (a + 8#32) .W32
          , .fetch 0x3bc#32 2, .store (a + 16#32) .W32, .fetch 0x3be#32 2, .store (a + 24#32) .W32
          , .fetch 0x3c0#32 4, .store (a + 32#32) .W32, .fetch 0x3c4#32 4, .store (a + 40#32) .W32
          , .fetch 0x3c8#32 4, .store (a + 48#32) .W32, .fetch 0x3cc#32 4, .store (a + 56#32) .W32
          , .fetch 0x3d0#32 2, .fetch 0x3d2#32 2, .load (c0StackBase + 44#32) .W32
          , .fetch 0x3d4#32 4, .branch (j + 1 != 2) ])
      ⟨⟨d, Int64.ofNat 0x3b8⟩, k₀⟩ := by
  let idx0 := 16 * b + j
  bct_step ⟨.SW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10, hx12]
  refine words32_store32_3rd_cont idx0 (by omega) (by omega) rfl (c0PolyA_aligned idx0 (by omega))
    hmem fun m1 hm1 => ?_
  sw_pa .x13 8 8#32 idx0 2 hx10 hx13 hm1 m2 hm2
  sw_pa .x14 16 16#32 idx0 4 hx10 hx14 hm2 m3 hm3
  sw_pa .x15 24 24#32 idx0 6 hx10 hx15 hm3 m4 hm4
  sw_pa .x5 32 32#32 idx0 8 hx10 hx5 hm4 m5 hm5
  sw_pa .x6 40 40#32 idx0 10 hx10 hx6 hm5 m6 hm6
  sw_pa .x7 48 48#32 idx0 12 hx10 hx7 hm6 m7 hm7
  sw_pa .x26 56 56#32 idx0 14 hx10 hx26 hm7 m8 hm8
  bct_step ⟨.ADDI .x10 .x10 (.int64 4)⟩
  rw [hx10, c0PolyA_off_bv idx0 1 4#32 (by decide), show idx0 + 1 = 16 * b + (j + 1) by omega]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 44⟩⟩
  rw [hx2, words32_load32_2nd 11 (by omega) (by omega) (by decide) (by decide) hm8, hst11]
  bct_step ⟨.BNE .x10 .x8 (.int64 (-56))⟩
  rw [bne_polyA_eq (16 * b + (j + 1)) (16 * b + 2) (by omega) (by omega),
    show (16 * b + (j + 1) != 16 * b + 2) = (j + 1 != 2) from by
      match j, hj with | 0, _ => simp [bne] | 1, _ => simp [bne]]
  cases hmore : (j + 1 != 2) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] <;>
    (try bct_jmp 0x3d4 0x3d8 (-56) 0x39c) <;>
    exact .done _ ⟨rfl, hm8, by rf_simp; exact hx2, by rf_simp; exact hx3, by rf_simp,
      by rf_simp; exact hx11,
      by simp only [show BitVec.setWidth 32 (Int64.toBitVec 44) = 44#32 by decide,
        List.append_assoc, List.cons_append, List.nil_append]⟩

private theorem ntt_p2_inner_ct (d : MachineData 32) (st w1 : List (BitVec 32)) (b j : Nat)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hb : b < 8) (hj : j < 2)
    (hst8 : st[8]'(by omega) = c0ZetaPtr (8 + b))
    (hst9 : st[9]'(by omega) = c0ZetaPtr (16 + 2 * b))
    (hst10 : st[10]'(by omega) = c0ZetaPtr (32 + 4 * b))
    (hst11 : st[11]'(by omega) = c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + 2)))
    (hst12 : st[12]'(by omega) = c0QInv)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + j)))
    (hx11 : d.regs.get .x11 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes (p2Partial w1 b j)).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = (if (j + 1 != 2) then Int64.ofNat 0x39c else Int64.ofNat 0x3d8) ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes (st.set 7 0x3b8#32)).At c0StackBase) ⋆
          Eq ((words32ToBytes (p2Partial w1 b (j + 1))).At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + (j + 1))) ∧
        st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.leak = k₀ ++ nttP2InnerLeak b j)
      ⟨⟨d, Int64.ofNat 0x39c⟩, k₀⟩ := by
  have hcurLen : (p2Partial w1 b j).length = 128 := by simp [p2Partial]
  have hcurRead : ∀ k (hk : k < 8),
    (p2Partial w1 b j)[16 * b + j + 2 * k]'(by rw [hcurLen]; omega) =
      w1.getD (16 * b + j + 2 * k) 0#32 := fun k hk => by
    simp [p2Partial, show (16 * b + j + 2 * k) / 16 = b by omega,
      show (16 * b + j + 2 * k) % 2 = j by omega]
  refine eventually_trans _ _ _ _
    (ntt_p2_loads_ct d (p2Partial w1 b j) b j
      (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes st).At c0StackBase) ⋆ R)
      k₀ hcurLen hb hj hx10 (sep3_pull_3rd hmem)) ?_
  rintro ⟨⟨d1, _⟩, tr1⟩ ⟨rfl, hdmEq1, h1x2, h1x3, h1x10, h1x11, h1x12, h1x13, h1x14, h1x15,
    h1x5, h1x6, h1x7, h1x26, htr1⟩
  dsimp only at hdmEq1 h1x2 h1x3 h1x10 h1x11 h1x12 h1x13 h1x14 h1x15 h1x5 h1x6 h1x7 h1x26 htr1
  bct_step ⟨.JAL .x1 (.int64 (-420))⟩
  bct_jmp 0x3b4 0x3b8 (-420) 0x210
  refine eventually_trans _ _ _ _ (radix8_ct_spec _ st (8 + b) (16 + 2 * b) (32 + 4 * b) 0x3b8#32
    (w1.getD (16 * b + j) 0#32) (w1.getD (16 * b + j + 2) 0#32)
    (w1.getD (16 * b + j + 4) 0#32) (w1.getD (16 * b + j + 6) 0#32)
    (w1.getD (16 * b + j + 8) 0#32) (w1.getD (16 * b + j + 10) 0#32)
    (w1.getD (16 * b + j + 12) 0#32) (w1.getD (16 * b + j + 14) 0#32)
    (Eq ((words32ToBytes (p2Partial w1 b j)).At c0PolyABase) ⋆ R) _ hstLen
    (by omega) (by omega) (by omega) (by decide) hst8 hst9 hst10 hst12
    (by rf_simp; decide) (by rf_simp; exact h1x2.trans hx2) (by rf_simp; exact h1x3.trans hx3)
    (by rf_simp; exact h1x11.trans hx11)
    (by rf_simp; rw [h1x12]; simpa using hcurRead 0 (by decide))
    (by rf_simp; rw [h1x13]; exact hcurRead 1 (by decide))
    (by rf_simp; rw [h1x14]; exact hcurRead 2 (by decide))
    (by rf_simp; rw [h1x15]; exact hcurRead 3 (by decide))
    (by rf_simp; rw [h1x5]; exact hcurRead 4 (by decide))
    (by rf_simp; rw [h1x6]; exact hcurRead 5 (by decide))
    (by rf_simp; rw [h1x7]; exact hcurRead 6 (by decide))
    (by rf_simp; rw [h1x26]; exact hcurRead 7 (by decide))
    (by dsimp only; rw [hdmEq1]; exact sep3_assoc_lr hmem)) ?_
  rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hdm2, h2x2, h2x3, h2x10, h2x11, h2x12, h2x13, h2x14, h2x15,
    h2x5, h2x6, h2x7, h2x26, htr2⟩
  dsimp only at hpc2 hdm2 h2x2 h2x3 h2x10 h2x11 h2x12 h2x13 h2x14 h2x15 h2x5 h2x6 h2x7 h2x26 htr2
  rw [ofBitVec_ofNat32_eq 0x3b8 (by decide)] at hpc2
  subst hpc2
  let out := swarRadix8 (w1.getD (16 * b + j) 0#32) (w1.getD (16 * b + j + 2) 0#32)
    (w1.getD (16 * b + j + 4) 0#32) (w1.getD (16 * b + j + 6) 0#32)
    (w1.getD (16 * b + j + 8) 0#32) (w1.getD (16 * b + j + 10) 0#32)
    (w1.getD (16 * b + j + 12) 0#32) (w1.getD (16 * b + j + 14) 0#32)
    (zZu (8 + b)) (zZu (16 + 2 * b)) (zZu (16 + 2 * b + 1))
    (zZu (32 + 4 * b)) (zZu (32 + 4 * b + 1)) (zZu (32 + 4 * b + 2)) (zZu (32 + 4 * b + 3))
  refine eventually_weaken _ _ _ _ ?_
    (ntt_p2_stores_ct d2 (st.set 7 0x3b8#32) (p2Partial w1 b j) b j out R tr2
      (by simp [hstLen]) hcurLen hb hj (by simp [hst11]) h2x2 h2x3
      (by rw [h2x10]; rf_simp; exact h1x10) h2x11
      h2x12 h2x13 h2x14 h2x15 h2x5 h2x6 h2x7 h2x26 (sep3_assoc_rl hdm2))
  rintro st' ⟨hpc', hdm', hx2', hx3', hx10', hx11', htr'⟩
  have hpolyEq : ((((((((p2Partial w1 b j).set (16 * b + j) (out ⟨0, by decide⟩)).set
      (16 * b + j + 2) (out ⟨1, by decide⟩)).set (16 * b + j + 4) (out ⟨2, by decide⟩)).set
      (16 * b + j + 6) (out ⟨3, by decide⟩)).set (16 * b + j + 8) (out ⟨4, by decide⟩)).set
      (16 * b + j + 10) (out ⟨5, by decide⟩)).set (16 * b + j + 12) (out ⟨6, by decide⟩)).set
      (16 * b + j + 14) (out ⟨7, by decide⟩) = p2Partial w1 b (j + 1) := by
    apply List.ext_getElem (by simp [p2Partial])
    intro idx hi _
    simp only [List.length_set, hcurLen] at hi
    by_cases hhit : idx / 16 = b ∧ idx % 2 = j
    · have hk : (idx % 16) / 2 < 8 := by omega
      have hr8 := (nttPass2_eq_radix8 w1 b j hb hj ⟨(idx % 16) / 2, hk⟩).symm
      have hrhs : (p2Partial w1 b (j + 1))[idx]'(by simp [p2Partial]; omega) =
          (nttPass2 w1)[idx]'(by rw [nttPass2_length]; omega) := by
        simp only [p2Partial, List.getElem_map, List.getElem_range,
          show idx / 16 < b ∨ idx / 16 = b ∧ idx % 2 < j + 1 by omega, ↓reduceIte]
        exact (getElem_eq_getD_of_lt (nttPass2 w1) _ 0#32 (by rw [nttPass2_length]; omega)).symm
      rw [hrhs]
      have hlhs := list_set8_getElem (p2Partial w1 b j) (16 * b + j) 2 out ⟨(idx % 16) / 2, hk⟩
        hcurLen (by decide) (by omega)
      have hidxEq : idx = (16 * b + j) + (idx % 16) / 2 * 2 := by omega
      have hidxEq' : 16 * b + j + 2 * ((idx % 16) / 2) = idx := by omega
      exact ((getElem_idx_eq hidxEq).trans hlhs).trans (hr8.trans (getElem_idx_eq hidxEq'))
    · have hne : ∀ k < 8, 16 * b + j + 2 * k ≠ idx := fun k _ heq => hhit ⟨by omega, by omega⟩
      simp only [List.getElem_set_ne (hne 7 (by decide)), List.getElem_set_ne (hne 6 (by decide)),
        List.getElem_set_ne (hne 5 (by decide)), List.getElem_set_ne (hne 4 (by decide)),
        List.getElem_set_ne (hne 3 (by decide)), List.getElem_set_ne (hne 2 (by decide)),
        List.getElem_set_ne (hne 1 (by decide)),
        List.getElem_set_ne (by simpa using hne 0 (by decide)),
        p2Partial, List.getElem_map, List.getElem_range]
      simp [show (idx / 16 < b ∨ idx / 16 = b ∧ idx % 2 < j) ↔
        (idx / 16 < b ∨ idx / 16 = b ∧ idx % 2 < j + 1) by omega]
  rw [hpolyEq] at hdm'
  exact ⟨hpc', hdm', hx2', hx3', hx10', hx11', by
    rw [htr', htr2, htr1]
    unfold nttP2InnerLeak
    simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

theorem ntt_p2_loop_ct (d : MachineData 32) (st w1 : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hstLen : st.length = 16) (hw1 : w1.length = 128)
    (hst8 : st[8]'(by omega) = c0ZetaPtr 8) (hst9 : st[9]'(by omega) = c0ZetaPtr 16)
    (hst10 : st[10]'(by omega) = c0ZetaPtr 32) (hst12 : st[12]'(by omega) = c0QInv)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx10 : d.regs.get .x10 = c0PolyABase) (hx11 : d.regs.get .x11 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes w1).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x3f4 ∧
        (∃ stF : List (BitVec 32), stF.length = 16 ∧
          (∀ i < 7, stF.getD i 0#32 = st.getD i 0#32) ∧
          stF.getD 12 0#32 = c0QInv ∧ stF.getD 14 0#32 = st.getD 14 0#32 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes stF).At c0StackBase) ⋆
            Eq ((words32ToBytes (nttPass2 w1)).At c0PolyABase) ⋆ R)) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.leak = k₀ ++ ((List.range 8).map nttP2OuterLeak).flatten)
      ⟨⟨d, Int64.ofNat 0x394⟩, k₀⟩ := by
  let stOk (b : Nat) (stC : List (BitVec 32)) : Prop :=
    stC.length = 16 ∧
    (∀ i < 7, stC.getD i 0#32 = st.getD i 0#32) ∧
    stC.getD 8 0#32 = c0ZetaPtr (8 + b) ∧
    stC.getD 9 0#32 = c0ZetaPtr (16 + 2 * b) ∧
    stC.getD 10 0#32 = c0ZetaPtr (32 + 4 * b) ∧
    stC.getD 12 0#32 = c0QInv ∧ stC.getD 14 0#32 = st.getD 14 0#32
  let onLoop (rem : Nat) (stS : MachineStateCT 32) : Prop :=
    rem ≤ 8 ∧ 0 < rem ∧ stS.ms.pc = Int64.ofNat 0x394 ∧
    stS.ms.data.regs.get .x2 = c0StackBase ∧ stS.ms.data.regs.get .x3 = c0Q ∧
    stS.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 * (8 - rem))) ∧
    stS.ms.data.regs.get .x11 = c0Mask16 ∧
    (∃ stC, stOk (8 - rem) stC ∧
      (stS.ms.data.dmem =⋆
        Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes stC).At c0StackBase) ⋆
        Eq ((words32ToBytes (p2Partial w1 (8 - rem) 0)).At c0PolyABase) ⋆ R)) ∧
    stS.leak = k₀ ++ ((List.range (8 - rem)).map nttP2OuterLeak).flatten
  let onExit (_ : Nat) (stS : MachineStateCT 32) : Prop :=
    stS.ms.pc = Int64.ofNat 0x3f4 ∧
    (∃ stF : List (BitVec 32), stF.length = 16 ∧
      (∀ i < 7, stF.getD i 0#32 = st.getD i 0#32) ∧
      stF.getD 12 0#32 = c0QInv ∧ stF.getD 14 0#32 = st.getD 14 0#32 ∧
      (stS.ms.data.dmem =⋆
        Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes stF).At c0StackBase) ⋆
        Eq ((words32ToBytes (nttPass2 w1)).At c0PolyABase) ⋆ R)) ∧
    stS.ms.data.regs.get .x2 = c0StackBase ∧ stS.ms.data.regs.get .x3 = c0Q ∧
    stS.ms.data.regs.get .x11 = c0Mask16 ∧
    stS.leak = k₀ ++ ((List.range 8).map nttP2OuterLeak).flatten
  refine tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf 8 ?_ ?_ fun _ h => h
  · have hz : p2Partial w1 0 0 = w1 := by
      apply List.ext_getElem (by simp [p2Partial, hw1])
      intro idx hi _
      simp only [p2Partial, List.length_map, List.length_range] at hi
      simp [p2Partial, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : idx < w1.length)]
    exact ⟨Nat.le_refl _, by decide, rfl, hx2, hx3, by simpa using hx10, hx11,
      ⟨st, ⟨hstLen, fun _ _ => rfl,
        (getElem_eq_getD_of_lt st 8 0#32 (by omega)).symm.trans hst8,
        (getElem_eq_getD_of_lt st 9 0#32 (by omega)).symm.trans hst9,
        (getElem_eq_getD_of_lt st 10 0#32 (by omega)).symm.trans hst10,
        (getElem_eq_getD_of_lt st 12 0#32 (by omega)).symm.trans hst12, rfl⟩,
        by simpa [hz] using hmem⟩, by simp⟩
  · intro rem ⟨⟨ds, pc⟩, tr⟩ ⟨hremLe, hremPos, hpc, hs2, hs3, hs10, hs11,
      ⟨stC, ⟨hCL, hCpre, hC8, hC9, hC10, hC12, hC14⟩, hdm⟩, htr⟩
    subst hpc
    dsimp only at hs2 hs3 hs10 hs11 hdm htr
    let b := 8 - rem
    have hb : b < 8 := by omega
    have hC8' : stC[8]'(by omega) = c0ZetaPtr (8 + b) :=
      (getElem_eq_getD_of_lt stC 8 0#32 (by omega)).trans hC8
    have hC9' : stC[9]'(by omega) = c0ZetaPtr (16 + 2 * b) :=
      (getElem_eq_getD_of_lt stC 9 0#32 (by omega)).trans hC9
    have hC10' : stC[10]'(by omega) = c0ZetaPtr (32 + 4 * b) :=
      (getElem_eq_getD_of_lt stC 10 0#32 (by omega)).trans hC10
    have hC12' : stC[12]'(by omega) = c0QInv :=
      (getElem_eq_getD_of_lt stC 12 0#32 (by omega)).trans hC12
    change ds.dmem =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes stC).At c0StackBase) ⋆
        Eq ((words32ToBytes (p2Partial w1 b 0)).At c0PolyABase) ⋆ R at hdm
    bct_step ⟨.ADDI .x8 .x10 (.int64 8)⟩
    rw [hs10, show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
      c0PolyA_off_bv (16 * b) 2 8#32 (by decide)]
    bct_step ⟨.SW .x8 ⟨.x2, .int64 44⟩⟩
    rw [hs2]
    refine words32_store32_2nd_cont 11 (by omega) (by omega) (by decide)
      (by decide) hdm fun m0 hm0 => ?_
    let st0 := stC.set 11 (c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + 2)))
    have hst0L : st0.length = 16 := by simp [st0, hCL]
    refine eventually_trans _ _ _ _
      (ntt_p2_inner_ct _ st0 w1 b 0 R _ hst0L hb (by decide)
        (by simp [st0, hC8']) (by simp [st0, hC9']) (by simp [st0, hC10'])
        (by simp [st0]) (by simp [st0, hC12'])
        (by rf_simp; exact hs2) (by rf_simp; exact hs3)
        (by rf_simp; exact hs10) (by rf_simp; exact hs11) hm0) ?_
    rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, h1x2, h1x3, h1x10, h1x11, htr1⟩
    dsimp only at hpc1 hdm1 h1x2 h1x3 h1x10 h1x11 htr1
    simp only [show (0 + 1 != 2) = true by decide, ↓reduceIte] at hpc1
    subst hpc1
    let st1 := st0.set 7 0x3b8#32
    have hst1L : st1.length = 16 := by simp [st1, hst0L]
    refine eventually_trans _ _ _ _
      (ntt_p2_inner_ct d1 st1 w1 b 1 R tr1 hst1L hb (by decide)
        (by simp [st1, st0, hC8']) (by simp [st1, st0, hC9']) (by simp [st1, st0, hC10'])
        (by simp [st1, st0]) (by simp [st1, st0, hC12']) h1x2 h1x3 h1x10 h1x11 hdm1) ?_
    rintro ⟨⟨⟨r2, m2, c2⟩, pc2⟩, tr2⟩ ⟨hpc2, hdm2, h2x2, h2x3, h2x10, h2x11, htr2⟩
    dsimp only at hpc2 hdm2 h2x2 h2x3 h2x10 h2x11 htr2
    simp only [show (1 + 1 != 2) = false by decide, Bool.false_eq_true, ↓reduceIte] at hpc2
    subst hpc2
    let st2 := st1.set 7 0x3b8#32
    have hst2L : st2.length = 16 := by simp [st2, hst1L]
    change m2 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes st2).At c0StackBase) ⋆
        Eq ((words32ToBytes (p2Partial w1 b 2)).At c0PolyABase) ⋆ R at hdm2
    bct_step ⟨.ADDI .x10 .x10 (.int64 56)⟩
    rw [h2x10, show BitVec.setWidth 32 (Int64.toBitVec 56) = 56#32 by decide,
      c0PolyA_off_bv (16 * b + 2) 14 56#32 (by decide),
        show 16 * b + 2 + 14 = 16 * (b + 1) by omega]
    bct_step ⟨.LW .x8 ⟨.x2, .int64 32⟩⟩
    rw [h2x2, words32_load32_2nd 8 (by omega) (by omega) (by decide) (by decide) hdm2,
      show st2[8]'(by omega) = c0ZetaPtr (8 + b) by simp [st2, st1, st0, hC8']]
    bct_step ⟨.ADDI .x8 .x8 (.int64 2)⟩
    rw [c0ZetaPtr_step_bv (8 + b) 1 2#32 (by decide)]
    bct_step ⟨.SW .x8 ⟨.x2, .int64 32⟩⟩
    rw [h2x2]
    refine words32_store32_2nd_cont 8 (by omega) (by omega) (by decide)
      (by decide) hdm2 fun m3 hm3 => ?_
    let st3 := st2.set 8 (c0ZetaPtr (8 + b + 1))
    have hst3L : st3.length = 16 := by
      simp [st3, hst2L]
    change m3 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes st3).At c0StackBase) ⋆
        Eq ((words32ToBytes (p2Partial w1 b 2)).At c0PolyABase) ⋆ R at hm3
    bct_step ⟨.LW .x8 ⟨.x2, .int64 36⟩⟩
    rw [h2x2, words32_load32_2nd 9 (by omega) (by omega) (by decide) (by decide) hm3,
      show st3[9]'(by omega) = c0ZetaPtr (16 + 2 * b) by simp [st3, st2, st1, st0, hC9']]
    bct_step ⟨.ADDI .x8 .x8 (.int64 4)⟩
    rw [c0ZetaPtr_step_bv (16 + 2 * b) 2 4#32 (by decide)]
    bct_step ⟨.SW .x8 ⟨.x2, .int64 36⟩⟩
    rw [h2x2]
    refine words32_store32_2nd_cont 9 (by omega) (by omega) (by decide)
      (by decide) hm3 fun m4 hm4 => ?_
    let st4 := st3.set 9 (c0ZetaPtr (16 + 2 * b + 2))
    have hst4L : st4.length = 16 := by
      simp [st4, hst3L]
    change m4 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes st4).At c0StackBase) ⋆
        Eq ((words32ToBytes (p2Partial w1 b 2)).At c0PolyABase) ⋆ R at hm4
    bct_step ⟨.LW .x8 ⟨.x2, .int64 40⟩⟩
    rw [h2x2, words32_load32_2nd 10 (by omega) (by omega) (by decide) (by decide) hm4,
      show st4[10]'(by omega) = c0ZetaPtr (32 + 4 * b) by simp [st4, st3, st2, st1, st0, hC10']]
    bct_step ⟨.ADDI .x8 .x8 (.int64 8)⟩
    rw [show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
      c0ZetaPtr_step_bv (32 + 4 * b) 4 8#32 (by decide)]
    bct_step ⟨.SW .x8 ⟨.x2, .int64 40⟩⟩
    rw [h2x2]
    refine words32_store32_2nd_cont 10 (by omega) (by omega) (by decide)
      (by decide) hm4 fun m5 hm5 => ?_
    let st5 := st4.set 10 (c0ZetaPtr (32 + 4 * b + 4))
    have hst5L : st5.length = 16 := by
      simp [st5, hst4L]
    bct_step ⟨.ADDI .x8 .x2 (.int64 576)⟩
    rw [h2x2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 576) =
      c0PolyABase + BitVec.ofNat 32 (4 * 128) by decide]
    bct_step ⟨.BNE .x10 .x8 (.int64 (-92))⟩
    rw [bne_polyA_eq (16 * (b + 1)) 128 (by omega) (by decide),
      show (16 * (b + 1) != 128) = (b + 1 != 8) by
        by_cases h : b + 1 = 8
        · simp [h]
        · rw [bne_iff_ne.mpr (by omega), bne_iff_ne.mpr h]]
    have hst5Ok : stOk (b + 1) st5 := by
      refine ⟨hst5L, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← getElem_eq_getD_of_lt st5 i 0#32 (by omega), ← hCpre i hi,
          ← getElem_eq_getD_of_lt stC i 0#32 (by omega)]
        simp [st5, st4, st3, st2, st1, st0, List.getElem_set_ne (by omega : 10 ≠ i),
          List.getElem_set_ne (by omega : 9 ≠ i), List.getElem_set_ne (by omega : 8 ≠ i),
          List.getElem_set_ne (by omega : 7 ≠ i), List.getElem_set_ne (by omega : 11 ≠ i)]
      · rw [← getElem_eq_getD_of_lt st5 8 0#32 (by omega)]
        simp [st5, st4, st3, st2, st1, st0, show 8 + (b + 1) = 8 + b + 1 by omega]
      · rw [← getElem_eq_getD_of_lt st5 9 0#32 (by omega)]
        simp [st5, st4, st3, st2, st1, st0, show 16 + 2 * (b + 1) = 16 + 2 * b + 2 by omega]
      · rw [← getElem_eq_getD_of_lt st5 10 0#32 (by omega)]
        simp [st5, st4, st3, st2, st1, st0, show 32 + 4 * (b + 1) = 32 + 4 * b + 4 by omega]
      · rw [← getElem_eq_getD_of_lt st5 12 0#32 (by omega)]
        simp [st5, st4, st3, st2, st1, st0,
          hC12']
      · rw [← getElem_eq_getD_of_lt st5 14 0#32 (by omega), ← hC14,
          ← getElem_eq_getD_of_lt stC 14 0#32 (by omega)]
        simp [st5, st4, st3, st2, st1, st0]
    have hpN : p2Partial w1 b 2 = p2Partial w1 (b + 1) 0 := by
      apply List.ext_getElem (by simp [p2Partial])
      intro idx hi _
      simp only [p2Partial, List.length_map, List.length_range] at hi ⊢
      simp [show (idx / 16 < b ∨ idx / 16 = b ∧ idx % 2 < 2) ↔
        (idx / 16 < b + 1 ∨ idx / 16 = b + 1 ∧ idx % 2 < 0) by omega]
    rw [hpN] at hm5
    have htrStep : ∀ flg, flg = (b + 1 != 8) →
        (tr2 ++ [.fetch 0x3d8#32 4, .fetch 0x3dc#32 2,
          .load (c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 32)) .W32, .fetch 0x3de#32 2,
          .fetch 0x3e0#32 2, .store (c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 32)) .W32,
          .fetch 0x3e2#32 2, .load (c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 36)) .W32,
          .fetch 0x3e4#32 2, .fetch 0x3e6#32 2,
          .store (c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 36)) .W32, .fetch 0x3e8#32 2,
          .load (c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 40)) .W32, .fetch 0x3ea#32 2,
          .fetch 0x3ec#32 2, .store (c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 40)) .W32,
          .fetch 0x3ee#32 2, .fetch 0x3f0#32 4, .branch flg]) =
        k₀ ++ ((List.range (b + 1)).map nttP2OuterLeak).flatten := by
      intro flg hf
      rw [hf, htr2, htr1, htr, List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
      apply congrArg (k₀ ++ ·)
      apply congrArg (((List.range b).map nttP2OuterLeak).flatten ++ ·)
      rw [show BitVec.setWidth 32 (Int64.toBitVec 32) = 32#32 by decide,
        show BitVec.setWidth 32 (Int64.toBitVec 36) = 36#32 by decide,
        show BitVec.setWidth 32 (Int64.toBitVec 40) = 40#32 by decide,
        show BitVec.setWidth 32 (Int64.toBitVec 44) = 44#32 by decide]
      dsimp only [nttP2OuterLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    by_cases hmore : (b + 1 != 8) = true
    · have hne := bne_iff_ne.mp hmore
      have hb1 : 8 - (rem - 1) = b + 1 := by omega
      simp only [hmore, ↓reduceIte]
      bct_jmp 0x3f0 0x3f4 (-92) 0x394
      refine .done _ (.loop (rem - 1) ⟨by omega, by omega, rfl, by rf_simp; exact h2x2,
        by rf_simp; exact h2x3, by rf_simp; rw [hb1], by rf_simp; exact h2x11,
        ⟨st5, by rwa [hb1], by rwa [hb1]⟩, ?_⟩ (by omega) fun _ h => h)
      simpa [hb1, List.append_assoc, List.cons_append,
        List.nil_append] using htrStep true hmore.symm
    · have hb8 : b + 1 = 8 := by
        have : ¬(b + 1 ≠ 8) := fun h => hmore (bne_iff_ne.mpr h)
        omega
      have hf : (b + 1 != 8) = false := Bool.eq_false_iff.mpr hmore
      have hp8 : p2Partial w1 8 0 = nttPass2 w1 := by
        apply List.ext_getElem (by simp [p2Partial, nttPass2_length])
        intro idx hi _
        simp only [p2Partial, List.length_map, List.length_range] at hi
        simp only [p2Partial, List.getElem_map, List.getElem_range, show idx / 16 < 8 by omega,
          true_or, ↓reduceIte]
        exact (getElem_eq_getD_of_lt (nttPass2 w1) idx 0#32
          (by rw [nttPass2_length]; exact hi)).symm
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
      refine .done _ (.break ⟨rfl,
        ⟨st5, hst5Ok.1, hst5Ok.2.1, hst5Ok.2.2.2.2.2.1, hst5Ok.2.2.2.2.2.2,
          by rwa [hb8, hp8] at hm5⟩,
        by rf_simp; exact h2x2, by rf_simp; exact h2x3, by rf_simp; exact h2x11, ?_⟩)
      simpa [hb8, List.append_assoc, List.cons_append, List.nil_append] using htrStep false hf.symm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
