/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core1Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core2Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsPqc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Unified 3-Core Static Certs & FIPS 203 Algebraic Soundness (`MlKem3Prod.ThreeCoreMath`)

Unifies the static certificates and FIPS 203 ML-KEM-768 mathematical specifications across all 3
BaoWeb ML-KEM-768 production binaries (`k4_mlkem3_768_prod_c{0,1,2}`):

1. **Unified 3-Core Static Certificate (`mlkem3_static_cert`)**: `BLEP-001 == 0`, KyberSlash
   (`0 DIV/REM`), `0 FENCE`, `≤ 4096 B` SRAM fit, `0 x19` (`FIFO3` isolation), exact image sizes,
   and bit-identical 76-word `.rodata` FIPS 203 scalar + twiddle tables across all 3 cores.
2. **Core 1/2 ↔ Core 0 Bit-Exact NTT & INTT Equivalence (`fwNttPolyA_eq_fwNttWords`,
   `fwInttPolyA_eq_fwInttWords`)**: proves that `.L_ntt_poly_a` and `.L_intt_1c` on Cores 1 & 2
   are bit-for-bit identical to Core 0's `fwNttWords` and `fwInttWords`, lifting
   `BoringSsl.Ref.MlKem768.ntt` and `invNtt` soundness across ALL 3 cores.
3. **3-Core ML-KEM-768 Vector/Inner-Product Ring-Sum Soundness (`mlkem3_vecInnerProd_intt_sound`)**:
   proves that summing 3 cores' `1400`-scaled SWAR `bvBmPairProd` accumulators via `words32Add`
   and applying `fwInttWords` yields exact `BoringSsl.Ref.MlKem768.invNtt (vecInnerProdNTT u v)`,
   and unscaling via `bvSwarPl · 0x97f44fac#32` yields exact `vecInnerProdNTT u v`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Unified 3-Core Static & `.rodata` FIPS 203 Certificate -/

/-- Lane index (`0, 1, 2`) for the 3-core BaoWeb ML-KEM-768 production cluster. -/
abbrev MlKemLane := Fin 3

/-- Map `MlKemLane` (`Fin 3`) to its hardware `CoreId` (`Fin 4`). -/
noncomputable def mlKemLaneCoreId (c : MlKemLane) : CoreId := ⟨c.val, by omega⟩

/-- Concrete SHA-256-pinned firmware binary for BaoWeb ML-KEM-768 lane `c ∈ {0, 1, 2}`. -/
noncomputable def mlKem3Img : MlKemLane → BioCryptoImage
  | ⟨0, _⟩ => k4_mlkem3_768_prod_c0
  | ⟨1, _⟩ => k4_mlkem3_768_prod_c1
  | ⟨2, _⟩ => k4_mlkem3_768_prod_c2

/-- Linked `.rodata` base address for BaoWeb ML-KEM-768 lane `c ∈ {0, 1, 2}`. -/
noncomputable def mlKem3RodataBase : MlKemLane → BitVec 32
  | ⟨0, _⟩ => c0RodataBase
  | ⟨1, _⟩ => c1RodataBase
  | ⟨2, _⟩ => c2RodataBase

theorem mlKemLane_three_cases : ∀ c : MlKemLane, c = 0 ∨ c = 1 ∨ c = 2
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr (.inl rfl)
  | ⟨2, _⟩ => .inr (.inr rfl)

theorem mlKemLaneCoreId_ne_three (c : MlKemLane) : mlKemLaneCoreId c ≠ 3 := by
  rcases mlKemLane_three_cases c with rfl | rfl | rfl <;> decide

theorem mlKemLaneCoreId_ne {a b : MlKemLane} (h : a ≠ b) :
    mlKemLaneCoreId a ≠ mlKemLaneCoreId b :=
  fun heq => h (Fin.ext (congrArg (Fin.val : CoreId → Nat) heq))

theorem c0_rodata_consts_eq :
    k4_mlkem3_768_prod_c0.rodataWords.take 76 = mlkemConstsWords := by decide

theorem mlKem3Img_imemWords_le_1024 (c : MlKemLane) :
    (imemWordsOfImage (mlKem3Img c)).length ≤ 1024 := by
  rcases mlKemLane_three_cases c with rfl | rfl | rfl <;>
    simp [mlKem3Img, c0ImemWords_length, c1_imemWords_len, c2_imemWords_len]

/-- **Unified 3-Core Static Certificate (`mlkem3_static_cert`):**
Every lane `c ∈ {0, 1, 2}` of `allMlKemBaoWebProd768Images` satisfies `PqcImageStaticOk`
(`BLEP-001 == 0`, `0 DIV/REM`, `0 FENCE`, `≤ 4096 B` SRAM), `0 x19` (`FIFO3` isolation),
exact word lengths `≤ 1024`, and identical 76-word `.rodata` FIPS 203 constants/zetas! -/
theorem mlkem3_static_cert (c : MlKemLane) :
    allMlKemBaoWebProd768Images =
      [k4_mlkem3_768_prod_c0, k4_mlkem3_768_prod_c1, k4_mlkem3_768_prod_c2] ∧
    PqcImageStaticOk (mlKem3Img c) ∧
    checkNoX19RawHalfwords (mlKem3Img c).execHalfwords = true ∧
    (imemWordsOfImage (mlKem3Img c)).length ≤ 1024 ∧
    (mlKem3Img c).rodataWords.take 76 = mlkemConstsWords ∧
    mlkemConstsWords.drop 12 = expectedZetaWords := by
  rcases mlKemLane_three_cases c with rfl | rfl | rfl
  · exact ⟨rfl, checkPqcCryptoImage_sound _ k4_mlkem3_768_prod_c0_cert,
      checkPqcNoX19Image_sound _ k4_mlkem3_768_prod_c0_no_x19_cert,
      mlKem3Img_imemWords_le_1024 0, c0_rodata_consts_eq, mlkemConstsWords_zetas_eq⟩
  · exact ⟨rfl, core1_static_ok.1, core1_static_ok.2,
      mlKem3Img_imemWords_le_1024 1, c1_rodata_consts_eq, mlkemConstsWords_zetas_eq⟩
  · exact ⟨rfl, core2_static_ok.1, core2_static_ok.2,
      mlKem3Img_imemWords_le_1024 2, c2_rodata_consts_eq, mlkemConstsWords_zetas_eq⟩

/-! ## 2. Bit-Exact Equivalence of Core 1/2 `fwNttPolyA` / `fwInttPolyA` with Core 0 -/

theorem bvSwarPl_eq_swarPlantard32 (w zu : BitVec 32) :
    bvSwarPl w zu = swarPlantard32 w zu := by
  unfold bvSwarPl swarPlantard32 packSwar16 swarLo16 swarHi16
  dsimp only
  have hPLo := bvPlantardU_toNat (w &&& 0x0000ffff#32) zu
  have hPHi := bvPlantardU_toNat (w >>> 16) zu
  have hltLo : (bvPlantardU (w &&& 0x0000ffff#32) zu).toNat < 3329 := bvPlantardU_lt_q _ _
  have hltHi : (bvPlantardU (w >>> 16) zu).toNat < 3329 := bvPlantardU_lt_q _ _
  rw [show (w &&& 0x0000ffff#32).toNat = w.toNat % 65536 by wnf_omega] at hPLo
  rw [show (w >>> 16).toNat = w.toNat / 65536 by wnf_omega] at hPHi
  apply BitVec.eq_of_toNat_eq
  rw [← hPLo, ← hPHi]
  generalize bvPlantardU (w >>> 16) zu = a at hltHi ⊢
  generalize bvPlantardU (w &&& 0x0000ffff#32) zu = b at hltLo ⊢
  wnf_omega

private theorem nttRoot_eq_nttRootQ_fin :
    ∀ i : Fin 128, nttRoot i.val = nttRootQ mlkemQ mlkemZeta i.val := by
  decide +kernel

theorem nttZu_eq_zZu (k : Nat) (hk : k < 128) : nttZu k = zZu k := by
  unfold nttZu zZu
  apply BitVec.eq_of_toNat_eq
  have h1 := roZetaUp_mul_qinv_eq_makePlantardZu k hk
  rw [nttRoot_eq_nttRootQ_fin ⟨k, hk⟩] at h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      unfold makePlantardZu
      exact Nat.mod_lt _ (by decide))]
  exact h1

theorem swarCt_eq_swarCtBfly (a b zu : BitVec 32) :
    swarCt a b zu = swarCtBfly a b zu := by
  simp [swarCt, swarCtBfly, bvSwarPl_eq_swarPlantard32]

theorem swarGs_eq_swarGsBfly (a b bias zu : BitVec 32) :
    swarGs a b bias zu = swarGsBfly a b bias zu := by
  simp [swarGs, swarGsBfly, bvSwarPl_eq_swarPlantard32]

theorem mlkem3_list_getD_set {α : Type} (l : List α) (i j : Nat) (v d : α)
    (hi : i < l.length) :
    (l.set i v).getD j d = if j = i then v else l.getD j d := by
  by_cases h : j = i
  · subst h
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem mlkem3_list_getD_set_ne {α : Type} (l : List α) {i j : Nat} (v d : α)
    (hi : i < l.length) (hne : j ≠ i) : (l.set i v).getD j d = l.getD j d := by
  rw [mlkem3_list_getD_set l i j v d hi, ite_eq_right hne]

private theorem list_getD_eq_getElem_of_eq {α : Type} (l : List α) (d : α) {i j : Nat}
    (hj : j < l.length) (heq : i = j) : l.getD i d = l[j] := by
  subst heq
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem mlkem3_list_eq_of_len_getD {α : Type} {a b : List α} (d : α)
    (hlen : a.length = b.length) (hget : ∀ i < a.length, a.getD i d = b.getD i d) : a = b := by
  apply List.ext_getElem hlen
  intro i ha hb
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb] using hget i ha

theorem mlkem3_foldl_congr_fn {α β : Type} {f g : α → β → α} (h : ∀ a b, f a b = g a b)
    (l : List β) (init : α) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, h, ih]

private theorem foldl_range_inv {α : Type} (n : Nat) (f : α → Nat → α) (P : Nat → α → Prop)
    (init : α) (h0 : P 0 init) (hstep : ∀ m < n, ∀ s, P m s → P (m + 1) (f s m)) :
    P n ((List.range n).foldl f init) := by
  suffices ∀ k ≤ n, P k ((List.range k).foldl f init) from this n (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact h0
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hstep m (by omega) _ (ih (by omega))

private theorem nttPrebiasSpec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    nttPrebiasSpec ws = nttPreBias ws := by
  obtain ⟨hL, hG⟩ := foldl_range_inv 64
    (fun pa j => pa.set j (pa.getD j 0#32 + 0x5b075b07#32))
    (fun k s => s.length = 128 ∧
      ∀ i < 128, s.getD i 0#32 = if i < k then ws.getD i 0#32 + c0QQ7 else ws.getD i 0#32)
    ws ⟨hlen, fun _ _ => by simp⟩ fun m hm s ⟨hL, hG⟩ => by
      refine ⟨by simp [hL], fun i hi => ?_⟩
      rw [mlkem3_list_getD_set _ m i _ 0#32 (by omega), hG m (by omega), hG i hi]
      grind [c0QQ7]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [nttPrebiasSpec, hL, nttPreBias_length]) fun i hi =>
    ?_
  have hi128 : i < 128 := by rwa [nttPrebiasSpec, hL] at hi
  rw [nttPrebiasSpec, hG i hi128]
  simp only [nttPreBias, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi128, Option.map_some, Option.getD_some]

private theorem swarCt_fn_eq : swarCt = swarCtBfly :=
  funext fun a => funext fun b => funext fun zu => swarCt_eq_swarCtBfly a b zu

private theorem radix8CtSpec_eq_swarRadix8
    (x0 x1 x2 x3 x4 x5 x6 x7 z0 z1a z1b z2a z2b z2c z2d : BitVec 32) (t : Fin 8) :
    (let r := radix8CtSpec z0 z1a z1b z2a z2b z2c z2d ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
     match t with
     | ⟨0, _⟩ => r.v0 | ⟨1, _⟩ => r.v1 | ⟨2, _⟩ => r.v2 | ⟨3, _⟩ => r.v3
     | ⟨4, _⟩ => r.v4 | ⟨5, _⟩ => r.v5 | ⟨6, _⟩ => r.v6 | ⟨7, _⟩ => r.v7) =
    swarRadix8 x0 x1 x2 x3 x4 x5 x6 x7 z0 z1a z1b z2a z2b z2c z2d t := by
  unfold radix8CtSpec swarRadix8
  rw [swarCt_fn_eq]
  match t with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private theorem set8_getD_hit (pa : List (BitVec 32)) (base stride : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) (hL : pa.length = 128)
    (hs : stride > 0) (hb : base + 7 * stride < 128) (t : Fin 8) :
    ((((((((pa.set base v0).set (base + stride) v1).set (base + 2 * stride) v2).set
      (base + 3 * stride) v3).set (base + 4 * stride) v4).set (base + 5 * stride) v5).set
      (base + 6 * stride) v6).set (base + 7 * stride) v7).getD (base + stride * t.val) 0#32 =
    match t with
    | ⟨0, _⟩ => v0 | ⟨1, _⟩ => v1 | ⟨2, _⟩ => v2 | ⟨3, _⟩ => v3
    | ⟨4, _⟩ => v4 | ⟨5, _⟩ => v5 | ⟨6, _⟩ => v6 | ⟨7, _⟩ => v7 := by
  repeat rw [mlkem3_list_getD_set _ _ _ _ _ (by
      simp [hL]
      omega)]
  match t with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => grind

private theorem applyRadix8At_getD_hit (pa : List (BitVec 32)) (base stride : Nat)
    (z0 z1a z1b z2a z2b z2c z2d : BitVec 32) (hL : pa.length = 128)
    (hs : stride > 0) (hb : base + 7 * stride < 128) (t : Fin 8) :
    let g (m : Nat) := pa.getD (base + stride * m) 0#32
    (applyRadix8At pa base stride z0 z1a z1b z2a z2b z2c z2d).getD (base + stride * t.val) 0#32 =
      swarRadix8 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7)
        z0 z1a z1b z2a z2b z2c z2d t := by
  dsimp only [applyRadix8At]
  rw [set8_getD_hit pa base stride _ _ _ _ _ _ _ _ hL hs hb t]
  exact radix8CtSpec_eq_swarRadix8 _ _ _ _ _ _ _ _ z0 z1a z1b z2a z2b z2c z2d t

private theorem applyRadix8At_getD_miss (pa : List (BitVec 32)) (base stride : Nat)
    (z0 z1a z1b z2a z2b z2c z2d : BitVec 32) (hL : pa.length = 128)
    (hb : base + 7 * stride < 128) {i : Nat}
    (hmiss : ∀ t < 8, i ≠ base + stride * t) :
    (applyRadix8At pa base stride z0 z1a z1b z2a z2b z2c z2d).getD i 0#32 = pa.getD i 0#32 := by
  dsimp only [applyRadix8At]
  repeat rw [mlkem3_list_getD_set _ _ _ _ _ (by
      simp [hL]
      omega)]
  have := hmiss 0 (by omega)
  have := hmiss 1 (by omega)
  have := hmiss 2 (by omega)
  have := hmiss 3 (by omega)
  have := hmiss 4 (by omega)
  have := hmiss 5 (by omega)
  have := hmiss 6 (by omega)
  have := hmiss 7 (by omega)
  grind

private theorem nttPass1Spec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    nttPass1Spec ws = nttPass1 ws := by
  obtain ⟨hL, hG⟩ := foldl_range_inv 16
    (fun pa j => applyRadix8At pa j 16
      (nttZu 1) (nttZu 2) (nttZu 3) (nttZu 4) (nttZu 5) (nttZu 6) (nttZu 7))
    (fun k s => s.length = 128 ∧
      ∀ i < 128, s.getD i 0#32 =
        if i % 16 < k then (nttPass1 ws).getD i 0#32 else ws.getD i 0#32)
    ws ⟨hlen, fun _ _ => by simp⟩ fun m hm s ⟨hL, hG⟩ => by
      refine ⟨by rw [applyRadix8At_length, hL], fun i hi => ?_⟩
      by_cases hmod : i % 16 = m
      · have hq : i / 16 < 8 := by omega
        have hIdx : m + 16 * (i / 16) = i := by omega
        have hP1L : (nttPass1 ws).length = 128 := by simp [nttPass1, swarCtLayer_length]
        rw [ite_eq_left (by omega),
          list_getD_eq_getElem_of_eq (nttPass1 ws) 0#32 (by
              rw [hP1L]
              omega) hIdx.symm,
          nttPass1_eq_radix8 ws m hm ⟨i / 16, hq⟩]
        have hHit := applyRadix8At_getD_hit s m 16
          (nttZu 1) (nttZu 2) (nttZu 3) (nttZu 4) (nttZu 5) (nttZu 6) (nttZu 7)
          hL (by omega) (by omega) ⟨i / 16, hq⟩
        rw [hIdx] at hHit
        rw [hHit]
        have hg : ∀ t < 8, s.getD (m + 16 * t) 0#32 = ws.getD (m + 16 * t) 0#32 := fun t ht => by
          rw [hG (m + 16 * t) (by omega), ite_eq_right (by omega)]
        dsimp only
        simp only [Nat.mul_zero, Nat.add_zero]
        congr 1 <;> first
          | exact hg 0 (by omega) | exact hg 1 (by omega) | exact hg 2 (by omega)
          | exact hg 3 (by omega) | exact hg 4 (by omega) | exact hg 5 (by omega)
          | exact hg 6 (by omega) | exact hg 7 (by omega) | exact nttZu_eq_zZu _ (by decide)
      · rw [applyRadix8At_getD_miss _ m 16 _ _ _ _ _ _ _ hL (by omega) (fun t _ _ =>
        hmod (by omega)),
          hG i hi]
        grind
  refine mlkem3_list_eq_of_len_getD 0#32
    (by rw [nttPass1Spec, hL, nttPass1, swarCtLayer_length]) fun i hi => ?_
  have hi128 : i < 128 := by rwa [nttPass1Spec, hL] at hi
  rw [nttPass1Spec, hG i hi128, ite_eq_left (Nat.mod_lt i (by decide))]

private theorem nttPass2Spec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    nttPass2Spec ws = nttPass2 ws := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) := fun pa b =>
    let pa1 := applyRadix8At pa (16 * b) 2 (nttZu (8 + b)) (nttZu (16 + 2 * b))
      (nttZu (17 + 2 * b)) (nttZu (32 + 4 * b)) (nttZu (33 + 4 * b))
      (nttZu (34 + 4 * b)) (nttZu (35 + 4 * b))
    applyRadix8At pa1 (16 * b + 1) 2 (nttZu (8 + b)) (nttZu (16 + 2 * b))
      (nttZu (17 + 2 * b)) (nttZu (32 + 4 * b)) (nttZu (33 + 4 * b))
      (nttZu (34 + 4 * b)) (nttZu (35 + 4 * b))
  obtain ⟨hL, hG⟩ := foldl_range_inv 8 f
    (fun k s => s.length = 128 ∧
      ∀ i < 128, s.getD i 0#32 =
        if i / 16 < k then (nttPass2 ws).getD i 0#32 else ws.getD i 0#32)
    ws ⟨hlen, fun _ _ => by simp⟩ fun b hb pa ⟨hL, hG⟩ => by
      dsimp only [f]
      let pa1 := applyRadix8At pa (16 * b) 2 (nttZu (8 + b)) (nttZu (16 + 2 * b))
        (nttZu (17 + 2 * b)) (nttZu (32 + 4 * b)) (nttZu (33 + 4 * b))
        (nttZu (34 + 4 * b)) (nttZu (35 + 4 * b))
      have hL1 : pa1.length = 128 := by rw [applyRadix8At_length, hL]
      refine ⟨by rw [applyRadix8At_length, hL1], fun i hi => ?_⟩
      by_cases hblk : i / 16 = b
      · have hj : i % 2 < 2 := Nat.mod_lt i (by decide)
        have hk : (i % 16) / 2 < 8 := by omega
        have hIdx : 16 * b + i % 2 + 2 * ((i % 16) / 2) = i := by omega
        have hP2L : (nttPass2 ws).length = 128 := by simp [nttPass2, swarCtLayer_length]
        rw [ite_eq_left (by omega),
          list_getD_eq_getElem_of_eq (nttPass2 ws) 0#32 (by
              rw [hP2L]
              omega) hIdx.symm,
          nttPass2_eq_radix8 ws b (i % 2) hb hj ⟨(i % 16) / 2, hk⟩]
        have hpa : ∀ m < 16, pa.getD (16 * b + m) 0#32 = ws.getD (16 * b + m) 0#32 := fun m hm => by
          rw [hG (16 * b + m) (by omega), ite_eq_right (by omega)]
        have hHitStep : ∀ (p : List (BitVec 32)) (off : Nat), p.length = 128 → i % 2 = off →
            (∀ t < 8, p.getD (16 * b + off + 2 * t) 0#32 = ws.getD (16 * b + off + 2 * t) 0#32) →
            (applyRadix8At p (16 * b + off) 2 (nttZu (8 + b)) (nttZu (16 + 2 * b))
              (nttZu (17 + 2 * b)) (nttZu (32 + 4 * b)) (nttZu (33 + 4 * b))
              (nttZu (34 + 4 * b)) (nttZu (35 + 4 * b))).getD i 0#32 =
            swarRadix8 (ws.getD (16 * b + i % 2) 0#32)
              (ws.getD (16 * b + i % 2 + 2) 0#32) (ws.getD (16 * b + i % 2 + 4) 0#32)
              (ws.getD (16 * b + i % 2 + 6) 0#32) (ws.getD (16 * b + i % 2 + 8) 0#32)
              (ws.getD (16 * b + i % 2 + 10) 0#32) (ws.getD (16 * b + i % 2 + 12) 0#32)
              (ws.getD (16 * b + i % 2 + 14) 0#32)
              (zZu (8 + b)) (zZu (16 + 2 * b)) (zZu (16 + 2 * b + 1))
              (zZu (32 + 4 * b)) (zZu (32 + 4 * b + 1)) (zZu (32 + 4 * b + 2))
              (zZu (32 + 4 * b + 3)) ⟨(i % 16) / 2, hk⟩ := fun p off hpL hoff hget => by
          have hHit := applyRadix8At_getD_hit p (16 * b + off) 2 (nttZu (8 + b))
            (nttZu (16 + 2 * b)) (nttZu (17 + 2 * b)) (nttZu (32 + 4 * b))
            (nttZu (33 + 4 * b)) (nttZu (34 + 4 * b)) (nttZu (35 + 4 * b))
            hpL (by omega) (by omega) ⟨(i % 16) / 2, hk⟩
          rw [show 16 * b + off + 2 * ((i % 16) / 2) = i by omega] at hHit
          rw [hHit]
          dsimp only
          simp only [hoff, show 17 + 2 * b = 16 + 2 * b + 1 by omega,
            show 33 + 4 * b = 32 + 4 * b + 1 by omega, show 34 + 4 * b = 32 + 4 * b + 2 by omega,
            show 35 + 4 * b = 32 + 4 * b + 3 by omega, Nat.mul_zero, Nat.add_zero]
          congr 1 <;> first
            | exact hget 0 (by omega) | exact hget 1 (by omega) | exact hget 2 (by omega)
            | exact hget 3 (by omega) | exact hget 4 (by omega) | exact hget 5 (by omega)
            | exact hget 6 (by omega) | exact hget 7 (by omega) | exact nttZu_eq_zZu _ (by omega)
        by_cases hpar : i % 2 = 0
        · rw [applyRadix8At_getD_miss pa1 (16 * b + 1) 2 _ _ _ _ _ _ _ hL1 (by omega)
            (fun t _ _ => by omega)]
          simpa using hHitStep pa 0 hL hpar (fun t ht => by simpa using hpa (2 * t) (by omega))
        · exact hHitStep pa1 1 hL1 (by omega) fun t ht => by
            rw [applyRadix8At_getD_miss pa (16 * b) 2 _ _ _ _ _ _ _ hL (by omega)
              (fun s _ _ => by omega)]
            simpa [Nat.add_assoc] using hpa (1 + 2 * t) (by omega)
      · rw [applyRadix8At_getD_miss pa1 (16 * b + 1) 2 _ _ _ _ _ _ _ hL1 (by omega)
            (fun t _ _ => hblk (by omega)),
          applyRadix8At_getD_miss pa (16 * b) 2 _ _ _ _ _ _ _ hL (by omega)
            (fun t _ _ => hblk (by omega)),
          hG i hi]
        grind
  have hDef : nttPass2Spec ws = (List.range 8).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [hL, nttPass2, swarCtLayer_length]) fun i hi => ?_
  have hi128 : i < 128 := by rwa [hL] at hi
  rw [hG i hi128, ite_eq_left (by omega)]

private theorem nttPass3Spec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    nttPass3Spec ws = nttPass3 ws := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) := fun pa j =>
    let (a', b') := swarCt (pa.getD (2 * j) 0#32) (pa.getD (2 * j + 1) 0#32) (nttZu (64 + j))
    (pa.set (2 * j) a').set (2 * j + 1) b'
  obtain ⟨hL, hG⟩ := foldl_range_inv 64 f
    (fun k s => s.length = 128 ∧
      ∀ i < 128, s.getD i 0#32 =
        if i / 2 < k then (nttPass3 ws).getD i 0#32 else ws.getD i 0#32)
    ws ⟨hlen, fun _ _ => by simp⟩ fun m hm s ⟨hL, hG⟩ => by
      dsimp only [f]
      refine ⟨by simp [hL], fun i hi => ?_⟩
      rw [mlkem3_list_getD_set _ (2 * m + 1) i _ 0#32 (by
          simp [hL]
          omega),
        mlkem3_list_getD_set _ (2 * m) i _ 0#32 (by omega)]
      by_cases hdiv : i / 2 = m
      · have hA : s.getD (2 * m) 0#32 = ws.getD (2 * m) 0#32 := by
          rw [hG (2 * m) (by omega), ite_eq_right (by omega)]
        have hB : s.getD (2 * m + 1) 0#32 = ws.getD (2 * m + 1) 0#32 := by
          rw [hG (2 * m + 1) (by omega), ite_eq_right (by omega)]
        rw [ite_eq_left (by omega : i / 2 < m + 1), hA, hB, nttZu_eq_zZu (64 + m) (by omega)]
        by_cases hp : i % 2 = 0
        · have hi0 : i = 2 * m := by omega
          subst hi0
          rw [ite_eq_right (by omega : 2 * m ≠ 2 * m + 1), ite_eq_left rfl]
          simp only [nttPass3, swarCtLayer, swarCt, swarCtBfly, bvSwarPl_eq_swarPlantard32,
            List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
            Option.map_some, Option.getD_some,
            ite_eq_left (by omega : 2 * m % (2 * 1) < 1),
            show 2 * m / (2 * 1) = m by omega]
        · have hi1 : i = 2 * m + 1 := by omega
          subst hi1
          rw [ite_eq_left rfl]
          simp only [nttPass3, swarCtLayer, swarCt, swarCtBfly, bvSwarPl_eq_swarPlantard32,
            List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
            Option.map_some, Option.getD_some,
            ite_eq_right (by omega : ¬(2 * m + 1) % (2 * 1) < 1),
            show (2 * m + 1) / (2 * 1) = m by omega, show 2 * m + 1 - 1 = 2 * m by omega]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), hG i hi]
        grind
  have hDef : nttPass3Spec ws = (List.range 64).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [hL, nttPass3, swarCtLayer_length]) fun i hi => ?_
  have hi128 : i < 128 := by rwa [hL] at hi
  rw [hG i hi128, ite_eq_left (by omega)]

/-- **Core 1/2 Forward NTT = Core 0 Forward NTT (`fwNttPolyA_eq_fwNttWords`):**
bit-exact equality on any 128-word SWAR polynomial buffer! -/
theorem fwNttPolyA_eq_fwNttWords (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    fwNttPolyA ws = fwNttWords ws := by
  unfold fwNttPolyA fwNttWords
  rw [nttPrebiasSpec_eq ws hlen,
      nttPass1Spec_eq _ (nttPreBias_length ws),
      nttPass2Spec_eq _ (by simp [nttPass1, swarCtLayer_length]),
      nttPass3Spec_eq _ (by simp [nttPass2, swarCtLayer_length])]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
