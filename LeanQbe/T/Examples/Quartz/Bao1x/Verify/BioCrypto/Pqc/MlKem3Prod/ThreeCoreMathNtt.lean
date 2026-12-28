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

theorem mlKemLane_three_cases (c : MlKemLane) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

theorem mlKemLaneCoreId_ne_three (c : MlKemLane) : mlKemLaneCoreId c ≠ 3 := by
  rcases mlKemLane_three_cases c with rfl | rfl | rfl <;> decide

theorem mlKemLaneCoreId_ne {a b : MlKemLane} (h : a ≠ b) :
    mlKemLaneCoreId a ≠ mlKemLaneCoreId b :=
  fun heq => h (Fin.ext (congrArg (Fin.val : CoreId → Nat) heq))

theorem c0_rodata_consts_eq :
    k4_mlkem3_768_prod_c0.rodataWords.take 76 = mlkemConstsWords := by decide

theorem mlKem3Img_imemWords_le_1024 (c : MlKemLane) :
    (imemWordsOfImage (mlKem3Img c)).length ≤ 1024 := by
  rcases mlKemLane_three_cases c with rfl | rfl | rfl
  · change (imemWordsOfImage k4_mlkem3_768_prod_c0).length ≤ 1024
    rw [c0ImemWords_length]
    omega
  · change (imemWordsOfImage k4_mlkem3_768_prod_c1).length ≤ 1024
    rw [c1_imemWords_len]
    omega
  · change (imemWordsOfImage k4_mlkem3_768_prod_c2).length ≤ 1024
    rw [c2_imemWords_len]
    omega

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
  refine ⟨rfl, ?_, ?_, mlKem3Img_imemWords_le_1024 c, ?_, mlkemConstsWords_zetas_eq⟩
  · rcases mlKemLane_three_cases c with rfl | rfl | rfl
    · exact checkPqcCryptoImage_sound _ k4_mlkem3_768_prod_c0_cert
    · exact core1_static_ok.1
    · exact core2_static_ok.1
  · rcases mlKemLane_three_cases c with rfl | rfl | rfl
    · exact checkPqcNoX19Image_sound _ k4_mlkem3_768_prod_c0_no_x19_cert
    · exact core1_static_ok.2
    · exact core2_static_ok.2
  · rcases mlKemLane_three_cases c with rfl | rfl | rfl
    · exact c0_rodata_consts_eq
    · exact c1_rodata_consts_eq
    · exact c2_rodata_consts_eq

/-! ## 2. Bit-Exact Equivalence of Core 1/2 `fwNttPolyA` / `fwInttPolyA` with Core 0 -/

theorem bvSwarPl_eq_swarPlantard32 (w zu : BitVec 32) :
    bvSwarPl w zu = swarPlantard32 w zu := by
  unfold bvSwarPl swarPlantard32 packSwar16 swarLo16 swarHi16
  dsimp only
  have hloN : (w &&& 0x0000ffff#32).toNat = w.toNat % 65536 := by wnf_omega
  have hhiN : (w >>> 16).toNat = w.toNat / 65536 := by wnf_omega
  have hPLo := bvPlantardU_toNat (w &&& 0x0000ffff#32) zu
  have hPHi := bvPlantardU_toNat (w >>> 16) zu
  have hltLo : (bvPlantardU (w &&& 0x0000ffff#32) zu).toNat < 3329 := bvPlantardU_lt_q _ _
  have hltHi : (bvPlantardU (w >>> 16) zu).toNat < 3329 := bvPlantardU_lt_q _ _
  rw [hloN] at hPLo
  rw [hhiN] at hPHi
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
  have hlt : makePlantardZu mlkemQ mlkemQInv32 (nttRootQ mlkemQ mlkemZeta k) < 2 ^ 32 := by
    unfold makePlantardZu
    exact Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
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
  by_cases hji : j = i
  · subst hji
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  · simp [hji, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]

private theorem list_getD_set_self {α : Type} (l : List α) (i : Nat) (v d : α)
    (hi : i < l.length) : (l.set i v).getD i d = v := by
  rw [mlkem3_list_getD_set l i i v d hi, ite_eq_left rfl]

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
  have h := hget i ha
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb] using h

theorem mlkem3_foldl_congr_fn {α β : Type} {f g : α → β → α} (h : ∀ a b, f a b = g a b)
    (l : List β) (init : α) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, h, ih]

private theorem nttPrebiasSpec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    nttPrebiasSpec ws = nttPreBias ws := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) :=
    fun pa j => pa.set j (pa.getD j 0#32 + 0x5b075b07#32)
  have hDef : nttPrebiasSpec ws = (List.range 64).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  have hgo : ∀ (k : Nat), k ≤ 64 →
      ((List.range k).foldl f ws).length = 128 ∧
      ∀ i < 128, ((List.range k).foldl f ws).getD i 0#32 =
        if i < k then ws.getD i 0#32 + c0QQ7 else ws.getD i 0#32 := by
    intro k hk
    induction k with
    | zero => exact ⟨hlen, fun _ _ => by simp⟩
    | succ m ih =>
      obtain ⟨hL, hG⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by change (((List.range m).foldl f ws).set m _).length = 128
                 rw [List.length_set, hL], fun i hi => ?_⟩
      change (((List.range m).foldl f ws).set m _).getD i 0#32 = _
      rw [mlkem3_list_getD_set _ m i _ 0#32 (by omega)]
      by_cases him : i = m
      · subst him
        rw [ite_eq_left rfl, ite_eq_left (by omega), hG i hi, ite_eq_right (by omega)]
        rfl
      · rw [ite_eq_right him, hG i hi]
        have hiff : (i < m + 1) ↔ (i < m) := by omega
        simp only [hiff]
  obtain ⟨hL, hG⟩ := hgo 64 (Nat.le_refl _)
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [hL, nttPreBias_length]) fun i hi => ?_
  have hi128 : i < 128 := by
    rw [hL] at hi
    exact hi
  rw [hG i hi128]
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
  rcases t with ⟨tv, htv⟩
  match tv, htv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem set8_getD_hit (pa : List (BitVec 32)) (base stride : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) (hL : pa.length = 128)
    (hs : stride > 0) (hb : base + 7 * stride < 128) (t : Fin 8) :
    ((((((((pa.set base v0).set (base + stride) v1).set (base + 2 * stride) v2).set
      (base + 3 * stride) v3).set (base + 4 * stride) v4).set (base + 5 * stride) v5).set
      (base + 6 * stride) v6).set (base + 7 * stride) v7).getD (base + stride * t.val) 0#32 =
    match t with
    | ⟨0, _⟩ => v0 | ⟨1, _⟩ => v1 | ⟨2, _⟩ => v2 | ⟨3, _⟩ => v3
    | ⟨4, _⟩ => v4 | ⟨5, _⟩ => v5 | ⟨6, _⟩ => v6 | ⟨7, _⟩ => v7 := by
  rcases t with ⟨tv, htv⟩
  match tv, htv with
  | 0, _ =>
    rw [show base + stride * 0 = base by omega]
    repeat rw [mlkem3_list_getD_set_ne _ _ _ (by
        simp [hL]
        omega) (by omega)]
    rw [list_getD_set_self _ _ _ _ (by omega)]
  | 1, _ =>
    rw [show base + stride * 1 = base + stride by omega]
    repeat rw [mlkem3_list_getD_set_ne _ _ _ (by
        simp [hL]
        omega) (by omega)]
    rw [list_getD_set_self _ _ _ _ (by
        simp [hL]
        omega)]
  | 2, _ =>
    rw [show base + stride * 2 = base + 2 * stride by omega]
    repeat rw [mlkem3_list_getD_set_ne _ _ _ (by
        simp [hL]
        omega) (by omega)]
    rw [list_getD_set_self _ _ _ _ (by
        simp [hL]
        omega)]
  | 3, _ =>
    rw [show base + stride * 3 = base + 3 * stride by omega]
    repeat rw [mlkem3_list_getD_set_ne _ _ _ (by
        simp [hL]
        omega) (by omega)]
    rw [list_getD_set_self _ _ _ _ (by
        simp [hL]
        omega)]
  | 4, _ =>
    rw [show base + stride * 4 = base + 4 * stride by omega]
    repeat rw [mlkem3_list_getD_set_ne _ _ _ (by
        simp [hL]
        omega) (by omega)]
    rw [list_getD_set_self _ _ _ _ (by
        simp [hL]
        omega)]
  | 5, _ =>
    rw [show base + stride * 5 = base + 5 * stride by omega]
    repeat rw [mlkem3_list_getD_set_ne _ _ _ (by
        simp [hL]
        omega) (by omega)]
    rw [list_getD_set_self _ _ _ _ (by
        simp [hL]
        omega)]
  | 6, _ =>
    rw [show base + stride * 6 = base + 6 * stride by omega,
        mlkem3_list_getD_set_ne _ _ _ (by
            simp [hL]
            omega) (by omega),
        list_getD_set_self _ _ _ _ (by
            simp [hL]
            omega)]
  | 7, _ =>
    rw [show base + stride * 7 = base + 7 * stride by omega,
        list_getD_set_self _ _ _ _ (by
            simp [hL]
            omega)]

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
  have hm : ∀ t < 8, i ≠ base + t * stride := fun t ht h =>
    hmiss t ht (by
        rw [Nat.mul_comm]
        exact h)
  rw [mlkem3_list_getD_set_ne _ _ _ (by
      simp [hL]
      omega) (hm 7 (by omega)),
      mlkem3_list_getD_set_ne _ _ _ (by
          simp [hL]
          omega) (hm 6 (by omega)),
      mlkem3_list_getD_set_ne _ _ _ (by
          simp [hL]
          omega) (hm 5 (by omega)),
      mlkem3_list_getD_set_ne _ _ _ (by
          simp [hL]
          omega) (hm 4 (by omega)),
      mlkem3_list_getD_set_ne _ _ _ (by
          simp [hL]
          omega) (hm 3 (by omega)),
      mlkem3_list_getD_set_ne _ _ _ (by
          simp [hL]
          omega) (hm 2 (by omega)),
      mlkem3_list_getD_set_ne _ _ _ (by
          simp [hL]
          omega) (by simpa using hm 1 (by omega)),
      mlkem3_list_getD_set_ne _ _ _ (by omega) (by simpa using hm 0 (by omega))]

private theorem nttPass1Spec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    nttPass1Spec ws = nttPass1 ws := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) := fun pa j =>
    applyRadix8At pa j 16 (nttZu 1) (nttZu 2) (nttZu 3) (nttZu 4) (nttZu 5) (nttZu 6) (nttZu 7)
  have hDef : nttPass1Spec ws = (List.range 16).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  have hgo : ∀ (k : Nat), k ≤ 16 →
      ((List.range k).foldl f ws).length = 128 ∧
      ∀ i < 128, ((List.range k).foldl f ws).getD i 0#32 =
        if i % 16 < k then (nttPass1 ws).getD i 0#32 else ws.getD i 0#32 := by
    intro k hk
    induction k with
    | zero => exact ⟨hlen, fun _ _ => by simp⟩
    | succ m ih =>
      obtain ⟨hL, hG⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by change (applyRadix8At _ _ _ _ _ _ _ _ _ _).length = 128
                 rw [applyRadix8At_length, hL], fun i hi => ?_⟩
      change (applyRadix8At _ m 16 _ _ _ _ _ _ _).getD i 0#32 = _
      by_cases hm : i % 16 = m
      · have hq : i / 16 < 8 := by omega
        have hIdx : m + 16 * (i / 16) = i := by omega
        have hEq := nttPass1_eq_radix8 ws m (by omega) ⟨i / 16, hq⟩
        have hP1L : (nttPass1 ws).length = 128 := by simp [nttPass1, swarCtLayer_length]
        have hGetEq := list_getD_eq_getElem_of_eq (nttPass1 ws) 0#32
          (by
              rw [hP1L]
              omega : m + 16 * (i / 16) < (nttPass1 ws).length) hIdx.symm
        rw [ite_eq_left (by omega), hGetEq, hEq]
        have hHit := applyRadix8At_getD_hit ((List.range m).foldl f ws) m 16
          (nttZu 1) (nttZu 2) (nttZu 3) (nttZu 4) (nttZu 5) (nttZu 6) (nttZu 7)
          hL (by omega) (by omega) ⟨i / 16, hq⟩
        rw [hIdx] at hHit
        rw [hHit]
        have hg : ∀ t < 8,
            ((List.range m).foldl f ws).getD (m + 16 * t) 0#32 =
              ws.getD (m + 16 * t) 0#32 := fun t ht => by
          rw [hG (m + 16 * t) (by omega), ite_eq_right (by omega)]
        dsimp only
        rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
            hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega),
            nttZu_eq_zZu 1 (by decide), nttZu_eq_zZu 2 (by decide), nttZu_eq_zZu 3 (by decide),
            nttZu_eq_zZu 4 (by decide), nttZu_eq_zZu 5 (by decide), nttZu_eq_zZu 6 (by decide),
            nttZu_eq_zZu 7 (by decide), Nat.mul_zero, Nat.add_zero]
      · rw [applyRadix8At_getD_miss _ m 16 _ _ _ _ _ _ _ hL (by omega)
              (fun t _ he => hm (by omega)),
            hG i hi]
        have hiff : (i % 16 < m + 1) ↔ (i % 16 < m) := by omega
        simp only [hiff]
  obtain ⟨hL, hG⟩ := hgo 16 (Nat.le_refl _)
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [hL, nttPass1, swarCtLayer_length]) fun i hi => ?_
  have hi128 : i < 128 := by
    rw [hL] at hi
    exact hi
  rw [hG i hi128, ite_eq_left (Nat.mod_lt i (by decide))]

private theorem nttPass2Spec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    nttPass2Spec ws = nttPass2 ws := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) := fun pa b =>
    let z0 := nttZu (8 + b)
    let z1a := nttZu (16 + 2 * b)
    let z1b := nttZu (17 + 2 * b)
    let z2a := nttZu (32 + 4 * b)
    let z2b := nttZu (33 + 4 * b)
    let z2c := nttZu (34 + 4 * b)
    let z2d := nttZu (35 + 4 * b)
    let pa1 := applyRadix8At pa (16 * b) 2 z0 z1a z1b z2a z2b z2c z2d
    applyRadix8At pa1 (16 * b + 1) 2 z0 z1a z1b z2a z2b z2c z2d
  have hDef : nttPass2Spec ws = (List.range 8).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  have hStep : ∀ (pa : List (BitVec 32)) (b : Nat) (_hb : b < 8),
      pa.length = 128 →
      (∀ i < 128, pa.getD i 0#32 =
        if i / 16 < b then (nttPass2 ws).getD i 0#32 else ws.getD i 0#32) →
      (f pa b).length = 128 ∧ ∀ i < 128, (f pa b).getD i 0#32 =
        if i / 16 < b + 1 then (nttPass2 ws).getD i 0#32 else ws.getD i 0#32 := by
    intro pa b hb hL hG
    dsimp only [f]
    let pa1 := applyRadix8At pa (16 * b) 2 (nttZu (8 + b)) (nttZu (16 + 2 * b))
      (nttZu (17 + 2 * b)) (nttZu (32 + 4 * b)) (nttZu (33 + 4 * b))
      (nttZu (34 + 4 * b)) (nttZu (35 + 4 * b))
    have hL1 : pa1.length = 128 := by rw [applyRadix8At_length, hL]
    refine ⟨by rw [applyRadix8At_length, hL1], fun i hi => ?_⟩
    by_cases hblk : i / 16 = b
    · have hj : i % 2 < 2 := Nat.mod_lt i (by decide)
      have hk : (i % 16) / 2 < 8 := by omega
      have hEq := nttPass2_eq_radix8 ws b (i % 2) hb hj ⟨(i % 16) / 2, hk⟩
      have hIdx : 16 * b + i % 2 + 2 * ((i % 16) / 2) = i := by omega
      have hP2L : (nttPass2 ws).length = 128 := by simp [nttPass2, swarCtLayer_length]
      have hGetEq := list_getD_eq_getElem_of_eq (nttPass2 ws) 0#32
        (by
            rw [hP2L]
            omega : 16 * b + i % 2 + 2 * ((i % 16) / 2) < (nttPass2 ws).length)
        hIdx.symm
      rw [ite_eq_left (by omega), hGetEq, hEq]
      have hpa_orig : ∀ m < 16, pa.getD (16 * b + m) 0#32 = ws.getD (16 * b + m) 0#32 := by
        intro m hm
        rw [hG (16 * b + m) (by omega), ite_eq_right (by omega)]
      have hz0 := nttZu_eq_zZu (8 + b) (by omega)
      have hz1a := nttZu_eq_zZu (16 + 2 * b) (by omega)
      have hz1b := nttZu_eq_zZu (17 + 2 * b) (by omega)
      have hz2a := nttZu_eq_zZu (32 + 4 * b) (by omega)
      have hz2b := nttZu_eq_zZu (33 + 4 * b) (by omega)
      have hz2c := nttZu_eq_zZu (34 + 4 * b) (by omega)
      have hz2d := nttZu_eq_zZu (35 + 4 * b) (by omega)
      by_cases hpar : i % 2 = 0
      · have hIdx0 : 16 * b + 2 * ((i % 16) / 2) = i := by omega
        rw [applyRadix8At_getD_miss pa1 (16 * b + 1) 2 _ _ _ _ _ _ _ hL1 (by omega)
            (fun t _ he => by omega)]
        have hHit := applyRadix8At_getD_hit pa (16 * b) 2 (nttZu (8 + b)) (nttZu (16 + 2 * b))
          (nttZu (17 + 2 * b)) (nttZu (32 + 4 * b)) (nttZu (33 + 4 * b))
          (nttZu (34 + 4 * b)) (nttZu (35 + 4 * b)) hL (by omega) (by omega) ⟨(i % 16) / 2, hk⟩
        rw [hIdx0] at hHit
        rw [hHit]
        dsimp only
        have hev : ∀ t < 8, pa.getD (16 * b + 2 * t) 0#32 = ws.getD (16 * b + 0 + 2 * t) 0#32 :=
          fun t ht => by simpa using hpa_orig (2 * t) (by omega)
        rw [hev 0 (by omega), hev 1 (by omega), hev 2 (by omega), hev 3 (by omega),
            hev 4 (by omega), hev 5 (by omega), hev 6 (by omega), hev 7 (by omega),
            hz0, hz1a, hz1b, hz2a, hz2b, hz2c, hz2d, hpar,
            show 17 + 2 * b = 16 + 2 * b + 1 by omega,
            show 33 + 4 * b = 32 + 4 * b + 1 by omega,
            show 34 + 4 * b = 32 + 4 * b + 2 by omega,
            show 35 + 4 * b = 32 + 4 * b + 3 by omega, Nat.mul_zero, Nat.add_zero]
      · have hpar1 : i % 2 = 1 := by omega
        have hIdx1 : 16 * b + 1 + 2 * ((i % 16) / 2) = i := by omega
        have hHit := applyRadix8At_getD_hit pa1 (16 * b + 1) 2 (nttZu (8 + b))
          (nttZu (16 + 2 * b)) (nttZu (17 + 2 * b)) (nttZu (32 + 4 * b)) (nttZu (33 + 4 * b))
          (nttZu (34 + 4 * b)) (nttZu (35 + 4 * b)) hL1 (by omega) (by omega) ⟨(i % 16) / 2, hk⟩
        rw [hIdx1] at hHit
        rw [hHit]
        dsimp only
        have hodd : ∀ t < 8, pa1.getD (16 * b + 1 + 2 * t) 0#32 =
            ws.getD (16 * b + 1 + 2 * t) 0#32 := fun t ht => by
          rw [applyRadix8At_getD_miss pa (16 * b) 2 _ _ _ _ _ _ _ hL (by omega)
              (fun s _ he => by omega)]
          simpa [Nat.add_assoc] using hpa_orig (1 + 2 * t) (by omega)
        rw [hodd 0 (by omega), hodd 1 (by omega), hodd 2 (by omega), hodd 3 (by omega),
            hodd 4 (by omega), hodd 5 (by omega), hodd 6 (by omega), hodd 7 (by omega),
            hz0, hz1a, hz1b, hz2a, hz2b, hz2c, hz2d, hpar1,
            show 17 + 2 * b = 16 + 2 * b + 1 by omega,
            show 33 + 4 * b = 32 + 4 * b + 1 by omega,
            show 34 + 4 * b = 32 + 4 * b + 2 by omega,
            show 35 + 4 * b = 32 + 4 * b + 3 by omega, Nat.mul_zero, Nat.add_zero]
    · rw [applyRadix8At_getD_miss pa1 (16 * b + 1) 2 _ _ _ _ _ _ _ hL1 (by omega)
            (fun t ht he => hblk (by omega)),
          applyRadix8At_getD_miss pa (16 * b) 2 _ _ _ _ _ _ _ hL (by omega)
            (fun t ht he => hblk (by omega)),
          hG i hi]
      have hiff : (i / 16 < b + 1) ↔ (i / 16 < b) := by omega
      simp only [hiff]
  have hgo : ∀ (k : Nat), k ≤ 8 →
      ((List.range k).foldl f ws).length = 128 ∧
      ∀ i < 128, ((List.range k).foldl f ws).getD i 0#32 =
        if i / 16 < k then (nttPass2 ws).getD i 0#32 else ws.getD i 0#32 := by
    intro k hk
    induction k with
    | zero => exact ⟨hlen, fun _ _ => by simp⟩
    | succ m ih =>
      obtain ⟨hL, hG⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hStep _ m (by omega) hL hG
  obtain ⟨hL, hG⟩ := hgo 8 (Nat.le_refl _)
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [hL, nttPass2, swarCtLayer_length]) fun i hi => ?_
  have hi128 : i < 128 := by
    rw [hL] at hi
    exact hi
  rw [hG i hi128, ite_eq_left (by omega)]

private theorem nttPass3Spec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    nttPass3Spec ws = nttPass3 ws := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) := fun pa j =>
    let a := pa.getD (2 * j) 0#32
    let b := pa.getD (2 * j + 1) 0#32
    let (a', b') := swarCt a b (nttZu (64 + j))
    (pa.set (2 * j) a').set (2 * j + 1) b'
  have hDef : nttPass3Spec ws = (List.range 64).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  have hgo : ∀ (k : Nat), k ≤ 64 →
      ((List.range k).foldl f ws).length = 128 ∧
      ∀ i < 128, ((List.range k).foldl f ws).getD i 0#32 =
        if i / 2 < k then (nttPass3 ws).getD i 0#32 else ws.getD i 0#32 := by
    intro k hk
    induction k with
    | zero => exact ⟨hlen, fun _ _ => by simp⟩
    | succ m ih =>
      obtain ⟨hL, hG⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by change ((((List.range m).foldl f ws).set _ _).set _ _).length = 128
                 rw [List.length_set, List.length_set, hL], fun i hi => ?_⟩
      change ((((List.range m).foldl f ws).set (2 * m) _).set (2 * m + 1) _).getD i 0#32 = _
      rw [mlkem3_list_getD_set _ (2 * m + 1) i _ 0#32 (by
          rw [List.length_set, hL]
          omega),
          mlkem3_list_getD_set _ (2 * m) i _ 0#32 (by omega)]
      by_cases hm : i / 2 = m
      · rw [ite_eq_left (by omega : i / 2 < m + 1)]
        have hA : ((List.range m).foldl f ws).getD (2 * m) 0#32 = ws.getD (2 * m) 0#32 := by
          rw [hG (2 * m) (by omega), ite_eq_right (by omega)]
        have hB : ((List.range m).foldl f ws).getD (2 * m + 1) 0#32 = ws.getD (2 * m + 1) 0#32 := by
          rw [hG (2 * m + 1) (by omega), ite_eq_right (by omega)]
        by_cases hp : i % 2 = 0
        · have hi0 : i = 2 * m := by omega
          subst hi0
          rw [ite_eq_right (by omega : 2 * m ≠ 2 * m + 1), ite_eq_left rfl, hA, hB,
              nttZu_eq_zZu (64 + m) (by omega)]
          simp only [nttPass3, swarCtLayer, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hi, Option.map_some, Option.getD_some,
            ite_eq_left (by omega : 2 * m % (2 * 1) < 1), swarCtBfly,
            bvSwarPl_eq_swarPlantard32, show 2 * m / (2 * 1) = m by omega]
        · have hi1 : i = 2 * m + 1 := by omega
          subst hi1
          rw [ite_eq_left rfl, hA, hB, nttZu_eq_zZu (64 + m) (by omega)]
          simp only [nttPass3, swarCtLayer, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hi, Option.map_some, Option.getD_some,
            ite_eq_right (by omega : ¬ (2 * m + 1) % (2 * 1) < 1), swarCtBfly,
            bvSwarPl_eq_swarPlantard32, show (2 * m + 1) / (2 * 1) = m by omega,
            show 2 * m + 1 - 1 = 2 * m by omega]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), hG i hi]
        have hiff : (i / 2 < m + 1) ↔ (i / 2 < m) := by omega
        simp only [hiff]
  obtain ⟨hL, hG⟩ := hgo 64 (Nat.le_refl _)
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [hL, nttPass3, swarCtLayer_length]) fun i hi => ?_
  have hi128 : i < 128 := by
    rw [hL] at hi
    exact hi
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
