module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0StepTactics
import LeanQbe.T.Logic.C0HeadStepTactics
import LeanQbe.T.Logic.ProofKitTactics
import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3

section

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1

private theorem vg_bin_ev_sound {c : FullCfg} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {ext : List (BitVec 64)} {s : FullState} {wmem0 wmem : List UInt8}
    {baseOff gmOff nBase b0 mask : Nat} {l0 l1 : BitVec 32}
    (hM6 : FullM6HdrInvW c F0 F_cur ext s)
    (hBaseBnd : baseOff + 32 * nBase ≤ gmOff) (hGmBnd : gmOff + 4 * nBase ≤ wmem.length)
    (hpre : ∀ i < gmOff, wmem[i]? = wmem0[i]?)
    (hWf : ∀ b < nBase, BaseRecWf wmem0 baseOff s.core.cur_vars s.core.vals b)
    (hSound : GotMaskSound wmem baseOff gmOff nBase F_cur)
    (hb0 : b0 < nBase) (hmask : mask < 4) (hknd2 : baseRecKind wmem baseOff b0 = 2)
    (hpop : (swarPopcnt32 (BitVec.ofNat 32 mask) &&& 1#32).toNat =
      (baseRecRhs wmem baseOff b0).toNat ^^^ 1)
    (hl0 : l0 = (rdU32At wmem (baseOff + 32 * b0 + 12) <<< 1) |||
      (BitVec.ofNat 32 mask &&& 1#32))
    (hl1 : l1 = (rdU32At wmem (baseOff + 32 * b0 + 16) <<< 1) |||
      ((BitVec.ofNat 32 mask >>> 1) &&& 1#32))
    (hEnt : (Kissat.Ref.cnfOfClauses F_cur).EntailsClause
      (Kissat.Ref.cnfClause [l0.toNat, l1.toNat])) :
    GotMaskSound
      (wrU32Bytes wmem (gmOff + 4 * b0)
        (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask)))
      baseOff gmOff nBase F_cur := by
  have hkLe5 : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecK wmem baseOff b ≤ 5 := by
    intro b hb hkb
    have h32 := Nat.mul_le_mul_left 32 (by omega : b + 1 ≤ nBase)
    have hwb := hWf b hb
    have hkeq : baseRecKind wmem0 baseOff b = baseRecKind wmem baseOff b := by
      simp only [baseRecKind]; exact congrArg UInt8.toNat (rdU8_eq_of_lt_pub hpre (by omega)).symm
    have hke : baseRecK wmem baseOff b = baseRecK wmem0 baseOff b := by
      simp only [baseRecK]; exact congrArg UInt8.toNat (rdU8_eq_of_lt_pub hpre (by omega))
    dsimp only [BaseRecWf] at hwb; rw [hkeq] at hwb
    rcases hkb with hk2 | hk3
    · rw [hk2] at hwb; simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
      rcases hwb.2.1 with ⟨_, h2⟩ | ⟨h23, _⟩ <;> omega
    · rw [hk3] at hwb; simp only [show (3 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
      rcases hwb.2.1 with ⟨h32', _⟩ | ⟨_, _, h5⟩ <;> omega
  have h32b := Nat.mul_le_mul_left 32 (by omega : b0 + 1 ≤ nBase)
  have hkeq0 : baseRecKind wmem0 baseOff b0 = 2 := by
    rw [← hknd2]; simp only [baseRecKind]
    exact congrArg UInt8.toNat (rdU8_eq_of_lt_pub hpre (by omega)).symm
  have hk2 : baseRecK wmem baseOff b0 = 2 := by
    have hwb := hWf b0 hb0
    have hke : baseRecK wmem baseOff b0 = baseRecK wmem0 baseOff b0 := by
      simp only [baseRecK]; exact congrArg UInt8.toNat (rdU8_eq_of_lt_pub hpre (by omega))
    dsimp only [BaseRecWf] at hwb; rw [hkeq0] at hwb
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
    rcases hwb.2.1 with ⟨_, h2⟩ | ⟨h23, _⟩ <;> omega
  let v0 := rdU32At wmem (baseOff + 32 * b0 + 12)
  let v1 := rdU32At wmem (baseOff + 32 * b0 + 16)
  have hvars : baseRecVars wmem baseOff b0 = [v0.toNat, v1.toNat] := by
    dsimp only [baseRecVars]
    have hk' : (rdU8 wmem (baseOff + 32 * b0 + 1)).toNat = 2 := hk2
    rw [hk']; have hr2 : List.range 2 = [0, 1] := rfl; simp [hr2, v0, v1]
  have hvarsLt : ∀ v ∈ baseRecVars wmem baseOff b0, v < s.core.cur_vars := by
    intro v hv
    have hwb := hWf b0 hb0
    have hveq : baseRecVars wmem baseOff b0 = baseRecVars wmem0 baseOff b0 := by
      dsimp only [baseRecVars]
      have hke : (rdU8 wmem (baseOff + 32 * b0 + 1)).toNat =
          (rdU8 wmem0 (baseOff + 32 * b0 + 1)).toNat :=
        congrArg UInt8.toNat (rdU8_eq_of_lt_pub hpre (by omega))
      rw [hke]; apply List.map_congr_left; intro t ht; rw [List.mem_range] at ht
      have hk3 : baseRecK wmem0 baseOff b0 = 2 := by
        rw [← hk2]; simp only [baseRecK]
        exact congrArg UInt8.toNat (rdU8_eq_of_lt_pub hpre (by omega)).symm
      have htk : t < 2 := by rw [← hk3]; exact ht
      exact congrArg BitVec.toNat (rdU32At_eq_of_lt_pub hpre (by omega))
    dsimp only [BaseRecWf] at hwb; rw [hkeq0] at hwb
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
    rw [hveq] at hv; exact (hwb.2.2.2 v hv).1
  have hcv := hM6.sparseW.1.core_ok.cur_vars_le
  have hmv := c.hmaxv
  have hdb : Kissat.Ref.dimacsBound = 2 ^ 28 := rfl
  have hv0Lt : v0.toNat < 2 ^ 31 := by
    have h0 := hvarsLt v0.toNat (by rw [hvars]; simp); omega
  have hv1Lt : v1.toNat < 2 ^ 31 := by
    have h1 := hvarsLt v1.toNat (by rw [hvars]; simp); omega
  have hl0n : l0.toNat = 2 * v0.toNat + mask % 2 := by
    rw [hl0]
    rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3) with rfl | rfl | rfl | rfl
    · simpa [v0] using bitvec_shl1_or_bit v0 0#32 hv0Lt (Or.inl rfl)
    · simpa [v0] using bitvec_shl1_or_bit v0 1#32 hv0Lt (Or.inr rfl)
    · simpa [v0] using bitvec_shl1_or_bit v0 0#32 hv0Lt (Or.inl rfl)
    · simpa [v0] using bitvec_shl1_or_bit v0 1#32 hv0Lt (Or.inr rfl)
  have hl1n : l1.toNat = 2 * v1.toNat + (mask / 2) % 2 := by
    rw [hl1]
    rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3) with rfl | rfl | rfl | rfl
    · simpa [v1] using bitvec_shl1_or_bit v1 0#32 hv1Lt (Or.inl rfl)
    · simpa [v1] using bitvec_shl1_or_bit v1 0#32 hv1Lt (Or.inl rfl)
    · simpa [v1] using bitvec_shl1_or_bit v1 1#32 hv1Lt (Or.inr rfl)
    · simpa [v1] using bitvec_shl1_or_bit v1 1#32 hv1Lt (Or.inr rfl)
  have hEnt' : (Kissat.Ref.cnfOfClauses F_cur).EntailsClause
      (Kissat.Ref.cnfClause (xorMaskClause (baseRecVars wmem baseOff b0) mask)) := by
    rw [hvars, xorMaskClause_k2 hmask, ← hl0n, ← hl1n]; exact hEnt
  exact got_mask_sound_set hb0 hBaseBnd hGmBnd hkLe5 hSound (Or.inl hknd2)
    (by rw [hk2]; omega) hpop hEnt'

public theorem vg_check_bin_evs_wp (Γ : Env) (hDeps : Γ.Sat xorGaussDeps)
    (hSat : Γ.Sat xorGaussSpecs) :
    ∀ a m Q X, vgCheckBinEvsSpec a m Q X →
      Func.wp Γ Part1.vg_check_bin_evs.body a m Q X := by
  intro a m Q X hPre
  unfold vgCheckBinEvsSpec at hPre
  rcases a with ⟨ah, memBase, outOff, gotMaskAddr, ⟨⟩⟩
  rcases hPre with ⟨c, F0, F_cur, ext, s, wmem0, memCap, gmOff, R,
    hh, hM6, hLvl, hwlen, hcap, hGm, hBevBnd, hGmBnd, hWf, hSound, hMem, hPost⟩
  dsimp only [vxgNBase, vxgNCev, vxgNBev, vxgBaseOff, vxgCevOff, vxgBevOff, Prod.fst, Prod.snd]
    at hh hGm hBevBnd hGmBnd hWf hSound hMem hPost
  subst hh
  have hw64 : wmem0.length < 2 ^ 64 := by omega
  let nBaseBv := rdU32At wmem0 (outOff.toNat + 8)
  let nCevBv := rdU32At wmem0 (outOff.toNat + 12)
  let nBevBv := rdU32At wmem0 (outOff.toNat + 16)
  have ho8 : (outOff + 8).toNat = outOff.toNat + 8 := by simp [BitVec.toNat_add]
  have ho12 : (outOff + 12).toNat = outOff.toNat + 12 := by simp [BitVec.toNat_add]
  have ho16 : (outOff + 16).toNat = outOff.toNat + 16 := by simp [BitVec.toNat_add]
  dsimp only [Func.wp, Part1.vg_check_bin_evs, Part1.vg_check_bin_evs_body]
  c0_hfast; try dsimp only [Prod.fst]
  refine vg_rd32_call (has_vg_rd32 hSat) hM6 hMem (by rw [ho8]; omega) hw64 ?_
  c0_hfast; try dsimp only [Prod.fst]
  refine vg_rd32_call (has_vg_rd32 hSat) hM6 hMem (by rw [ho12]; omega) hw64 ?_
  c0_hfast; try dsimp only [Prod.fst]
  refine vg_rd32_call (has_vg_rd32 hSat) hM6 hMem (by rw [ho16]; omega) hw64 ?_
  c0_hfast; try dsimp only [Prod.fst]
  rw [ho8, ho12, ho16]
  refine wp_while_state1 (α := Nat × List UInt8)
    (fun st => BitVec.ofNat 64 st.1)
    (fun st => nBevBv.toNat - st.1)
    (fun st ml =>
      st.1 ≤ nBevBv.toNat ∧
      st.2.length = wmem0.length ∧
      (∀ i < gmOff, st.2[i]? = wmem0[i]?) ∧
      (∀ i, gmOff + 4 * nBaseBv.toNat ≤ i → i < memCap → st.2[i]? = wmem0[i]?) ∧
      GotMaskSound st.2 (outOff.toNat + 32) gmOff nBaseBv.toNat F_cur ∧
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase st.2 ⋆ R) ml)
    ?_ ?_
  · intro J hJ
    c0_hfast
    exact hJ (0, wmem0) m ⟨Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ _ => rfl, hSound, hMem⟩
  · intro J_outer ⟨e, wmem⟩ ml hInvLoop hrec
    dsimp only at hInvLoop hrec
    rcases hInvLoop with ⟨he_le, hwlen', hpre, hpostR, hSound', hm'⟩
    dsimp only [Blocks.get, Member.here, Prod.fst, Prod.snd]
    have hw64' : wmem.length < 2 ^ 64 := by omega
    have he64 : (BitVec.ofNat 64 e).toNat = e := by
      have hlt := nBevBv.isLt; rw [BitVec.toNat_ofNat]; omega
    c0_hfast
    · have he : e < nBevBv.toNat := by simpa [he64] using hc
      clear hc
      have h16 := Nat.mul_le_mul_left 16 (by omega : e + 1 ≤ nBevBv.toNat)
      let bevAddr := ((outOff + 32 + BitVec.setWidth 64 nBaseBv * 32) +
          BitVec.setWidth 64 nCevBv * 12) + BitVec.ofNat 64 e * 16
      have hbev : bevAddr.toNat = outOff.toNat + 32 + 32 * nBaseBv.toNat +
          12 * nCevBv.toNat + 16 * e := by
        dsimp only [bevAddr, nBaseBv, nCevBv]
        have hbn : (BitVec.setWidth 64 (rdU32At wmem0 (outOff.toNat + 8))).toNat =
            nBaseBv.toNat := by simp [nBaseBv]
        have hcn : (BitVec.setWidth 64 (rdU32At wmem0 (outOff.toNat + 12))).toNat =
            nCevBv.toNat := by simp [nCevBv]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, hbn, hcn]
        have hc32 : (32 : BitVec 64).toNat = 32 := rfl
        have hc12 : (12 : BitVec 64).toNat = 12 := rfl
        have hc16 : (16 : BitVec 64).toNat = 16 := rfl
        rw [hc32, hc12, hc16, he64,
          Nat.mod_eq_of_lt (by omega : nBaseBv.toNat * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : outOff.toNat + 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (outOff.toNat + 32) + nBaseBv.toNat * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : nCevBv.toNat * 12 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega :
            (outOff.toNat + 32 + nBaseBv.toNat * 32) + nCevBv.toNat * 12 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : e * 16 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
        dsimp only [nBaseBv, nCevBv]; omega
      have hbevBnd' : bevAddr.toNat + 16 ≤ gmOff := by
        rw [hbev]; dsimp only [nBaseBv, nCevBv, nBevBv] at h16 ⊢; omega
      have hbev4 : (bevAddr + 4).toNat = bevAddr.toNat + 4 := by simp [BitVec.toNat_add]
      have hbev8 : (bevAddr + 8).toNat = bevAddr.toNat + 8 := by simp [BitVec.toNat_add]
      have hbev12 : (bevAddr + 12).toNat = bevAddr.toNat + 12 := by simp [BitVec.toNat_add]
      refine vg_rd32_call (has_vg_rd32 hSat) hM6 hm'
        (by change bevAddr.toNat + 4 ≤ wmem.length; omega) hw64' ?_
      c0_hfast; try dsimp only [Prod.fst]
      refine vg_rd16_step (has_vg_rd16 hSat) hM6 hm'
        (by change (bevAddr + 4).toNat + 2 ≤ wmem.length; rw [hbev4]; omega) hw64' ?_
      c0_hfast; try dsimp only [Prod.fst]
      refine vg_rd32_call (has_vg_rd32 hSat) hM6 hm'
        (by change (bevAddr + 8).toNat + 4 ≤ wmem.length; rw [hbev8]; omega) hw64' ?_
      c0_hfast; try dsimp only [Prod.fst]
      refine vg_rd32_call (has_vg_rd32 hSat) hM6 hm'
        (by change (bevAddr + 12).toNat + 4 ≤ wmem.length; rw [hbev12]; omega) hw64' ?_
      c0_hfast
      · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hm'
      · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hm'
      · try dsimp only [Prod.fst]
        have hbevEq : outOff + 32 + BitVec.setWidth 64 (rdU32At wmem0 (outOff.toNat + 8)) * 32 +
            BitVec.setWidth 64 (rdU32At wmem0 (outOff.toNat + 12)) * 12 + BitVec.ofNat 64 e * 16 =
            bevAddr := rfl
        rw [hbevEq]
        rename_i hc1
        have hbevRaw : (BitVec.toNat outOff + BitVec.toNat (32 : BitVec 64) +
            (rdU32At wmem0 (BitVec.toNat outOff + 8)).toNat * BitVec.toNat (32 : BitVec 64) +
            (rdU32At wmem0 (BitVec.toNat outOff + 12)).toNat * BitVec.toNat (12 : BitVec 64) +
            e % 2 ^ 64 * BitVec.toNat (16 : BitVec 64)) % 2 ^ 64 = bevAddr.toNat := by
          have hc32 : (32 : BitVec 64).toNat = 32 := rfl
          have hc12 : (12 : BitVec 64).toNat = 12 := rfl
          have hc16 : (16 : BitVec 64).toNat = 16 := rfl
          rw [hc32, hc12, hc16, hbev]
          dsimp only [nBaseBv, nCevBv] at *
          rw [Nat.mod_eq_of_lt (by omega : e < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
        have hbev4Raw : (BitVec.toNat outOff + BitVec.toNat (32 : BitVec 64) +
            (rdU32At wmem0 (BitVec.toNat outOff + 8)).toNat * BitVec.toNat (32 : BitVec 64) +
            (rdU32At wmem0 (BitVec.toNat outOff + 12)).toNat * BitVec.toNat (12 : BitVec 64) +
            e % 2 ^ 64 * BitVec.toNat (16 : BitVec 64) + BitVec.toNat (4 : BitVec 64)) % 2 ^ 64 =
            (bevAddr + 4).toNat := by
          have hc32 : (32 : BitVec 64).toNat = 32 := rfl
          have hc12 : (12 : BitVec 64).toNat = 12 := rfl
          have hc16 : (16 : BitVec 64).toNat = 16 := rfl
          have hc4 : (4 : BitVec 64).toNat = 4 := rfl
          rw [hc32, hc12, hc16, hc4, hbev4, hbev]
          dsimp only [nBaseBv, nCevBv] at *
          rw [Nat.mod_eq_of_lt (by omega : e < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hbevRaw] at hc1
        rw [hbev4Raw] at hc
        let bBv := rdU32At wmem bevAddr.toNat
        let maskBv := rdU16At wmem (bevAddr + 4).toNat
        have hb : bBv.toNat < nBaseBv.toNat := by
          change ¬ nBaseBv.toNat ≤ bBv.toNat at hc1; omega
        have hmask4 : maskBv.toNat < 4 := by
          have hc4 : (4 : BitVec 32).toNat = 4 := rfl
          change ¬ BitVec.toNat (4 : BitVec 32) ≤ maskBv.toNat at hc; rw [hc4] at hc; omega
        have h32b := Nat.mul_le_mul_left 32 (by omega : bBv.toNat + 1 ≤ nBaseBv.toNat)
        have h4b := Nat.mul_le_mul_left 4 (by omega : bBv.toNat + 1 ≤ nBaseBv.toNat)
        dsimp only [nBaseBv, nCevBv, nBevBv] at h32b h4b hBevBnd hGmBnd
        let recAddr := outOff + 32 + BitVec.setWidth 64 bBv * 32
        have hrecAddr : recAddr.toNat = outOff.toNat + 32 + 32 * bBv.toNat := by
          dsimp only [recAddr]
          have ho32 : (outOff + 32).toNat = outOff.toNat + 32 := by
            have : (32 : BitVec 64).toNat = 32 := rfl
            rw [BitVec.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
          have hbm : (BitVec.setWidth 64 bBv * 32).toNat = 32 * bBv.toNat := by
            have h32 : (32 : BitVec 64).toNat = 32 := rfl
            have hbs : (BitVec.setWidth 64 bBv).toNat = bBv.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := bBv.isLt; omega)]
            rw [BitVec.toNat_mul, h32, hbs, Nat.mod_eq_of_lt (by have := bBv.isLt; omega)]; omega
          rw [BitVec.toNat_add, ho32, hbm, Nat.mod_eq_of_lt (by omega)]
        have hrecBnd : recAddr.toNat + 32 ≤ gmOff := by omega
        have hrec2 : (recAddr + 2).toNat = recAddr.toNat + 2 := by simp [BitVec.toNat_add]
        have hrec12 : (recAddr + 12).toNat = recAddr.toNat + 12 := by simp [BitVec.toNat_add]
        have hrec16 : (recAddr + 16).toNat = recAddr.toNat + 16 := by simp [BitVec.toNat_add]
        have hr2Raw : (BitVec.toNat recAddr + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 =
            recAddr.toNat + 2 := by rw [← BitVec.toNat_add, hrec2]
        have hb4Raw : (BitVec.toNat bevAddr + BitVec.toNat (4 : BitVec 64)) % 2 ^ 64 =
            (bevAddr + 4).toNat := by rw [← BitVec.toNat_add]
        have hrecEq : outOff + 32 + BitVec.setWidth 64 (rdU32At wmem bevAddr.toNat) * 32 =
            recAddr := rfl
        rw [hrecEq]
        refine vg_rd8_step (has_vg_rd8 hSat) hM6 hm' (by omega) hw64' ?_
        c0_hfast; try dsimp only [Prod.fst]
        · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hm'
        · have hknd2 : baseRecKind wmem (outOff.toNat + 32) bBv.toNat = 2 := by
            have hm1 : BitVec.ofNat 32 (rdU8 wmem recAddr.toNat).toNat = 2 := by simpa using hc
            simpa [baseRecKind, hrecAddr] using congrArg BitVec.toNat hm1
          refine vg_rd8_step (has_vg_rd8 hSat) hM6 hm' (by rw [hrec2]; omega) hw64' ?_
          c0_hfast; try dsimp only [Prod.fst]
          refine vg_popcnt32_step (has_vg_popcnt32 hSat) ?_
          c0_hfast; try dsimp only [Prod.fst]
          · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hm'
          · have hpopEq : (swarPopcnt32 (BitVec.ofNat 32 maskBv.toNat) &&& 1#32).toNat =
                (baseRecRhs wmem (outOff.toNat + 32) bBv.toNat).toNat ^^^ 1 := by
              have h := hc
              have hmb : BitVec.ofNat 32 maskBv.toNat = rdU16At wmem (bevAddr + 4).toNat := by
                simp [maskBv]
              rw [hmb]
              rw [hr2Raw, hb4Raw, hrecAddr] at h
              have h1lt : (rdU8 wmem (outOff.toNat + 32 + 32 * bBv.toNat + 2)).toNat < 2 ^ 32 :=
                Nat.lt_trans (rdU8 wmem _).toBitVec.isLt (by decide)
              have hm1 : swarPopcnt32 (rdU16At wmem (bevAddr + 4).toNat) &&& 1#32 =
                  BitVec.ofNat 32
                    (rdU8 wmem (outOff.toNat + 32 + 32 * bBv.toNat + 2)).toNat ^^^ 1#32 := by
                simpa using h
              simpa [baseRecRhs, BitVec.toNat_xor, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt h1lt] using congrArg BitVec.toNat hm1
            let gmAddr := gotMaskAddr + BitVec.setWidth 64 bBv * 4
            have hgmAddr : gmAddr = memBase + BitVec.ofNat 64 (gmOff + 4 * bBv.toNat) := by
              dsimp only [gmAddr]
              rw [hGm, BitVec.add_assoc]
              rw [show BitVec.setWidth 64 bBv * 4 = BitVec.ofNat 64 (4 * bBv.toNat) by
                apply BitVec.eq_of_toNat_eq
                have hbs : (BitVec.setWidth 64 bBv).toNat = bBv.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := bBv.isLt; omega)]
                have h4 : (4 : BitVec 64).toNat = 4 := rfl
                rw [BitVec.toNat_mul, hbs, h4, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by have := bBv.isLt; omega),
                  Nat.mod_eq_of_lt (by have := bBv.isLt; omega)]; omega]
              rw [← BitVec.ofNat_add]
            have hgmEq :
                gotMaskAddr + BitVec.setWidth 64 (rdU32At wmem bevAddr.toNat) * 4 =
                gmAddr := rfl
            rw [hgmEq, wp_load]
            refine ⟨rdU32At wmem (gmOff + 4 * bBv.toNat), ?_, ?_⟩
            · rw [hgmAddr]; exact load_wasmBytes_u32 hM6 (by omega) hw64' hm'
            · c0_hfast; try dsimp only [Prod.fst]
              · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hm'
              · refine vg_rd32_call (has_vg_rd32 hSat) hM6 hm'
                  (by rw [hrec12]; omega) hw64' ?_
                c0_hfast; try dsimp only [Prod.fst]
                refine vg_rd32_call (has_vg_rd32 hSat) hM6 hm'
                  (by rw [hrec16]; omega) hw64' ?_
                c0_hfast; try dsimp only [Prod.fst]
                · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hm'
                · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hm'
                · rename_i hl0Eq
                  have hl1Eq := hc
                  have hb8 : (BitVec.toNat bevAddr + BitVec.toNat (8 : BitVec 64)) % 2 ^ 64 =
                      (bevAddr + 8).toNat := by rw [← BitVec.toNat_add]
                  have hb12 : (BitVec.toNat bevAddr + BitVec.toNat (12 : BitVec 64)) % 2 ^ 64 =
                      (bevAddr + 12).toNat := by rw [← BitVec.toNat_add]
                  have hr12 : (BitVec.toNat recAddr + BitVec.toNat (12 : BitVec 64)) % 2 ^ 64 =
                      recAddr.toNat + 12 := by rw [← BitVec.toNat_add, hrec12]
                  have hr16 : (BitVec.toNat recAddr + BitVec.toNat (16 : BitVec 64)) % 2 ^ 64 =
                      recAddr.toNat + 16 := by rw [← BitVec.toNat_add, hrec16]
                  rw [hb8, hr12, hb4Raw, hrecAddr] at hl0Eq
                  rw [hb12, hr16, hb4Raw, hrecAddr] at hl1Eq
                  refine vg_full_has_bin_step
                    (Kissat.Proof.Watch.Spec.has_kissat_has_binary
                      (deps_sat_watch hDeps)) hM6 hm' ?_
                  intro ok_bin hbin
                  c0_hfast; try dsimp only [Prod.fst]
                  · have ⟨_, _, _, _, hent⟩ := hbin hc
                    have hmb : BitVec.ofNat 32 maskBv.toNat =
                        rdU16At wmem (bevAddr + 4).toNat := by simp [maskBv]
                    have hpopEq' : (swarPopcnt32 (BitVec.ofNat 32 maskBv.toNat) &&& 1#32).toNat =
                        (baseRecRhs wmem (outOff.toNat + 32) bBv.toNat).toNat ^^^ 1 := hpopEq
                    have hl0' : rdU32At wmem (bevAddr + 8).toNat =
                        (rdU32At wmem (outOff.toNat + 32 + 32 * bBv.toNat + 12) <<< 1) |||
                        (BitVec.ofNat 32 maskBv.toNat &&& 1#32) := by
                      rw [hmb]; exact hl0Eq
                    have hl1' : rdU32At wmem (bevAddr + 12).toNat =
                        (rdU32At wmem (outOff.toNat + 32 + 32 * bBv.toNat + 16) <<< 1) |||
                        ((BitVec.ofNat 32 maskBv.toNat >>> 1) &&& 1#32) := by
                      rw [hmb]; exact hl1Eq
                    have hSound'' := vg_bin_ev_sound (baseOff := outOff.toNat + 32)
                      (gmOff := gmOff) (nBase := nBaseBv.toNat) (b0 := bBv.toNat)
                      (mask := maskBv.toNat) (l0 := rdU32At wmem (bevAddr + 8).toNat)
                      (l1 := rdU32At wmem (bevAddr + 12).toNat) hM6
                      (by dsimp only [nBaseBv, nCevBv, nBevBv]; omega)
                      (by dsimp only [nBaseBv]; omega) hpre hWf hSound' hb hmask4 hknd2
                      hpopEq' hl0' hl1' hent
                    rw [hgmEq, wp_load]
                    refine ⟨rdU32At wmem (gmOff + 4 * bBv.toNat), ?_, ?_⟩
                    · rw [hgmAddr]; exact load_wasmBytes_u32 hM6 (by omega) hw64' hm'
                    · c0_hfast; try dsimp only [Prod.fst]
                      rw [wp_store]
                      have ⟨hok, hm''⟩ := store_wasmBytes_u32
                        (rdU32At wmem (gmOff + 4 * bBv.toNat) ||| (1#32 <<< maskBv))
                        hM6 (by omega : gmOff + 4 * bBv.toNat + 4 ≤ wmem.length) hw64' hm'
                      rw [← hgmAddr] at hok hm''
                      refine ⟨hok, ?_⟩
                      c0_hfast; try dsimp only [Arg.val]
                      have hshlEq : (1 : BitVec 32) <<<
                          ((rdU16At wmem (bevAddr + 4).toNat).toNat % 32) =
                          1#32 <<< BitVec.ofNat 32 maskBv.toNat := by
                        have h1 : (1 : BitVec 32) = 1#32 := rfl
                        rw [h1]; dsimp only [maskBv]
                        rw [Nat.mod_eq_of_lt (by omega : maskBv.toNat < 32)]
                        symm
                        rw [BitVec.shiftLeft_eq', BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by have := maskBv.isLt; exact this)]
                      let wmem' := wrU32Bytes wmem (gmOff + 4 * bBv.toNat)
                        (rdU32At wmem (gmOff + 4 * bBv.toNat) |||
                          (1#32 <<< BitVec.ofNat 32 maskBv.toNat))
                      have hmbo : BitVec.ofNat 32 maskBv.toNat = maskBv := by simp
                      rw [← hmbo] at hm''
                      rw [hshlEq, show BitVec.ofNat 64 e + (1 : BitVec 64) =
                        BitVec.ofNat 64 (e + 1) by apply BitVec.eq_of_toNat_eq; simp]
                      exact hrec (e + 1, wmem') _
                        (by dsimp only [nBevBv] at he ⊢; omega)
                        ⟨by dsimp only [nBevBv] at he ⊢; omega,
                         by rw [wrU32Bytes_length (by omega), hwlen'],
                         fun i hi => by
                           rw [wrU32Bytes_getElem?_ne (by omega) (Or.inl (by omega))]
                           exact hpre i hi,
                         fun i hi1 hi2 => by
                           rw [wrU32Bytes_getElem?_ne (by omega) (Or.inr (by omega))]
                           exact hpostR i hi1 hi2,
                         hSound'',
                         hm''⟩
                  · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hm'
    · exact hPost true wmem ml hwlen' hpre hpostR (fun _ => hSound') hm'

end

/-! ## 2. Helpers for `vg_check_deriv_steps` (`Part2`, Function 14) -/

section DerivHelpers

open Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Ref

public theorem bv64_align_up_pow2 {n k : Nat} (_hk : 1 ≤ k)
    (_hfit : n + (2 ^ k - 1) < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ k - 1)) &&&
        ~~~BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 ((n + (2 ^ k - 1)) / 2 ^ k * 2 ^ k) := by
  have hm : BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (n + (2 ^ k - 1)) := by
    rw [← BitVec.ofNat_add]
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  rw [show ((n + (2 ^ k - 1)) / 2 ^ k * 2 ^ k) = ((n + (2 ^ k - 1)) / 2 ^ k) <<< k by
    rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · simp [hik, show ¬ k ≤ i by omega]
  · have hle : k ≤ i := by omega
    simp only [hik, decide_false, hle, decide_true, Bool.true_and]
    rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hle]
    simp

public theorem bv64_sub_shr2_eq {memBase memBytes : BitVec 64} {off : Nat}
    (hoff : off ≤ memBytes.toNat) :
    ((memBase + memBytes) - (memBase + BitVec.ofNat 64 off)) >>>
        ((2#32).signExtend 64) =
      BitVec.ofNat 64 ((memBytes.toNat - off) / 4) := by
  have hsub : (memBase + memBytes) - (memBase + BitVec.ofNat 64 off) =
      BitVec.ofNat 64 (memBytes.toNat - off) := by
    rw [← BitVec.sub_sub, BitVec.add_comm memBase memBytes, BitVec.add_sub_cancel]
    apply BitVec.eq_of_toNat_eq
    have hle : BitVec.ofNat 64 off ≤ memBytes := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := memBytes.isLt; omega)]
      exact hoff
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := memBytes.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsub, show ((2#32 : BitVec 32).signExtend 64) = 2#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]

private theorem list_set_eq_splice {α : Type _} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    xs.set i v = xs.take i ++ [v] ++ xs.drop (i + 1) := by
  have hl : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  apply List.ext_getElem
  · simp [hl]; omega
  · intro j hj1 hj2
    by_cases hji : j < i
    · have h1 : j < (xs.take i ++ [v]).length := by simp [hl]; omega
      rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [hl]; omega),
        List.getElem_append_left (by omega), List.getElem_take]
    · by_cases hje : j = i
      · subst hje
        rw [List.getElem_set_self, List.getElem_append_left (by simp [hl]),
          List.getElem_append_right (by omega)]
        simp [hl]
      · have hle1 : (xs.take i ++ [v]).length ≤ j := by simp [hl]; omega
        rw [List.getElem_set_ne (by omega), List.getElem_append_right hle1, List.getElem_drop]
        congr 1; simp [hl]; omega

public theorem rdU32At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 4, w1[off + k]? = w2[off + k]?) :
    rdU32At w1 off = rdU32At w2 off := by
  have h0 := h 0 (by decide); simp only [Nat.add_zero] at h0
  unfold rdU32At rdU8
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

public theorem rdU16At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 2, w1[off + k]? = w2[off + k]?) :
    rdU16At w1 off = rdU16At w2 off := by
  have h0 := h 0 (by decide); simp only [Nat.add_zero] at h0
  unfold rdU16At rdU8
  rw [h0, h 1 (by decide)]

private theorem u8_cell_eq_bytes (a : BitVec 64) (b : UInt8) :
    cell (t := i8) a b.toBitVec = bytes a [b] := by
  have h1 := byte1_eq_cell_i8 a (b.toBitVec.setWidth 64)
  have h2 : (b.toBitVec.setWidth 64).setWidth 8 = b.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [h2] at h1
  rw [← h1]
  unfold byte1
  change Eq ((Int.toBytes 1 (b.toBitVec.setWidth 64).toNat).At a) = bytes a [b]
  have h3 : (b.toBitVec.setWidth 64).toNat = b.toNat := by simp
  rw [h3, toBytes_u8]
  rfl

private theorem u32_bytesN_eq (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v =
      bytes a (bytesN 4 [v.setWidth 64]) := by
  have h1 := int4_eq_cell_i32 a (v.setWidth 64)
  have h2 : (v.setWidth 64).setWidth 32 = v := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [h2] at h1
  have h3 := int4Array_eq a [v.setWidth 64] (by simp)
  rw [show int4Array a [v.setWidth 64] = int4 a (v.setWidth 64) ⋆ emp from rfl, sep_emp] at h3
  rw [← h1, h3]
  rfl

public theorem bytes_split3_deriv {base : BitVec 64} {bs : List UInt8} {off len : Nat}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + len ≤ bs.length) :
    bytes base bs =
      (bytes base (bs.take off) ⋆
        bytes (base + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
        bytes (base + BitVec.ofNat 64 (off + len)) (bs.drop (off + len))) := by
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen2 : ((bs.drop off).take len).length = len :=
    List.length_take_of_le (by simp [List.length_drop]; omega)
  have hsplit : bs = bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) := by
    have hd : bs.drop (off + len) = (bs.drop off).drop len := by
      rw [List.drop_drop]
    rw [List.append_assoc, hd, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  have h12 : (bs.take off ++ (bs.drop off).take len).length + (bs.drop (off + len)).length ≤
      2 ^ 64 := by
    simp [hlen1, hlen2, List.length_drop]; omega
  have h1 : (bs.take off).length + ((bs.drop off).take len).length ≤ 2 ^ 64 := by
    rw [hlen1, hlen2]; omega
  change Eq (((bs.take off ++ (bs.drop off).take len) ++ bs.drop (off + len)).At base) =
    (Eq ((bs.take off).At base) ⋆
      Eq (((bs.drop off).take len).At (base + BitVec.ofNat 64 off)) ⋆
      Eq ((bs.drop (off + len)).At (base + BitVec.ofNat 64 (off + len))))
  rw [eq_append_At base _ _ h12, eq_append_At base _ _ h1, hlen1, List.length_append, hlen1, hlen2]

public theorem bytes_merge3_deriv {base : BitVec 64} {b1 b2 b3 : List UInt8}
    (hlen : b1.length + b2.length + b3.length ≤ 2 ^ 64) :
    (bytes base b1 ⋆
      bytes (base + BitVec.ofNat 64 b1.length) b2 ⋆
      bytes (base + BitVec.ofNat 64 (b1.length + b2.length)) b3) =
      bytes base (b1 ++ b2 ++ b3) := by
  have h12 : (b1 ++ b2).length + b3.length ≤ 2 ^ 64 := by simp; omega
  have h1 : b1.length + b2.length ≤ 2 ^ 64 := by omega
  change _ = Eq (((b1 ++ b2) ++ b3).At base)
  rw [eq_append_At base (b1 ++ b2) b3 h12, eq_append_At base b1 b2 h1, List.length_append]
  funext m; apply propext
  exact ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

public theorem bv64_ofNat_toNat_id (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

public theorem loadVal_bytes_u8_bv {base off : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i8 (base + off) = some (rdU8 bs off.toNat).toBitVec := by
  have hm1 : (bytes (base + BitVec.ofNat 64 off.toNat) ((bs.drop off.toNat).take 1) ⋆
      (bytes base (bs.take off.toNat) ⋆
        bytes (base + BitVec.ofNat 64 (off.toNat + 1)) (bs.drop (off.toNat + 1)) ⋆ R)) m := by
    rw [bytes_split3_deriv hlen (by omega : off.toNat + 1 ≤ bs.length)] at hm
    exact sep_cast hm (by ac_rfl)
  have htk : (bs.drop off.toNat).take 1 = [bs[off.toNat]'hoff] := by
    have hd : bs.drop off.toNat = bs[off.toNat]'hoff :: bs.drop (off.toNat + 1) :=
      List.drop_eq_getElem_cons hoff
    rw [hd]; rfl
  rw [htk, ← u8_cell_eq_bytes] at hm1
  have hld := loadVal_cell (t := i8) (by decide) hm1
  rw [bv64_ofNat_toNat_id] at hld
  rw [hld]
  congr 1; unfold rdU8; rw [List.getElem?_eq_getElem hoff, Option.getD_some]

public theorem store_bytes_u8_bv {base off : BitVec 64} {bs : List UInt8} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    storeOk m i8 (base + off) ∧
      (bytes base (bs.set off.toNat (UInt8.ofBitVec v)) ⋆ R) (storeMem m i8 (base + off) v) := by
  have hm1 : (bytes (base + BitVec.ofNat 64 off.toNat) ((bs.drop off.toNat).take 1) ⋆
      (bytes base (bs.take off.toNat) ⋆
        bytes (base + BitVec.ofNat 64 (off.toNat + 1)) (bs.drop (off.toNat + 1)) ⋆ R)) m := by
    rw [bytes_split3_deriv hlen (by omega : off.toNat + 1 ≤ bs.length)] at hm
    exact sep_cast hm (by ac_rfl)
  have htk : (bs.drop off.toNat).take 1 = [bs[off.toNat]'hoff] := by
    have hd : bs.drop off.toNat = bs[off.toNat]'hoff :: bs.drop (off.toNat + 1) :=
      List.drop_eq_getElem_cons hoff
    rw [hd]; rfl
  rw [htk, ← u8_cell_eq_bytes] at hm1
  obtain ⟨hok, hst⟩ := store_cell (t := i8) v (by decide) hm1
  rw [bv64_ofNat_toNat_id] at hok hst
  refine ⟨hok, ?_⟩
  have hcell : cell (t := i8) (base + off) v =
      bytes (base + BitVec.ofNat 64 off.toNat) [UInt8.ofBitVec v] := by
    rw [bv64_ofNat_toNat_id, ← u8_cell_eq_bytes]
  rw [hcell] at hst
  have hl1 : (bs.take off.toNat).length = off.toNat := List.length_take_of_le (Nat.le_of_lt hoff)
  have hst' : (bytes base (bs.take off.toNat ++ [UInt8.ofBitVec v] ++
      bs.drop (off.toNat + 1)) ⋆ R) (storeMem m i8 (base + off) v) := by
    have hm3 := bytes_merge3_deriv (base := base)
      (b1 := bs.take off.toNat) (b2 := [UInt8.ofBitVec v]) (b3 := bs.drop (off.toNat + 1))
      (by simp [hl1, List.length_drop]; omega)
    rw [hl1, List.length_singleton] at hm3
    rw [← hm3]
    exact sep_cast hst (by ac_rfl)
  rwa [← list_set_eq_splice bs off.toNat (UInt8.ofBitVec v) hoff] at hst'

private theorem u32_bytesN_four (b0 b1 b2 b3 : UInt8) :
    bytesN 4 [(rdU32At [b0, b1, b2, b3] 0).setWidth 64] = [b0, b1, b2, b3] := by
  unfold bytesN rdU32At rdU8
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have hlt32 : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat < 2 ^ 32 := by
    omega
  rw [Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
  have hof : (((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat) :
      Int)) = Int.ofBytes [b0, b1, b2, b3] := by
    dsimp only [Int.ofBytes]; simp [List.foldr]; omega
  rw [hof]
  simpa using Int.toBytes_ofBytes_all [b0, b1, b2, b3]

private theorem u32_cell_eq_bytes (a : BitVec 64) (bs : List UInt8) (off : Nat)
    (hoff : off + 4 ≤ bs.length) :
    cell (t := i32) a (rdU32At bs off) = bytes a ((bs.drop off).take 4) := by
  have htk : (bs.drop off).take 4 =
      [bs[off]'(by omega), bs[off + 1]'(by omega),
       bs[off + 2]'(by omega), bs[off + 3]'(by omega)] := by
    have hd0 : bs.drop off = bs[off]'(by omega) :: bs.drop (off + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hd1 : bs.drop (off + 1) = bs[off + 1]'(by omega) :: bs.drop (off + 2) :=
      List.drop_eq_getElem_cons (by omega)
    have hd2 : bs.drop (off + 2) = bs[off + 2]'(by omega) :: bs.drop (off + 3) :=
      List.drop_eq_getElem_cons (by omega)
    have hd3 : bs.drop (off + 3) = bs[off + 3]'(by omega) :: bs.drop (off + 4) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hd0, hd1, hd2, hd3]; rfl
  have hrd : rdU32At bs off = rdU32At
      [bs[off]'(by omega), bs[off + 1]'(by omega),
       bs[off + 2]'(by omega), bs[off + 3]'(by omega)] 0 := by
    unfold rdU32At rdU8
    simp [(by omega : off < bs.length), (by omega : off + 1 < bs.length),
      (by omega : off + 2 < bs.length), (by omega : off + 3 < bs.length)]
  rw [htk, hrd, u32_bytesN_eq, u32_bytesN_four]

private def u32Slice (wmem : List UInt8) (off : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => rdU32At wmem off :: u32Slice wmem (off + 4) n

private theorem u32Slice_length (wmem : List UInt8) (off n : Nat) :
    (u32Slice wmem off n).length = n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp [u32Slice, ih]

private theorem u32Slice_getElem? (wmem : List UInt8) (off n j : Nat) (hj : j < n) :
    (u32Slice wmem off n)[j]? = some (rdU32At wmem (off + 4 * j)) := by
  induction n generalizing off j with
  | zero => cases hj
  | succ n ih =>
    cases j with
    | zero => simp [u32Slice]
    | succ j =>
      rw [u32Slice, List.getElem?_cons_succ, ih (off + 4) j (by omega),
        show off + 4 * (j + 1) = (off + 4) + 4 * j by omega]

private theorem bytes_eq_array_i32_slice (a : BitVec 64) (wmem : List UInt8)
    (off cnt : Nat) (hoff : off + 4 * cnt ≤ wmem.length) (hlen : wmem.length ≤ 2 ^ 64) :
    bytes a ((wmem.drop off).take (4 * cnt)) = array (t := i32) a (u32Slice wmem off cnt) := by
  induction cnt generalizing a off with
  | zero =>
    rw [Nat.mul_zero, List.take_zero, u32Slice, array_nil]
    exact (eq_nil_At a).symm
  | succ n ih =>
    have h4 : 4 + 4 * n = 4 * (n + 1) := by omega
    have hsp : ((wmem.drop off).take (4 * (n + 1))) =
        ((wmem.drop off).take 4) ++ ((wmem.drop (off + 4)).take (4 * n)) := by
      have hd : wmem.drop (off + 4) = (wmem.drop off).drop 4 := by
        rw [List.drop_drop]
      rw [hd, ← h4, List.take_add]
    have hl1 : ((wmem.drop off).take 4).length = 4 :=
      List.length_take_of_le (by simp [List.length_drop]; omega)
    have hl2 : ((wmem.drop (off + 4)).take (4 * n)).length = 4 * n :=
      List.length_take_of_le (by simp [List.length_drop]; omega)
    have hcat : bytes a (((wmem.drop off).take 4) ++ ((wmem.drop (off + 4)).take (4 * n))) =
        bytes a ((wmem.drop off).take 4) ⋆
          bytes (a + BitVec.ofNat 64 4) ((wmem.drop (off + 4)).take (4 * n)) := by
      change Eq ((((wmem.drop off).take 4) ++ ((wmem.drop (off + 4)).take (4 * n))).At a) = _
      rw [eq_append_At a _ _ (by rw [hl1, hl2]; omega), hl1]
      rfl
    rw [hsp, hcat, ← u32_cell_eq_bytes a wmem off (by omega),
      ih (a + BitVec.ofNat 64 4) (off + 4) (by omega)]
    rfl

public theorem fullM6Hdr_load_pVals {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    loadVal m i64 (c.hdr + 64#64) = some c.pVals := by
  have h := fullHdrTailGet 4 (by decide) (fullM6HdrMem_focus_full hm)
  exact h

public theorem fullM6Hdr_load_pMark {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    loadVal m i64 (c.hdr + 72#64) = some c.pMark := by
  have h := fullHdrTailGet 5 (by decide) (fullM6HdrMem_focus_full hm)
  exact h

public theorem fullM6Hdr_load_cur_vars {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    loadVal m i64 (c.hdr + 776#64) = some (BitVec.ofNat 64 s.core.cur_vars) := by
  have h := fullHdrTailGet 93 (by decide) (fullM6HdrMem_focus_full hm)
  exact h

public theorem fullM6Hdr_load_vals {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} {idx : Nat}
    (hi : idx < s.core.vals.length) (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    loadVal m i8 (c.pVals + BitVec.ofNat 64 idx) = some (s.core.vals[idx]'hi) := by
  have h := fullArr_load .vals (c := c) (s := s) (R := m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)
    (i := idx) hi (fullM6HdrMem_focus_full hm)
  exact h

public theorem fullM6Hdr_load_mrk {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} {v : Nat}
    (hv : v < s.core.mrk.length) (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    loadVal m i8 (c.pMark + BitVec.ofNat 64 v) = some (s.core.mrk[v]'hv) := by
  have h := fullArr_load .mrk (c := c) (s := s) (R := m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)
    (i := v) hv (fullM6HdrMem_focus_full hm)
  exact h

public theorem fullM6Hdr_store_mrk {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} {v : Nat} (val : BitVec 8)
    (hv : v < s.core.mrk.length) (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    storeOk m i8 (c.pMark + BitVec.ofNat 64 v) ∧
      (FullM6HdrMem c ext { s with core := { s.core with mrk := s.core.mrk.set v val } } ⋆ R)
        (storeMem m i8 (c.pMark + BitVec.ofNat 64 v) val) := by
  obtain ⟨hok, hst⟩ := fullArr_store .mrk (c := c) (s := s)
    (R := m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R) (i := v) val hv (fullM6HdrMem_focus_full hm)
  exact ⟨hok, fullM6HdrMem_unfocus_full hst⟩

private theorem fullM6Hdr_mrk_rest_eq (c : FullCfg) (s : FullState) (mrk' : List (BitVec 8)) :
    ArrayField.rest .mrk c { s with core := { s.core with mrk := mrk' } } =
      ArrayField.rest .mrk c s := rfl

private theorem fullM6Hdr_mrk_set_self (s : FullState) :
    ArrayField.set .mrk s s.core.mrk = s := by
  cases s with
  | mk core scratch =>
    cases core; rfl

public theorem vg_clear_marks_deriv_step {Γ : Env}
    (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tcnt : Nat}
    {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwlen : wmem.length = wmem0.length)
    (hpres0 : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (hwlt : wmem.length < 2 ^ 32)
    (htq : tqOff + 4 * tcnt ≤ wmem.length)
    (hmrkLen : mrkCur.length = c.max_vars)
    (hmrkZeroOut : ∀ v < s.core.cur_vars,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkCur[v]? = s.core.mrk[v]?)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < s.core.cur_vars)
    (hm : (FullM6HdrMem c ext
      { s with core := { s.core with mrk := mrkCur } } ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hPost : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
        (.var c.pMark, .var (memBase + BitVec.ofNat 64 tqOff),
          .var (BitVec.ofNat 64 tcnt), ())
        fun (_ : Tup Val []) => .ret (.imm 0#32, ())) m := by
  have hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec :=
    XorGaussWp0.has_vg_clear_marks hSpecs
  have hlen := hInv.sparseW.1
  have hcm := hlen.core_ok.cur_vars_le
  have hmrk0 := hInv.sparseW.2.2.1.1
  have hw1 : wasmMemBytes memBase wmem =
      (bytes memBase (wmem.take tqOff) ⋆
        array (t := i32) (memBase + BitVec.ofNat 64 tqOff) (u32Slice wmem tqOff tcnt) ⋆
        bytes (memBase + BitVec.ofNat 64 (tqOff + 4 * tcnt)) (wmem.drop (tqOff + 4 * tcnt))) := by
    unfold wasmMemBytes
    rw [bytes_split3_deriv (by omega) htq,
      bytes_eq_array_i32_slice _ wmem tqOff tcnt htq (by omega)]
  have hmFocus : (array (t := i8) c.pMark mrkCur ⋆
      array (t := i32) (memBase + BitVec.ofNat 64 tqOff) (u32Slice wmem tqOff tcnt) ⋆
      (ArrayField.rest .mrk c s ⋆
        m6ExtMem (m6ExtAddr c.hdr) ext ⋆
        bytes memBase (wmem.take tqOff) ⋆
        bytes (memBase + BitVec.ofNat 64 (tqOff + 4 * tcnt)) (wmem.drop (tqOff + 4 * tcnt)) ⋆
        R)) m := by
    have hm0 : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆
        (wasmMemBytes memBase wmem ⋆ R)) m := sep_cast hm (by ac_rfl)
    have hm1 := ArrayField.focus .mrk (fullM6HdrMem_focus_full hm0)
    dsimp only [ArrayField.ptr, ArrayField.get] at hm1
    rw [fullM6Hdr_mrk_rest_eq, hw1] at hm1
    exact sep_cast hm1 (by ac_rfl)
  have htcnt64 : (BitVec.ofNat 64 tcnt).toNat = tcnt := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  c0_call hClr
  refine ⟨mrkCur, u32Slice wmem tqOff tcnt, _, ?_, ?_, ?_, ?_, hmFocus, ?_⟩
  · rw [htcnt64, u32Slice_length]; exact Nat.le_refl _
  · rw [u32Slice_length]; omega
  · rw [hmrkLen]; have := fullInv_max_vars_lt32 c; omega
  · intro j hj
    rw [htcnt64] at hj
    rw [u32Slice_getElem? wmem tqOff tcnt j hj, Option.getD_some, hmrkLen]
    exact Nat.lt_of_lt_of_le (htqLt j hj) hcm
  · intro mrk' m' hlen' hclr hpres hm'
    c0_hsteps
    have hmrkEq : mrk' = s.core.mrk := by
      apply List.ext_getElem (by rw [hlen', hmrkLen, hlen.core_ok.mrk_len])
      intro v hv1 hv2
      have hv1' : v < c.max_vars := by rw [← hmrkLen, ← hlen']; exact hv1
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hv1, ← List.getElem?_eq_getElem hv2]
      by_cases hcv : v < s.core.cur_vars
      · have hc2 : s.core.mrk[v]? = some 0#8 := by
          have h0 := hmrk0 v (Nat.lt_of_lt_of_le hcv hcm)
          rw [List.getElem?_eq_getElem hv2, Option.getD_some] at h0
          rw [List.getElem?_eq_getElem hv2, h0]
        rw [hc2]
        by_cases hin : ∃ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat = v
        · obtain ⟨j, hj, hjv⟩ := hin
          have hc1 := hclr j (by omega)
          rw [u32Slice_getElem? wmem tqOff tcnt j hj, Option.getD_some, hjv] at hc1
          exact hc1
        · have hp1 := hpres v (by omega) (fun j hj => by
            rw [u32Slice_getElem? wmem tqOff tcnt j (by omega), Option.getD_some]
            intro heq; exact hin ⟨j, by omega, heq⟩)
          have hz1 := hmrkZeroOut v hcv (fun j hj heq => hin ⟨j, hj, heq⟩)
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hz1
          rw [hp1, List.getElem?_eq_getElem (by omega), hz1]
      · have hp1 := hpres v (by omega) (fun j hj => by
          rw [u32Slice_getElem? wmem tqOff tcnt j (by omega), Option.getD_some]
          have := htqLt j (by omega)
          omega)
        exact hp1.trans (hmrkTail v (by omega) hv1')
    subst hmrkEq
    have hmBack : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m' := by
      have hmA : (array (t := i8) c.pMark s.core.mrk ⋆
          (ArrayField.rest .mrk c s ⋆
            (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ (wasmMemBytes memBase wmem ⋆ R)))) m' := by
        rw [hw1]
        exact sep_cast hm' (by ac_rfl)
      have hmB := ArrayField.unfocus .mrk (c := c) (s := s) (xs := s.core.mrk)
        (by dsimp only [ArrayField.ptr, ArrayField.elemTy]; exact hmA)
      rw [fullM6Hdr_mrk_set_self] at hmB
      exact sep_cast (fullM6HdrMem_unfocus_full hmB) (by ac_rfl)
    exact hPost wmem m' hwlen hpres0 hmBack

public theorem derivStepSound_congr {w1 w2 : List UInt8}
    {outEnd mv nb st sc : Nat} {F_cur : List (List Nat)}
    (hs : DerivStepSound w1 outEnd mv nb st sc F_cur)
    (heq : ∀ i < outEnd, w2[i]? = w1[i]?) :
    DerivStepSound w2 outEnd mv nb st sc F_cur := by
  obtain ⟨hrid, hns, hok, hrhs, hbd, hpw, hlt, hsnd⟩ := hs
  have hrd8 : ∀ off, off < outEnd → rdU8 w2 off = rdU8 w1 off := fun off hoff => by
    unfold rdU8; rw [heq _ hoff]
  have hrd16 : ∀ off, off + 2 ≤ outEnd → rdU16At w2 off = rdU16At w1 off :=
    fun off hoff => rdU16At_congr fun k hk => heq (off + k) (by omega)
  have hrd32 : ∀ off, off + 4 ≤ outEnd → rdU32At w2 off = rdU32At w1 off :=
    fun off hoff => rdU32At_congr fun k hk => heq (off + k) (by omega)
  have hsc_bd : sc + 12 + 4 * ((rdU16At w1 (sc + 4)).toNat + derivStepOutK w1 sc) ≤ outEnd := hbd
  have hns_eq : rdU16At w2 (sc + 4) = rdU16At w1 (sc + 4) := hrd16 _ (by omega)
  have hok_eq : derivStepOutK w2 sc = derivStepOutK w1 sc := by
    unfold derivStepOutK; rw [hrd8 _ (by omega)]
  have hrhs_eq : derivStepRhs w2 sc = derivStepRhs w1 sc := by
    unfold derivStepRhs; rw [hrd8 _ (by omega)]
  have hovs_eq : derivStepOutVars w2 sc = derivStepOutVars w1 sc := by
    unfold derivStepOutVars
    rw [hns_eq, hrd8 _ (by omega)]
    refine List.map_congr_left fun t ht => ?_
    rw [List.mem_range] at ht
    have hok1 : (rdU8 w1 (sc + 6)).toNat = derivStepOutK w1 sc := rfl
    rw [hrd32 _ (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrd32 _ (by omega)]; exact hrid
  · rwa [hns_eq]
  · rwa [hok_eq]
  · rwa [hrhs_eq]
  · rw [hns_eq, hok_eq]; exact hbd
  · rwa [hovs_eq]
  · rwa [hovs_eq]
  · rw [hovs_eq, hrhs_eq]; exact hsnd

public theorem xorRowPoolInv_congr {w1 w2 : List UInt8}
    {baseOff roOff soOff outEnd mv nb lim : Nat} {F_cur : List (List Nat)}
    (hInv : XorRowPoolInv w1 baseOff roOff soOff outEnd mv nb lim F_cur)
    (hBase : baseOff + 32 * nb ≤ outEnd) (hout : outEnd ≤ roOff)
    (hro : ∀ i < roOff + nb + lim, w2[i]? = w1[i]?)
    (hso : ∀ st < lim, ∀ k < 4, w2[soOff + 4 * st + k]? = w1[soOff + 4 * st + k]?) :
    XorRowPoolInv w2 baseOff roOff soOff outEnd mv nb lim F_cur := by
  have hltOut : ∀ i < outEnd, w2[i]? = w1[i]? := fun i hi => hro i (by omega)
  have hrd8 : ∀ off, off < roOff + nb + lim → rdU8 w2 off = rdU8 w1 off :=
    fun off h => by unfold rdU8; rw [hro _ h]
  refine ⟨?_, ?_⟩
  · intro b hb hok2
    have hok1 : (rdU8 w1 (roOff + b)).toNat = 1 := by rwa [← hrd8 _ (by omega)]
    obtain ⟨hk1, hk5, hrhs1, hlt, hsnd⟩ := hInv.1 b hb hok1
    have hb32 : 32 * (b + 1) ≤ 32 * nb := Nat.mul_le_mul_left 32 hb
    have hbOff : baseOff + 32 * b + 32 ≤ outEnd := by omega
    have hk_eq : baseRecK w2 baseOff b = baseRecK w1 baseOff b := by
      unfold baseRecK; rw [hrd8 _ (by omega)]
    have hrhs_eq : baseRecRhs w2 baseOff b = baseRecRhs w1 baseOff b := by
      unfold baseRecRhs; rw [hrd8 _ (by omega)]
    have hvs_eq : baseRecVars w2 baseOff b = baseRecVars w1 baseOff b := by
      dsimp only [baseRecVars]
      have hk_bd : baseOff + 32 * b + 1 < roOff + nb + lim := by have := hb32; omega
      rw [hrd8 _ hk_bd]
      refine List.map_congr_left fun t ht => ?_
      rw [List.mem_range] at ht
      have hk5' : (rdU8 w1 (baseOff + 32 * b + 1)).toNat ≤ 5 := hk5
      change (rdU32At w2 (baseOff + 32 * b + 12 + 4 * t)).toNat = _
      rw [rdU32At_congr fun k hk => hltOut _ (by have := hb32; omega)]
    exact ⟨hk_eq ▸ hk1, hk_eq ▸ hk5, hrhs_eq ▸ hrhs1, hvs_eq ▸ hlt,
      by rw [hvs_eq, hrhs_eq]; exact hsnd⟩
  · intro st hst
    obtain ⟨hok1, hds1⟩ := hInv.2 st hst
    have hsc_eq : rdU32At w2 (soOff + 4 * st) = rdU32At w1 (soOff + 4 * st) :=
      rdU32At_congr (hso st hst)
    refine ⟨?_, ?_⟩
    · rw [hrd8 _ (by omega)]; exact hok1
    · rw [hsc_eq]; exact derivStepSound_congr hds1 hltOut

local macro "mkOp" c:term:arg args:term:arg : term =>
  `({ sig := _, code := $c, args := $args })

@[expose] public def vgDerivToggleLoopExpr (use64Inc : Bool)
    (memBase touchedAddr mrkPtr touchedCap srcVarsOff : Val i64)
    (srcK : Val i32) (afterLoop : Val i64 → Expr Val Cont [i32])
    (tcntInit : Val i64) : Expr Val Cont [i32] :=
  .group (fun Js_3 =>
    .cons (fun (p_97 : Tup Val [i64, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl) (.var p_97.snd.fst, .var srcK, ())) fun p_98 =>
      .jnz (.var p_98.fst)
        (.let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_100 =>
         .let_ (mkOp (.mul i64) (.var p_100.fst, .imm 4#64, ())) fun p_101 =>
         .let_ (mkOp (.add i64) (.var srcVarsOff, .var p_101.fst, ())) fun p_102 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
             (.var memBase, .var p_102.fst, ()) fun p =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var mrkPtr, .var touchedAddr, .var p_97.fst, ())
               fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.cmp .uge i64 .bool rfl)
             (.var p_97.fst, .var touchedCap, ())) fun p_103 =>
         .jnz (.var p_103.fst) (.jump Js.fst ())
           (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_104 =>
            .let_ (mkOp (.add i64) (.var mrkPtr, .var p_104.fst, ())) fun p_105 =>
            .load i8 (.var p_105.fst) fun ld =>
            .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_106 =>
            .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_107 =>
            .let_ (mkOp (.zext 8 32) (.var p_106.fst, ())) fun p_108 =>
            .let_ (mkOp (.cmp .sgt i32 .bool rfl)
                (.var p_107.fst, .var p_108.fst, ())) fun p_109 =>
            .jnz (.var p_109.fst) (.jump Js.fst ())
              (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_110 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_110.fst, ())) fun p_111 =>
               .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_112 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_112.fst, ())) fun p_113 =>
               .load i8 (.var p_113.fst) fun ld2 =>
               .let_ (mkOp (.zext 8 32) (.var ld2, ())) fun p_114 =>
               .let_ (mkOp (.xor i32) (.var p_114.fst, .imm 1#32, ())) fun p_115 =>
               .let_ (mkOp (.trunc 32 8) (.var p_115.fst, ())) fun p_116 =>
               .store (t := i8) (.var p_116.fst) (.var p_111.fst)
                 (.let_ (mkOp (.mul i64) (.var p_97.fst, .imm 4#64, ())) fun p_117 =>
                  .let_ (mkOp (.add i64) (.var touchedAddr, .var p_117.fst, ())) fun p_118 =>
                  .store (t := i32) (.var p.fst) (.var p_118.fst)
                    (.let_ (mkOp (.add i64) (.var p_97.fst, .imm 1#64, ())) fun p_tcnt' =>
                     if use64Inc then
                       .let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_119 =>
                       .let_ (mkOp (.add i64) (.var p_119.fst, .imm 1#64, ())) fun p_120 =>
                       .let_ (mkOp (.trunc 64 32) (.var p_120.fst, ())) fun p_121 =>
                       .jump Js_3.fst (.var p_tcnt'.fst, .var p_121.fst, ())
                     else
                       .let_ (mkOp (.add i32) (.var p_97.snd.fst, .imm 1#32, ())) fun p_121 =>
                       .jump Js_3.fst (.var p_tcnt'.fst, .var p_121.fst, ()))))))
        (afterLoop p_97.fst)) .nil)
    fun Js_3 => .jump Js_3.fst (.var tcntInit, .imm 0#32, ())

private theorem mrkToggleStep_getElem_lt {m : List (BitVec 8)} {v u : Nat}
    (hv : v < m.length) (hne : u ≠ v) :
    (m.set v (m[v] ^^^ 1#8))[u]? = m[u]? :=
  List.getElem?_set_ne hne.symm

public theorem store_bytes_u32_deriv {base : BitVec 64} {bs : List UInt8} {off : Nat}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : off + 4 ≤ bs.length) (hcap : bs.length ≤ 2 ^ 64)
    (hm : (wasmMemBytes base bs ⋆ R) m) :
    let addr := base + BitVec.ofNat 64 off
    let bsNew : List UInt8 :=
      [UInt8.ofNat (v.toNat % 256), UInt8.ofNat ((v.toNat >>> 8) % 256),
       UInt8.ofNat ((v.toNat >>> 16) % 256), UInt8.ofNat ((v.toNat >>> 24) % 256)]
    let bs' := bs.take off ++ bsNew ++ bs.drop (off + 4)
    storeOk m i32 addr ∧ (wasmMemBytes base bs' ⋆ R) (storeMem m i32 addr v) ∧
      bs'.length = bs.length ∧
      (∀ i, i < off → bs'[i]? = bs[i]?) ∧
      (∀ i, off + 4 ≤ i → i < bs.length → bs'[i]? = bs[i]?) ∧
      rdU32At bs' off = v := by
  intro addr bsNew bs'
  have hmS : (bytes base (bs.take off) ⋆ bytes addr ((bs.drop off).take 4) ⋆
      bytes (base + BitVec.ofNat 64 (off + 4)) (bs.drop (off + 4)) ⋆ R) m := by
    have hs := bytes_split3_deriv (base := base) (bs := bs) (off := off) (len := 4)
      hcap hlen
    rw [show wasmMemBytes base bs = bytes base bs from rfl] at hm
    rw [hs] at hm
    exact sep_cast hm (by ac_rfl)
  have hcell : bytes addr ((bs.drop off).take 4) = cell (t := i32) addr (rdU32At bs off) := by
    simpa [u32_cell_eq_bytes] using (u32_cell_eq_bytes addr bs off (by omega)).symm
  rw [hcell] at hmS
  obtain ⟨hok, hmStore⟩ := store_cell (t := i32) v (by decide : (i32 : Ty).bytes ≤ 2 ^ 64)
    (R := bytes base (bs.take off) ⋆
      bytes (base + BitVec.ofNat 64 (off + 4)) (bs.drop (off + 4)) ⋆ R)
    (sep_cast hmS (by ac_rfl))
  have hrd_bsNew : rdU32At bsNew 0 = v := by
    unfold rdU32At rdU8
    apply BitVec.eq_of_toNat_eq
    dsimp only [bsNew]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
    have hv_lt : v.toNat < 2 ^ 32 := v.isLt
    have hm0 : (v.toNat % 256) % 256 = v.toNat % 256 := Nat.mod_mod _ _
    have hm1 : ((v.toNat >>> 8) % 256) % 256 = (v.toNat / 256) % 256 := by
      rw [Nat.shiftRight_eq_div_pow]; simp
    have hm2 : ((v.toNat >>> 16) % 256) % 256 = (v.toNat / 65536) % 256 := by
      rw [Nat.shiftRight_eq_div_pow]; simp
    have hm3 : ((v.toNat >>> 24) % 256) % 256 = v.toNat / 16777216 := by
      rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.reducePow, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm0, hm1, hm2, hm3]
    omega
  have hbytes4 : cell (t := i32) addr v = bytes addr bsNew := by
    rw [u32_bytesN_eq, ← hrd_bsNew, u32_bytesN_four]
  rw [hbytes4] at hmStore
  have hmerge := bytes_merge3_deriv (base := base) (b1 := bs.take off) (b2 := bsNew)
    (b3 := bs.drop (off + 4))
    (by dsimp only [bsNew]; simp [List.length_take, List.length_drop]; omega)
  have hmFinal : (wasmMemBytes base bs' ⋆ R) (storeMem m i32 addr v) := by
    have htakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
    have hmerge' : (bytes base (bs.take off) ⋆
        bytes (base + BitVec.ofNat 64 off) bsNew ⋆
          bytes (base + BitVec.ofNat 64 (off + 4)) (bs.drop (off + 4))) =
        bytes base bs' := by
      simpa [htakeLen, bsNew, bs', addr] using hmerge
    rw [show wasmMemBytes base bs' = bytes base bs' from rfl, ← hmerge']
    exact sep_cast hmStore (by ac_rfl)
  have hlen' : bs'.length = bs.length := by
    dsimp only [bs', bsNew]
    simp [List.length_take, List.length_drop]; omega
  refine ⟨hok, hmFinal, hlen', ?_, ?_, ?_⟩
  · intro i hi
    have h1 : i < (bs.take off).length := by rw [List.length_take_of_le (by omega)]; exact hi
    rw [show bs' = bs.take off ++ (bsNew ++ bs.drop (off + 4)) by simp [bs', List.append_assoc]]
    rw [List.getElem?_append_left h1, List.getElem?_take_of_lt hi]
  · intro i hi1 hi2
    have htk : (bs.take off).length = off := List.length_take_of_le (by omega)
    have hge1 : (bs.take off ++ bsNew).length ≤ i := by
      dsimp only [bsNew]; simp [htk]; omega
    rw [show bs' = (bs.take off ++ bsNew) ++ bs.drop (off + 4) by simp [bs', List.append_assoc]]
    rw [List.getElem?_append_right hge1, List.getElem?_drop]
    have hidx : off + 4 + (i - (bs.take off ++ bsNew).length) = i := by
      dsimp only [bsNew]; simp [htk]; omega
    rw [hidx]
  · have htk : (bs.take off).length = off := List.length_take_of_le (by omega)
    have hb (k : Nat) (hk : k < 4) : bs'[off + k]? = some (bsNew[k]'(by dsimp [bsNew]; omega)) := by
      rw [show bs' = bs.take off ++ (bsNew ++ bs.drop (off + 4)) by simp [bs', List.append_assoc]]
      rw [List.getElem?_append_right (by omega), htk, show off + k - off = k by omega,
        List.getElem?_append_left (by dsimp [bsNew]; omega), List.getElem?_eq_getElem]
    have hb0 : rdU8 bs' off = bsNew[0]'(by dsimp [bsNew]; decide) := by
      have h := hb 0 (by omega); simp only [Nat.add_zero] at h; unfold rdU8; rw [h]; rfl
    have hb1 : rdU8 bs' (off + 1) = bsNew[1]'(by dsimp [bsNew]; decide) := by
      unfold rdU8; rw [hb 1 (by omega)]; rfl
    have hb2 : rdU8 bs' (off + 2) = bsNew[2]'(by dsimp [bsNew]; decide) := by
      unfold rdU8; rw [hb 2 (by omega)]; rfl
    have hb3 : rdU8 bs' (off + 3) = bsNew[3]'(by dsimp [bsNew]; decide) := by
      unfold rdU8; rw [hb 3 (by omega)]; rfl
    have hbs (k : Nat) (hk : k < 4) :
        rdU8 bsNew k = bsNew[k]'(by dsimp [bsNew]; omega) := by
      unfold rdU8; rw [List.getElem?_eq_getElem (by dsimp [bsNew]; omega)]; rfl
    have hrd_bsNew' : rdU32At bsNew 0 = v := hrd_bsNew
    unfold rdU32At at hrd_bsNew' ⊢
    rw [hb0, hb1, hb2, hb3]
    rw [← hbs 0 (by omega), ← hbs 1 (by omega), ← hbs 2 (by omega), ← hbs 3 (by omega)]
    exact hrd_bsNew'

public theorem vg_deriv_toggle_loop_wp {Γ : Env}
    (hSpecs : Γ.Sat xorGaussSpecs) (use64Inc : Bool)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmemInit : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tqCap srcVarsOff : Nat}
    {srcK : BitVec 32} {tcntInit : Nat}
    {mrkInit : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Val i64 → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwlen0 : wmemInit.length = wmem0.length)
    (hwlt0 : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmemInit[i]? = wmem0[i]?)
    (hroDisj : roOff + nb ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcnt0 : tcntInit ≤ tqCap)
    (hsrcOff : srcVarsOff + 4 * srcK.toNat ≤ wmem0.length)
    (hsrcDisj : srcVarsOff + 4 * srcK.toNat ≤ tqOff)
    (hsrcVarsLt : ∀ t < srcK.toNat, (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat < s.core.cur_vars)
    (hmrkLen : mrkInit.length = c.max_vars)
    (hmrkDom : ∀ v < s.core.cur_vars,
      mrkInit[v]?.getD 0#8 = 0#8 ∨ mrkInit[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < s.core.cur_vars,
      (∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat ≠ v) → mrkInit[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkInit[v]? = s.core.mrk[v]?)
    (htqLt0 : ∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat < s.core.cur_vars)
    (hm : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkInit } } ⋆
      wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (wmemEnd : List UInt8) (mEnd : Mem 64),
      let srcVars := (List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat
      let mrkEnd := List.foldl
        (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
        mrkInit srcVars
      let tcntEnd := tcntInit + srcK.toNat
      wmemEnd.length = wmem0.length →
      tcntEnd ≤ tqCap →
      (∀ i < tqOff + 4 * tcntInit, wmemEnd[i]? = wmemInit[i]?) →
      (∀ i < roOff + nb, wmemEnd[i]? = wmem0[i]?) →
      (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat < s.core.cur_vars) →
      mrkEnd.length = c.max_vars →
      (∀ v < s.core.cur_vars,
        (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkEnd[v]? = s.core.mrk[v]?) →
      (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkEnd } } ⋆
        wasmMemBytes memBase wmemEnd ⋆ R) mEnd →
      wp Γ Q X (afterLoop (BitVec.ofNat 64 tcntEnd)) mEnd) :
    wp Γ Q X
      (vgDerivToggleLoopExpr use64Inc memBase (memBase + BitVec.ofNat 64 tqOff)
        c.pMark (BitVec.ofNat 64 tqCap) (BitVec.ofNat 64 srcVarsOff)
        srcK afterLoop (BitVec.ofNat 64 tcntInit)) m := by
  have hRd32 : Γ.Has "vg_rd32" vgRd32Spec := XorGaussWp0.has_vg_rd32 hSpecs
  have hcm := hInv.sparseW.1.core_ok.cur_vars_le
  let srcVars : List Nat :=
    (List.range srcK.toNat).map fun t => (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat
  let togFn : List (BitVec 8) → Nat → List (BitVec 8) :=
    fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk
  let St : Type := { p : Nat × List UInt8 × List (BitVec 8) //
    p.1 ≤ srcK.toNat ∧
    tcntInit + p.1 ≤ tqCap ∧
    p.2.1.length = wmem0.length ∧
    (∀ i < tqOff + 4 * tcntInit, p.2.1[i]? = wmemInit[i]?) ∧
    (∀ i < roOff + nb, p.2.1[i]? = wmem0[i]?) ∧
    (∀ j < tcntInit + p.1, (rdU32At p.2.1 (tqOff + 4 * j)).toNat < s.core.cur_vars) ∧
    p.2.2 = List.foldl togFn mrkInit (srcVars.take p.1) ∧
    p.2.2.length = c.max_vars ∧
    (∀ v < s.core.cur_vars, p.2.2[v]?.getD 0#8 = 0#8 ∨ p.2.2[v]?.getD 0#8 = 1#8) ∧
    (∀ v < s.core.cur_vars,
      (∀ j < tcntInit + p.1, (rdU32At p.2.1 (tqOff + 4 * j)).toNat ≠ v) →
        p.2.2[v]?.getD 0#8 = 0#8) ∧
    (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → p.2.2[v]? = s.core.mrk[v]?) }
  unfold vgDerivToggleLoopExpr
  refine wp_while_state (α := St)
    (fun st => (BitVec.ofNat 64 (tcntInit + st.1.1), BitVec.ofNat 32 st.1.1, ()))
    (fun st => srcK.toNat - st.1.1)
    (fun st m' => (FullM6HdrMem c ext { s with core := { s.core with mrk := st.1.2.2 } } ⋆
      wasmMemBytes memBase st.1.2.1 ⋆ R) m')
    ?_ ?_
  · intro J hJ
    c0_hsteps
    exact hJ ⟨(0, wmemInit, mrkInit),
      Nat.zero_le _, by omega, hwlen0, fun _ _ => rfl, hpres0, htqLt0,
      by simp, hmrkLen, hmrkDom, hmrkZeroOut, hmrkTail⟩ m hm
  · rintro J ⟨⟨t, wmemCur, mrkCur⟩, htLe, htqBd, hwlenC, hpresTq0, hpresC, htqLtC,
      hmrkFold, hmrkLenC, hmrkDomC, hmrkZeroC, hmrkTailC⟩ m' hm' ih
    dsimp only at htLe htqBd hwlenC hpresTq0 hpresC htqLtC hmrkFold hmrkLenC hmrkDomC
    dsimp only at hmrkZeroC hmrkTailC hm'
    have ht_lt32 : t < 2 ^ 32 := Nat.lt_of_le_of_lt htLe srcK.isLt
    have ht_lt64 : t < 2 ^ 64 := Nat.lt_trans ht_lt32 (by decide)
    have htcnt_lt64 : tcntInit + t < 2 ^ 64 := by omega
    have hbv_t : (BitVec.ofNat 32 t).toNat = t := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_lt32]
    have hbv_tcnt : (BitVec.ofNat 64 (tcntInit + t)).toNat = tcntInit + t := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htcnt_lt64]
    c0_hfast_nogrp
    · have ht_lt : t < srcK.toNat := by c0_bound
      have hsrcOff_t : srcVarsOff + 4 * t + 4 ≤ wmemCur.length := by omega
      have haddr_src : BitVec.ofNat 64 srcVarsOff + (BitVec.ofNat 32 t).setWidth 64 * 4#64 =
          BitVec.ofNat 64 (srcVarsOff + 4 * t) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      c0_call hRd32
      refine ⟨wmemCur, FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆ R,
        by rw [haddr_src, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsrcOff_t,
        by omega, sep_cast hm' (by ac_rfl), ?_⟩
      -- After vg_rd32 returns v := rdU32At wmemCur (srcVarsOff + 4 * t)
      let v32 := rdU32At wmemCur ((BitVec.ofNat 64 srcVarsOff +
        (BitVec.ofNat 32 t).setWidth 64 * 4#64).toNat)
      have hv32_eq : v32 = rdU32At wmemInit (srcVarsOff + 4 * t) := by
        dsimp only [v32]
        rw [haddr_src, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact rdU32At_congr fun k hk => hpresTq0 _ (by omega)
      have hv_lt_cv : v32.toNat < s.core.cur_vars := by
        rw [hv32_eq]; exact hsrcVarsLt t ht_lt
      have hv_lt_mv : v32.toNat < c.max_vars := Nat.lt_of_lt_of_le hv_lt_cv hcm
      have htqCap_nat : (BitVec.ofNat 64 tqCap).toNat = tqCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine wp_join_group
        (fun _ mFail => (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆
          wasmMemBytes memBase wmemCur ⋆ R) mFail)
        (fun _ _ mFail hmFail => ?_)
        (fun Js hJs => ?_)
      · exact vg_clear_marks_deriv_step hSpecs hInv hwlenC hpresC (by omega) (by omega)
          hmrkLenC hmrkZeroC hmrkTailC htqLtC hmFail hFail
      · -- Test tcnt >= tqCap
        c0_hfast_nogrp
        · -- Case tcnt >= tqCap: jump Js ()
          exact hJs () m' hm'
        · -- Case tcnt < tqCap
          have htcnt_lt_cap : tcntInit + t < tqCap := by c0_bound
          have hmMrk : loadVal m' i8 (c.pMark + v32.setWidth 64) =
              some (mrkCur[v32.toNat]'(by omega)) := by
            have hv64 : v32.setWidth 64 = BitVec.ofNat 64 v32.toNat := by
              apply BitVec.eq_of_toNat_eq; simp
            rw [hv64]
            exact fullM6Hdr_load_mrk (c := c)
              (s := { s with core := { s.core with mrk := mrkCur } })
              (R := wasmMemBytes memBase wmemCur ⋆ R) (v := v32.toNat)
              (by simpa [hmrkLenC] using hv_lt_mv) (sep_cast hm' (by ac_rfl))
          have hmDomV : mrkCur[v32.toNat]'(by omega) = 0#8 ∨
              mrkCur[v32.toNat]'(by omega) = 1#8 := by
            have hd := hmrkDomC v32.toNat hv_lt_cv
            rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hd
          have hsgt_false : (BitVec.slt ((BitVec.truncate 8 1#32).setWidth 32)
              ((mrkCur[v32.toNat]'(by omega)).setWidth 32)) = false := by
            rcases hmDomV with h | h <;> simp [h]
          t_wp_unfold
          refine ⟨mrkCur[v32.toNat]'(by omega), by simpa [v32] using hmMrk, ?_⟩
          refine ⟨fun hc => ?_, fun _ => ?_⟩
          · -- True branch of sgt: impossible by hsgt_false
            have hsgt_true : (BitVec.slt ((BitVec.truncate 8 1#32).setWidth 32)
                ((mrkCur[v32.toNat]'(by omega)).setWidth 32)) = true := by
              simpa [v32] using hc
            rw [hsgt_false] at hsgt_true
            cases hsgt_true
          · -- False branch of sgt: load mrk again, store toggled mrk, store tq[tcnt] := v32
            refine ⟨mrkCur[v32.toNat]'(by omega), by simpa [v32] using hmMrk, ?_⟩
            have hv64 : v32.setWidth 64 = BitVec.ofNat 64 v32.toNat := by
              apply BitVec.eq_of_toNat_eq; simp
            let oldB := mrkCur[v32.toNat]'(by omega)
            let newB : BitVec 8 := BitVec.truncate 8 ((oldB.setWidth 32) ^^^ 1#32)
            have hnewB_eq : newB = oldB ^^^ 1#8 := by
              rcases hmDomV with h | h <;> simp [newB, oldB, h]
            obtain ⟨hst8_ok, hm1⟩ := fullM6Hdr_store_mrk (c := c)
              (s := { s with core := { s.core with mrk := mrkCur } })
              (R := wasmMemBytes memBase wmemCur ⋆ R) (v := v32.toNat) newB
              (by simpa [hmrkLenC] using hv_lt_mv) (sep_cast hm' (by ac_rfl))
            rw [← hv64] at hst8_ok hm1
            refine ⟨by simpa [v32, oldB, newB] using hst8_ok, ?_⟩
            let m1 := storeMem m' i8 (c.pMark + v32.setWidth 64) newB
            let mrkNext := mrkCur.set v32.toNat newB
            have hm1' : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkNext } } ⋆
                wasmMemBytes memBase wmemCur ⋆ R) m1 := sep_cast hm1 (by ac_rfl)
            let tqEntryOff := tqOff + 4 * (tcntInit + t)
            have haddr_tq : (memBase + BitVec.ofNat 64 tqOff) +
                BitVec.ofNat 64 (tcntInit + t) * 4#64 = memBase + BitVec.ofNat 64 tqEntryOff := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, tqEntryOff]
              omega
            obtain ⟨hst32_ok, hm2, hwlenN, hpresN1, hpresN2, hrdN⟩ :=
              store_bytes_u32_deriv (base := memBase) (bs := wmemCur) (off := tqEntryOff) v32
                (R := FullM6HdrMem c ext { s with core := { s.core with mrk := mrkNext } } ⋆ R)
                (by omega) (by omega) (sep_cast hm1' (by ac_rfl))
            rw [← haddr_tq] at hst32_ok hm2
            refine ⟨by simpa [m1, v32, tqEntryOff, newB, oldB] using hst32_ok, ?_⟩
            let m2 := storeMem m1 i32
              ((memBase + BitVec.ofNat 64 tqOff) + BitVec.ofNat 64 (tcntInit + t) * 4#64) v32
            let wmemNext := wmemCur.take tqEntryOff ++
              [UInt8.ofNat (v32.toNat % 256), UInt8.ofNat ((v32.toNat >>> 8) % 256),
               UInt8.ofNat ((v32.toNat >>> 16) % 256), UInt8.ofNat ((v32.toNat >>> 24) % 256)] ++
              wmemCur.drop (tqEntryOff + 4)
            have hm2' : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkNext } } ⋆
                wasmMemBytes memBase wmemNext ⋆ R) m2 := by
              dsimp only [wmemNext]
              exact sep_cast hm2 (by ac_rfl)
            have hrd_wmemNext : rdU32At wmemNext tqEntryOff = v32 := hrdN
            have hwmemPres_lt : ∀ i < tqEntryOff, wmemNext[i]? = wmemCur[i]? := hpresN1
            have hpresTq0' : ∀ i < tqOff + 4 * tcntInit, wmemNext[i]? = wmemInit[i]? := fun i hi =>
              (hwmemPres_lt i (by omega)).trans (hpresTq0 i hi)
            have hpresC' : ∀ i < roOff + nb, wmemNext[i]? = wmem0[i]? := fun i hi =>
              (hwmemPres_lt i (by omega)).trans (hpresC i hi)
            have htqLt' : ∀ j < tcntInit + (t + 1),
                (rdU32At wmemNext (tqOff + 4 * j)).toNat < s.core.cur_vars := by
              intro j hj
              by_cases hjeq : j = tcntInit + t
              · subst hjeq
                rw [show tqOff + 4 * (tcntInit + t) = tqEntryOff from rfl, hrd_wmemNext]
                exact hv_lt_cv
              · have hjlt : j < tcntInit + t := by omega
                have hrdSame : rdU32At wmemNext (tqOff + 4 * j) = rdU32At wmemCur (tqOff + 4 * j) :=
                  rdU32At_congr fun k hk => hwmemPres_lt _ (by omega)
                rw [hrdSame]; exact htqLtC j hjlt
            have hsrc_t : srcVars[t]'(by simp [srcVars]; omega) = v32.toNat := by
              simp [srcVars, hv32_eq]
            have hmrkFold' : mrkNext = List.foldl togFn mrkInit (srcVars.take (t + 1)) := by
              rw [List.take_add_one, List.getElem?_eq_getElem (by simp [srcVars]; omega),
                Option.toList_some, List.foldl_append, ← hmrkFold]
              simp [togFn, hsrc_t, mrkNext, newB, hnewB_eq, oldB, hmrkLenC, hv_lt_mv]
            have hmrkLen' : mrkNext.length = c.max_vars := by simp [mrkNext, hmrkLenC]
            have hmrkDom' : ∀ v < s.core.cur_vars,
                mrkNext[v]?.getD 0#8 = 0#8 ∨ mrkNext[v]?.getD 0#8 = 1#8 := by
              intro v hv
              by_cases hveq : v = v32.toNat
              · subst hveq
                have hget : mrkNext[v32.toNat]? = some newB := by
                  simp [mrkNext, List.getElem?_set_self (by omega : v32.toNat < mrkCur.length)]
                rw [hget, Option.getD_some, hnewB_eq]
                rcases hmDomV with h0 | h1
                · right; simp [oldB, h0]
                · left; simp [oldB, h1]
              · have hget : mrkNext[v]? = mrkCur[v]? := by
                  simp only [mrkNext, List.getElem?_set_ne (Ne.symm hveq)]
                rw [hget]; exact hmrkDomC v hv
            have hmrkZero' : ∀ v < s.core.cur_vars,
                (∀ j < tcntInit + (t + 1), (rdU32At wmemNext (tqOff + 4 * j)).toNat ≠ v) →
                mrkNext[v]?.getD 0#8 = 0#8 := by
              intro v hv hnot
              have hne : v ≠ v32.toNat := by
                have h := hnot (tcntInit + t) (by omega)
                rw [show tqOff + 4 * (tcntInit + t) = tqEntryOff from rfl, hrd_wmemNext] at h
                exact Ne.symm h
              have hget : mrkNext[v]? = mrkCur[v]? := by
                simp only [mrkNext, List.getElem?_set_ne (Ne.symm hne)]
              rw [hget]
              apply hmrkZeroC v hv
              intro j hj
              have hrdSame : rdU32At wmemCur (tqOff + 4 * j) = rdU32At wmemNext (tqOff + 4 * j) :=
                (rdU32At_congr fun k hk => hwmemPres_lt _ (by omega)).symm
              rw [hrdSame]
              exact hnot j (by omega)
            have hmrkTail' : ∀ v, s.core.cur_vars ≤ v → v < c.max_vars →
                mrkNext[v]? = s.core.mrk[v]? := by
              intro v hv1 hv2
              have hne : v ≠ v32.toNat := by omega
              have hget : mrkNext[v]? = mrkCur[v]? := by
                simp only [mrkNext, List.getElem?_set_ne (Ne.symm hne)]
              rw [hget]; exact hmrkTailC v hv1 hv2
            let st' : St := ⟨(t + 1, wmemNext, mrkNext), by omega, by omega,
              hwlenN.trans hwlenC, hpresTq0', hpresC', htqLt', hmrkFold', hmrkLen',
              hmrkDom', hmrkZero', hmrkTail'⟩
            have hlt_meas : srcK.toNat - st'.1.1 < srcK.toNat - t := by dsimp [st']; omega
            have htcnt_succ : BitVec.ofNat 64 (tcntInit + t) + 1#64 =
                BitVec.ofNat 64 (tcntInit + (t + 1)) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; try omega
            cases use64Inc <;> t_wp_unfold
            · have ht_succ : BitVec.ofNat 32 t + 1#32 = BitVec.ofNat 32 (t + 1) := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; try omega
              simpa [htcnt_succ, ht_succ, m2, m1, v32, oldB, newB] using ih st' m2 hlt_meas hm2'
            · have ht_succ : BitVec.setWidth 32 ((BitVec.ofNat 32 t).setWidth 64 + 1#64) =
                  BitVec.ofNat 32 (t + 1) := by
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                try omega
              simpa [htcnt_succ, ht_succ, m2, m1, v32, oldB, newB] using ih st' m2 hlt_meas hm2'
    · -- Exit loop: ¬(t < srcK.toNat), so t = srcK.toNat!
      have hge : srcK.toNat ≤ t := by c0_bound
      have ht_eq : t = srcK.toNat := Nat.le_antisymm htLe hge
      subst ht_eq
      have htake : srcVars.take srcK.toNat = srcVars :=
        List.take_of_length_le (by simp [srcVars])
      rw [htake] at hmrkFold
      rw [hmrkFold] at hmrkLenC hmrkZeroC hmrkTailC hm'
      exact hAfter wmemCur m' hwlenC htqBd hpresTq0 hpresC htqLtC hmrkLenC hmrkZeroC
        hmrkTailC hm'

end DerivHelpers

end LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3
