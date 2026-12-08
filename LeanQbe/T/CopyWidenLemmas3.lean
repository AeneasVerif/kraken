module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.CopyWidenLemmas0
public import LeanQbe.T.CopyWidenLemmas2
public import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.CopyWidenLemmas1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.PassFlatKit
import Kraken.Mem

/-!
# Soundness Helpers for `LeanQbe.T.CopyWiden` (Part 3: 4-Elem Multi-Stream, Disjoint Copy & Fill WP)

Proves:
1. 4-element scalar GPR multi-stream wide copy body WP (`emitWideCopyStreams4_wp`,
   `mkCopyWideBody_multi4_wp`).
2. `BaseOffEnvMatch` semantic invariant and `resolveBaseOff_correct` / `evalBaseOffOp_wp`.
3. Statically-disjoint constant-trip same-base copy unrolling WP (`mkSmallDisjointCopy_wp`,
   `trySmallDisjointCopy_wp`).
4. Post-`Canon` small constant-trip fill unrolling WP (`mkNormSmallFill_wp`,
   `tryNormSmallFillSingle_wp`, `trySmallConstFillSingle_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace CopyWiden

/-! ## Section 1: 4-Elem Scalar Multi-Stream Wide Body WP -/

private theorem denoteArg_limit3 {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {lim : BitVec w}
    {vsRest : List ((t : Ty) × Val t)} :
    denoteArg (pushTup ivs (⟨.bits w, lim⟩ :: vsRest)) (.var (numIVs isTwo)) =
      some (.var (t := .bits w) lim) := by
  cases isTwo with
  | false =>
    cases ivs with | mk v0 u =>
    cases u
    change denoteArg (⟨.bits w, v0⟩ :: ⟨.bits w, lim⟩ :: vsRest) (.var 1) =
      some (.var (t := .bits w) lim)
    dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
  | true =>
    cases ivs with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    change denoteArg (⟨.bits w, v1⟩ :: ⟨.bits w, v0⟩ :: ⟨.bits w, lim⟩ :: vsRest) (.var 2) =
      some (.var (t := .bits w) lim)
    dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]

private theorem ule_limit_iff3 {w : Nat} {iv bnd : BitVec w} {stride rem : Nat}
    (hStW : stride < 2 ^ w) (hStBnd : stride ≤ bnd.toNat)
    (hle : iv ≤ bnd) (hrem : (bnd - iv).toNat = rem) :
    iv.ule (bnd - BitVec.ofNat w stride) = decide (stride ≤ rem) := by
  have hleN : iv.toNat ≤ bnd.toNat := BitVec.le_def.mp hle
  have hsub : (bnd - iv).toNat = bnd.toNat - iv.toNat := BitVec.toNat_sub_of_le hle
  have hstLe : BitVec.ofNat w stride ≤ bnd := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStW]; exact hStBnd
  have hlim : (bnd - BitVec.ofNat w stride).toNat = bnd.toNat - stride := by
    rw [BitVec.toNat_sub_of_le hstLe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStW]
  simp only [BitVec.ule, hlim]
  exact decide_eq_decide.mpr (by omega)

/-- 4-element wide destination byte intervals (`4 * elemBytes` each) for `csts` at `ivs`. -/
private def wideDstRanges4 (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (csts : List ConcCopyStream) : List (BitVec 64 × Nat) :=
  csts.map fun s => (s.dstPtr w isTwo ivs, 4 * s.elemBytes)

/-- 4-element wide copy step memory readiness for `csts` at `ivs`. -/
private def CopyStep4Ok (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m : Mem 64) (csts : List ConcCopyStream) : Prop :=
  ∀ s ∈ csts,
    (m.loadBytes (s.srcPtr w isTwo ivs) (4 * s.elemBytes)).isSome = true ∧
    ∀ j < 4 * s.elemBytes, (m.get? (s.dstPtr w isTwo ivs + BitVec.ofNat 64 j)).isSome = true

/-- Pure memory transformer for 4-element wide copy streams at `ivs`, reading from `m0`. -/
private def applyWideCopyBytes4 (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m0 : Mem 64) : List ConcCopyStream → Mem 64 → Mem 64
  | [], m => m
  | s :: rest, m =>
    match m0.loadBytes (s.srcPtr w isTwo ivs) (4 * s.elemBytes) with
    | some bs => applyWideCopyBytes4 w isTwo ivs m0 rest (m.storeBytes (s.dstPtr w isTwo ivs) bs)
    | none => applyWideCopyBytes4 w isTwo ivs m0 rest m

private theorem stepDisj_of_copyDisjInv3 {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem k : Nat} {cAll : List ConcCopyStream}
    (hinv : CopyDisjInv w isTwo ivs rem cAll) (hk : k < rem) :
    let ivsk := ivTupAdd w isTwo ivs (BitVec.ofNat w k)
    ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges w isTwo ivsk cAll)
      (s.srcPtr w isTwo ivsk) s.elemBytes := by
  intro ivsk s hs p hp i hi j hj
  rcases hinv with ⟨hnw, _, hst, hsd, _⟩
  rw [stepDstRanges, List.mem_map] at hp
  rcases hp with ⟨s2, hs2, rfl⟩
  have ⟨hsi1, hdi1, hsnw1, _⟩ := hst s hs
  have ⟨hsi2, hdi2, _, hdnw2⟩ := hst s2 hs2
  have ⟨hps1, _⟩ := ptr_add_step hnw hk hsi1 hdi1
  have ⟨_, hpd2⟩ := ptr_add_step hnw hk hsi2 hdi2
  rw [hps1, hpd2]
  have hsub1 : k * s.elemBytes + s.elemBytes ≤ rem * s.elemBytes := by
    have := Nat.mul_le_mul_right s.elemBytes (show k + 1 ≤ rem by omega)
    rw [Nat.succ_mul] at this; omega
  have hsub2 : k * s2.elemBytes + s2.elemBytes ≤ rem * s2.elemBytes := by
    have := Nat.mul_le_mul_right s2.elemBytes (show k + 1 ≤ rem by omega)
    rw [Nat.succ_mul] at this; omega
  simpa using interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj

private theorem wideDisj4_of_copyDisjInv {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem : Nat} {cAll : List ConcCopyStream}
    (hinv : CopyDisjInv w isTwo ivs rem cAll) (hge : 4 ≤ rem) :
    ∀ s ∈ cAll, RangeDisjFrom (wideDstRanges4 w isTwo ivs cAll)
      (s.srcPtr w isTwo ivs) (4 * s.elemBytes) := by
  intro s hs p hp i hi j hj
  rcases hinv with ⟨_, _, hst, hsd, _⟩
  rw [wideDstRanges4, List.mem_map] at hp
  rcases hp with ⟨s2, hs2, rfl⟩
  have ⟨_, _, hsnw1, _⟩ := hst s hs
  have ⟨_, _, _, hdnw2⟩ := hst s2 hs2
  have hsub1 : 0 + 4 * s.elemBytes ≤ rem * s.elemBytes := by
    have := Nat.mul_le_mul_right s.elemBytes hge; omega
  have hsub2 : 0 + 4 * s2.elemBytes ≤ rem * s2.elemBytes := by
    have := Nat.mul_le_mul_right s2.elemBytes hge; omega
  simpa using interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj

private theorem wideDst2_sub_wide4 {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem : Nat} {cAll : List ConcCopyStream}
    (hinv : CopyDisjInv w isTwo ivs rem cAll) (hge : 4 ≤ rem) :
    let ivs2 := ivTupAdd w isTwo ivs (BitVec.ofNat w 2)
    ∀ s ∈ cAll, RangeDisjFrom (cAll.map fun s2 => (s2.dstPtr w isTwo ivs, 2 * s2.elemBytes))
      (s.srcPtr w isTwo ivs2) (2 * s.elemBytes) := by
  intro ivs2 s hs p hp i hi j hj
  rcases hinv with ⟨hnw, _, hst, hsd, _⟩
  rw [List.mem_map] at hp
  rcases hp with ⟨s2, hs2, rfl⟩
  have ⟨hsi1, hdi1, hsnw1, _⟩ := hst s hs
  have ⟨_, _, _, hdnw2⟩ := hst s2 hs2
  have ⟨hps1, _⟩ := ptr_add_step hnw (by omega : 2 < rem) hsi1 hdi1
  rw [hps1]
  have hsub1 : 2 * s.elemBytes + 2 * s.elemBytes ≤ rem * s.elemBytes := by
    have := Nat.mul_le_mul_right s.elemBytes hge; omega
  have hsub2 : 0 + 2 * s2.elemBytes ≤ rem * s2.elemBytes := by
    have := Nat.mul_le_mul_right s2.elemBytes (by omega : 2 ≤ rem); omega
  simpa using interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj

private theorem storeBytes_comm_applyWideCopyBytes {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {m0 : Mem 64} {a : BitVec 64} {bs : List UInt8} :
    ∀ {xs : List ConcCopyStream} (m : Mem 64),
      (∀ s ∈ xs, ∀ i < bs.length, ∀ j < 2 * s.elemBytes,
        a + BitVec.ofNat 64 i ≠ s.dstPtr w isTwo ivs + BitVec.ofNat 64 j) →
      applyWideCopyBytes w isTwo ivs m0 xs (m.storeBytes a bs) =
        (applyWideCopyBytes w isTwo ivs m0 xs m).storeBytes a bs
  | [], _, _ => rfl
  | s :: xs, m, hdisj => by
    dsimp only [applyWideCopyBytes]
    cases hlb : m0.loadBytes (s.srcPtr w isTwo ivs) (2 * s.elemBytes) with
    | none =>
      exact storeBytes_comm_applyWideCopyBytes m
        (fun s' hs' => hdisj s' (List.mem_cons_of_mem _ hs'))
    | some bss =>
      dsimp only
      have hlen := loadBytes_length hlb
      rw [storeBytes_comm_disjoint m a (s.dstPtr w isTwo ivs) bs bss
        (fun i hi j hj => hdisj s (List.mem_cons_self ..) i hi j (hlen ▸ hj))]
      exact storeBytes_comm_applyWideCopyBytes _
        (fun s' hs' => hdisj s' (List.mem_cons_of_mem _ hs'))

private theorem wideStep4_eq_two_wideSteps {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem : Nat} {cAll : List ConcCopyStream} {m0 : Mem 64}
    (hinv : CopyDisjInv w isTwo ivs rem cAll) (hge : 4 ≤ rem)
    (hok : CopyStep4Ok w isTwo ivs m0 cAll) :
    let ivs2 := ivTupAdd w isTwo ivs (BitVec.ofNat w 2)
    applyWideCopyBytes4 w isTwo ivs m0 cAll m0 =
      applyWideCopyBytes w isTwo ivs2 m0 cAll (applyWideCopyBytes w isTwo ivs m0 cAll m0) := by
  intro ivs2
  have hgo : ∀ (xs : List ConcCopyStream) (m : Mem 64),
      CopyDisjInv w isTwo ivs rem xs →
      CopyStep4Ok w isTwo ivs m0 xs →
      applyWideCopyBytes4 w isTwo ivs m0 xs m =
        applyWideCopyBytes w isTwo ivs2 m0 xs (applyWideCopyBytes w isTwo ivs m0 xs m) := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons s xs ih =>
      intro m hinvR hokR
      rcases hinvR with ⟨hnw, hrem60, hst, hsd, hdd⟩
      have hsIn : s ∈ s :: xs := List.mem_cons_self ..
      have ⟨hsi, hdi, _, hdnw⟩ := hst s hsIn
      have ⟨hps2, hpd2⟩ := ptr_add_step hnw (by omega : 2 < rem) hsi hdi
      obtain ⟨bs4, hbs4⟩ := Option.isSome_iff_exists.mp (hokR s hsIn).1
      rw [show 4 * s.elemBytes = 2 * s.elemBytes + 2 * s.elemBytes by omega, loadBytes_add] at hbs4
      cases hbs0 : m0.loadBytes (s.srcPtr w isTwo ivs) (2 * s.elemBytes) with
      | none => simp [hbs0] at hbs4
      | some bs0 =>
        rw [hbs0, Option.bind_some] at hbs4
        cases hbs1 : m0.loadBytes (s.srcPtr w isTwo ivs + BitVec.ofNat 64 (2 * s.elemBytes))
            (2 * s.elemBytes) with
        | none => simp [hbs1] at hbs4
        | some bs1 =>
          rw [hbs1, Option.map_some, Option.some.injEq] at hbs4; subst hbs4
          have hlen0 := loadBytes_length hbs0
          have hlen1 := loadBytes_length hbs1
          have hbs4' : m0.loadBytes (s.srcPtr w isTwo ivs) (4 * s.elemBytes) =
              some (bs0 ++ bs1) := by
            rw [show 4 * s.elemBytes = 2 * s.elemBytes + 2 * s.elemBytes by omega, loadBytes_add,
              hbs0, Option.bind_some, hbs1]; rfl
          have hbs1' : m0.loadBytes (s.srcPtr w isTwo ivs2) (2 * s.elemBytes) = some bs1 := by
            rwa [hps2]
          have hinvTail : CopyDisjInv w isTwo ivs rem xs := by
            refine ⟨hnw, hrem60, fun x hx => hst x (List.mem_cons_of_mem _ hx),
              fun x hx y hy => hsd x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy),
              fun i j hi hj hne => ?_⟩
            exact hdd (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega)
          have hokTail : CopyStep4Ok w isTwo ivs m0 xs :=
            fun x hx => hokR x (List.mem_cons_of_mem _ hx)
          dsimp only [applyWideCopyBytes4, applyWideCopyBytes]
          rw [hbs4', hbs0]; dsimp only
          have hbound : bs0.length + bs1.length ≤ 2 ^ 64 := by
            rw [hlen0, hlen1]; cases hs64 : s.is64 <;> simp [ConcCopyStream.elemBytes, hs64]
          rw [← storeBytes_append m (s.dstPtr w isTwo ivs) bs0 bs1 hbound, hlen0, ← hpd2]
          rw [ih _ hinvTail hokTail]
          rw [storeBytes_comm_applyWideCopyBytes (ivs := ivs) (m :=
            m.storeBytes (s.dstPtr w isTwo ivs) bs0)]
          · rw [hbs1']
          · intro s' hs' i hi j hj
            obtain ⟨idx, hidxLt, rfl⟩ := List.mem_iff_getElem.mp hs'
            have hs'In : xs[idx] ∈ s :: xs := List.mem_cons_of_mem _ (List.getElem_mem hidxLt)
            have ⟨_, _, _, hdnw'⟩ := hst xs[idx] hs'In
            have hdd0 := hdd 0 (idx + 1) (by simp) (by simp; omega) (by omega)
            have hsub1 : 2 * s.elemBytes + 2 * s.elemBytes ≤ rem * s.elemBytes := by
              have := Nat.mul_le_mul_right s.elemBytes hge; omega
            have hsub2 : 0 + 2 * xs[idx].elemBytes ≤ rem * xs[idx].elemBytes := by
              have := Nat.mul_le_mul_right xs[idx].elemBytes (by omega : 2 ≤ rem); omega
            rw [hpd2]
            simpa using interval_sub_addr_ne hdnw hdnw' hdd0 hsub1 hsub2 (hlen1 ▸ hi) hj
  exact hgo cAll m0 hinv hok

private theorem applyWideCopyBytes_props {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {m0 : Mem 64} {cAll : List ConcCopyStream} :
    ∀ (xs : List ConcCopyStream) (mc : Mem 64),
      (∀ s ∈ xs, s ∈ cAll) → CopyStep2Ok w isTwo ivs m0 xs →
      (∀ q, (mc.get? q).isSome = (m0.get? q).isSome) →
      MemAgreesOutside (cAll.map fun s => (s.dstPtr w isTwo ivs, 2 * s.elemBytes)) m0 mc →
      (∀ q, ((applyWideCopyBytes w isTwo ivs m0 xs mc).get? q).isSome = (m0.get? q).isSome) ∧
      MemAgreesOutside (cAll.map fun s => (s.dstPtr w isTwo ivs, 2 * s.elemBytes)) m0
        (applyWideCopyBytes w isTwo ivs m0 xs mc)
  | [], mc, _, _, hd, ha => ⟨hd, ha⟩
  | s :: xs, mc, hsub, hok, hd, ha => by
    have hsIn := hsub s (List.mem_cons_self ..)
    have hsOk := hok s (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsOk.1
    have hlen := loadBytes_length hbs
    dsimp only [applyWideCopyBytes]; rw [hbs]
    refine applyWideCopyBytes_props xs _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      (fun x hx => hok x (List.mem_cons_of_mem _ hx)) ?_ ?_
    · intro q
      rw [storeBytes_preserves_dom mc _ bs (fun j hj => by
        rw [hd]; exact hsOk.2 j (hlen ▸ hj)), hd]
    · exact memAgreesOutside_storeBytes ha (by rw [hlen]; exact List.mem_map.mpr ⟨s, hsIn, rfl⟩)

/-- Execute 2 scalar loop steps under `CopyDisjInv` (`2 ≤ rem`), collapsing into one 2-elem wide
step. -/
private theorem twoScalarSteps_of_copyDisjInv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx : Nat}
    {body : TFlat rs} {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {streams : List CopyStream} {cAll : List ConcCopyStream}
    {JLoop : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hEv : evalCopyStreams vsOuter streams = some cAll)
    (hm : matchCopyBody is32 isTwo #[] body = some (mkCopyBound is32 isLt ivIdx bnd, streams, none))
    (hJLoopUnfold : ∀ ivs m, JLoop ivs m →
      wp Γ Q X (denote Val Cont body (pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m)
    {rem : Nat} {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)} {m : Mem 64}
    (hge : 2 ≤ rem)
    (hrem : (bndA.val - ivTupVal (if is32 then 32 else 64) isTwo ivs ivIdx).toNat = rem)
    (hle : ivTupVal (if is32 then 32 else 64) isTwo ivs ivIdx ≤ bndA.val)
    (hinv : CopyDisjInv (if is32 then 32 else 64) isTwo ivs rem cAll)
    (hJLoop : JLoop ivs m) :
    let w := if is32 then 32 else 64
    CopyStep2Ok w isTwo ivs m cAll ∧
    JLoop (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) (applyWideCopyBytes w isTwo ivs m cAll m) ∧
    (bndA.val - ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) ivIdx).toNat = rem - 2 ∧
    ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) ivIdx ≤ bndA.val := by
  intro w
  change (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat = rem at hrem
  change ivTupVal w isTwo ivs ivIdx ≤ bndA.val at hle
  have h1lt : 1 < 2 ^ w := by dsimp [w]; cases is32 <;> decide
  have h2lt : 2 < 2 ^ w := by dsimp [w]; cases is32 <;> decide
  have hBndLt : bndA.val.toNat < 2 ^ w := bndA.val.isLt
  have hleNat : (ivTupVal w isTwo ivs ivIdx).toNat ≤ bndA.val.toNat := BitVec.le_def.mp hle
  have hsubNat : (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat =
      bndA.val.toNat - (ivTupVal w isTwo ivs ivIdx).toNat := BitVec.toNat_sub_of_le hle
  have hlt0 : ivTupVal w isTwo ivs ivIdx < bndA.val := by rw [BitVec.lt_def]; omega
  have hCond0 : (if isLt then decide (ivTupVal w isTwo ivs ivIdx < bndA.val)
                 else decide (ivTupVal w isTwo ivs ivIdx ≤ bndA.val)) = true := by
    cases isLt <;> simp [hlt0, hle]
  have hDisj0 : ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges w isTwo ivs cAll)
      (s.srcPtr w isTwo ivs) s.elemBytes := by
    have h := stepDisj_of_copyDisjInv3 hinv (by omega : 0 < rem)
    simpa [BitVec.ofNat_eq_ofNat, ivTupAdd_zero] using h
  have hStep0 := matchCopyBody_spec (vsLocal := []) (env := #[]) hBnd hCond0 hDisj0
    symEnvMatch_empty hEv hm (hJLoopUnfold ivs m hJLoop)
  rw [applyCopyPoisonBytes_none] at hStep0
  let ivs1 := ivTupAdd w isTwo ivs (BitVec.ofNat w 1)
  let m1 := applyCopyBytes w isTwo ivs m cAll m
  have hiv1Nat : (ivTupVal w isTwo ivs1 ivIdx).toNat =
      (ivTupVal w isTwo ivs ivIdx).toNat + 1 := by
    rw [ivTupVal_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
      Nat.mod_eq_of_lt (by omega)]
  have hlt1 : ivTupVal w isTwo ivs1 ivIdx < bndA.val := by rw [BitVec.lt_def]; omega
  have hle1 : ivTupVal w isTwo ivs1 ivIdx ≤ bndA.val := BitVec.le_of_lt hlt1
  have hCond1 : (if isLt then decide (ivTupVal w isTwo ivs1 ivIdx < bndA.val)
                 else decide (ivTupVal w isTwo ivs1 ivIdx ≤ bndA.val)) = true := by
    cases isLt <;> simp [hlt1, hle1]
  have hDisj1 := stepDisj_of_copyDisjInv3 hinv (by omega : 1 < rem)
  have hStep1 := matchCopyBody_spec (vsLocal := []) (env := #[]) hBnd hCond1 hDisj1
    symEnvMatch_empty hEv hm (hJLoopUnfold ivs1 m1 hStep0.2)
  rw [applyCopyPoisonBytes_none] at hStep1
  have hm1Props : (∀ q, (m1.get? q).isSome = (m.get? q).isSome) ∧
      MemAgreesOutside (stepDstRanges w isTwo ivs cAll) m m1 := by
    have hgo : ∀ (xs : List ConcCopyStream) (mc : Mem 64),
        (∀ s ∈ xs, s ∈ cAll) → Step1Ok w isTwo ivs m xs →
        (∀ q, (mc.get? q).isSome = (m.get? q).isSome) →
        MemAgreesOutside (stepDstRanges w isTwo ivs cAll) m mc →
        (∀ q, ((applyCopyBytes w isTwo ivs m xs mc).get? q).isSome = (m.get? q).isSome) ∧
        MemAgreesOutside (stepDstRanges w isTwo ivs cAll) m
          (applyCopyBytes w isTwo ivs m xs mc) := by
      intro xs; induction xs with
      | nil => intro mc _ _ hd ha; exact ⟨hd, ha⟩
      | cons s xs ih' =>
        intro mc hsub hokX hdm hag
        have hsIn := hsub s (List.mem_cons_self ..)
        have hsOk := hokX s (List.mem_cons_self ..)
        obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsOk.1
        have hlen := loadBytes_length hbs
        dsimp only [applyCopyBytes]; rw [hbs]
        refine ih' _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          (fun x hx => hokX x (List.mem_cons_of_mem _ hx)) ?_ ?_
        · intro q; rw [storeBytes_preserves_dom mc _ bs (fun j hj => by
            rw [hdm]; exact hsOk.2 j (hlen ▸ hj)), hdm]
        · exact memAgreesOutside_storeBytes hag
            (by rw [hlen]; exact List.mem_map.mpr ⟨s, hsIn, rfl⟩)
    exact hgo cAll m (fun _ h => h) hStep0.1 (fun _ => rfl) (fun _ _ => rfl)
  have hSrc1Agr : ∀ s ∈ cAll, m1.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes =
      m.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes := by
    intro s hs
    apply loadBytes_eq_of_agreesOutside hm1Props.2
    rcases hinv with ⟨hnw, _, hst, hsd, _⟩
    intro p hp i hi j hj
    rw [stepDstRanges, List.mem_map] at hp
    rcases hp with ⟨s2, hs2, rfl⟩
    have ⟨hsi1, hdi1, hsnw1, _⟩ := hst s hs
    have ⟨_, _, _, hdnw2⟩ := hst s2 hs2
    have ⟨hps1, _⟩ := ptr_add_step hnw (by omega : 1 < rem) hsi1 hdi1
    rw [hps1]
    have hsub1 : 1 * s.elemBytes + s.elemBytes ≤ rem * s.elemBytes := by
      have := Nat.mul_le_mul_right s.elemBytes hge; omega
    have hsub2 : 0 + s2.elemBytes ≤ rem * s2.elemBytes := by
      have := Nat.mul_le_mul_right s2.elemBytes (by omega : 1 ≤ rem); omega
    simpa using interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj
  have hStep2Ok : CopyStep2Ok w isTwo ivs m cAll := by
    intro s hs
    have ⟨hsi, hdi, _, _⟩ := hinv.2.2.1 s hs
    have ⟨hps1, hpd1⟩ := ptr_add_step hinv.1 (by omega : 1 < rem) hsi hdi
    simp only [Nat.one_mul] at hps1 hpd1
    have h0 := hStep0.1 s hs
    have h1 := hStep1.1 s hs
    constructor
    · obtain ⟨bs0, hbs0⟩ := Option.isSome_iff_exists.mp h0.1
      have h1m : (m.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes).isSome = true := by
        rw [← hSrc1Agr s hs]; exact h1.1
      obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.mp h1m
      rw [hps1] at hbs1
      rw [Nat.two_mul, loadBytes_add, hbs0, Option.bind_some, hbs1]; rfl
    · intro j hj
      by_cases hj0 : j < s.elemBytes
      · exact h0.2 j hj0
      · have hj1 : j - s.elemBytes < s.elemBytes := by omega
        have hget1 := h1.2 (j - s.elemBytes) hj1
        rw [hm1Props.1, hpd1, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_sub_of_le (by omega)] at hget1
        exact hget1
  have hm2Eq : applyCopyBytes w isTwo ivs1 m1 cAll m1 =
      applyCopyBytes w isTwo ivs1 m cAll m1 := by
    have hgo : ∀ (xs : List ConcCopyStream) (mc : Mem 64), (∀ s ∈ xs, s ∈ cAll) →
        applyCopyBytes w isTwo ivs1 m1 xs mc = applyCopyBytes w isTwo ivs1 m xs mc := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons s xs ih' =>
        intro mc hsub
        dsimp only [applyCopyBytes]
        rw [hSrc1Agr s (hsub s (List.mem_cons_self ..))]
        cases m.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes <;>
          exact ih' _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    exact hgo cAll m1 (fun _ h => h)
  have hWideEq : applyWideCopyBytes w isTwo ivs m cAll m =
      applyCopyBytes w isTwo ivs1 m1 cAll m1 := by
    rw [hm2Eq]; exact wideStep_eq_two_scalarSteps hinv hge hStep2Ok
  have hJLoop2 : JLoop (ivTupAdd w isTwo ivs (BitVec.ofNat w 2))
      (applyWideCopyBytes w isTwo ivs m cAll m) := by
    rw [hWideEq]
    have hadd2 : ivTupAdd w isTwo ivs1 (BitVec.ofNat w 1) =
        ivTupAdd w isTwo ivs (BitVec.ofNat w 2) := by
      dsimp only [ivs1]; rw [ivTupAdd_add]; congr 1; simp [← BitVec.ofNat_add]
    rw [← hadd2]; exact hStep1.2
  have hiv2Nat : (ivTupVal w isTwo ivs ivIdx + BitVec.ofNat w 2).toNat =
      (ivTupVal w isTwo ivs ivIdx).toNat + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt,
      Nat.mod_eq_of_lt (by omega)]
  have hle2 : ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) ivIdx ≤ bndA.val := by
    rw [ivTupVal_add, BitVec.le_def, hiv2Nat]; omega
  have hrem2 : (bndA.val -
      ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) ivIdx).toNat = rem - 2 := by
    rw [BitVec.toNat_sub_of_le hle2, ivTupVal_add, hiv2Nat]; omega
  exact ⟨hStep2Ok, hJLoop2, hrem2, hle2⟩

private theorem loadBytes_split16 (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (h : m.loadBytes a 16 = some bs) :
    ∃ bs0 bs1, bs = bs0 ++ bs1 ∧ bs0.length = 8 ∧ bs1.length = 8 ∧
      m.loadBytes a 8 = some bs0 ∧ m.loadBytes (a + 8#64) 8 = some bs1 := by
  rw [show (16 : Nat) = 8 + 8 by rfl, loadBytes_add] at h
  cases h0 : m.loadBytes a 8 with
  | none => simp [h0] at h
  | some bs0 =>
    rw [h0, Option.bind_some] at h
    cases h1 : m.loadBytes (a + 8#64) 8 with
    | none => simp [h1] at h
    | some bs1 =>
      rw [h1, Option.map_some, Option.some.injEq] at h
      exact ⟨bs0, bs1, h.symm, loadBytes_length h0, loadBytes_length h1, rfl, rfl⟩

private theorem loadBytes_split32 (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (h : m.loadBytes a 32 = some bs) :
    ∃ bs0 bs1 bs2 bs3,
      bs = bs0 ++ bs1 ++ bs2 ++ bs3 ∧
      bs0.length = 8 ∧ bs1.length = 8 ∧ bs2.length = 8 ∧ bs3.length = 8 ∧
      m.loadBytes a 8 = some bs0 ∧
      m.loadBytes (a + 8#64) 8 = some bs1 ∧
      m.loadBytes (a + 16#64) 8 = some bs2 ∧
      m.loadBytes (a + 24#64) 8 = some bs3 := by
  rw [show (32 : Nat) = 16 + 16 by rfl, loadBytes_add] at h
  cases ha : m.loadBytes a 16 with
  | none => simp [ha] at h
  | some bsa =>
    rw [ha, Option.bind_some] at h
    cases hb : m.loadBytes (a + 16#64) 16 with
    | none => simp [hb] at h
    | some bsb =>
      rw [hb, Option.map_some, Option.some.injEq] at h
      obtain ⟨bs0, bs1, rfl, hl0, hl1, h0, h1⟩ := loadBytes_split16 m a bsa ha
      obtain ⟨bs2, bs3, rfl, hl2, hl3, h2, h3⟩ := loadBytes_split16 m (a + 16#64) bsb hb
      refine ⟨bs0, bs1, bs2, bs3, by rw [← h]; simp [List.append_assoc], hl0, hl1, hl2, hl3, h0, h1,
        h2,
        ?_⟩
      simpa [BitVec.add_assoc] using h3

private theorem storeBytes_i64_4_eq (m : Mem 64) (a : BitVec 64) (bs0 bs1 bs2 bs3 : List UInt8)
    (hl0 : bs0.length = 8) (hl1 : bs1.length = 8) (hl2 : bs2.length = 8) (hl3 : bs3.length = 8) :
    (((m.storeBytes a bs0).storeBytes (a + 8#64) bs1).storeBytes (a + 16#64) bs2).storeBytes
        (a + 24#64) bs3 =
      m.storeBytes a (bs0 ++ bs1 ++ bs2 ++ bs3) := by
  have h1 : (m.storeBytes a bs0).storeBytes (a + 8#64) bs1 = m.storeBytes a (bs0 ++ bs1) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 bs0.length by rw [hl0]]
    exact storeBytes_append m a bs0 bs1 (by omega)
  have h2 : (m.storeBytes a (bs0 ++ bs1)).storeBytes (a + 16#64) bs2 =
      m.storeBytes a (bs0 ++ bs1 ++ bs2) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (bs0 ++ bs1).length by simp [hl0, hl1]]
    exact storeBytes_append m a (bs0 ++ bs1) bs2 (by simp [hl0, hl1, hl2])
  have h3 : (m.storeBytes a (bs0 ++ bs1 ++ bs2)).storeBytes (a + 24#64) bs3 =
      m.storeBytes a (bs0 ++ bs1 ++ bs2 ++ bs3) := by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 (bs0 ++ bs1 ++ bs2).length by simp [hl0, hl1,
      hl2]]
    exact storeBytes_append m a (bs0 ++ bs1 ++ bs2) bs3 (by simp [hl0, hl1, hl2, hl3])
  rw [h1, h2, h3]

private theorem emitWideCopyStreams4_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsPre vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {outerShift : Nat} {JWide : Cont (ivSig w isTwo)}
    {ivs : Tup Val (ivSig w isTwo)} {m0 : Mem 64} {cAll : List ConcCopyStream}
    (ho : vsPre.length = outerShift)
    (hAllDisj : ∀ s ∈ cAll, RangeDisjFrom (wideDstRanges4 w isTwo ivs cAll)
      (s.srcPtr w isTwo ivs) (4 * s.elemBytes)) :
    ∀ {streams : List CopyStream} {csts : List ConcCopyStream}
      {vsLocal : List ((t : Ty) × Val t)} {d : Nat} {m : Mem 64},
      vsLocal.length = d →
      BodyVal64Ok w isTwo ivs vsLocal →
      evalCopyStreams vsOuter streams = some csts →
      (∀ s ∈ csts, s ∈ cAll) →
      CopyStep4Ok w isTwo ivs m0 csts →
      MemAgreesOutside (wideDstRanges4 w isTwo ivs cAll) m0 m →
      (∀ q, (m.get? q).isSome = (m0.get? q).isSome) →
      JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w 4)) (applyWideCopyBytes4 w isTwo ivs m0 csts m) →
      wp Γ Q X (denote Val Cont (emitWideCopyStreams4 w isTwo outerShift streams d)
        (vsLocal ++ pushTup ivs (vsPre ++ vsOuter)) (⟨ivSig w isTwo, JWide⟩ :: lsOuter)) m
  | [], csts, vsLocal, d, m, hd, _, hev, _, _, _, _, hJ => by
    cases hev; exact mkStepJump_wp hd hJ
  | st :: rest, csts, vsLocal, d, m, hd, hok, hev, hsub, hstep4, hagr, hdom, hJ => by
    dsimp only [evalCopyStreams] at hev
    cases hcs : evalCopyStream vsOuter st with
    | none => simp [hcs] at hev
    | some cs =>
      rw [hcs] at hev; simp only [Option.bind_eq_bind, Option.bind_some] at hev
      cases hcr : evalCopyStreams vsOuter rest with
      | none => simp [hcr] at hev
      | some cr =>
        rw [hcr] at hev; simp only [Option.bind_some, Option.some.injEq] at hev
        subst hev
        dsimp only [evalCopyStream] at hcs
        cases hsrcEv : evalAddrSpec vsOuter st.src with
        | none => simp [hsrcEv] at hcs
        | some sp =>
          rcases sp with ⟨sb, so⟩
          rw [hsrcEv] at hcs; simp only [Option.bind_eq_bind, Option.bind_some] at hcs
          cases hdstEv : evalAddrSpec vsOuter st.dst with
          | none => simp [hdstEv] at hcs
          | some dp =>
            rcases dp with ⟨db, doff⟩
            rw [hdstEv] at hcs; simp only [Option.bind_some, Option.some.injEq] at hcs
            subst hcs
            let cst0 : ConcCopyStream :=
              { is64 := st.is64, srcBase := sb, srcOff := so, srcIvIdx := st.src.ivIdx,
                dstBase := db, dstOff := doff, dstIvIdx := st.dst.ivIdx }
            have hcsIn : cst0 ∈ cAll := hsub _ (List.mem_cons_self ..)
            have hcrSub : ∀ s ∈ cr, s ∈ cAll := fun s hs => hsub s (List.mem_cons_of_mem _ hs)
            have hcsOk := hstep4 _ (List.mem_cons_self ..)
            have hcrOk : CopyStep4Ok w isTwo ivs m0 cr :=
              fun s hs => hstep4 s (List.mem_cons_of_mem _ hs)
            obtain ⟨bs4, hbs4⟩ := Option.isSome_iff_exists.mp hcsOk.1
            have hlen4 := loadBytes_length hbs4
            have hbs4M : m.loadBytes (cst0.srcPtr w isTwo ivs) (4 * cst0.elemBytes) = some bs4 :=
              (loadBytes_eq_of_agreesOutside hagr (hAllDisj _ hcsIn)).trans hbs4
            have hdstIn : (cst0.dstPtr w isTwo ivs, bs4.length) ∈
                wideDstRanges4 w isTwo ivs cAll := by
              rw [hlen4]; exact List.mem_map.mpr ⟨cst0, hcsIn, rfl⟩
            have hdom' : ∀ q, ((m.storeBytes (cst0.dstPtr w isTwo ivs) bs4).get? q).isSome =
                (m0.get? q).isSome := by
              intro q
              rw [storeBytes_preserves_dom m (cst0.dstPtr w isTwo ivs) bs4
                (fun j hj => by rw [hdom]; exact hcsOk.2 j (hlen4 ▸ hj)), hdom]
            have hagr' : MemAgreesOutside (wideDstRanges4 w isTwo ivs cAll) m0
                (m.storeBytes (cst0.dstPtr w isTwo ivs) bs4) :=
              memAgreesOutside_storeBytes hagr hdstIn
            dsimp only [applyWideCopyBytes4] at hJ
            rw [hbs4] at hJ
            dsimp only [emitWideCopyStreams4]
            have hshLt : st.shift < 64 := by dsimp [CopyStream.shift]; cases st.is64 <;> decide
            refine emitBodyAddr_wp hd ho hok hsrcEv hshLt
              fun vs1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
            refine emitBodyAddr_wp hd1 ho hok1 hdstEv hshLt
              fun vs2 dstLvl d2 hd2 hdst2 hext2 hok2 => ?_
            have hsrc2 := hext2 srcLvl _ hsrc1
            let sp0 := cst0.srcPtr w isTwo ivs
            let dp0 := cst0.dstPtr w isTwo ivs
            have hdstGet : ∀ j < 4 * cst0.elemBytes,
              (m.get? (dp0 + BitVec.ofNat 64 j)).isSome = true :=
              fun j hj => by rw [hdom]; exact hcsOk.2 j hj
            cases his64 : st.is64 with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              have hsp0 : sp0 = sb + ((ivTupVal64 w isTwo ivs st.src.ivIdx + so) <<< 2) := by
                dsimp [sp0, cst0, ConcCopyStream.srcPtr, ConcCopyStream.shift]; simp [his64]
              have hdp0 : dp0 = db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff) <<< 2) := by
                dsimp [dp0, cst0, ConcCopyStream.dstPtr, ConcCopyStream.shift]; simp [his64]
              have h4eb : 4 * cst0.elemBytes = 16 := by simp [cst0, ConcCopyStream.elemBytes, his64]
              rw [h4eb] at hbs4M hdstGet
              obtain ⟨bs0, bs1, rfl, hl0, hl1, hb0, hb1⟩ := loadBytes_split16 m sp0 bs4 hbs4M
              obtain ⟨v0, hlv0⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hb0
              obtain ⟨bs0', hbs0', _, hst0⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv0
              change m.loadBytes sp0 8 = some bs0' at hbs0'; rw [hb0] at hbs0'; cases hbs0'
              obtain ⟨v1, hlv1⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hb1
              obtain ⟨bs1', hbs1', _, hst1⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv1
              change m.loadBytes (sp0 + 8#64) 8 = some bs1' at hbs1'; rw [hb1] at hbs1'; cases hbs1'
              have hstOk0 : storeOk m i64 dp0 :=
                (storeOk_iff_forall_mem m i64 dp0).mpr fun j hj => hdstGet j (by omega)
              have hstOk1 : storeOk (m.storeBytes dp0 bs0) i64 (dp0 + 8#64) := by
                rw [storeOk_iff_forall_mem]; intro j hj
                rw [storeBytes_preserves_dom m dp0 bs0 (fun k hk => hdstGet k (by omega))]
                simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using hdstGet (8 + j) (by omega)
              have hsrc2' : vs2.reverse[srcLvl]? = some ⟨i64, sp0⟩ := by
                simpa [hsp0, CopyStream.shift, his64] using hsrc2
              have hdst2' : vs2.reverse[dstLvl]? = some ⟨i64, dp0⟩ := by
                simpa [hdp0, CopyStream.shift, his64] using hdst2
              rw [denote_load_eq, denoteArg_lvl hd2 hsrc2']; dsimp only [wp]
              refine ⟨v0, hlv0, ?_⟩
              rw [← List.cons_append, wp_let_op2]
              have hs1 := denoteArg_lvl (vsLocal := ⟨i64, v0⟩ :: vs2)
                (vsRest := pushTup ivs (vsPre ++ vsOuter)) (d := d2 + 1) (by simp [hd2])
                (rev_getElem?_cons hsrc2')
              rw [Nat.add_sub_cancel] at hs1; rw [hs1]
              simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
                Arg.val, pushTup]
              rw [← List.cons_append, denote_load_eq, denoteArg_var0_app]; dsimp only [wp]
              refine ⟨v1, hlv1, ?_⟩
              rw [← List.cons_append, denote_store_eq]
              have hv0A : denoteArg (⟨i64, v1⟩ :: ⟨i64, sp0 + 8#64⟩ :: ⟨i64, v0⟩ :: vs2 ++
                  pushTup ivs (vsPre ++ vsOuter)) (.var 2) = some (.var v0) := by
                simp only [List.cons_append, denoteArg, lookupV, listGet?, castTy_self]
              have hd3 := denoteArg_lvl (vsLocal := ⟨i64, v1⟩ :: ⟨i64, sp0 + 8#64⟩ :: ⟨i64,
                v0⟩ :: vs2)
                (vsRest := pushTup ivs (vsPre ++ vsOuter))
                (d := d2 +
                  3) (by simp [hd2]) (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
                  hdst2')))
              have hsub3 : d2 + 3 - 1 - dstLvl = d2 + 2 - dstLvl := by omega
              rw [hsub3] at hd3; rw [hv0A, hd3]; dsimp only [wp, arg_val_var]
              refine ⟨hstOk0, ?_⟩; rw [hst0]
              rw [wp_let_op2, hd3]
              simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
                Arg.val, pushTup]
              rw [← List.cons_append, denote_store_eq, denoteArg_var0_app]
              have hv1A : denoteArg (⟨i64, dp0 + 8#64⟩ :: ⟨i64, v1⟩ :: ⟨i64, sp0 + 8#64⟩ ::
                  ⟨i64, v0⟩ :: vs2 ++ pushTup ivs (vsPre ++ vsOuter)) (.var 1) = some (.var v1) :=
                    by
                simp only [List.cons_append, denoteArg, lookupV, listGet?, castTy_self]
              rw [hv1A]; dsimp only [wp, arg_val_var]
              refine ⟨hstOk1, ?_⟩; rw [hst1]
              have hMemEq : (m.storeBytes dp0 bs0).storeBytes (dp0 + 8#64) bs1 =
                  m.storeBytes dp0 (bs0 ++ bs1) := by
                rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 bs0.length by rw [hl0]]
                exact storeBytes_append m dp0 bs0 bs1 (by omega)
              rw [hMemEq]
              exact emitWideCopyStreams4_wp ho hAllDisj (by simp [hd2])
                (bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons hok2))))
                hcr hcrSub hcrOk hagr' hdom' hJ
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hsp0 : sp0 = sb + ((ivTupVal64 w isTwo ivs st.src.ivIdx + so) <<< 3) := by
                dsimp [sp0, cst0, ConcCopyStream.srcPtr, ConcCopyStream.shift]; simp [his64]
              have hdp0 : dp0 = db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff) <<< 3) := by
                dsimp [dp0, cst0, ConcCopyStream.dstPtr, ConcCopyStream.shift]; simp [his64]
              have h4eb : 4 * cst0.elemBytes = 32 := by simp [cst0, ConcCopyStream.elemBytes, his64]
              rw [h4eb] at hbs4M hdstGet
              obtain ⟨bs0, bs1, bs2, bs3, rfl, hl0, hl1, hl2, hl3, hb0, hb1, hb2, hb3⟩ :=
                loadBytes_split32 m sp0 bs4 hbs4M
              obtain ⟨v0, hlv0⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hb0
              obtain ⟨bs0', hbs0', _, hst0⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv0
              change m.loadBytes sp0 8 = some bs0' at hbs0'; rw [hb0] at hbs0'; cases hbs0'
              obtain ⟨v1, hlv1⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hb1
              obtain ⟨bs1', hbs1', _, hst1⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv1
              change m.loadBytes (sp0 + 8#64) 8 = some bs1' at hbs1'; rw [hb1] at hbs1'; cases hbs1'
              obtain ⟨v2, hlv2⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hb2
              obtain ⟨bs2', hbs2', _, hst2⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv2
              change m.loadBytes (sp0 + 16#64) 8 = some bs2' at hbs2'; rw [hb2] at hbs2';
                cases hbs2'
              obtain ⟨v3, hlv3⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hb3
              obtain ⟨bs3', hbs3', _, hst3⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv3
              change m.loadBytes (sp0 + 24#64) 8 = some bs3' at hbs3'; rw [hb3] at hbs3';
                cases hbs3'
              have hsrc2' : vs2.reverse[srcLvl]? = some ⟨i64, sp0⟩ := by
                simpa [hsp0, CopyStream.shift, his64] using hsrc2
              have hdst2' : vs2.reverse[dstLvl]? = some ⟨i64, dp0⟩ := by
                simpa [hdp0, CopyStream.shift, his64] using hdst2
              have hstOk0 : storeOk m i64 dp0 :=
                (storeOk_iff_forall_mem m i64 dp0).mpr fun j hj => hdstGet j (by omega)
              have hdom1 : ∀ q, ((m.storeBytes dp0 bs0).get? q).isSome = (m.get? q).isSome :=
                fun q => storeBytes_preserves_dom m dp0 bs0 (fun k hk => hdstGet k (by omega)) q
              have hstOk1 : storeOk (m.storeBytes dp0 bs0) i64 (dp0 + 8#64) :=
                (storeOk_iff_forall_mem _ i64 _).mpr fun j hj => by
                  rw [hdom1]; simpa [BitVec.add_assoc,
                    ← BitVec.ofNat_add] using hdstGet (8 + j) (by omega)
              have hdom2 : ∀ q,
                (((m.storeBytes dp0 bs0).storeBytes (dp0 + 8#64) bs1).get? q).isSome =
                  (m.get? q).isSome := fun q => by
                rw [storeBytes_preserves_dom _ _ bs1 (fun k hk => by
                  rw [hdom1]; simpa [BitVec.add_assoc,
                    ← BitVec.ofNat_add] using hdstGet (8 + k) (by omega)), hdom1]
              have hstOk2 : storeOk ((m.storeBytes dp0 bs0).storeBytes (dp0 + 8#64) bs1) i64 (dp0 +
                16#64) :=
                (storeOk_iff_forall_mem _ i64 _).mpr fun j hj => by
                  rw [hdom2]; simpa [BitVec.add_assoc,
                    ← BitVec.ofNat_add] using hdstGet (16 + j) (by omega)
              have hdom3 : ∀ q, ((((m.storeBytes dp0 bs0).storeBytes (dp0 + 8#64) bs1).storeBytes
                  (dp0 + 16#64) bs2).get? q).isSome = (m.get? q).isSome := fun q => by
                rw [storeBytes_preserves_dom _ _ bs2 (fun k hk => by
                  rw [hdom2]; simpa [BitVec.add_assoc,
                    ← BitVec.ofNat_add] using hdstGet (16 + k) (by omega)), hdom2]
              have hstOk3 : storeOk (((m.storeBytes dp0 bs0).storeBytes (dp0 + 8#64) bs1).storeBytes
                  (dp0 + 16#64) bs2) i64 (dp0 + 24#64) :=
                (storeOk_iff_forall_mem _ i64 _).mpr fun j hj => by
                  rw [hdom3]; simpa [BitVec.add_assoc,
                    ← BitVec.ofNat_add] using hdstGet (24 + j) (by omega)
              -- Push helper for repeated lvl lookups
              have hGetRep : ∀ (xs : List ((t : Ty) × Val t)) (lvl : Nat) (val : BitVec 64) (off :
                Nat),
                  vs2.reverse[lvl]? = some ⟨i64, val⟩ → d2 + xs.length - 1 - lvl = off →
                  denoteArg (xs ++ vs2 ++ pushTup ivs (vsPre ++ vsOuter)) (.var off) =
                    some (.var (t := i64) val) := by
                intro xs lvl val off hget hoff
                have hrev : (xs ++ vs2).reverse[lvl]? = some ⟨i64, val⟩ := by
                  rw [List.reverse_append]
                  have hlt : lvl < vs2.reverse.length := by
                    rcases Nat.lt_or_ge lvl vs2.reverse.length with h | h
                    · exact h
                    · rw [List.getElem?_eq_none h] at hget; cases hget
                  rw [List.getElem?_append_left hlt]; exact hget
                rw [← hoff]
                exact denoteArg_lvl (vsLocal := xs ++ vs2) (d := d2 + xs.length)
                  (by simp [hd2]; omega) hrev
              rw [denote_load_eq, denoteArg_lvl hd2 hsrc2']; dsimp only [wp]
              refine ⟨v0, hlv0, ?_⟩
              rw [← List.cons_append, wp_let_op2]
              have hs1 := hGetRep [⟨i64, v0⟩] srcLvl sp0 (d2 - srcLvl) hsrc2' (by simp)
              rw [List.cons_append, List.nil_append] at hs1; rw [hs1]
              simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
                Arg.val, pushTup]
              rw [← List.cons_append, denote_load_eq, denoteArg_var0_app]; dsimp only [wp]
              refine ⟨v1, hlv1, ?_⟩
              rw [← List.cons_append, wp_let_op2]
              have hs2 := hGetRep [⟨i64, v1⟩, ⟨i64, sp0 + 8#64⟩, ⟨i64,
                v0⟩] srcLvl sp0 (d2 + 2 - srcLvl) hsrc2' (by simp)
              change denoteArg (⟨i64, v1⟩ :: ⟨i64, sp0 + 8#64⟩ :: ⟨i64,
                v0⟩ :: vs2 ++ pushTup ivs (vsPre ++ vsOuter)) _ = _ at hs2
              rw [hs2]
              simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
                Arg.val, pushTup]
              rw [← List.cons_append, denote_load_eq, denoteArg_var0_app]; dsimp only [wp]
              refine ⟨v2, hlv2, ?_⟩
              rw [← List.cons_append, wp_let_op2]
              have hs3 := hGetRep [⟨i64, v2⟩, ⟨i64, sp0 + 16#64⟩, ⟨i64, v1⟩, ⟨i64, sp0 + 8#64⟩,
                ⟨i64, v0⟩]
                  srcLvl sp0 (d2 + 4 - srcLvl) hsrc2' (by simp)
              change denoteArg (⟨i64, v2⟩ :: ⟨i64, sp0 + 16#64⟩ :: ⟨i64, v1⟩ :: ⟨i64, sp0 + 8#64⟩ ::
                ⟨i64, v0⟩ :: vs2 ++ pushTup ivs (vsPre ++ vsOuter)) _ = _ at hs3
              rw [hs3]
              simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
                Arg.val, pushTup]
              rw [← List.cons_append, denote_load_eq, denoteArg_var0_app]; dsimp only [wp]
              refine ⟨v3, hlv3, ?_⟩
              let xs7 : List ((t : Ty) × Val t) :=
                [⟨i64, v3⟩, ⟨i64, sp0 + 24#64⟩, ⟨i64, v2⟩, ⟨i64, sp0 + 16#64⟩,
                 ⟨i64, v1⟩, ⟨i64, sp0 + 8#64⟩, ⟨i64, v0⟩]
              change wp Γ Q X (denote Val Cont _ ((xs7 ++ vs2) ++ pushTup ivs (vsPre ++
                vsOuter)) _) m
              rw [denote_store_eq]
              have hv0_7 : denoteArg ((xs7 ++ vs2) ++ pushTup ivs (vsPre ++ vsOuter)) (.var 6) =
                  some (.var v0) := by
                simp only [xs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?,
                  castTy_self]
              have hd_7 := hGetRep xs7 dstLvl dp0 (d2 + 6 - dstLvl) hdst2' (by simp [xs7])
              rw [hv0_7, hd_7]; dsimp only [wp, arg_val_var]
              refine ⟨hstOk0, ?_⟩; rw [hst0]
              rw [wp_let_op2, hd_7]
              simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
                Arg.val, pushTup]
              rw [denote_store_eq, denoteArg_var0, ← List.cons_append, ← List.cons_append]
              have hv1_8 : denoteArg (((⟨i64,
                dp0 + 8#64⟩ :: xs7) ++ vs2) ++ pushTup ivs (vsPre ++ vsOuter))
                  (.var 5) = some (.var v1) := by
                simp only [xs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?,
                  castTy_self]
              rw [hv1_8]; dsimp only [wp, arg_val_var]
              refine ⟨hstOk1, ?_⟩; rw [hst1]
              have hd_8 := hGetRep (⟨i64, dp0 + 8#64⟩ :: xs7) dstLvl dp0 (d2 + 7 - dstLvl) hdst2'
                (by simp [xs7])
              rw [wp_let_op2, hd_8]
              simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
                Arg.val, pushTup]
              rw [denote_store_eq, denoteArg_var0, ← List.cons_append, ← List.cons_append]
              have hv2_9 : denoteArg (((⟨i64, dp0 + 16#64⟩ :: ⟨i64, dp0 + 8#64⟩ :: xs7) ++ vs2) ++
                  pushTup ivs (vsPre ++ vsOuter)) (.var 4) = some (.var v2) := by
                simp only [xs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?,
                  castTy_self]
              rw [hv2_9]; dsimp only [wp, arg_val_var]
              refine ⟨hstOk2, ?_⟩; rw [hst2]
              have hd_9 := hGetRep (⟨i64, dp0 + 16#64⟩ :: ⟨i64, dp0 + 8#64⟩ :: xs7) dstLvl dp0
                (d2 + 8 - dstLvl) hdst2' (by simp [xs7])
              rw [wp_let_op2, hd_9]
              simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
                Arg.val, pushTup]
              rw [denote_store_eq, denoteArg_var0, ← List.cons_append, ← List.cons_append]
              have hv3_10 : denoteArg (((⟨i64, dp0 + 24#64⟩ :: ⟨i64, dp0 + 16#64⟩ :: ⟨i64,
                dp0 + 8#64⟩ ::
                  xs7) ++ vs2) ++ pushTup ivs (vsPre ++ vsOuter)) (.var 3) = some (.var v3) := by
                simp only [xs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?,
                  castTy_self]
              rw [hv3_10]; dsimp only [wp, arg_val_var]
              refine ⟨hstOk3, ?_⟩; rw [hst3]
              rw [storeBytes_i64_4_eq m dp0 bs0 bs1 bs2 bs3 hl0 hl1 hl2 hl3]
              have hok10 : BodyVal64Ok w isTwo ivs
                  (⟨i64, dp0 + 24#64⟩ :: ⟨i64, dp0 + 16#64⟩ :: ⟨i64,
                    dp0 + 8#64⟩ :: xs7 ++ vs2) := by
                dsimp only [xs7]
                exact bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons
                  (bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons
                    (bodyVal64Ok_cons (bodyVal64Ok_cons hok2)))))))))
              exact emitWideCopyStreams4_wp ho hAllDisj (by simp [xs7, hd2]) hok10
                hcr hcrSub hcrOk hagr' hdom' hJ

/-- Multi-stream 4-element scalar GPR wide copy loop body WP (`cfg.useVec16 = false`,
pairwise disjointness, `poison? = none`, precomputed `limit = bound - 4`). -/
public theorem mkCopyWideBody_multi4_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cfg : CopyWidenConfig} (hNoVec : cfg.useVec16 = false)
    {vsGuard vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx outerShift : Nat}
    {body : TFlat rs} {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {streams : List CopyStream} {cAll : List ConcCopyStream}
    {JLoop JWide : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    (hMulti : ∀ st, streams ≠ [st])
    (ho : (⟨.bits (if is32 then 32 else 64),
      bndA.val - BitVec.ofNat (if is32 then 32 else 64) 4⟩ :: vsGuard).length = outerShift)
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hEv : evalCopyStreams vsOuter streams = some cAll)
    (hm : matchCopyBody is32 isTwo #[] body = some (mkCopyBound is32 isLt ivIdx bnd, streams, none))
    (h4Bnd : 4 ≤ bndA.val.toNat)
    (hJLoopUnfold : ∀ ivs m, JLoop ivs m →
      wp Γ Q X (denote Val Cont body (pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m)
    (hJWideUnfold : ∀ ivs m,
      wp Γ Q X (denote Val Cont
        (mkCopyWideBody cfg (if is32 then 32 else 64) isTwo ivIdx outerShift streams none)
        (pushTup ivs (⟨.bits (if is32 then 32 else 64),
          bndA.val - BitVec.ofNat (if is32 then 32 else 64) 4⟩ :: vsGuard ++ vsOuter))
        (⟨ivSig (if is32 then 32 else 64) isTwo, JWide⟩ ::
         ⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m →
      JWide ivs m) :
    let w := if is32 then 32 else 64
    ∀ (rem : Nat) (ivs : Tup Val (ivSig w isTwo)) (m : Mem 64),
      (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat = rem →
      ivTupVal w isTwo ivs ivIdx ≤ bndA.val →
      CopyDisjInv w isTwo ivs rem cAll →
      JLoop ivs m →
      JWide ivs m := by
  intro w
  let limVal : BitVec w := bndA.val - BitVec.ofNat w 4
  let vsPre : List ((t : Ty) × Val t) := ⟨.bits w, limVal⟩ :: vsGuard
  have h4lt : 4 < 2 ^ w := by dsimp [w]; cases is32 <;> decide
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro ivs m hrem hle hinv hJLoop
    apply hJWideUnfold ivs m
    change wp Γ Q X (denote Val Cont (mkCopyWideBody cfg w isTwo ivIdx outerShift streams none)
      (pushTup ivs (vsPre ++ vsOuter))
      (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m
    dsimp only [mkCopyWideBody]
    rw [wp_let_op2]
    have hiv0 := denoteArg_ivVarIdx (vsLocal := []) (vsInner := vsPre ++ vsOuter) w isTwo ivs 0
      rfl ivIdx
    simp only [List.nil_append] at hiv0
    have hlim0 := denoteArg_limit3 (w := w) (isTwo := isTwo) (ivs := ivs) (lim := limVal)
      (vsRest := vsGuard ++ vsOuter)
    rw [hiv0, show vsPre ++ vsOuter = ⟨.bits w, limVal⟩ :: (vsGuard ++ vsOuter) from rfl, hlim0]
    simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
      CmpOp.evalBits, pushTup]
    rw [denote_jnz_eq, denoteArg_var0]
    simp only [wp, arg_val_var]
    rw [ule_limit_iff3 h4lt h4Bnd hle hrem]
    constructor
    · intro hgeB
      have hge : 4 ≤ rem := of_decide_eq_true hgeB
      obtain ⟨hStep2A, hJ2, hrem2, hle2⟩ :=
        twoScalarSteps_of_copyDisjInv hBnd hEv hm hJLoopUnfold (by omega : 2 ≤ rem) hrem hle hinv
          hJLoop
      let ivs2 := ivTupAdd w isTwo ivs (BitVec.ofNat w 2)
      let m2 := applyWideCopyBytes w isTwo ivs m cAll m
      have hinv2 := copyDisjInv_step2 hinv (by omega : 2 ≤ rem)
      obtain ⟨hStep2B, hJ4, hrem4, hle4⟩ :=
        twoScalarSteps_of_copyDisjInv hBnd hEv hm hJLoopUnfold (by omega : 2 ≤ rem - 2) hrem2 hle2
          hinv2 hJ2
      have hm2Props := applyWideCopyBytes_props cAll m (fun _ h => h) hStep2A (fun _ => rfl)
        (fun _ _ => rfl)
      have hSrc2Agr : ∀ s ∈ cAll, m2.loadBytes (s.srcPtr w isTwo ivs2) (2 * s.elemBytes) =
          m.loadBytes (s.srcPtr w isTwo ivs2) (2 * s.elemBytes) := fun s hs =>
        loadBytes_eq_of_agreesOutside hm2Props.2 (wideDst2_sub_wide4 hinv hge s hs)
      have hStep4Ok : CopyStep4Ok w isTwo ivs m cAll := by
        intro s hs
        have ⟨hsi, hdi, _, _⟩ := hinv.2.2.1 s hs
        have ⟨hps2, hpd2⟩ := ptr_add_step hinv.1 (by omega : 2 < rem) hsi hdi
        have hA := hStep2A s hs
        have hB := hStep2B s hs
        constructor
        · obtain ⟨bs0, hbs0⟩ := Option.isSome_iff_exists.mp hA.1
          have hBm : (m.loadBytes (s.srcPtr w isTwo ivs2) (2 * s.elemBytes)).isSome = true := by
            rw [← hSrc2Agr s hs]; exact hB.1
          obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.mp hBm
          rw [hps2] at hbs1
          rw [show 4 * s.elemBytes = 2 * s.elemBytes + 2 * s.elemBytes by omega,
            loadBytes_add, hbs0, Option.bind_some, hbs1]; rfl
        · intro j hj
          by_cases hj0 : j < 2 * s.elemBytes
          · exact hA.2 j hj0
          · have hj1 : j - 2 * s.elemBytes < 2 * s.elemBytes := by omega
            have hget1 := hB.2 (j - 2 * s.elemBytes) hj1
            rw [hm2Props.1, hpd2, BitVec.add_assoc, ← BitVec.ofNat_add,
              Nat.add_sub_of_le (by omega)] at hget1
            exact hget1
      have hm4Eq : applyWideCopyBytes w isTwo ivs2 m2 cAll m2 =
          applyWideCopyBytes w isTwo ivs2 m cAll m2 := by
        have hgo : ∀ (xs : List ConcCopyStream) (mc : Mem 64), (∀ s ∈ xs, s ∈ cAll) →
            applyWideCopyBytes w isTwo ivs2 m2 xs mc = applyWideCopyBytes w isTwo ivs2 m xs mc := by
          intro xs; induction xs with
          | nil => intro _ _; rfl
          | cons s xs ih' =>
            intro mc hsub
            dsimp only [applyWideCopyBytes]
            rw [hSrc2Agr s (hsub s (List.mem_cons_self ..))]
            cases m.loadBytes (s.srcPtr w isTwo ivs2) (2 * s.elemBytes) <;>
              exact ih' _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        exact hgo cAll m2 (fun _ h => h)
      have hWide4Eq : applyWideCopyBytes4 w isTwo ivs m cAll m =
          applyWideCopyBytes w isTwo ivs2 m2 cAll m2 := by
        rw [hm4Eq]; exact wideStep4_eq_two_wideSteps hinv hge hStep4Ok
      have hadd4 : ivTupAdd w isTwo ivs2 (BitVec.ofNat w 2) =
          ivTupAdd w isTwo ivs (BitVec.ofNat w 4) := by
        dsimp only [ivs2]; rw [ivTupAdd_add]; congr 1; simp [← BitVec.ofNat_add]
      have hJLoop4 : JLoop (ivTupAdd w isTwo ivs (BitVec.ofNat w 4))
          (applyWideCopyBytes4 w isTwo ivs m cAll m) := by
        rw [hWide4Eq, ← hadd4]; exact hJ4
      have hinv4 : CopyDisjInv w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 4)) (rem - 4) cAll :=
        by
        rw [← hadd4, show rem - 4 = rem - 2 - 2 by omega]
        exact copyDisjInv_step2 hinv2 (by omega)
      have hJWide4 : JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w 4))
          (applyWideCopyBytes4 w isTwo ivs m cAll m) :=
        ih (rem - 4) (by omega) _ _ (by rw [← hadd4]; omega) (by rw [← hadd4]; exact hle4)
          hinv4 hJLoop4
      have hWideDisj := wideDisj4_of_copyDisjInv hinv hge
      cases is32 with
      | true =>
        simp only [w, ↓reduceIte, beq_self_eq_true]
        let vs1 : List ((t : Ty) × Val t) := [⟨.bool, decide (4 ≤ rem)⟩]
        cases isTwo with
        | true =>
          simp only [↓reduceIte]
          change wp Γ Q X (denote Val Cont _ (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) _) m
          rw [wp_let_op1, denoteArg_ivVarIdx (vsLocal := vs1) 32 true ivs 1 rfl 0]
          simp only [OpCode.wp, arg_val_var, pushTup]
          refine ⟨by decide, ?_⟩
          rw [← List.cons_append, wp_let_op1,
            denoteArg_ivVarIdx (vsLocal := ⟨i64, _⟩ :: vs1) 32 true ivs 2 rfl 1]
          simp only [OpCode.wp, arg_val_var, pushTup]
          refine ⟨by decide, ?_⟩
          rw [← List.cons_append, hNoVec]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact emitWideCopyStreams4_wp (w := 32) ho hWideDisj rfl
            ⟨Or.inl rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩ hEv (fun _ h => h) hStep4Ok
            (fun _ _ => rfl) (fun _ => rfl) hJWide4
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          change wp Γ Q X (denote Val Cont _ (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) _) m
          rw [wp_let_op1, denoteArg_ivVarIdx (vsLocal := vs1) 32 false ivs 1 rfl 0]
          simp only [OpCode.wp, arg_val_var, pushTup]
          refine ⟨by decide, ?_⟩
          rw [← List.cons_append, hNoVec]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact emitWideCopyStreams4_wp (w := 32) ho hWideDisj rfl
            ⟨Or.inl rfl, fun _ => ⟨rfl, fun h => by cases h⟩⟩ hEv (fun _ h => h) hStep4Ok
            (fun _ _ => rfl) (fun _ => rfl) hJWide4
      | false =>
        simp only [w, Bool.false_eq_true, ↓reduceIte, show (64 == 32) = false from rfl]
        let vs1 : List ((t : Ty) × Val t) := [⟨.bool, decide (4 ≤ rem)⟩]
        change wp Γ Q X (denote Val Cont _ (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) _) m
        rw [hNoVec]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact emitWideCopyStreams4_wp (w := 64) ho hWideDisj rfl
          ⟨Or.inr rfl, fun h => by cases h⟩ hEv (fun _ h => h) hStep4Ok
          (fun _ _ => rfl) (fun _ => rfl) hJWide4
    · intro _
      exact mkTailJump_wp (vsLocal := [⟨.bool, decide (4 ≤ rem)⟩])
        (vsInner := vsPre ++ vsOuter) rfl hJLoop

/-! ## Section 2: `BaseOffEnvMatch` & `evalBaseOffOp_wp` -/

/-- Local-index validity for `BaseKey` at depth `d`. -/
@[expose] public def BaseKeyLt (d : Nat) : BaseKey → Prop
  | .local lvl => lvl < d
  | .param _ => True

/-- Semantic invariant for `BaseOffEnv`: every recorded `some (key, off)` at local level `lvl`
equals `base(key) + off` in the runtime value environment `vs`. -/
@[expose] public def BaseOffEnvMatch (vs : List ((t : Ty) × Val t)) (benv : BaseOffEnv) : Prop :=
  benv.size ≤ vs.length ∧
    ∀ (lvl : Nat) (hl : lvl < benv.size) (key : BaseKey) (off : BitVec 64),
      benv[lvl] = some (key, off) →
      BaseKeyLt benv.size key ∧
      ∃ (bA : Arg Val i64),
        denoteArg vs (baseKeyToArg benv.size key) = some bA ∧
        vs[benv.size - 1 - lvl]? = some ⟨i64, bA.val + off⟩

public theorem baseOffEnvMatch_empty {vs : List ((t : Ty) × Val t)} :
    BaseOffEnvMatch vs #[] :=
  ⟨Nat.zero_le _, fun _ hl _ _ _ => by simp at hl⟩

private theorem baseKeyLt_succ {d : Nat} {key : BaseKey} (h : BaseKeyLt d key) :
    BaseKeyLt (d + 1) key := by
  cases key with
  | «local» lvl => dsimp only [BaseKeyLt] at h ⊢; omega
  | param _ => trivial

private theorem denoteArg_baseKeyToArg_cons {vs : List ((t : Ty) × Val t)} {t : Ty} (v : Val t)
    {d : Nat} {key : BaseKey} {bA : Arg Val i64} (hLt : BaseKeyLt d key)
    (h : denoteArg vs (baseKeyToArg d key) = some bA) :
    denoteArg (⟨t, v⟩ :: vs) (baseKeyToArg (d + 1) key) = some bA := by
  cases key with
  | «local» lvl =>
    dsimp only [BaseKeyLt] at hLt
    dsimp only [baseKeyToArg, denoteArg, lookupV] at h ⊢
    rw [show d + 1 - 1 - lvl = (d - 1 - lvl) + 1 by omega, listGet?_cons_succ_eq]; exact h
  | param idx =>
    dsimp only [baseKeyToArg, denoteArg, lookupV] at h ⊢
    rw [show d + 1 + idx = (d + idx) + 1 by omega, listGet?_cons_succ_eq]; exact h

public theorem baseOffEnvMatch_push {vs : List ((t : Ty) × Val t)} {benv : BaseOffEnv}
    (hm : BaseOffEnvMatch vs benv) {t : Ty} (v : Val t)
    (entry : Option (BaseKey × BitVec 64))
    (hEntry : ∀ key off, entry = some (key, off) →
      BaseKeyLt benv.size key ∧
      ∃ (bA : Arg Val i64),
        denoteArg vs (baseKeyToArg benv.size key) = some bA ∧
        (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i64, bA.val + off⟩) :
    BaseOffEnvMatch (⟨t, v⟩ :: vs) (benv.push entry) := by
  refine ⟨by simp; have := hm.1; omega, fun lvl hl key off he => ?_⟩
  simp only [Array.size_push] at hl ⊢
  by_cases hlt : lvl < benv.size
  · rw [Array.getElem_push_lt hlt] at he
    obtain ⟨hKLt, bA, hBA, hVs⟩ := hm.2 lvl hlt key off he
    refine ⟨baseKeyLt_succ hKLt, bA, denoteArg_baseKeyToArg_cons v hKLt hBA, ?_⟩
    rw [show benv.size + 1 - 1 - lvl = (benv.size - 1 - lvl) + 1 by omega]
    exact hVs
  · have hEq : lvl = benv.size := by omega
    subst hEq
    rw [Array.getElem_push_eq] at he
    obtain ⟨hKLt, bA, hBA, hV⟩ := hEntry key off he
    refine ⟨baseKeyLt_succ hKLt, bA, denoteArg_baseKeyToArg_cons v hKLt hBA, ?_⟩
    rw [show benv.size + 1 - 1 - benv.size = 0 by omega]
    simp [hV]

public theorem baseOffEnvMatch_push_nones {vs : List ((t : Ty) × Val t)} {benv : BaseOffEnv}
    (hm : BaseOffEnvMatch vs benv) : {ts : List Ty} → (xs : Tup Val ts) →
    BaseOffEnvMatch (pushTup xs vs) (benv ++ (ts.map fun _ => none).toArray)
  | [], () => by simp [pushTup]; exact hm
  | _ :: _, (x, xs) => by
    dsimp only [pushTup, List.map]
    rw [List.toArray_cons, ← Array.append_assoc, ← Array.push_eq_append]
    exact baseOffEnvMatch_push_nones (baseOffEnvMatch_push hm x none fun _ _ h => by cases h) xs

public theorem resolveBaseOff_correct {vs : List ((t : Ty) × Val t)} {benv : BaseOffEnv}
    (hm : BaseOffEnvMatch vs benv) {a : Arg K i64} {aVal : Arg Val i64}
    (hda : denoteArg vs a = some aVal) {key : BaseKey} {off : BitVec 64}
    (hr : resolveBaseOff benv a = some (key, off)) :
    BaseKeyLt benv.size key ∧
    ∃ (bA : Arg Val i64),
      denoteArg vs (baseKeyToArg benv.size key) = some bA ∧ aVal.val = bA.val + off := by
  cases a with
  | imm _ => simp [resolveBaseOff] at hr
  | var idx =>
    dsimp only [K] at idx
    dsimp only [resolveBaseOff] at hr
    split at hr
    · next hlt =>
      have hlt' : idx < benv.size := hlt
      have hlvl : benv.size - 1 - idx < benv.size := by omega
      rw [getElem!_pos benv (benv.size - 1 - idx) hlvl] at hr
      cases he : benv[benv.size - 1 - idx] with
      | some p =>
        rw [he] at hr; cases hr
        obtain ⟨hKLt, bA, hBA, hVs⟩ := hm.2 (benv.size - 1 - idx) hlvl key off he
        rw [show benv.size - 1 - (benv.size - 1 - idx) = idx by omega] at hVs
        dsimp only [denoteArg, lookupV] at hda
        rw [listGet?_eq_getElem?, hVs] at hda
        simp only [castTy_self, Option.some.injEq] at hda
        subst hda
        exact ⟨hKLt, bA, hBA, rfl⟩
      | none =>
        rw [he] at hr; cases hr
        refine ⟨hlvl, aVal, ?_, by simp⟩
        dsimp only [baseKeyToArg]
        rw [show benv.size - 1 - (benv.size - 1 - idx) = idx by omega]
        exact hda
    · next hge =>
      have hge' : ¬ idx < benv.size := hge
      cases hr
      refine ⟨trivial, aVal, ?_, by simp⟩
      dsimp only [baseKeyToArg]
      rw [show benv.size + (idx - benv.size) = idx by omega]
      exact hda

public theorem evalBaseOffOp_wp {vs : List ((t : Ty) × Val t)} {benv : BaseOffEnv}
    (hm : BaseOffEnvMatch vs benv) {ts : List Ty} (op : Op K ts)
    {valArgs : Tup (Arg Val) op.sig} (hda : denoteArgs vs op.args = some valArgs)
    {P Q : Tup Val ts → Prop}
    (hStep : ∀ r,
      BaseOffEnvMatch (pushTup r vs) (benv ++ (evalBaseOffOp benv op).toArray) → P r → Q r)
    (hwp : Op.wp ⟨op.code, valArgs⟩ P) : Op.wp ⟨op.code, valArgs⟩ Q := by
  have hNones : evalBaseOffOp benv op = ts.map (fun _ => none) → Op.wp ⟨op.code, valArgs⟩ Q := by
    intro hEq
    refine Op.wp_mono (fun r hr => hStep r ?_ hr) hwp
    rw [hEq]; exact baseOffEnvMatch_push_nones hm r
  cases ts with
  | nil => exact hNones rfl
  | cons t ts' =>
    cases ts' with
    | cons t2 ts'' =>
      exact hNones (by
        dsimp only [evalBaseOffOp]
        split
        · next _ _ _ h _ => cases h
        · rfl)
    | nil =>
      cases t with
      | float _ | bool | pair _ _ => exact hNones rfl
      | bits w =>
        by_cases hw : w = 64
        · subst hw
          have hArr : (evalBaseOffOp benv op).toArray = #[evalBaseOffOp1 benv op] := rfl
          cases he : evalBaseOffOp1 benv op with
          | none =>
            refine Op.wp_mono (fun r hr => hStep r ?_ hr) hwp
            rw [hArr, he, ← Array.push_eq_append]
            rcases r with ⟨v, ⟨⟩⟩
            exact baseOffEnvMatch_push hm v none fun _ _ h => by cases h
          | some p =>
            rcases p with ⟨key, off⟩
            rcases op with ⟨code, args⟩
            dsimp only at hda hwp hStep
            cases code with
            | copy t' =>
              dsimp only [evalBaseOffOp1] at he
              split at he
              · next _ =>
                rcases args with ⟨a, ⟨⟩⟩
                rw [denoteArgs_singleton_eq] at hda
                cases ha : denoteArg vs a with
                | none => simp [ha] at hda
                | some aVal =>
                  rw [ha] at hda; cases hda
                  obtain ⟨hKLt, bA, hBA, hvEq⟩ := resolveBaseOff_correct hm ha he
                  dsimp only [Op.wp, OpCode.wp, vals] at hwp ⊢
                  refine hStep (aVal.val, ()) ?_ hwp
                  rw [hArr]; dsimp only [evalBaseOffOp1, ↓reduceDIte]
                  rw [he, ← Array.push_eq_append]
                  exact baseOffEnvMatch_push hm aVal.val (some (key, off)) fun k' o' h => by
                    cases h; exact ⟨hKLt, bA, hBA, by rw [hvEq]⟩
              · cases he
            | add t' =>
              dsimp only [evalBaseOffOp1] at he
              split at he
              · next _ =>
                rcases args with ⟨a, b, ⟨⟩⟩
                rw [denoteArgs_pair_eq] at hda
                cases ha : denoteArg vs a with
                | none => simp [ha] at hda
                | some aVal =>
                  cases hb : denoteArg vs b with
                  | none => simp [ha, hb] at hda
                  | some bVal =>
                    rw [ha, hb] at hda; cases hda
                    dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte,
                      lift2, vals] at hwp ⊢
                    cases a <;> cases b <;> dsimp only at he
                    · cases he
                    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
                      obtain ⟨⟨k', o'⟩, hr', rfl, rfl⟩ := he
                      obtain ⟨hKLt, bA, hBA, hvEq⟩ := resolveBaseOff_correct hm ha hr'
                      cases hb
                      refine hStep (aVal.val + _, ()) ?_ hwp
                      rw [hArr]; dsimp only [evalBaseOffOp1, ↓reduceDIte]
                      rw [hr', Option.map_some, ← Array.push_eq_append]
                      exact baseOffEnvMatch_push hm _ _ fun k'' o'' h => by
                        cases h; exact ⟨hKLt, bA, hBA, by simp [hvEq, BitVec.add_assoc]⟩
                    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
                      obtain ⟨⟨k', o'⟩, hr', rfl, rfl⟩ := he
                      obtain ⟨hKLt, bA, hBA, hvEq⟩ := resolveBaseOff_correct hm hb hr'
                      cases ha
                      refine hStep (_ + bVal.val, ()) ?_ hwp
                      rw [hArr]; dsimp only [evalBaseOffOp1, ↓reduceDIte]
                      rw [hr', Option.map_some, ← Array.push_eq_append]
                      exact baseOffEnvMatch_push hm _ _ fun k'' o'' h => by
                        cases h; refine ⟨hKLt, bA, hBA, ?_⟩
                        change (⟨i64, (Arg.imm _).val + bVal.val⟩ : (u : Ty) × Val u) = ⟨i64,
                          bA.val + (o' + _)⟩
                        rw [hvEq]; dsimp only [Arg.val]; congr 1; bv_omega
                    · cases he
              · cases he
            | sub t' =>
              dsimp only [evalBaseOffOp1] at he
              split at he
              · next _ =>
                rcases args with ⟨a, b, ⟨⟩⟩
                rw [denoteArgs_pair_eq] at hda
                cases ha : denoteArg vs a with
                | none => simp [ha] at hda
                | some aVal =>
                  cases hb : denoteArg vs b with
                  | none => simp [ha, hb] at hda
                  | some bVal =>
                    rw [ha, hb] at hda; cases hda
                    cases b with
                    | var _ => dsimp only at he; cases he
                    | imm c =>
                      dsimp only at he
                      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
                      obtain ⟨⟨k', o'⟩, hr', rfl, rfl⟩ := he
                      obtain ⟨hKLt, bA, hBA, hvEq⟩ := resolveBaseOff_correct hm ha hr'
                      cases hb
                      dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte,
                        lift2, vals] at hwp ⊢
                      refine hStep (aVal.val - c, ()) ?_ hwp
                      rw [hArr]; dsimp only [evalBaseOffOp1, ↓reduceDIte]
                      rw [hr', Option.map_some, ← Array.push_eq_append]
                      exact baseOffEnvMatch_push hm _ _ fun k'' o'' h => by
                        cases h; refine ⟨hKLt, bA, hBA, ?_⟩
                        change (⟨i64, aVal.val - c⟩ : (u : Ty) × Val u) = ⟨i64, bA.val + (o' - c)⟩
                        rw [hvEq]; congr 1; bv_omega
              · cases he
            | _ => dsimp only [evalBaseOffOp1] at he; cases he
        · exact hNones (by
            dsimp only [evalBaseOffOp]
            split
            · next _ _ _ h _ => injection h with h1 _; injection h1 with h2; exact (hw h2).elim
            · rfl)

end CopyWiden
end LeanQbe.T
