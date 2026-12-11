/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.Shard
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Signature-Append, `UTblOkAt` Lifting & `WSlab` Helpers (`NvKit.SigsCommon`)

Arch-free (`0` ISA/Kraken imports, `0` `Kissat.Proof.*` imports, `<= std3`) helpers shared across
linked `NvKit` signature tables and NV inputs (`Cec.NvTier2`, `Bitblast.NvCdcl`, `Kissat.NvCdcl`):
- `sub_l`, `sub_r`, `mem_take_append_left`: list-subset helpers for module slice membership.
- `findSigIdx_append_left`, `compileU_sigs_append`, `compileUBlocks_sigs_append`: prefix
  monotonicity of `compileU` when appending extra module signatures on the right.
- `utblOkAt_lift_left`, `utbl_leaf_of_sub`, `fn_names_disj_of_all`: O(1) Kissat leaf lifting,
  sub-list leaf certification, and boolean name-disjointness bridges.
- `wslab_split_bytes_region`, `bytes_append`, `array_i8_map_toBitVec_eq_bytes`: shared `WSlab`
  → separation-logic `(bytes ⋆ region ⋆ emp)` footprint bridges.
-/

set_option autoImplicit false

namespace LeanQbe.T.NvKit

open Std.ExtHashMap
open LeanQbe.T

public section

/-- Subset projection onto the left operand of `a ++ b`. -/
theorem sub_l {α : Type _} {a b c : List α} (h : ∀ x ∈ a ++ b, x ∈ c) :
    ∀ x ∈ a, x ∈ c := fun x hx => h x (List.mem_append_left b hx)

/-- Subset projection onto the right operand of `a ++ b`. -/
theorem sub_r {α : Type _} {a b c : List α} (h : ∀ x ∈ a ++ b, x ∈ c) :
    ∀ x ∈ b, x ∈ c := fun x hx => h x (List.mem_append_right a hx)

/-- Membership in a prefix `a` is preserved by `(a ++ b).take n` when `a.length ≤ n`. -/
theorem mem_take_append_left {α : Type _} {a b : List α} {n : Nat}
    (hlen : a.length ≤ n) {x : α} (hx : x ∈ a) : x ∈ (a ++ b).take n := by
  rw [List.take_append, List.take_of_length_le hlen]
  exact List.mem_append_left _ hx

/-- `findSigIdx` is preserved when appending additional signatures on the right. -/
theorem findSigIdx_append_left {target : SigEntry} {sigs2 : List SigEntry} :
    ∀ {sigs1 : List SigEntry} {idx res : Nat},
      findSigIdx target sigs1 idx = some res →
      findSigIdx target (sigs1 ++ sigs2) idx = some res
  | [], _, _, h => by cases h
  | s :: ss, idx, res, h => by
    dsimp only [List.cons_append, findSigIdx] at h ⊢
    cases hb : SigEntry.beq s target
    · rw [hb] at h; exact findSigIdx_append_left h
    · rw [hb] at h; exact h

mutual
/-- `compileU` is preserved when appending additional signatures on the right. -/
theorem compileU_sigs_append {sigs1 sigs2 : List SigEntry} :
    ∀ {Δ : List (List Ty)} {Γ : List Ty} {rs : List Ty} {tf : TFlat rs} {uf : UFlat},
      compileU sigs1 Δ Γ tf = some uf →
      compileU (sigs1 ++ sigs2) Δ Γ tf = some uf
  | _, _, _, .let_ op k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hop : compileOp _ op with
    | none => rw [hop] at h; cases h
    | some mk =>
      rw [hop] at h; dsimp only at h ⊢
      cases hk : compileU sigs1 _ _ k with
      | none => rw [hk] at h; cases h
      | some uk =>
        rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .load t a k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hsc : scalarMemCode t with
    | none => rw [hsc] at h; cases h
    | some nb =>
      cases ha : compileUArg _ i64 a with
      | none => rw [hsc, ha] at h; cases h
      | some ua =>
        rw [hsc, ha] at h; dsimp only at h ⊢
        cases hk : compileU sigs1 _ _ k with
        | none => rw [hk] at h; cases h
        | some uk =>
          rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .store v a k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hsc : scalarMemCode _ with
    | none => rw [hsc] at h; cases h
    | some nb =>
      cases hv : compileUArg _ _ v with
      | none => rw [hsc, hv] at h; cases h
      | some uv =>
        cases ha : compileUArg _ i64 a with
        | none => rw [hsc, hv, ha] at h; cases h
        | some ua =>
          rw [hsc, hv, ha] at h; dsimp only at h ⊢
          cases hk : compileU sigs1 _ _ k with
          | none => rw [hk] at h; cases h
          | some uk =>
            rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .call f bs args k _, _, h => by
    dsimp only [compileU] at h ⊢
    cases hidx : findSigIdx (f, _, bs) sigs1 0 with
    | none => rw [hidx] at h; cases h
    | some fnId =>
      cases ha : compileUArgs _ args with
      | none => rw [hidx, ha] at h; cases h
      | some uargs =>
        rw [hidx, ha] at h; rw [findSigIdx_append_left hidx]; dsimp only at h ⊢
        cases hk : compileU sigs1 _ _ k with
        | none => rw [hk] at h; cases h
        | some uk =>
          rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .jnz c t e, _, h => by
    dsimp only [compileU] at h ⊢
    cases hc : compileUArg _ .bool c with
    | none => rw [hc] at h; cases h
    | some uc =>
      cases ht : compileU sigs1 _ _ t with
      | none => rw [hc, ht] at h; cases h
      | some ut =>
        cases he : compileU sigs1 _ _ e with
        | none => rw [hc, ht, he] at h; cases h
        | some ue =>
          rw [hc, ht, he] at h
          rw [compileU_sigs_append ht, compileU_sigs_append he]
          exact h
  | _, _, _, .jump j args, _, h => h
  | _, _, _, .ret vs, _, h => h
  | _, _, _, .exit _ _, _, h => by cases h
  | _, _, _, .hlt, _, h => h
  | _, _, _, .group bodies k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hb : compileUBlocks sigs1 _ _ bodies [] with
    | none => rw [hb] at h; cases h
    | some ubs =>
      cases hk : compileU sigs1 _ _ k with
      | none => rw [hb, hk] at h; cases h
      | some uk =>
        rw [hb, hk] at h
        rw [compileUBlocks_sigs_append hb, compileU_sigs_append hk]
        exact h

/-- `compileUBlocks` is preserved when appending additional signatures on the right. -/
theorem compileUBlocks_sigs_append {sigs1 sigs2 : List SigEntry} :
    ∀ {Δ : List (List Ty)} {Γ : List Ty} {rs : List Ty} {sig : List (List Ty)}
      {bodies : TBlocks rs sig} {acc ubs : List UFlat},
      compileUBlocks sigs1 Δ Γ bodies acc = some ubs →
      compileUBlocks (sigs1 ++ sigs2) Δ Γ bodies acc = some ubs
  | _, _, _, [], .nil, _, _, h => h
  | _, _, _, _ :: _, .cons b bs, acc, _, h => by
    change (match compileU sigs1 _ _ b with
      | some ub => compileUBlocks sigs1 _ _ bs (ub :: acc)
      | none => none) = some _ at h
    change (match compileU (sigs1 ++ sigs2) _ _ b with
      | some ub => compileUBlocks (sigs1 ++ sigs2) _ _ bs (ub :: acc)
      | none => none) = some _
    cases hb : compileU sigs1 _ _ b with
    | none => rw [hb] at h; cases h
    | some ub =>
      rw [hb] at h; rw [compileU_sigs_append hb]
      exact compileUBlocks_sigs_append h
end

/-- Lift any certified `UTblOkAt` leaf from `(M, sigs1)` into `(M', sigs1 ++ sigs2)` in O(1)
without re-running `compileU`. -/
theorem utblOkAt_lift_left {M M' : Module} {sigs1 sigs2 : List SigEntry}
    {fnId : Nat} {uf : UFlat}
    (hsub : ∀ fn ∈ M.fns, fn ∈ M'.fns)
    (hok : UTblOkAt M sigs1 0 fnId (.leaf uf)) :
    UTblOkAt M' (sigs1 ++ sigs2) 0 fnId (.leaf uf) := by
  cases hok with
  | @leaf _ _ fn hmem hsig hwf hcomp =>
    have hlt : fnId < sigs1.length := by
      cases Nat.lt_or_ge fnId sigs1.length with
      | inl h => exact h
      | inr hge => rw [List.getElem?_eq_none hge] at hsig; cases hsig
    have hsig' : (sigs1 ++ sigs2)[fnId]? = some fn.sig := by
      rw [List.getElem?_append_left hlt]
      exact hsig
    exact .leaf (hsub fn hmem) hsig' hwf (compileU_sigs_append hcomp)

/-- Certify one `UTblOkAt` leaf for `M` from `xs[localIdx]? = some fn` inside `tgtFns ⊆ M.fns`. -/
theorem utbl_leaf_of_sub {M : Module} {sigs : List SigEntry} {tgtFns xs : List Fn}
    {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}
    (hin : ∀ f ∈ tgtFns, f ∈ M.fns) (hwf : ∀ f ∈ tgtFns, f.Wf)
    (hsub : ∀ f ∈ xs, f ∈ tgtFns) (hget : xs[localIdx]? = some fn)
    (hsig : sigs[fnId]? = some fn.sig)
    (hcomp : compileU sigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
    UTblOkAt M sigs 0 fnId (.leaf uf) :=
  have hmem : fn ∈ tgtFns := hsub fn (List.mem_of_getElem? hget)
  .leaf (hin fn hmem) hsig (hwf fn hmem) hcomp

/-- Convert a boolean `List.all` name-disjointness witness into universal non-membership. -/
theorem fn_names_disj_of_all {fs1 fs2 : List Fn}
    (hall : (fs1.map Fn.name).all (fun s => !(fs2.map Fn.name).contains s) = true) :
    ∀ s ∈ fs1.map Fn.name, s ∉ fs2.map Fn.name := by
  intro s hs hmem
  have h1 := List.all_eq_true.mp hall s hs
  rw [List.contains_iff_mem.mpr hmem] at h1
  cases h1

private theorem toBytes_i8_eq (b : UInt8) :
    Int.toBytes i8.bytes ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt = [b] := by
  cases b with | ofBitVec b => revert b; decide

private theorem bytesOf_map_toBitVec (bs : List UInt8) :
    bytesOf (t := i8) (bs.map UInt8.toBitVec) = bs := by
  induction bs with
  | nil => simp [bytesOf]
  | cons b rest ih =>
    rw [List.map_cons]
    change Int.toBytes i8.bytes ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt ++
        bytesOf (t := i8) (rest.map UInt8.toBitVec) = b :: rest
    rw [toBytes_i8_eq, ih, List.cons_append, List.nil_append]

/-- Equivalence between `array (t := i8)` of `UInt8.toBitVec` and `bytes`. -/
theorem array_i8_map_toBitVec_eq_bytes (a : BitVec 64) (bs : List UInt8)
    (hfit : bs.length ≤ 2 ^ 64) :
    array (t := i8) a (bs.map UInt8.toBitVec) = bytes a bs := by
  funext m; apply propext; constructor
  · intro hm
    have hlen : i8.bytes * (bs.map UInt8.toBitVec).length ≤ 2 ^ 64 := by
      simp [show i8.bytes = 1 from rfl, hfit]
    have h := array_eq_bytesOf (t := i8) a (bs.map UInt8.toBitVec) hlen hm
    rw [bytesOf_map_toBitVec] at h
    exact h.symm
  · intro hm
    have hm' : m = bs.At a := hm.symm
    subst hm'
    have hlen : i8.bytes * (bs.map UInt8.toBitVec).length ≤ 2 ^ 64 := by
      simp [show i8.bytes = 1 from rfl, hfit]
    have h := array_bytes (t := i8) a (bs.map UInt8.toBitVec) hlen
    rw [bytesOf_map_toBitVec] at h
    exact h

/-- Split `bytes a (b1 ++ b2)` into `(bytes a b1 ⋆ bytes (a + BitVec.ofNat 64 b1.length) b2)`. -/
theorem bytes_append (a : BitVec 64) (b1 b2 : List UInt8)
    (h : b1.length + b2.length ≤ 2 ^ 64) :
    bytes a (b1 ++ b2) = (bytes a b1 ⋆ bytes (a + BitVec.ofNat 64 b1.length) b2) :=
  eq_append_At a b1 b2 h

/-- Split a `WSlab.Rel` memory `m'` into its verified prefix `bytes base prefBs` and trailing
mutable scratch `region (base + BitVec.ofNat 64 prefBs.length) workLen`. -/
theorem wslab_split_bytes_region {s' : WSlab} {m' : Mem 64} {base : BitVec 64}
    {prefBs : List UInt8} {workLen : Nat}
    (hrel : s'.Rel m') (hbase : s'.base = base.toNat)
    (hlen : s'.len = prefBs.length + workLen)
    (hfit : prefBs.length + workLen ≤ 2 ^ 64)
    (hpref : s'.loadBytes base prefBs.length = some prefBs) :
    (bytes base prefBs ⋆ region (base + BitVec.ofNat 64 prefBs.length) workLen ⋆ emp) m' := by
  have hm'_eq : m' = (WTree.getBytesAux s'.depth s'.tree 0 (prefBs.length + workLen)).At base := by
    have h := WSlab.mem_eq_of_rel hrel
    rw [hbase, hlen, BitVec.ofNat_toNat] at h
    exact h
  have hpref_bs : WTree.getBytesAux s'.depth s'.tree 0 prefBs.length = prefBs := by
    dsimp only [WSlab.loadBytes] at hpref
    rw [hbase, hlen] at hpref
    have hsub : sub64 base.toNat base.toNat = 0 := by
      rw [sub64_eq_bv, BitVec.sub_self, BitVec.toNat_zero]
    have hble : (Nat.add 0 prefBs.length).ble (prefBs.length + workLen) = true :=
      Nat.ble_eq.mpr (by simp)
    rw [hsub, hble] at hpref
    exact Option.some.inj hpref
  let workBs := WTree.getBytesAux s'.depth s'.tree prefBs.length workLen
  have hall_split : WTree.getBytesAux s'.depth s'.tree 0 (prefBs.length + workLen) =
      prefBs ++ workBs := by
    dsimp only [workBs]
    rw [WTree.getBytesAux_add, Nat.zero_add, hpref_bs]
  have hwork_len : workBs.length = workLen :=
    WTree.getBytesAux_length s'.depth s'.tree workLen prefBs.length
  have hsep : (bytes base prefBs ⋆ region (base + BitVec.ofNat 64 prefBs.length) workLen) m' := by
    rw [hm'_eq, hall_split]
    have hEq := eq_append_At base prefBs workBs (by rw [hwork_len]; exact hfit)
    have hsplit : (Eq (prefBs.At base) ⋆
        Eq (workBs.At (base + BitVec.ofNat 64 prefBs.length)))
        ((prefBs ++ workBs).At base) := hEq ▸ rfl
    rw [sep_comm] at hsplit ⊢
    exact sep_mono (fun _ h => ⟨workBs, hwork_len, h.symm⟩) hsplit
  rwa [Std.ExtHashMap.sep_emp]

end

end LeanQbe.T.NvKit
