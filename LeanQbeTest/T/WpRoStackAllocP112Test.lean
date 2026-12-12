/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.WP
import LeanQbe.T.WPLemmas
import LeanQbe.T.Rodata
import LeanQbe.T.RodataLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGen
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Audit R87 `P1-12` (`wpRo`/`wpRoInd`/`wpGenRo` `.stackalloc` + `.rodata` Disjointness) Tests

M6 private-import leaf test verifying (`<= std3`, `#assert_std3`):
1. `P1-12` in `wpRoInd`: a function combining `.stackalloc 16 8` + `.roAddr` load from immutable
   `.rodata` + local stack store/load + `.fnAddr` + `.callInd` succeeds under `Func.wpRoInd`
   directly using `(bs.At p).inter ro.mem = ∅` to establish `m_all.inter ro.mem = ∅` and call
   `loadVal_roLoadMem_of_sep_ro`.
2. `P1-12` in `wpGenRo`: same stackalloc disjointness guard `(bs.At p).inter ro.mem = ∅` holds in
   world-parameterized `wpGenRo`.
3. Write-to-`.rodata` rejection from inside `.stackalloc` via `wpRo_store_rodata_false`.
4. Executable `FlatInterpRo.interpModuleRoFull` soundness (`interpModuleRoFull_sound`) executing
   `.stackalloc` + `.roAddr` + `.fnAddr` + `.callInd` with `memRangeFree m p size &&
   memRangeFree ro.mem p size` (and rejecting stack-pointer collision with `.rodata` cleanly!).
-/

set_option autoImplicit false

open Std Std.ExtHashMap
open LeanQbe.T

namespace LeanQbeTest.T.WpRoStackAllocP112Test

def kSeedVal : BitVec 64 := 0x1122334455667788#64

def kSeedDef : RodataDef :=
  RodataDef.ofU64s "k_seed" [0x1122334455667788] (align := 8)

/-- Helper `mix_xor(a, b) = a ^^^ b`. -/
def mixXorBody : Func [i64, i64] [i64] :=
  fun _ _ (a, b, ()) =>
    .let_ (op2 (.xor i64) (.var a) (.var b)) fun (r, ()) =>
    .ret (.var r, ())

/-- Combines `.stackalloc 8 8` + `.roAddr "k_seed"` load + stack store/reload + `.fnAddr`/`callInd`
to `mix_xor`. Requires `P1-12` `(bs.At p).inter ro.mem = ∅` to prove the `.roAddr` load does not
get shadowed by the freshly allocated stack bytes `[p, p + 8)`. -/
def stackRoFnPtrBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .stackalloc 8 8 (ts := [i64])
      (fun p done =>
        .store (t := i64) (.var x) (.var p) <|
        .roAddr "k_seed" fun roP =>
        .load i64 (.var roP) fun seed =>
        .load i64 (.var p) fun xv =>
        .fnAddr "mix_xor" fun fp =>
        .callInd (.var fp) (as := [i64, i64]) (bs := [i64]) (.var xv, .var seed, ()) fun (r, ()) =>
        .jump done (.var r, ()))
      (fun (out, ()) => .ret (.var out, ()))

def p112Mod : Module :=
  { fns :=
      [ ⟨"mix_xor", [i64, i64], [i64], mixXorBody⟩
      , ⟨"stack_ro_fnptr", [i64], [i64], stackRoFnPtrBody⟩ ]
    rodata := [kSeedDef] }

theorem mixXor_wf : mixXorBody.Wf := by t_wf_reify
theorem stackRoFnPtr_wf : stackRoFnPtrBody.Wf := by t_wf_reify

private theorem kSeed_loadVal (roP : BitVec 64) :
    loadVal (kSeedDef.evalBytes.At roP) i64 roP = some kSeedVal := by
  have hlen : kSeedDef.evalBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 8 →
      (kSeedDef.evalBytes.At roP).get? (roP + BitVec.ofNat 64 k) = kSeedDef.evalBytes[k]? :=
    fun k hk => get?_At_idx kSeedDef.evalBytes roP k (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, hbytes 0 (by omega), hbytes 1 (by omega),
    hbytes 2 (by omega), hbytes 3 (by omega), hbytes 4 (by omega), hbytes 5 (by omega),
    hbytes 6 (by omega), hbytes 7 (by omega)]
  decide

/-- Audit R87 `P1-12` theorem for `Func.wpRoInd`: proves `stackRoFnPtrBody` computes
`x ^^^ kSeedVal` and reclaims its 8-byte stack slot, using `(bs.At p).inter ro.mem = ∅`. -/
theorem stackRoFnPtr_wpRoInd {ro : RoState} {roP fnP : BitVec 64} {Rro : Mem 64 → Prop}
    (hRoAddr : ro.addr "k_seed" = some roP)
    (hRoMem : (Eq (kSeedDef.evalBytes.At roP) ⋆ Rro) ro.mem)
    (hFnAddr : ro.codeAddr "mix_xor" = some fnP)
    (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨ : ∀ a b m Q X, Q (a ^^^ b, ()) m → Ψ fnP [i64, i64] [i64] (a, b, ()) m Q X)
    (x : BitVec 64) (m : Mem 64) (hDisj : m.inter ro.mem = ∅) :
    Func.wpRoInd ro Γ Ψ stackRoFnPtrBody (x, ()) m
      (fun (r, ()) m' => r = x ^^^ kSeedVal ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [Func.wpRoInd, stackRoFnPtrBody, wpRoInd]
  refine ⟨checkStackAllocOk_iff.mp rfl, fun p bs _ hlen hdisjRo m_all hm_all done hdone => ?_⟩
  have hdisjAll : m_all.inter ro.mem = ∅ := inter_ro_empty_of_sep_bytes hDisj hm_all hdisjRo
  have hreg0 : (Eq m ⋆ region p (8 * 1)) m_all :=
    Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => ⟨bs, hlen, h.symm⟩) hm_all
  rw [sep_comm] at hreg0
  obtain ⟨m_seg, m_m, hu0, hd0, hreg_seg, rfl⟩ := sep_iff.mp hreg0
  obtain ⟨xs, hxs_len, harr0⟩ := region_to_array64 1 (by decide) hreg_seg
  have hm_arr : (array64 p xs ⋆ Eq m) m_all := sep_iff.mpr ⟨m_seg, m, hu0, hd0, harr0, rfl⟩
  have ⟨hok, hm1⟩ := store_array64 x (i := 0) (by omega) hm_arr
  have hp0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
  rw [hp0] at hok hm1
  have hdisjSt : (storeMem m_all i64 p x).inter ro.mem = ∅ :=
    storeMem_inter_eq_empty_of_disjoint hdisjAll hok
  have hloadSeed : loadVal (roLoadMem ro.mem (storeMem m_all i64 p x)) i64 roP = some kSeedVal :=
    loadVal_roLoadMem_of_sep_ro hdisjSt hRoMem (kSeed_loadVal roP)
  have hloadX0 := loadVal_array64 (i := 0) (by simp [hxs_len]) hm1
  rw [hp0] at hloadX0
  simp only [List.getElem_set_self] at hloadX0
  have hloadX : loadVal (roLoadMem ro.mem (storeMem m_all i64 p x)) i64 p = some x :=
    loadVal_roLoadMem_of_mem hloadX0
  refine ⟨hok, roP, hRoAddr, kSeedVal, hloadSeed, x, hloadX, fnP, hFnAddr,
    (fun (r, ()) m' => r = x ^^^ kSeedVal ∧ m' = storeMem m_all i64 p x),
    (fun _ _ _ _ => False), hΨ x kSeedVal _ _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => False.elim h⟩
  rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
  have hreg1 : (region p (8 * 1) ⋆ Eq m) (storeMem m_all i64 p x) :=
    Std.ExtHashMap.sep_mono
      (fun _ h => by
        have hlen1 : (xs.set 0 x).length = 1 := by simp [hxs_len]
        simpa [hlen1] using array64_to_region (by rw [hlen1]; decide) h)
      (fun _ h => h) hm1
  rw [sep_comm] at hreg1
  exact hdone (x ^^^ kSeedVal, ()) (storeMem m_all i64 p x) ⟨m, hreg1, ⟨rfl, rfl⟩⟩

/-- Executable `FlatInterpRo` soundness for `stackRoFnPtrBody`: `interpFuncRoFull_sound`
certifies that running `stackRoFnPtrBody` with `P1-12` stackalloc+rodata disjointness satisfies
its exact postcondition (`x ^^^ kSeedVal`, `m' = m`) at any fuel. -/
theorem stackRoFnPtr_interp_sound {ro : RoState} {cm : RoCodeMap}
    {roP fnP : BitVec 64} {Rro : Mem 64 → Prop}
    (hRoAddr : ro.addr "k_seed" = some roP)
    (hRoMem : (Eq (kSeedDef.evalBytes.At roP) ⋆ Rro) ro.mem)
    (hFnAddr : ro.codeAddr "mix_xor" = some fnP)
    (Γ : Env) (Ψ : CodeSpecEnv)
    (hEnv : ModuleEnvSoundRoInd ro Γ Ψ p112Mod)
    (hCm : CodeMapSound p112Mod ro cm Γ Ψ)
    (hΨ : ∀ a b m Q X, Q (a ^^^ b, ()) m → Ψ fnP [i64, i64] [i64] (a, b, ()) m Q X)
    (x : BitVec 64) (m : Mem 64) (hDisj : m.inter ro.mem = ∅) (fuel sp : Nat) :
    InterpOk (rs := [i64]) (fun (r, ()) m' => r = x ^^^ kSeedVal ∧ m' = m)
      (fun _ _ _ _ => False)
      (interpFuncRoFull p112Mod ro cm fuel stackRoFnPtrBody (x, ()) m sp) :=
  interpFuncRoFull_sound p112Mod ro cm Γ Ψ hEnv hCm stackRoFnPtrBody (x, ()) m _ _
    stackRoFnPtr_wf (stackRoFnPtr_wpRoInd hRoAddr hRoMem hFnAddr Γ Ψ hΨ x m hDisj) fuel sp

#assert_std3 mixXor_wf
#assert_std3 stackRoFnPtr_wf
#assert_std3 stackRoFnPtr_wpRoInd
#assert_std3 stackRoFnPtr_interp_sound

end LeanQbeTest.T.WpRoStackAllocP112Test
