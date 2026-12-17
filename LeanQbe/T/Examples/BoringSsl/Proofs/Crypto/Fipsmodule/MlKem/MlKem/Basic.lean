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
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.Basic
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
# Shared FrameCalc V2.9, Array, `.rodata`, & Pure Algebra Helpers for ML-KEM-768

Provides reusable (`<= std3`, `0` `public section`, `framecalc.check true`) helpers across all
per-function ML-KEM proofs:
1. Non-recursive single-step `wpRoInd` and `wpGenRo` (`ObsSem.ct`) combinators.
2. Generic `array (t := i16)` (`ScalarMem` / `MulcacheMem`) and `array (t := i32)` load/store
   lemmas with automatic `.rodata` disjointness preservation.
3. `.rodata` table loaders for `k_mlkem_{ntt,inv_ntt,mod}_roots[128]`.
4. Pure polynomial bound / congruence / NTT layer helpers.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

/-! ## 1. Non-Recursive Single-Step `wpRoInd` & `ObsSem.ct` Combinators -/

public theorem mlkem_wp_let_of {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs} {res : Tup Val ts}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hop : ∀ (P : Tup Val ts → Prop), P res → op.wp P)
    (hk : wpRoInd ro Γ Ψ Q X (k res) m) :
    wpRoInd ro Γ Ψ Q X (.let_ op k) m :=
  hop (fun r => wpRoInd ro Γ Ψ Q X (k r) m) hk

public theorem mlkem_wp_let {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {ts : List Ty} {op : Op Val (t :: ts)} {k : Tup Val (t :: ts) → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (h : op.wp (fun vs => wpRoInd ro Γ Ψ Q X (k vs) m)) :
    wpRoInd ro Γ Ψ Q X (.let_ op k) m := h

public theorem mlkem_wp_load {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {a : Arg Val i64} {v : Val t} {k : Val t → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hld : loadVal (roLoadMem ro.mem m) t a.val = some v)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load t a k) m := ⟨v, hld, hk⟩

public theorem mlkem_wp_store {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {v : Arg Val t} {a : Arg Val i64} {k : Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hst : storeOk m t a.val) (hk : wpRoInd ro Γ Ψ Q X k (storeMem m t a.val v.val)) :
    wpRoInd ro Γ Ψ Q X (.store v a k) m := ⟨hst, hk⟩

public theorem mlkem_wp_roAddr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {sym : Sym} {p : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (ha : ro.addr sym = some p) (hk : wpRoInd ro Γ Ψ Q X (k p) m) :
    wpRoInd ro Γ Ψ Q X (.roAddr sym k) m := ⟨p, ha, hk⟩

public theorem mlkem_wp_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {c : Arg Val Ty.bool} {t e : Expr Val Cont rs} {Q : Post rs} {X : XPost} {m : Mem 64}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (hf : c.val = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t e) m := ⟨ht, hf⟩

public theorem mlkem_ct_let_of {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace}
    {rs : List Ty} {t : Ty} {ts : List Ty} {op : Op Val (t :: ts)}
    {k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs}
    {res : Tup Val (t :: ts)} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (hop : ∀ (P : Tup Val (t :: ts) → Prop), P res → op.wp P)
    (hdoit : OpCode.isDoitSafe op.code = true)
    (hk : wpGenRo ro ObsSem.ct Γ Ψ Q X (k res) m tr) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.let_ op k) m tr :=
  hop (fun r => OpCode.isDoitSafe op.code = true ∧ wpGenRo ro ObsSem.ct Γ Ψ Q X (k r) m tr)
    ⟨hdoit, hk⟩

public theorem mlkem_ct_let {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace}
    {rs : List Ty} {t : Ty} {ts : List Ty} {op : Op Val (t :: ts)}
    {k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (h : op.wp (fun vs => OpCode.isDoitSafe op.code = true ∧
      wpGenRo ro ObsSem.ct Γ Ψ Q X (k vs) m tr)) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.let_ op k) m tr := h

public theorem mlkem_ct_load {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace}
    {rs : List Ty} {t : Ty} {a : Arg Val i64} {v : Val t}
    {k : Val t → Expr Val (ContG LeakTrace) rs} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (hld : loadVal (roLoadMem ro.mem m) t a.val = some v)
    (hk : wpGenRo ro ObsSem.ct Γ Ψ Q X (k v) m (tr ++ [.load t a.val])) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.load t a k) m tr := ⟨v, hld, hk⟩

public theorem mlkem_ct_store {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace}
    {rs : List Ty} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {k : Expr Val (ContG LeakTrace) rs} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (hst : storeOk m t a.val)
    (hk : wpGenRo ro ObsSem.ct Γ Ψ Q X k (storeMem m t a.val v.val) (tr ++ [.store t a.val])) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.store v a k) m tr := ⟨hst, hk⟩

public theorem mlkem_ct_roAddr {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace}
    {rs : List Ty} {sym : Sym} {p : BitVec 64} {k : Val i64 → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (ha : ro.addr sym = some p) (hk : wpGenRo ro ObsSem.ct Γ Ψ Q X (k p) m tr) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.roAddr sym k) m tr := ⟨p, ha, hk⟩

public theorem mlkem_ct_jnz {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace}
    {rs : List Ty} {c : Arg Val Ty.bool} {t e : Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (ht : c.val = true → wpGenRo ro ObsSem.ct Γ Ψ Q X t m (tr ++ [.branch c.val]))
    (hf : c.val = false → wpGenRo ro ObsSem.ct Γ Ψ Q X e m (tr ++ [.branch c.val])) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.jnz c t e) m tr := ⟨ht, hf⟩

public theorem mlkem_ct_call {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (hc : Γ.call f as bs (vals args) m (tr ++ [.call f])
      (fun r m' tr' => wpGenRo ro ObsSem.ct Γ Ψ Q X (k r) m' tr') X) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.call f (hint := hint) args k) m tr :=
  ⟨_, _, hc, fun _ _ _ hr => hr, fun _ _ _ _ _ hx => hx⟩

public theorem mlkem_ct_loop_inv {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {ts rs : List Ty}
    {b : Tup (ContG LeakTrace) [ts] → Tup Val ts → Expr Val (ContG LeakTrace) rs}
    {entry : Tup (ContG LeakTrace) [ts] → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (Inv : Tup Val ts → Mem 64 → LeakTrace → Prop)
    (meas : Tup Val ts → Mem 64 → LeakTrace → Nat)
    (hEntry : ∀ J : ContG LeakTrace ts,
      (∀ xs m' tr', Inv xs m' tr' → J xs m' tr') →
        wpGenRo ro ObsSem.ct Γ Ψ Q X (entry (J, ())) m tr)
    (hStep : ∀ (J : ContG LeakTrace ts) xs m' tr', Inv xs m' tr' →
      (∀ xs' m'' tr'', meas xs' m'' tr'' < meas xs m' tr' → Inv xs' m'' tr'' → J xs' m'' tr'') →
      wpGenRo ro ObsSem.ct Γ Ψ Q X (b (J, ()) xs) m' tr') :
    wpGenRo ro ObsSem.ct Γ Ψ Q X
      (.group (sig := [ts]) (fun Js => .cons (b Js) .nil) entry) m tr := by
  intro ⟨J, ⟨⟩⟩ hc
  have hInv : ∀ n xs m' tr', meas xs m' tr' = n → Inv xs m' tr' → J xs m' tr' := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs m' tr' hmeas hi
      exact hc.1 xs m' tr' (hStep J xs m' tr' hi (fun xs' m'' tr'' hlt hi' =>
        ih _ (by omega) xs' m'' tr'' rfl hi'))
  exact hEntry J (fun xs m' tr' hi => hInv _ xs m' tr' rfl hi)

/-! ## 2. Generic `array (t := i16)` & `array (t := i32)` Load/Store Lemmas -/

public theorem array_isArray (t : Ty) : IsArray t.bytes (cell (t := t)) (array (t := t)) :=
  { nil := fun _ => rfl, cons := fun _ _ _ => rfl }

public theorem load_array16_at (ro : RoState) {p : BitVec 64} {xs : List (BitVec 16)}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < xs.length)
    (hm : (array (t := i16) p xs ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i16 (p + BitVec.ofNat 64 (2 * k)) = some xs[k] := by
  rw [(array_isArray i16).split_mul p xs k hk] at hm
  exact load_cell_ro ro (t := i16) (by decide) (by fperm hm)

public theorem store_array16_at {p : BitVec 64} {xs : List (BitVec 16)}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (v : BitVec 16) (hk : k < xs.length)
    (hm : (array (t := i16) p xs ⋆ R) m) :
    storeOk m i16 (p + BitVec.ofNat 64 (2 * k)) ∧
      (array (t := i16) p (xs.set k v) ⋆ R)
        (storeMem m i16 (p + BitVec.ofNat 64 (2 * k)) v) := by
  rw [(array_isArray i16).split_mul p xs k hk] at hm
  obtain ⟨hst, hm'⟩ := store_cell (t := i16) v (by decide) (by fperm hm)
  refine ⟨hst, ?_⟩
  rw [(array_isArray i16).split_replace_mul p xs v k hk]
  fperm hm'

public theorem load_array32_at (ro : RoState) {p : BitVec 64} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i32 (p + BitVec.ofNat 64 (4 * k)) = some xs[k] := by
  rw [(array_isArray i32).split_mul p xs k hk] at hm
  exact load_cell_ro ro (t := i32) (by decide) (by fperm hm)

public theorem store_array32_at {p : BitVec 64} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (v : BitVec 32) (hk : k < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) :
    storeOk m i32 (p + BitVec.ofNat 64 (4 * k)) ∧
      (array (t := i32) p (xs.set k v) ⋆ R)
        (storeMem m i32 (p + BitVec.ofNat 64 (4 * k)) v) := by
  rw [(array_isArray i32).split_mul p xs k hk] at hm
  obtain ⟨hst, hm'⟩ := store_cell (t := i32) v (by decide) (by fperm hm)
  refine ⟨hst, ?_⟩
  rw [(array_isArray i32).split_replace_mul p xs v k hk]
  fperm hm'

public theorem load_scalar_at (ro : RoState) {p : BitVec 64} {f : Poly}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < f.length)
    (hm : (ScalarMem p f ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i16 (p + BitVec.ofNat 64 (2 * k)) =
      some (BitVec.ofNat 16 (f.getD k 0)) := by
  dsimp only [ScalarMem] at hm
  have hld := load_array16_at ro k (by simp [polyToBv16, hk]) hm
  have hget : (polyToBv16 f)[k]'(by simp [polyToBv16, hk]) = BitVec.ofNat 16 (f.getD k 0) := by
    simp only [polyToBv16, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  rwa [hget] at hld

public theorem store_scalar_at {p : BitVec 64} {f : Poly} {R : Mem 64 → Prop} {m : Mem 64}
    (k v : Nat) (hk : k < f.length) (hm : (ScalarMem p f ⋆ R) m) :
    storeOk m i16 (p + BitVec.ofNat 64 (2 * k)) ∧
      (ScalarMem p (f.set k v) ⋆ R)
        (storeMem m i16 (p + BitVec.ofNat 64 (2 * k)) (BitVec.ofNat 16 v)) := by
  dsimp only [ScalarMem] at hm ⊢
  obtain ⟨hst, hm'⟩ := store_array16_at k (BitVec.ofNat 16 v) (by simp [polyToBv16, hk]) hm
  refine ⟨hst, ?_⟩
  have hset : (polyToBv16 f).set k (BitVec.ofNat 16 v) = polyToBv16 (f.set k v) := by
    simp [polyToBv16, List.map_set]
  rwa [hset] at hm'

/-! ## 3. `.rodata` Loaders for `k_mlkem_{ntt,inv_ntt,mod}_roots[128]` -/

public theorem mlkemNttRootsBytes_len : mlkemNttRootsBytes.length = 256 := by decide +kernel
public theorem mlkemInvNttRootsBytes_len : mlkemInvNttRootsBytes.length = 256 := by decide +kernel
public theorem mlkemModRootsBytes_len : mlkemModRootsBytes.length = 256 := by decide +kernel

private theorem mlkemNttRootsBytes_slice_fin :
    ∀ k : Fin 128,
      (mlkemNttRootsBytes.drop (2 * k.val)).take 2 =
        Int.toBytes 2 (BitVec.ofNat 16 (nttRoot k.val)).toInt := by
  decide +kernel

private theorem mlkemInvNttRootsBytes_slice_fin :
    ∀ k : Fin 128,
      (mlkemInvNttRootsBytes.drop (2 * k.val)).take 2 =
        Int.toBytes 2 (BitVec.ofNat 16 (invNttRoot k.val)).toInt := by
  decide +kernel

private theorem mlkemModRootsBytes_slice_fin :
    ∀ k : Fin 128,
      (mlkemModRootsBytes.drop (2 * k.val)).take 2 =
        Int.toBytes 2 (BitVec.ofNat 16 (modRoot k.val)).toInt := by
  decide +kernel

public theorem mlkem_ro_load_ntt_root (ro : RoState) (hro : MlKemRoMem ro) {m : Mem 64}
    (hd : m.inter ro.mem = ∅) (k : Nat) (hk : k < 128) :
    ∃ p, ro.addr "k_mlkem_ntt_roots" = some p ∧
      loadVal (roLoadMem ro.mem m) i16 (p + BitVec.ofNat 64 (2 * k)) =
        some (BitVec.ofNat 16 (nttRoot k)) := by
  obtain ⟨⟨p, R_ro, haddr, hmem⟩, _, _⟩ := hro
  refine ⟨p, haddr, ?_⟩
  have hfit : 2 * k + (Ty.bits 16).bytes ≤ 256 := by
    have : (Ty.bits 16).bytes = 2 := rfl; omega
  have hld := loadVal_bits_ro_off ro p mlkemNttRootsBytes 256 (2 * k) 16
    (BitVec.ofNat 16 (nttRoot k)) R_ro m hd mlkemNttRootsBytes_len hfit (by decide)
    (mlkemNttRootsBytes_slice_fin ⟨k, hk⟩) hmem
  rwa [bv64_ofInt_eq_ofNat (by omega)] at hld

public theorem mlkem_ro_load_inv_ntt_root (ro : RoState) (hro : MlKemRoMem ro) {m : Mem 64}
    (hd : m.inter ro.mem = ∅) (k : Nat) (hk : k < 128) :
    ∃ p, ro.addr "k_mlkem_inv_ntt_roots" = some p ∧
      loadVal (roLoadMem ro.mem m) i16 (p + BitVec.ofNat 64 (2 * k)) =
        some (BitVec.ofNat 16 (invNttRoot k)) := by
  obtain ⟨_, ⟨p, R_ro, haddr, hmem⟩, _⟩ := hro
  refine ⟨p, haddr, ?_⟩
  have hfit : 2 * k + (Ty.bits 16).bytes ≤ 256 := by
    have : (Ty.bits 16).bytes = 2 := rfl; omega
  have hld := loadVal_bits_ro_off ro p mlkemInvNttRootsBytes 256 (2 * k) 16
    (BitVec.ofNat 16 (invNttRoot k)) R_ro m hd mlkemInvNttRootsBytes_len hfit (by decide)
    (mlkemInvNttRootsBytes_slice_fin ⟨k, hk⟩) hmem
  rwa [bv64_ofInt_eq_ofNat (by omega)] at hld

public theorem mlkem_ro_load_mod_root (ro : RoState) (hro : MlKemRoMem ro) {m : Mem 64}
    (hd : m.inter ro.mem = ∅) (k : Nat) (hk : k < 128) :
    ∃ p, ro.addr "k_mlkem_mod_roots" = some p ∧
      loadVal (roLoadMem ro.mem m) i16 (p + BitVec.ofNat 64 (2 * k)) =
        some (BitVec.ofNat 16 (modRoot k)) := by
  obtain ⟨_, _, ⟨p, R_ro, haddr, hmem⟩⟩ := hro
  refine ⟨p, haddr, ?_⟩
  have hfit : 2 * k + (Ty.bits 16).bytes ≤ 256 := by
    have : (Ty.bits 16).bytes = 2 := rfl; omega
  have hld := loadVal_bits_ro_off ro p mlkemModRootsBytes 256 (2 * k) 16
    (BitVec.ofNat 16 (modRoot k)) R_ro m hd mlkemModRootsBytes_len hfit (by decide)
    (mlkemModRootsBytes_slice_fin ⟨k, hk⟩) hmem
  rwa [bv64_ofInt_eq_ofNat (by omega)] at hld

/-! ## 4. Pure Polynomial Bound & Congruence Helpers -/

public theorem polyModEq_refl (f : Poly) (hl : f.length = mlkemN) : polyModEq f f :=
  ⟨hl, hl, fun _ _ => rfl⟩

public theorem polyModEq_trans {f g h : Poly} (h1 : polyModEq f g) (h2 : polyModEq g h) :
    polyModEq f h :=
  ⟨h1.1, h2.2.1, fun i hi => (h1.2.2 i hi).trans (h2.2.2 i hi)⟩

public theorem polyBound_mono {b1 b2 : Nat} {f : Poly} (hle : b1 ≤ b2) (hf : polyBound b1 f) :
    polyBound b2 f :=
  ⟨hf.1, fun i hi => Nat.lt_of_lt_of_le (hf.2 i hi) hle⟩

public theorem region_to_array16 :
    ∀ (n : Nat) (p : BitVec 64), 2 * n ≤ 2 ^ 64 → ∀ m,
      region p (2 * n) m → ∃ xs : List (BitVec 16), xs.length = n ∧ array (t := i16) p xs m
  | 0, p, _, m, hm => by
    rw [Nat.mul_zero, region_zero] at hm
    exact ⟨[], rfl, hm⟩
  | n + 1, p, hle, m, hm => by
    have hsp : region p (2 * (n + 1)) = (region p 2 ⋆ region (p + 2#64) (2 * n)) := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, region_split (by omega)]
    rw [hsp] at hm
    obtain ⟨v, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
      region_to_cell_bits (a := p) (b := 2) h) hm)
    obtain ⟨xs, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
      region_to_array16 n (p + 2#64) (by omega) _ h) (by fperm hm1))
    obtain ⟨hL, hm3⟩ := sep_pure_l.mp hm2
    exact ⟨v :: xs, by simp [hL], by dsimp only [array]; fperm hm3⟩

public theorem region_to_array32 :
    ∀ (n : Nat) (p : BitVec 64), 4 * n ≤ 2 ^ 64 → ∀ m,
      region p (4 * n) m → ∃ xs : List (BitVec 32), xs.length = n ∧ array (t := i32) p xs m
  | 0, p, _, m, hm => by
    rw [Nat.mul_zero, region_zero] at hm
    exact ⟨[], rfl, hm⟩
  | n + 1, p, hle, m, hm => by
    have hsp : region p (4 * (n + 1)) = (region p 4 ⋆ region (p + 4#64) (4 * n)) := by
      rw [show 4 * (n + 1) = 4 + 4 * n by omega, region_split (by omega)]
    rw [hsp] at hm
    obtain ⟨v, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
      region_to_cell_bits (a := p) (b := 4) h) hm)
    obtain ⟨xs, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
      region_to_array32 n (p + 4#64) (by omega) _ h) (by fperm hm1))
    obtain ⟨hL, hm3⟩ := sep_pure_l.mp hm2
    exact ⟨v :: xs, by simp [hL], by dsimp only [array]; fperm hm3⟩

public theorem region512_to_scalar (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p bsslMlKemScalarBytes ⋆ R) m) :
    ∃ f : Poly, f.length = mlkemN ∧ (ScalarMem p f ⋆ R) m := by
  dsimp only [bsslMlKemScalarBytes] at hm
  obtain ⟨xs, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array16 256 p (by decide) _ h) hm)
  obtain ⟨hL, hm2⟩ := sep_pure_l.mp hm1
  refine ⟨xs.map BitVec.toNat, by simp [hL, mlkemN], ?_⟩
  dsimp only [ScalarMem, polyToBv16]
  have hid : (xs.map BitVec.toNat).map (BitVec.ofNat 16) = xs := by
    rw [List.map_map]
    have h : (BitVec.ofNat 16 ∘ BitVec.toNat) = id := funext fun v => by simp
    rw [h, List.map_id]
  rwa [hid]

public theorem array16_to_region :
    ∀ {xs : List (BitVec 16)} {p : BitVec 64}, 2 * xs.length ≤ 2 ^ 64 → ∀ {m : Mem 64},
      array (t := i16) p xs m → region p (2 * xs.length) m
  | [], _, _, _, hm => by rw [List.length_nil, Nat.mul_zero, region_zero]; exact hm
  | _ :: xs, p, hle, m, hm => by
    rw [List.length_cons] at hle
    dsimp only [array] at hm
    have h1 : (region p 2 ⋆ region (p + 2#64) (2 * xs.length)) m := by
      have ha : (region p 2 ⋆ array (t := i16) (p + 2#64) xs) m :=
        sep_mono (fun _ h => cell_to_region (b := 2) h) hm
      have hb : (region (p + 2#64) (2 * xs.length) ⋆ region p 2) m :=
        sep_mono (fun _ h => array16_to_region (by omega) h) (by fperm ha)
      fperm hb
    have hsp : region p (2 * (xs.length + 1)) =
        (region p 2 ⋆ region (p + 2#64) (2 * xs.length)) := by
      rw [show 2 * (xs.length + 1) = 2 + 2 * xs.length by omega, region_split (by omega)]
    rw [List.length_cons, hsp]; exact h1

public theorem array32_to_region :
    ∀ {xs : List (BitVec 32)} {p : BitVec 64}, 4 * xs.length ≤ 2 ^ 64 → ∀ {m : Mem 64},
      array (t := i32) p xs m → region p (4 * xs.length) m
  | [], _, _, _, hm => by rw [List.length_nil, Nat.mul_zero, region_zero]; exact hm
  | _ :: xs, p, hle, m, hm => by
    rw [List.length_cons] at hle
    dsimp only [array] at hm
    have h1 : (region p 4 ⋆ region (p + 4#64) (4 * xs.length)) m := by
      have ha : (region p 4 ⋆ array (t := i32) (p + 4#64) xs) m :=
        sep_mono (fun _ h => cell_to_region (b := 4) h) hm
      have hb : (region (p + 4#64) (4 * xs.length) ⋆ region p 4) m :=
        sep_mono (fun _ h => array32_to_region (by omega) h) (by fperm ha)
      fperm hb
    have hsp : region p (4 * (xs.length + 1)) =
        (region p 4 ⋆ region (p + 4#64) (4 * xs.length)) := by
      rw [show 4 * (xs.length + 1) = 4 + 4 * xs.length by omega, region_split (by omega)]
    rw [List.length_cons, hsp]; exact h1

public theorem scalar_to_region512 {p : BitVec 64} {f : Poly} (hL : f.length = mlkemN)
    {m : Mem 64} (hm : ScalarMem p f m) : region p bsslMlKemScalarBytes m := by
  dsimp only [ScalarMem] at hm
  have hr := array16_to_region (by simp [polyToBv16, hL, mlkemN]) hm
  simpa [polyToBv16, hL, mlkemN, bsslMlKemScalarBytes] using hr

#assert_std3 mlkem_wp_let_of
#assert_std3 mlkem_ct_let_of
#assert_std3 array16_to_region
#assert_std3 array32_to_region
#assert_std3 scalar_to_region512
#assert_std3 region_to_array16
#assert_std3 region_to_array32
#assert_std3 region512_to_scalar

#assert_std3 mlkem_wp_let
#assert_std3 mlkem_wp_load
#assert_std3 mlkem_wp_store
#assert_std3 mlkem_wp_roAddr
#assert_std3 mlkem_wp_jnz
#assert_std3 mlkem_ct_let
#assert_std3 mlkem_ct_load
#assert_std3 mlkem_ct_store
#assert_std3 mlkem_ct_roAddr
#assert_std3 mlkem_ct_jnz
#assert_std3 mlkem_ct_call
#assert_std3 mlkem_ct_loop_inv
#assert_std3 array_isArray
#assert_std3 load_array16_at
#assert_std3 store_array16_at
#assert_std3 load_array32_at
#assert_std3 store_array32_at
#assert_std3 load_scalar_at
#assert_std3 store_scalar_at
#assert_std3 mlkemNttRootsBytes_len
#assert_std3 mlkemInvNttRootsBytes_len
#assert_std3 mlkemModRootsBytes_len
#assert_std3 mlkem_ro_load_ntt_root
#assert_std3 mlkem_ro_load_inv_ntt_root
#assert_std3 mlkem_ro_load_mod_root
#assert_std3 polyModEq_refl
#assert_std3 polyModEq_trans
#assert_std3 polyBound_mono

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
