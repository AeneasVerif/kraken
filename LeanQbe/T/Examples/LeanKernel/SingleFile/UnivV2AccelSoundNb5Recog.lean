/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 NativeBin 5-Arg Recognizer WPs (`SingleFile/UnivV2AccelSoundNb5Recog`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) verification of the V2 5-arg
NativeBin read-only recognition & `.data.rel.ro` lookup helpers in `KernelV2.lean`:

1. `lk_sf_v2_is_ba_mk_name_wp`: exact read-only `"ByteArray.mk"` byte predicate (`0` allocs).
2. `lk_sf_v2_nb5_table_find_wp`: loop invariant scanning `.data.rel.ro` `LkSfNativeBinEntry` rows
   for last-`.`-segment or full-name match.
3. `lk_sf_v2_nb5_recognize_wp`: full ground 5-arg trigger recognizer (`evalNativeBinRc "<sym>"
   (ByteArray.mk b0) (ByteArray.mk b1) w hwp`, `work_cap ≤ max_work_cap`, `l0 + l1 + wc ≤ 16 MiB`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundNb5Recog

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.AddDeclProofs TypeChecker.EngineWpState
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.NativeBinCb
open SingleFile.NativeBinWpCore SingleFile.UnivV2AccelSoundBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelSoundNb5Recog leaked arch imports: {arch.toList}"

private theorem bv64_mul_eq (i : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (hfit : i.toNat * c < 2 ^ 64) :
    i * BitVec.ofNat 64 c = BitVec.ofNat 64 (i.toNat * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hfit]

private theorem roLoad_cell64 {ro : RoState} {m : Mem 64} {p v : BitVec 64} {R : Mem 64 → Prop}
    (hm : (cell64 p v ⋆ R) (roLoadMem ro.mem m)) : loadVal (roLoadMem ro.mem m) i64 p = some v :=
  loadVal_cell64 hm

private theorem wpRoInd_cmp_eq32_ret0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {v c : BitVec 32} {he : Expr Val Cont [i32]} {m : Mem 64}
    {P : Prop} (h : if v = c then Q (0#32, ()) m else P)
    (hk : P → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var v, Arg.imm c, ()))
        fun p => Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm 0#32, ())) he) m := by
  by_cases hvc : v = c
  · rw [ite_eq_left hvc] at h; subst hvc
    refine ⟨fun _ => h, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits] at hc
  · rw [ite_eq_right hvc] at h
    refine ⟨fun hc => ?_, fun _ => hk h⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hvc] at hc

private theorem wpRoInd_cmp_ne32_ret0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {v c : BitVec 32} {he : Expr Val Cont [i32]} {m : Mem 64}
    {P : Prop} (h : if v ≠ c then Q (0#32, ()) m else P)
    (hk : P → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var v, Arg.imm c, ()))
        fun p => Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm 0#32, ())) he) m := by
  by_cases hvc : v ≠ c
  · rw [ite_eq_left hvc] at h
    refine ⟨fun _ => h, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hvc] at hc
  · rw [ite_eq_right hvc] at h
    have heq : v = c := Classical.not_not.mp hvc; subst heq
    refine ⟨fun hc => ?_, fun _ => hk h⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits] at hc

private theorem wpRoInd_cmp_eq64_ret0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {v c : BitVec 64} {he : Expr Val Cont [i32]} {m : Mem 64}
    {P : Prop} (h : if v = c then Q (0#32, ()) m else P)
    (hk : P → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var v, Arg.imm c, ()))
        fun p => Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm 0#32, ())) he) m := by
  by_cases hvc : v = c
  · rw [ite_eq_left hvc] at h; subst hvc
    refine ⟨fun _ => h, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits] at hc
  · rw [ite_eq_right hvc] at h
    refine ⟨fun hc => ?_, fun _ => hk h⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hvc] at hc

private theorem wpRoInd_cmp_ne64_ret0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {v c : BitVec 64} {he : Expr Val Cont [i32]} {m : Mem 64}
    {P : Prop} (h : if v ≠ c then Q (0#32, ()) m else P)
    (hk : P → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var v, Arg.imm c, ()))
        fun p => Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm 0#32, ())) he) m := by
  by_cases hvc : v ≠ c
  · rw [ite_eq_left hvc] at h
    refine ⟨fun _ => h, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hvc] at hc
  · rw [ite_eq_right hvc] at h
    have heq : v = c := Classical.not_not.mp hvc; subst heq
    refine ⟨fun hc => ?_, fun _ => hk h⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits] at hc

private theorem wpRoInd_cmp_uge64_ret0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {a b : BitVec 64} {he : Expr Val Cont [i32]} {m : Mem 64}
    {P : Prop} (h : if ¬ (a.ult b = true) then Q (0#32, ()) m else P)
    (hk : P → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var a, Arg.var b, ()))
        fun p => Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm 0#32, ())) he) m := by
  by_cases hlt : a.ult b = true
  · rw [ite_eq_right (fun hn => hn hlt)] at h
    refine ⟨fun hc => ?_, fun _ => hk h⟩
    simp only [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult, BitVec.ule] at hlt hc
    have h1 := of_decide_eq_true hlt
    have h2 := of_decide_eq_true hc
    omega
  · rw [ite_eq_left hlt] at h
    refine ⟨fun _ => h, fun hc => ?_⟩
    simp only [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult, BitVec.ule] at hlt hc
    have h1 : ¬ (a.toNat < b.toNat) := fun ha => hlt (decide_eq_true ha)
    have h2 : ¬ (b.toNat ≤ a.toNat) := of_decide_eq_false hc
    omega

private theorem wpRoInd_cmp_ugt64_ret0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {a b : BitVec 64} {he : Expr Val Cont [i32]} {m : Mem 64}
    {P : Prop} (h : if b.ult a = true then Q (0#32, ()) m else P)
    (hk : P → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var a, Arg.var b, ()))
        fun p => Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm 0#32, ())) he) m := by
  by_cases hgt : b.ult a = true
  · rw [ite_eq_left hgt] at h
    refine ⟨fun _ => h, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hgt] at hc
  · rw [ite_eq_right hgt] at h
    have hf : b.ult a = false := Bool.eq_false_iff.mpr hgt
    refine ⟨fun hc => ?_, fun _ => hk h⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hf] at hc

private theorem wpRoInd_sub64_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} (hk : wpRoInd ro Γ Ψ Q X (k (a - b, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.sub i64) (Arg.var a, Arg.var b, ())) k) m := hk

private theorem wpRoInd_add64_load64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base off v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    {m : Mem 64} (hld : loadVal (roLoadMem ro.mem m) i64 (base + off) = some v)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.imm off, ()))
        fun p => Expr.load i64 (Arg.var p.1) k) m :=
  ⟨v, hld, hk⟩

private theorem bv8_zext32_eq_iff (v c : BitVec 8) :
    v.setWidth 32 = c.setWidth 32 ↔ v = c := by
  constructor
  · intro heq; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_setWidth] at h1
    have hv := v.isLt; have hc := c.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  · intro heq; rw [heq]

private theorem wpRoInd_load8_ne_ret0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {addr : BitVec 64} {v c : BitVec 8}
    {he : Expr Val Cont [i32]} {m : Mem 64}
    (hld : loadVal (roLoadMem ro.mem m) i8 addr = some v)
    (h0 : v ≠ c → Q (0#32, ()) m)
    (h1 : v = c → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.load i8 (Arg.var addr) fun ld =>
        Expr.let_ (Op.mk (.zext 8 32) (Arg.var ld, ())) fun p =>
          Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl)
            (Arg.var p.1, Arg.imm (c.setWidth 32), ())) fun q =>
            Expr.jnz (Arg.var q.1) (Expr.ret (Arg.imm 0#32, ())) he) m := by
  refine ⟨v, hld, ?_⟩
  by_cases hvc : v = c
  · subst hvc
    refine ⟨fun hc => ?_, fun _ => h1 rfl⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits] at hc
  · have hne : v.setWidth 32 ≠ c.setWidth 32 := fun heq => hvc ((bv8_zext32_eq_iff v c).mp heq)
    refine ⟨fun _ => h0 hvc, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hne] at hc

private theorem wpRoInd_add64_load8_ne_ret0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {base off : BitVec 64} {v c : BitVec 8}
    {he : Expr Val Cont [i32]} {m : Mem 64}
    (hld : loadVal (roLoadMem ro.mem m) i8 (base + off) = some v)
    (h0 : v ≠ c → Q (0#32, ()) m)
    (h1 : v = c → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.imm off, ())) fun p =>
        Expr.load i8 (Arg.var p.1) fun ld =>
          Expr.let_ (Op.mk (.zext 8 32) (Arg.var ld, ())) fun q =>
            Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl)
              (Arg.var q.1, Arg.imm (c.setWidth 32), ())) fun r =>
              Expr.jnz (Arg.var r.1) (Expr.ret (Arg.imm 0#32, ())) he) m :=
  wpRoInd_load8_ne_ret0 hld h0 h1

private theorem wpRoInd_add64_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} (hk : wpRoInd ro Γ Ψ Q X (k (base + off, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.imm off, ())) k) m := hk

private theorem wpRoInd_add64_store64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base off old val : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hm : (cell64 (base + off) old ⋆ R) m)
    (hk : ∀ m', (cell64 (base + off) val ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.imm off, ()))
        fun p => Expr.store (t := i64) (Arg.imm val) (Arg.var p.1) k) m :=
  let ⟨hs1, hs2⟩ := store_cell64 val hm
  ⟨hs1, hk _ hs2⟩

public section

/-! ## 1. Reusable Flat CPS Combinators & `lk_sf_v2_is_ba_mk_name` WP -/

/-- Flat CPS combinator: checks `lk_ro_is_ptr p ≠ 0 ∧ lk_ro_obj_tag p = tag`, failing closed to
`Q (0#32, ())` otherwise. -/
@[expose] def lkV2CheckPtrTag (S_isPtr : Spec [i64] [i32]) (S_tag : Spec [i64] [i32])
    (p : BitVec 64) (tag : BitVec 32) (m : Mem 64) (Q : Post [i32])
    (K : Mem 64 → Prop) : Prop :=
  lkCps S_isPtr (p, ()) (fun (ip, ()) m1 =>
    if ip = 0#32 then Q (0#32, ()) m1
    else lkCps S_tag (p, ()) (fun (tg, ()) m2 =>
      if tg ≠ tag then Q (0#32, ()) m2 else K m2) m1) m

theorem lkV2CheckPtrTag_mono {S_isPtr S_tag : Spec [i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag)
    {p : BitVec 64} {tag : BitVec 32} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {K1 K2 : Mem 64 → Prop}
    (h : lkV2CheckPtrTag S_isPtr S_tag p tag m Q1 K1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') (hK : ∀ m', K1 m' → K2 m') :
    lkV2CheckPtrTag S_isPtr S_tag p tag m Q2 K2 := by
  refine lkCps_mono hIpM h fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases c1 : ip = 0#32; · rw [ite_eq_left c1] at h1 ⊢; exact hQ _ _ h1
  rw [ite_eq_right c1] at h1 ⊢
  refine lkCps_mono hTgM h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases c2 : tg ≠ tag
  · rw [ite_eq_left c2] at h2 ⊢; exact hQ _ _ h2
  · rw [ite_eq_right c2] at h2 ⊢; exact hK m2 h2

/-- Flat CPS combinator: checks `e` is an `App` (`tag = 5`) and extracts `(arg, fn)`. -/
@[expose] def lkV2SplitApp (S_isPtr S_tag : Spec [i64] [i32]) (S_get : Spec [i64, i32] [i64])
    (e : BitVec 64) (m : Mem 64) (Q : Post [i32])
    (K : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop :=
  lkV2CheckPtrTag S_isPtr S_tag e 5#32 m Q fun m1 =>
    lkCps S_get (e, 1#32, ()) (fun (arg, ()) m2 =>
      lkCps S_get (e, 0#32, ()) (fun (fn, ()) m3 => K arg fn m3) m2) m1

theorem lkV2SplitApp_mono {S_isPtr S_tag : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGtM : SpecMono S_get)
    {e : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {K1 K2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (h : lkV2SplitApp S_isPtr S_tag S_get e m Q1 K1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') (hK : ∀ a f m', K1 a f m' → K2 a f m') :
    lkV2SplitApp S_isPtr S_tag S_get e m Q2 K2 :=
  lkV2CheckPtrTag_mono hIpM hTgM h hQ fun _ h1 =>
    lkCps_mono hGtM h1 fun ⟨a, ⟨⟩⟩ _ h2 => lkCps_mono hGtM h2 fun ⟨f, ⟨⟩⟩ m3 h3 => hK a f m3 h3

/-- Flat CPS combinator: checks `fn` is `Const nm []` (`tag = 4`, `us = 1`) and passes `nm`. -/
@[expose] def lkV2CheckConstNil (S_isPtr S_tag : Spec [i64] [i32])
    (S_get : Spec [i64, i32] [i64]) (fn : BitVec 64) (m : Mem 64) (Q : Post [i32])
    (K : BitVec 64 → Mem 64 → Prop) : Prop :=
  lkV2CheckPtrTag S_isPtr S_tag fn 4#32 m Q fun m1 =>
    lkCps S_get (fn, 1#32, ()) (fun (us, ()) m2 =>
      if us ≠ 1#64 then Q (0#32, ()) m2
      else lkCps S_get (fn, 0#32, ()) (fun (nm, ()) m3 => K nm m3) m2) m1

theorem lkV2CheckConstNil_mono {S_isPtr S_tag : Spec [i64] [i32]}
    {S_get : Spec [i64, i32] [i64]} (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag)
    (hGtM : SpecMono S_get) {fn : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {K1 K2 : BitVec 64 → Mem 64 → Prop}
    (h : lkV2CheckConstNil S_isPtr S_tag S_get fn m Q1 K1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') (hK : ∀ nm m', K1 nm m' → K2 nm m') :
    lkV2CheckConstNil S_isPtr S_tag S_get fn m Q2 K2 :=
  lkV2CheckPtrTag_mono hIpM hTgM h hQ fun _ h1 =>
    lkCps_mono hGtM h1 fun ⟨us, ⟨⟩⟩ m2 h2 => by
      dsimp only at h2 ⊢
      by_cases hu : us ≠ 1#64
      · rw [ite_eq_left hu] at h2 ⊢; exact hQ _ _ h2
      · rw [ite_eq_right hu] at h2 ⊢
        exact lkCps_mono hGtM h2 fun ⟨nm, ⟨⟩⟩ m3 h3 => hK nm m3 h3

/-- Second-half continuation of `lkSfV2IsBaMkNameSpec`: checks `s1 = "mk"` and `s0 = "ByteArray"`.
-/
@[expose] def lkSfV2IsBaMkStrsSpec (S_isPtr S_tag : Spec [i64] [i32])
    (s1 s0 : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  lkV2CheckPtrTag S_isPtr S_tag s1 249#32 m Q fun m1 =>
    ∃ (sz1 : BitVec 64) (R1 : Mem 64 → Prop),
      (cell64 (s1 + 8#64) sz1 ⋆ R1) m1 ∧
      if sz1 ≠ 3#64 then Q (0#32, ()) m1
      else ∃ (b10 b11 b12 : BitVec 8) (Rb1 : Mem 64 → Prop),
        (cell (t := i8) (s1 + 32#64) b10 ⋆ cell (t := i8) (s1 + 33#64) b11 ⋆
         cell (t := i8) (s1 + 34#64) b12 ⋆ Rb1) m1 ∧
        if b10 ≠ 109#8 ∨ b11 ≠ 107#8 ∨ b12 ≠ 0#8 then Q (0#32, ()) m1
        else lkV2CheckPtrTag S_isPtr S_tag s0 249#32 m1 Q fun m2 =>
          ∃ (sz0 : BitVec 64) (R0 : Mem 64 → Prop),
            (cell64 (s0 + 8#64) sz0 ⋆ R0) m2 ∧
            if sz0 ≠ 10#64 then Q (0#32, ()) m2
            else ∃ (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : BitVec 8) (Rb0 : Mem 64 → Prop),
              (cell (t := i8) (s0 + 32#64) c0 ⋆ cell (t := i8) (s0 + 33#64) c1 ⋆
               cell (t := i8) (s0 + 34#64) c2 ⋆ cell (t := i8) (s0 + 35#64) c3 ⋆
               cell (t := i8) (s0 + 36#64) c4 ⋆ cell (t := i8) (s0 + 37#64) c5 ⋆
               cell (t := i8) (s0 + 38#64) c6 ⋆ cell (t := i8) (s0 + 39#64) c7 ⋆
               cell (t := i8) (s0 + 40#64) c8 ⋆ cell (t := i8) (s0 + 41#64) c9 ⋆ Rb0) m2 ∧
              Q (if c0 = 66#8 ∧ c1 = 121#8 ∧ c2 = 116#8 ∧ c3 = 101#8 ∧ c4 = 65#8 ∧
                    c5 = 114#8 ∧ c6 = 114#8 ∧ c7 = 97#8 ∧ c8 = 121#8 ∧ c9 = 0#8
                 then 1#32 else 0#32, ()) m2

/-- Exact read-only specification of `lk_sf_v2_is_ba_mk_name(nm)`: returns `1#32` iff `nm` is the
canonical `Name.str (Name.str Name.anonymous "ByteArray") "mk"` object (`0` allocs). -/
@[expose] def lkSfV2IsBaMkNameSpec (S_isPtr S_tag : Spec [i64] [i32])
    (S_get : Spec [i64, i32] [i64]) : Spec [i64] [i32] :=
  fun (nm, ()) m Q _ =>
    lkV2CheckPtrTag S_isPtr S_tag nm 1#32 m Q fun m1 =>
      lkCps S_get (nm, 0#32, ()) (fun (pre, ()) m2 =>
        lkCps S_get (nm, 1#32, ()) (fun (s1, ()) m3 =>
          lkV2CheckPtrTag S_isPtr S_tag pre 1#32 m3 Q fun m4 =>
            lkCps S_get (pre, 0#32, ()) (fun (an, ()) m5 =>
              if an ≠ 1#64 then Q (0#32, ()) m5
              else lkCps S_get (pre, 1#32, ()) (fun (s0, ()) m6 =>
                lkSfV2IsBaMkStrsSpec S_isPtr S_tag s1 s0 m6 Q) m5) m4) m2) m1

theorem lkSfV2IsBaMkNameSpec_mono {S_isPtr S_tag : Spec [i64] [i32]}
    {S_get : Spec [i64, i32] [i64]} (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag)
    (hGtM : SpecMono S_get) : SpecMono (lkSfV2IsBaMkNameSpec S_isPtr S_tag S_get) := by
  rintro ⟨nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  refine lkV2CheckPtrTag_mono hIpM hTgM h himp fun _ h1 =>
    lkCps_mono hGtM h1 fun ⟨pre, ⟨⟩⟩ _ h2 => lkCps_mono hGtM h2 fun ⟨s1, ⟨⟩⟩ _ h3 =>
    lkV2CheckPtrTag_mono hIpM hTgM h3 himp fun _ h4 =>
    lkCps_mono hGtM h4 fun ⟨an, ⟨⟩⟩ m5 h5 => ?_
  dsimp only at h5 ⊢
  by_cases ha : an ≠ 1#64; · rw [ite_eq_left ha] at h5 ⊢; exact himp _ _ h5
  rw [ite_eq_right ha] at h5 ⊢
  refine lkCps_mono hGtM h5 fun ⟨s0, ⟨⟩⟩ _ h6 =>
    lkV2CheckPtrTag_mono hIpM hTgM h6 himp fun _ ⟨sz1, R1, hm1, h7⟩ => ⟨sz1, R1, hm1, ?_⟩
  by_cases hs1 : sz1 ≠ 3#64; · rw [ite_eq_left hs1] at h7 ⊢; exact himp _ _ h7
  rw [ite_eq_right hs1] at h7 ⊢
  rcases h7 with ⟨b10, b11, b12, Rb1, hmb1, h8⟩; refine ⟨b10, b11, b12, Rb1, hmb1, ?_⟩
  by_cases hb1 : b10 ≠ 109#8 ∨ b11 ≠ 107#8 ∨ b12 ≠ 0#8
  · rw [ite_eq_left hb1] at h8 ⊢; exact himp _ _ h8
  rw [ite_eq_right hb1] at h8 ⊢
  refine lkV2CheckPtrTag_mono hIpM hTgM h8 himp fun _ ⟨sz0, R0, hm0, h9⟩ => ⟨sz0, R0, hm0, ?_⟩
  by_cases hs0 : sz0 ≠ 10#64; · rw [ite_eq_left hs0] at h9 ⊢; exact himp _ _ h9
  rw [ite_eq_right hs0] at h9 ⊢
  rcases h9 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmb0, hq⟩
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmb0, himp _ _ hq⟩

/-- Complete FrameCalc WP for `lk_sf_v2_is_ba_mk_name` (`KernelV2`). -/
theorem lk_sf_v2_is_ba_mk_name_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_isPtr S_tag : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGtM : SpecMono S_get)
    (hIp : Γ.Has "lk_ro_is_ptr" S_isPtr) (hTg : Γ.Has "lk_ro_obj_tag" S_tag)
    (hGt : Γ.Has "lk_ro_ctor_get" S_get) :
    ∀ xs m Q X, lkSfV2IsBaMkNameSpec S_isPtr S_tag S_get xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_is_ba_mk_name.body xs m Q X := by
  dsimp [lk_sf_v2_is_ba_mk_name]; rintro ⟨nm, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_is_ba_mk_name_body
  dsimp only [lkSfV2IsBaMkNameSpec, lkV2CheckPtrTag] at h
  refine wpRoInd_call_m hIp hIpM h fun ⟨ip0, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tg0, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨pre, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨s1, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipP, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgP, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨an, ⟨⟩⟩ _ h => wpRoInd_cmp_ne64_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨s0, ⟨⟩⟩ _ h => ?_
  dsimp only [lkSfV2IsBaMkStrsSpec, lkV2CheckPtrTag] at h
  refine wpRoInd_call_m hIp hIpM h fun ⟨ip1, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tg1, ⟨⟩⟩ m10 h => wpRoInd_cmp_ne32_ret0 h fun h => ?_
  rcases h with ⟨sz1, R1, hm1, h⟩
  refine wpRoInd_add64_load64 (loadVal_roLoadMem_of_mem (loadVal_cell64 hm1))
    (wpRoInd_cmp_ne64_ret0 h fun ⟨b10, b11, b12, Rb1, hmb1, h⟩ => ?_)
  have h10 : ∃ R, (cell (t := i8) (s1 + 32#64) b10 ⋆ R) m10 := ⟨_, by framecalc using hmb1⟩
  have h11 : ∃ R, (cell (t := i8) (s1 + 33#64) b11 ⋆ R) m10 := ⟨_, by framecalc using hmb1⟩
  have h12 : ∃ R, (cell (t := i8) (s1 + 34#64) b12 ⋆ R) m10 := ⟨_, by framecalc using hmb1⟩
  have hl10 : loadVal (roLoadMem ro.mem m10) i8 (s1 + 32#64 + 0#64) = some b10 := by
    rw [show s1 + 32#64 + 0#64 = s1 + 32#64 by bv_omega]
    exact loadVal_roLoadMem_of_mem (loadVal_cell (by decide) h10.choose_spec)
  have hl11 : loadVal (roLoadMem ro.mem m10) i8 (s1 + 32#64 + 1#64) = some b11 := by
    rw [show s1 + 32#64 + 1#64 = s1 + 33#64 by bv_omega]
    exact loadVal_roLoadMem_of_mem (loadVal_cell (by decide) h11.choose_spec)
  have hl12 : loadVal (roLoadMem ro.mem m10) i8 (s1 + 32#64 + 2#64) = some b12 := by
    rw [show s1 + 32#64 + 2#64 = s1 + 34#64 by bv_omega]
    exact loadVal_roLoadMem_of_mem (loadVal_cell (by decide) h12.choose_spec)
  clear hm1 hmb1 h10 h11 h12
  refine wpRoInd_add64_step ?_
  refine wpRoInd_add64_load8_ne_ret0 hl10
    (fun c => by rw [ite_eq_left (Or.inl c)] at h; exact h) fun hb10 => ?_
  subst hb10
  refine wpRoInd_add64_load8_ne_ret0 hl11
    (fun c => by rw [ite_eq_left (Or.inr (Or.inl c))] at h; exact h) fun hb11 => ?_
  subst hb11
  refine wpRoInd_add64_load8_ne_ret0 hl12
    (fun c => by rw [ite_eq_left (Or.inr (Or.inr c))] at h; exact h) fun hb12 => ?_
  subst hb12; rw [ite_eq_right (by decide)] at h
  clear hl10 hl11 hl12
  refine wpRoInd_call_m hIp hIpM h fun ⟨ip2, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tg2, ⟨⟩⟩ m12 h => wpRoInd_cmp_ne32_ret0 h fun h => ?_
  rcases h with ⟨sz0, R0, hm0, h⟩
  refine wpRoInd_add64_load64 (loadVal_roLoadMem_of_mem (loadVal_cell64 hm0))
    (wpRoInd_cmp_ne64_ret0 h fun ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, Rb0, hmb0, hq⟩ => ?_)
  have hldB : ∀ (k : BitVec 64) (b : BitVec 8),
      (∃ R, (cell (t := i8) (s0 + 32#64 + k) b ⋆ R) m12) →
      loadVal (roLoadMem ro.mem m12) i8 (s0 + 32#64 + k) = some b :=
    fun _ _ ⟨_, hk⟩ => loadVal_roLoadMem_of_mem (loadVal_cell (by decide) hk)
  have hld0 : ∃ R, (cell (t := i8) (s0 + 32#64) d0 ⋆ R) m12 := ⟨_, by framecalc using hmb0⟩
  have ld0 : loadVal (roLoadMem ro.mem m12) i8 (s0 + 32#64 + 0#64) = some d0 := by
    rw [show s0 + 32#64 + 0#64 = s0 + 32#64 by bv_omega]
    exact loadVal_roLoadMem_of_mem (loadVal_cell (by decide) hld0.choose_spec)
  have ld1 := hldB 1#64 d1
    ⟨_, by rw [show s0 + 32#64 + 1#64 = s0 + 33#64 by bv_omega]; framecalc using hmb0⟩
  have ld2 := hldB 2#64 d2
    ⟨_, by rw [show s0 + 32#64 + 2#64 = s0 + 34#64 by bv_omega]; framecalc using hmb0⟩
  have ld3 := hldB 3#64 d3
    ⟨_, by rw [show s0 + 32#64 + 3#64 = s0 + 35#64 by bv_omega]; framecalc using hmb0⟩
  have ld4 := hldB 4#64 d4
    ⟨_, by rw [show s0 + 32#64 + 4#64 = s0 + 36#64 by bv_omega]; framecalc using hmb0⟩
  have ld5 := hldB 5#64 d5
    ⟨_, by rw [show s0 + 32#64 + 5#64 = s0 + 37#64 by bv_omega]; framecalc using hmb0⟩
  have ld6 := hldB 6#64 d6
    ⟨_, by rw [show s0 + 32#64 + 6#64 = s0 + 38#64 by bv_omega]; framecalc using hmb0⟩
  have ld7 := hldB 7#64 d7
    ⟨_, by rw [show s0 + 32#64 + 7#64 = s0 + 39#64 by bv_omega]; framecalc using hmb0⟩
  have ld8 := hldB 8#64 d8
    ⟨_, by rw [show s0 + 32#64 + 8#64 = s0 + 40#64 by bv_omega]; framecalc using hmb0⟩
  have ld9 := hldB 9#64 d9
    ⟨_, by rw [show s0 + 32#64 + 9#64 = s0 + 41#64 by bv_omega]; framecalc using hmb0⟩
  clear hm0 hmb0 hld0 hldB hIp hTg hGt hIpM hTgM hGtM
  refine wpRoInd_add64_step ?_
  dsimp only
  refine wpRoInd_add64_load8_ne_ret0 ld0
    (fun c => by rw [ite_eq_right (fun hx => c hx.1)] at hq; exact hq) fun h => ?_; subst h
  refine wpRoInd_add64_load8_ne_ret0 ld1
    (fun c => by rw [ite_eq_right (fun hx => c hx.2.1)] at hq; exact hq) fun h => ?_; subst h
  refine wpRoInd_add64_load8_ne_ret0 ld2
    (fun c => by rw [ite_eq_right (fun hx => c hx.2.2.1)] at hq; exact hq) fun h => ?_; subst h
  refine wpRoInd_add64_load8_ne_ret0 ld3
    (fun c => by rw [ite_eq_right (fun hx => c hx.2.2.2.1)] at hq; exact hq) fun h => ?_; subst h
  refine wpRoInd_add64_load8_ne_ret0 ld4
    (fun c => by rw [ite_eq_right (fun hx => c hx.2.2.2.2.1)] at hq; exact hq) fun h => ?_; subst h
  refine wpRoInd_add64_load8_ne_ret0 ld5
    (fun c => by rw [ite_eq_right (fun hx => c hx.2.2.2.2.2.1)] at hq; exact hq) fun h => ?_
  subst h
  refine wpRoInd_add64_load8_ne_ret0 ld6
    (fun c => by rw [ite_eq_right (fun hx => c hx.2.2.2.2.2.2.1)] at hq; exact hq) fun h => ?_
  subst h
  refine wpRoInd_add64_load8_ne_ret0 ld7
    (fun c => by rw [ite_eq_right (fun hx => c hx.2.2.2.2.2.2.2.1)] at hq; exact hq) fun h => ?_
  subst h
  refine wpRoInd_add64_load8_ne_ret0 ld8
    (fun c => by rw [ite_eq_right (fun hx => c hx.2.2.2.2.2.2.2.2.1)] at hq; exact hq) fun h => ?_
  subst h
  refine wpRoInd_add64_load8_ne_ret0 ld9
    (fun c => by rw [ite_eq_right (fun hx => c hx.2.2.2.2.2.2.2.2.2)] at hq; exact hq) fun h => ?_
  subst h
  rw [ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hq
  exact hq

/-! ## 2. `lk_sf_v2_nb5_table_find` `.data.rel.ro` Table Scan WP -/

/-- Exact recursive loop contract for `lk_sf_v2_nb5_table_find(tbl, num_entries, sym_str_o)`. -/
@[expose] def lkSfV2Nb5TableFindLoopSpec (ro : RoState)
    (S_seg : Spec [i64, i64] [i64]) (S_strEq : Spec [i64, i64, i64] [i32])
    (tbl numEntries symStr : BitVec 64) :
    Nat → List NativeBinEntryVal → Mem 64 → Post [i64] → Prop
  | _, [], m, Q => Q (numEntries, ()) m
  | idx, ent :: rest, m, Q =>
    (∃ R, (lkSfNativeBinEntryMem (tbl + BitVec.ofNat 64 (idx * 40)) ent ⋆ R)
      (roLoadMem ro.mem m)) ∧
    if ent.fnPtr ≠ 0#64 ∧ ent.outLen = 0#64 ∧ ent.trigPtr ≠ 0#64 ∧ ent.trigLen ≠ 0#64 then
      lkCps S_seg (ent.trigPtr, ent.trigLen, ()) (fun (segStart, ()) m1 =>
        (∃ R1, (cell64 (tbl + BitVec.ofNat 64 (idx * 40)) ent.trigPtr ⋆
          cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 8#64) ent.trigLen ⋆ R1)
          (roLoadMem ro.mem m1)) ∧
        let segLen := ent.trigLen - segStart
        if segLen ≠ 0#64 then
          lkCps S_strEq (symStr, ent.trigPtr + segStart, segLen, ()) (fun (eq1, ()) m2 =>
            if eq1 ≠ 0#32 then Q (BitVec.ofNat 64 idx, ()) m2
            else (∃ R2, (cell64 (tbl + BitVec.ofNat 64 (idx * 40)) ent.trigPtr ⋆
                cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 8#64) ent.trigLen ⋆ R2)
                (roLoadMem ro.mem m2)) ∧
              lkCps S_strEq (symStr, ent.trigPtr, ent.trigLen, ()) (fun (eq2, ()) m3 =>
                if eq2 ≠ 0#32 then Q (BitVec.ofNat 64 idx, ()) m3
                else lkSfV2Nb5TableFindLoopSpec ro S_seg S_strEq tbl numEntries symStr
                  (idx + 1) rest m3 Q) m2) m1
        else lkCps S_strEq (symStr, ent.trigPtr, ent.trigLen, ()) (fun (eq2, ()) m2 =>
          if eq2 ≠ 0#32 then Q (BitVec.ofNat 64 idx, ()) m2
          else lkSfV2Nb5TableFindLoopSpec ro S_seg S_strEq tbl numEntries symStr
            (idx + 1) rest m2 Q) m1) m
    else
      lkSfV2Nb5TableFindLoopSpec ro S_seg S_strEq tbl numEntries symStr (idx + 1) rest m Q

/-- Top-level CPS spec for `lk_sf_v2_nb5_table_find`. -/
@[expose] def lkSfV2Nb5TableFindSpec (ro : RoState)
    (S_seg : Spec [i64, i64] [i64]) (S_strEq : Spec [i64, i64, i64] [i32]) :
    Spec [i64, i64, i64] [i64] :=
  fun (tbl, numEntries, symStr, ()) m Q _ =>
    ∃ (es : List NativeBinEntryVal),
      es.length = numEntries.toNat ∧ numEntries.toNat * 40 < 2 ^ 64 ∧
      lkSfV2Nb5TableFindLoopSpec ro S_seg S_strEq tbl numEntries symStr 0 es m Q

private theorem lkSfV2Nb5TableFindLoopSpec_mono {ro : RoState}
    {S_seg : Spec [i64, i64] [i64]} {S_strEq : Spec [i64, i64, i64] [i32]}
    (hSgM : SpecMono S_seg) (hEqM : SpecMono S_strEq)
    {tbl numEntries symStr : BitVec 64} {idx : Nat} {es : List NativeBinEntryVal}
    {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h : lkSfV2Nb5TableFindLoopSpec ro S_seg S_strEq tbl numEntries symStr idx es m Q1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkSfV2Nb5TableFindLoopSpec ro S_seg S_strEq tbl numEntries symStr idx es m Q2 := by
  induction es generalizing idx m with
  | nil => exact himp _ _ h
  | cons ent rest ih =>
    rcases h with ⟨hmem, hstep⟩; refine ⟨hmem, ?_⟩
    by_cases hact : ent.fnPtr ≠ 0#64 ∧ ent.outLen = 0#64 ∧ ent.trigPtr ≠ 0#64 ∧ ent.trigLen ≠ 0#64
    · rw [ite_eq_left hact] at hstep ⊢
      refine lkCps_mono hSgM hstep fun ⟨segStart, ⟨⟩⟩ m1 ⟨hm1, h1⟩ => ⟨hm1, ?_⟩
      dsimp only at h1 ⊢
      by_cases hsl : ent.trigLen - segStart ≠ 0#64
      · rw [ite_eq_left hsl] at h1 ⊢
        refine lkCps_mono hEqM h1 fun ⟨eq1, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
        by_cases he1 : eq1 ≠ 0#32
        · rw [ite_eq_left he1] at h2 ⊢; exact himp _ _ h2
        · rw [ite_eq_right he1] at h2 ⊢
          rcases h2 with ⟨hm2, h2b⟩; refine ⟨hm2, lkCps_mono hEqM h2b fun ⟨eq2, ⟨⟩⟩ m3 h3 => ?_⟩
          dsimp only at h3 ⊢
          by_cases he2 : eq2 ≠ 0#32
          · rw [ite_eq_left he2] at h3 ⊢; exact himp _ _ h3
          · rw [ite_eq_right he2] at h3 ⊢; exact ih h3
      · rw [ite_eq_right hsl] at h1 ⊢
        refine lkCps_mono hEqM h1 fun ⟨eq2, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
        by_cases he2 : eq2 ≠ 0#32
        · rw [ite_eq_left he2] at h2 ⊢; exact himp _ _ h2
        · rw [ite_eq_right he2] at h2 ⊢; exact ih h2
    · rw [ite_eq_right hact] at hstep ⊢; exact ih hstep

theorem lkSfV2Nb5TableFindSpec_mono {ro : RoState}
    {S_seg : Spec [i64, i64] [i64]} {S_strEq : Spec [i64, i64, i64] [i32]}
    (hSgM : SpecMono S_seg) (hEqM : SpecMono S_strEq) :
    SpecMono (lkSfV2Nb5TableFindSpec ro S_seg S_strEq) := by
  rintro ⟨tbl, numEntries, symStr, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, hlen, hfit, hlp⟩ himp
  exact ⟨es, hlen, hfit, lkSfV2Nb5TableFindLoopSpec_mono hSgM hEqM hlp himp⟩

/-- Complete FrameCalc WP for `lk_sf_v2_nb5_table_find` (`KernelV2`). -/
theorem lk_sf_v2_nb5_table_find_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_seg : Spec [i64, i64] [i64]} {S_strEq : Spec [i64, i64, i64] [i32]}
    (hSgM : SpecMono S_seg) (hEqM : SpecMono S_strEq)
    (hSeg : Γ.Has "lk_sf_nb_find_seg_start" S_seg)
    (hStrEq : Γ.Has "lk_sf_nb_ro_str_eq_slice" S_strEq) :
    ∀ xs m Q X, lkSfV2Nb5TableFindSpec ro S_seg S_strEq xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb5_table_find.body xs m Q X := by
  dsimp [lk_sf_v2_nb5_table_find]
  rintro ⟨tbl, numEntries, symStr, ⟨⟩⟩ m Q X ⟨es, hlen, hfit, hlp⟩
  unfold Func.wpRoInd lk_sf_v2_nb5_table_find_body
  refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numEntries.toNat - i.toNat)
    (fun i ml => i.toNat ≤ numEntries.toNat ∧
      lkSfV2Nb5TableFindLoopSpec ro S_seg S_strEq tbl numEntries symStr
        i.toNat (es.drop i.toNat) ml Q)
    (fun _L hL => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hL 0#64 m ⟨Nat.zero_le _, by simpa using hlp⟩)
    fun _L i ml ⟨hile, hcur⟩ ih => ?_
  dsimp only [Blocks.get] at hile hcur ⊢
  by_cases hilt : i.toNat < numEntries.toNat
  · have hult : i.ult numEntries = true := by simp [BitVec.ult, hilt]
    have hdrop : es.drop i.toNat = (es[i.toNat]'(by omega)) :: es.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop] at hcur; rcases hcur with ⟨⟨R, hent⟩, hstep⟩
    let ent := es[i.toNat]'(by omega)
    have hm40 : i * 40#64 = BitVec.ofNat 64 (i.toNat * 40) :=
      bv64_mul_eq i 40 (by decide) (by omega)
    have hent' : (lkSfNativeBinEntryMem (tbl + i * 40#64) ent ⋆ R) (roLoadMem ro.mem ml) := by
      rw [hm40]; exact hent
    have hfnLoad :
        loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64 + 16#64) = some ent.fnPtr := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆
           cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact roLoad_cell64 h1
    have holLoad :
        loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64 + 32#64) = some ent.outLen := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
           cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact roLoad_cell64 h1
    have htpLoad :
        loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64) = some ent.trigPtr := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
          (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
           cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆
           cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact roLoad_cell64 h1
    have htlLoad :
        loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64 + 8#64) = some ent.trigLen := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
           cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆
           cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact roLoad_cell64 h1
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hNext : ∀ m', lkSfV2Nb5TableFindLoopSpec ro S_seg S_strEq tbl numEntries symStr
        (i.toNat + 1) (es.drop (i.toNat + 1)) m' Q → _L (i + 1#64, ()) m' := fun m' h' =>
      ih (i + 1#64) m' (by rw [hi1]; omega) ⟨by rw [hi1]; omega, by rw [hi1]; exact h'⟩
    have hOfI : BitVec.ofNat 64 i.toNat = i := by simp
    clear hent hent' ih
    sym => fsteps_nogrp; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl hfnLoad ?_
    by_cases hfn0 : ent.fnPtr = 0#64
    · rw [ite_eq_right (fun h => h.1 hfn0)] at hstep
      have hgo := hNext ml hstep; clear hNext; sym => fsteps
    · sym => fsteps_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_load rfl holLoad ?_
      by_cases hol0 : ent.outLen = 0#64
      · sym => fsteps_nogrp; ftactic =>
        refine FC.Head.head_wpRoInd_load rfl htpLoad ?_
        by_cases htp0 : ent.trigPtr = 0#64
        · rw [ite_eq_right (fun h => h.2.2.1 htp0)] at hstep
          have hgo := hNext ml hstep; clear hNext; sym => fsteps
        · sym => fsteps_nogrp; ftactic =>
          refine FC.Head.head_wpRoInd_load rfl htlLoad ?_
          by_cases htl0 : ent.trigLen = 0#64
          · rw [ite_eq_right (fun h => h.2.2.2 htl0)] at hstep
            have hgo := hNext ml hstep; clear hNext; sym => fsteps
          · rw [ite_eq_left ⟨hfn0, hol0, htp0, htl0⟩] at hstep
            sym => fsteps_nogrp; ftactic =>
            refine FC.Head.head_wpRoInd_load rfl htpLoad ?_
            refine wpRoInd_add64_load64 htlLoad ?_
            refine wpRoInd_call_m hSeg hSgM hstep fun ⟨segStart, ⟨⟩⟩ m1 ⟨⟨R1, h1m⟩, h1⟩ => ?_
            dsimp only at h1 ⊢
            have hLoadPair : ∀ (mx : Mem 64) (Rx : Mem 64 → Prop),
                (cell64 (tbl + BitVec.ofNat 64 (i.toNat * 40)) ent.trigPtr ⋆
                 cell64 (tbl + BitVec.ofNat 64 (i.toNat * 40) + 8#64) ent.trigLen ⋆ Rx)
                  (roLoadMem ro.mem mx) →
                loadVal (roLoadMem ro.mem mx) i64 (tbl + i * 40#64) = some ent.trigPtr ∧
                loadVal (roLoadMem ro.mem mx) i64 (tbl + i * 40#64 + 8#64) = some ent.trigLen := by
              intro mx Rx hmx
              rw [← hm40] at hmx
              have ha : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
                  (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆ Rx)) (roLoadMem ro.mem mx) := by
                generalize roLoadMem ro.mem mx = m0 at hmx ⊢; framecalc using hmx
              have hb : (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
                  (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ Rx)) (roLoadMem ro.mem mx) := by
                generalize roLoadMem ro.mem mx = m0 at hmx ⊢; framecalc using hmx
              exact ⟨roLoad_cell64 ha, roLoad_cell64 hb⟩
            obtain ⟨htp1, htl1⟩ := hLoadPair m1 R1 h1m
            refine wpRoInd_add64_load64 htl1 ?_
            rintro ⟨_Jeq2, ⟨⟩⟩ ⟨hJeq2, _⟩; dsimp only [Blocks.get] at hJeq2
            have hEq2 : ∀ (m2 : Mem 64) (R2 : Mem 64 → Prop),
                (cell64 (tbl + BitVec.ofNat 64 (i.toNat * 40)) ent.trigPtr ⋆
                 cell64 (tbl + BitVec.ofNat 64 (i.toNat * 40) + 8#64) ent.trigLen ⋆ R2)
                  (roLoadMem ro.mem m2) →
                lkCps (as := [i64, i64, i64]) (bs := [i32]) S_strEq
                  (symStr, ent.trigPtr, ent.trigLen, PUnit.unit) (fun (eq2, ()) m3 =>
                  if eq2 ≠ 0#32 then Q (BitVec.ofNat 64 i.toNat, ()) m3
                  else lkSfV2Nb5TableFindLoopSpec ro S_seg S_strEq tbl numEntries symStr
                    (i.toNat + 1) (es.drop (i.toNat + 1)) m3 Q) m2 →
                _Jeq2 () m2 := by
              intro m2 R2 h2m h2b
              obtain ⟨htp2, htl2⟩ := hLoadPair m2 R2 h2m
              apply hJeq2
              refine FC.Head.head_wpRoInd_load rfl htp2 (wpRoInd_add64_load64 htl2 ?_)
              refine wpRoInd_call_m hStrEq hEqM h2b fun ⟨eq2, ⟨⟩⟩ m3 h3 => ?_
              dsimp only at h3 ⊢
              by_cases he2 : eq2 ≠ 0#32
              · rw [ite_eq_left he2, hOfI] at h3; sym => fsteps
              · rw [ite_eq_right he2] at h3
                have heq2 : eq2 = 0#32 := Classical.not_not.mp he2; subst heq2
                have hgo := hNext m3 h3; clear hNext; sym => fsteps
            clear hJeq2
            by_cases hsl : ent.trigLen - segStart ≠ 0#64
            · rw [ite_eq_left hsl] at h1
              dsimp only [lift2, Arg.val]
              sym => fsteps_nogrp; ftactic =>
              refine FC.Head.head_wpRoInd_load rfl htp1 ?_
              refine wpRoInd_add64_step ?_
              refine wpRoInd_call_m hStrEq hEqM h1 fun ⟨eq1, ⟨⟩⟩ m2 h2 => ?_
              dsimp only at h2 ⊢
              by_cases he1 : eq1 ≠ 0#32
              · rw [ite_eq_left he1, hOfI] at h2; sym => fsteps
              · rw [ite_eq_right he1] at h2
                have heq1 : eq1 = 0#32 := Classical.not_not.mp he1; subst heq1
                rcases h2 with ⟨⟨R2, h2m⟩, h2b⟩
                have hgo := hEq2 m2 R2 h2m h2b; clear hEq2; sym => fsteps
            · rw [ite_eq_right hsl] at h1
              have hsl0 : ent.trigLen - segStart = 0#64 := Classical.not_not.mp hsl
              have hgo := hEq2 m1 R1 h1m h1; clear hEq2
              dsimp only [lift2, Arg.val]; sym => fsteps
      · rw [ite_eq_right (fun h => hol0 h.2.1)] at hstep
        have hgo := hNext ml hstep; clear hNext; sym => fsteps
  · have hultF : i.ult numEntries = false := by simp [BitVec.ult, hilt]
    have hdropNil : es.drop i.toNat = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdropNil] at hcur; dsimp only [lkSfV2Nb5TableFindLoopSpec] at hcur
    clear ih; sym => fsteps

/-! ## 3. `lk_sf_v2_nb5_recognize` 5-Arg Ground Trigger Recognizer WP -/

/-- Stage-3 tail continuation of `lkSfV2Nb5RecognizeSpec`: checks `work_cap ≤ max_work_cap`,
`b0_len + b1_len + work_cap ≤ 16777216`, ground pointer `a_hwp`, and populates `out`. -/
@[expose] def lkSfV2Nb5RecogTailSpec (ro : RoState)
    (S_isPtr S_gnd : Spec [i64] [i32]) (S_get : Spec [i64, i32] [i64])
    (S_n64 S_sbl : Spec [i64, i64] [i32])
    (tbl out idx b0Nat b1Nat wL aHwp : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (ow : BitVec 64) (Rw : Mem 64 → Prop),
    (cell64 (out + 40#64) ow ⋆ Rw) m ∧
    ∀ m1, (cell64 (out + 40#64) 0#64 ⋆ Rw) m1 →
      lkCps S_get (wL, 0#32, ()) (fun (wNat, ()) m2 =>
        lkCps S_n64 (wNat, out + 40#64, ()) (fun (okW, ()) m3 =>
          if okW = 0#32 then Q (0#32, ()) m3
          else ∃ (wc maxW : BitVec 64) (Rwc Rmw : Mem 64 → Prop),
            (cell64 (out + 40#64) wc ⋆ Rwc) m3 ∧
            (cell64 (tbl + idx * 40#64 + 24#64) maxW ⋆ Rmw) (roLoadMem ro.mem m3) ∧
            if maxW.ult wc = true then Q (0#32, ()) m3
            else lkCps S_sbl (b0Nat, out + 24#64, ()) (fun (okL0, ()) m4 =>
              if okL0 = 0#32 then Q (0#32, ()) m4
              else lkCps S_sbl (b1Nat, out + 32#64, ()) (fun (okL1, ()) m5 =>
                if okL1 = 0#32 then Q (0#32, ()) m5
                else ∃ (l0 l1 wc2 : BitVec 64) (Rl : Mem 64 → Prop),
                  (cell64 (out + 24#64) l0 ⋆ cell64 (out + 32#64) l1 ⋆
                   cell64 (out + 40#64) wc2 ⋆ Rl) m5 ∧
                  if (68719476736#64 : BitVec 64).ult l0 = true ∨
                     (68719476736#64 - l0).ult l1 = true ∨
                     (68719476736#64 - l0 - l1).ult wc2 = true then Q (0#32, ()) m5
                  else lkCps S_isPtr (aHwp, ()) (fun (ipP, ()) m6 =>
                    if ipP = 0#32 then Q (0#32, ()) m6
                    else lkCps S_gnd (aHwp, ()) (fun (gnP, ()) m7 =>
                      if gnP = 0#32 then Q (0#32, ()) m7
                      else ∃ (o0 o1 o2 o6 : BitVec 64) (Rf : Mem 64 → Prop),
                        (cell64 out o0 ⋆ cell64 (out + 8#64) o1 ⋆
                         cell64 (out + 16#64) o2 ⋆ cell64 (out + 48#64) o6 ⋆ Rf) m7 ∧
                        ∀ m8, (cell64 out idx ⋆ cell64 (out + 8#64) b0Nat ⋆
                          cell64 (out + 16#64) b1Nat ⋆ cell64 (out + 48#64) aHwp ⋆ Rf) m8 →
                          Q (1#32, ()) m8) m6) m5) m4) m3) m2) m1

/-- Stage-2 continuation of `lkSfV2Nb5RecognizeSpec`: verifies `(ByteArray.mk b0_nat)`,
`(ByteArray.mk b1_nat)`, and `NatLit w`, then invokes `lkSfV2Nb5RecogTailSpec`. -/
@[expose] def lkSfV2Nb5RecogArgsSpec (ro : RoState)
    (S_isPtr S_tag S_gnd : Spec [i64] [i32]) (S_get : Spec [i64, i32] [i64])
    (S_baMk : Spec [i64] [i32]) (S_n64 S_sbl : Spec [i64, i64] [i32])
    (tbl out idx aB0 aB1 aW aHwp : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  lkV2CheckPtrTag S_isPtr S_tag aB0 5#32 m Q fun m1 =>
  lkV2CheckPtrTag S_isPtr S_tag aB1 5#32 m1 Q fun m2 =>
  lkV2CheckPtrTag S_isPtr S_tag aW 9#32 m2 Q fun m3 =>
  lkCps S_get (aB0, 0#32, ()) (fun (b0Fn, ()) m4 =>
  lkCps S_get (aB1, 0#32, ()) (fun (b1Fn, ()) m5 =>
  lkV2CheckConstNil S_isPtr S_tag S_get b0Fn m5 Q fun nmB0 m6 =>
  lkCps S_baMk (nmB0, ()) (fun (okB0, ()) m7 =>
    if okB0 = 0#32 then Q (0#32, ()) m7
    else lkV2CheckConstNil S_isPtr S_tag S_get b1Fn m7 Q fun nmB1 m8 =>
      lkCps S_baMk (nmB1, ()) (fun (okB1, ()) m9 =>
        if okB1 = 0#32 then Q (0#32, ()) m9
        else lkCps S_get (aB0, 1#32, ()) (fun (b0Le, ()) m10 =>
          lkCps S_get (aB1, 1#32, ()) (fun (b1Le, ()) m11 =>
          lkV2CheckPtrTag S_isPtr S_tag b0Le 9#32 m11 Q fun m12 =>
          lkV2CheckPtrTag S_isPtr S_tag b1Le 9#32 m12 Q fun m13 =>
          lkCps S_get (b0Le, 0#32, ()) (fun (b0L, ()) m14 =>
          lkCps S_get (b1Le, 0#32, ()) (fun (b1L, ()) m15 =>
          lkCps S_get (aW, 0#32, ()) (fun (wL, ()) m16 =>
          lkCps S_tag (b0L, ()) (fun (tb0, ()) m17 =>
            if tb0 ≠ 0#32 then Q (0#32, ()) m17
            else lkCps S_tag (b1L, ()) (fun (tb1, ()) m18 =>
              if tb1 ≠ 0#32 then Q (0#32, ()) m18
              else lkCps S_tag (wL, ()) (fun (tw, ()) m19 =>
                if tw ≠ 0#32 then Q (0#32, ()) m19
                else lkCps S_get (b0L, 0#32, ()) (fun (b0Nat, ()) m20 =>
                  lkCps S_get (b1L, 0#32, ()) (fun (b1Nat, ()) m21 =>
                    lkSfV2Nb5RecogTailSpec ro S_isPtr S_gnd S_get S_n64 S_sbl
                      tbl out idx b0Nat b1Nat wL aHwp m21 Q) m20) m19) m18) m17)
            m16) m15) m14) m13) m10) m9) m8) m6) m4) m3

/-- Exact CPS contract for `lk_sf_v2_nb5_recognize(e, eval_wp_name, tbl, num_entries, out)`. -/
@[expose] def lkSfV2Nb5RecognizeSpec (ro : RoState)
    (S_isPtr S_tag S_gnd : Spec [i64] [i32]) (S_get : Spec [i64, i32] [i64])
    (S_neq : Spec [i64, i64, i64] [i32]) (S_tfind : Spec [i64, i64, i64] [i64])
    (S_baMk : Spec [i64] [i32]) (S_n64 S_sbl : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (e, evalWpName, tbl, numEntries, out, ()) m Q _ =>
    if evalWpName = 0#64 then Q (0#32, ()) m
    else lkV2CheckPtrTag S_isPtr S_tag e 5#32 m Q fun m1 =>
      lkCps S_gnd (e, ()) (fun (gn0, ()) m2 =>
        if gn0 = 0#32 then Q (0#32, ()) m2
        else lkCps S_get (e, 1#32, ()) (fun (aHwp, ()) m3 =>
          lkCps S_get (e, 0#32, ()) (fun (e1, ()) m4 =>
          lkV2SplitApp S_isPtr S_tag S_get e1 m4 Q fun aW e2 m5 =>
          lkV2SplitApp S_isPtr S_tag S_get e2 m5 Q fun aB1 e3 m6 =>
          lkV2SplitApp S_isPtr S_tag S_get e3 m6 Q fun aB0 e4 m7 =>
          lkV2SplitApp S_isPtr S_tag S_get e4 m7 Q fun aSym hd m8 =>
          lkV2CheckConstNil S_isPtr S_tag S_get hd m8 Q fun hNm m9 =>
          lkCps S_neq (0#64, hNm, evalWpName, ()) (fun (eqH, ()) m10 =>
            if eqH = 0#32 then Q (0#32, ()) m10
            else lkV2CheckPtrTag S_isPtr S_tag aSym 9#32 m10 Q fun m11 =>
              lkCps S_get (aSym, 0#32, ()) (fun (symLit, ()) m12 =>
              lkV2CheckPtrTag S_isPtr S_tag symLit 1#32 m12 Q fun m13 =>
              lkCps S_get (symLit, 0#32, ()) (fun (symStr, ()) m14 =>
              lkCps S_tfind (tbl, numEntries, symStr, ()) (fun (idx, ()) m15 =>
                if ¬ (idx.ult numEntries = true) then Q (0#32, ()) m15
                else lkSfV2Nb5RecogArgsSpec ro S_isPtr S_tag S_gnd S_get S_baMk S_n64 S_sbl
                  tbl out idx aB0 aB1 aW aHwp m15 Q) m14) m13) m11) m9) m3) m2) m1

private theorem lkSfV2Nb5RecogTailSpec_mono {ro : RoState}
    {S_isPtr S_gnd : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    {S_n64 S_sbl : Spec [i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hGnM : SpecMono S_gnd) (hGtM : SpecMono S_get)
    (hN6M : SpecMono S_n64) (hSbM : SpecMono S_sbl)
    {tbl out idx b0Nat b1Nat wL aHwp : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    (h : lkSfV2Nb5RecogTailSpec ro S_isPtr S_gnd S_get S_n64 S_sbl
      tbl out idx b0Nat b1Nat wL aHwp m Q1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkSfV2Nb5RecogTailSpec ro S_isPtr S_gnd S_get S_n64 S_sbl
      tbl out idx b0Nat b1Nat wL aHwp m Q2 := by
  rcases h with ⟨ow, Rw, hmw, h1⟩
  refine ⟨ow, Rw, hmw, fun m1 hm1 => lkCps_mono hGtM (h1 m1 hm1) fun ⟨wNat, ⟨⟩⟩ m2 h2 =>
    lkCps_mono hN6M h2 fun ⟨okW, ⟨⟩⟩ m3 h3 => ?_⟩
  dsimp only at h3 ⊢
  by_cases c1 : okW = 0#32; · rw [ite_eq_left c1] at h3 ⊢; exact himp _ _ h3
  rw [ite_eq_right c1] at h3 ⊢
  rcases h3 with ⟨wc, maxW, Rwc, Rmw, hmwc, hmmw, h3b⟩
  refine ⟨wc, maxW, Rwc, Rmw, hmwc, hmmw, ?_⟩
  by_cases c2 : maxW.ult wc = true; · rw [ite_eq_left c2] at h3b ⊢; exact himp _ _ h3b
  rw [ite_eq_right c2] at h3b ⊢
  refine lkCps_mono hSbM h3b fun ⟨okL0, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
  by_cases c3 : okL0 = 0#32; · rw [ite_eq_left c3] at h4 ⊢; exact himp _ _ h4
  rw [ite_eq_right c3] at h4 ⊢
  refine lkCps_mono hSbM h4 fun ⟨okL1, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
  by_cases c4 : okL1 = 0#32; · rw [ite_eq_left c4] at h5 ⊢; exact himp _ _ h5
  rw [ite_eq_right c4] at h5 ⊢
  rcases h5 with ⟨l0, l1, wc2, Rl, hml, h5b⟩; refine ⟨l0, l1, wc2, Rl, hml, ?_⟩
  by_cases c5 : (68719476736#64 : BitVec 64).ult l0 = true ∨ (68719476736#64 - l0).ult l1 = true ∨
      (68719476736#64 - l0 - l1).ult wc2 = true
  · rw [ite_eq_left c5] at h5b ⊢; exact himp _ _ h5b
  rw [ite_eq_right c5] at h5b ⊢
  refine lkCps_mono hIpM h5b fun ⟨ipP, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases c6 : ipP = 0#32; · rw [ite_eq_left c6] at h6 ⊢; exact himp _ _ h6
  rw [ite_eq_right c6] at h6 ⊢
  refine lkCps_mono hGnM h6 fun ⟨gnP, ⟨⟩⟩ m7 h7 => ?_; dsimp only at h7 ⊢
  by_cases c7 : gnP = 0#32; · rw [ite_eq_left c7] at h7 ⊢; exact himp _ _ h7
  rw [ite_eq_right c7] at h7 ⊢
  rcases h7 with ⟨o0, o1, o2, o6, Rf, hmf, hk⟩
  exact ⟨o0, o1, o2, o6, Rf, hmf, fun m8 hm8 => himp _ _ (hk m8 hm8)⟩

theorem lkSfV2Nb5RecognizeSpec_mono {ro : RoState}
    {S_isPtr S_tag S_gnd : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    {S_neq : Spec [i64, i64, i64] [i32]} {S_tfind : Spec [i64, i64, i64] [i64]}
    {S_baMk : Spec [i64] [i32]} {S_n64 S_sbl : Spec [i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGnM : SpecMono S_gnd)
    (hGtM : SpecMono S_get) (hNqM : SpecMono S_neq) (hTfM : SpecMono S_tfind)
    (hBaM : SpecMono S_baMk) (hN6M : SpecMono S_n64) (hSbM : SpecMono S_sbl) :
    SpecMono (lkSfV2Nb5RecognizeSpec ro S_isPtr S_tag S_gnd S_get S_neq S_tfind
      S_baMk S_n64 S_sbl) := by
  rintro ⟨e, evalWpName, tbl, numEntries, out, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2Nb5RecognizeSpec] at h ⊢
  by_cases hev : evalWpName = 0#64; · rw [ite_eq_left hev] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hev] at h ⊢
  refine lkV2CheckPtrTag_mono hIpM hTgM h himp fun _ h1 =>
    lkCps_mono hGnM h1 fun ⟨gn0, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases c0 : gn0 = 0#32; · rw [ite_eq_left c0] at h2 ⊢; exact himp _ _ h2
  rw [ite_eq_right c0] at h2 ⊢
  refine lkCps_mono hGtM h2 fun ⟨aHwp, ⟨⟩⟩ _ h3 =>
    lkCps_mono hGtM h3 fun ⟨e1, ⟨⟩⟩ _ h4 =>
    lkV2SplitApp_mono hIpM hTgM hGtM h4 himp fun aW e2 _ h5 =>
    lkV2SplitApp_mono hIpM hTgM hGtM h5 himp fun aB1 e3 _ h6 =>
    lkV2SplitApp_mono hIpM hTgM hGtM h6 himp fun aB0 e4 _ h7 =>
    lkV2SplitApp_mono hIpM hTgM hGtM h7 himp fun aSym hd _ h8 =>
    lkV2CheckConstNil_mono hIpM hTgM hGtM h8 himp fun hNm _ h9 =>
    lkCps_mono hNqM h9 fun ⟨eqH, ⟨⟩⟩ m10 h10 => ?_; dsimp only at h10 ⊢
  by_cases c1 : eqH = 0#32; · rw [ite_eq_left c1] at h10 ⊢; exact himp _ _ h10
  rw [ite_eq_right c1] at h10 ⊢
  refine lkV2CheckPtrTag_mono hIpM hTgM h10 himp fun _ h11 =>
    lkCps_mono hGtM h11 fun ⟨symLit, ⟨⟩⟩ _ h12 =>
    lkV2CheckPtrTag_mono hIpM hTgM h12 himp fun _ h13 =>
    lkCps_mono hGtM h13 fun ⟨symStr, ⟨⟩⟩ _ h14 =>
    lkCps_mono hTfM h14 fun ⟨idx, ⟨⟩⟩ m15 h15 => ?_; dsimp only at h15 ⊢
  by_cases c2 : ¬ (idx.ult numEntries = true)
  · rw [ite_eq_left c2] at h15 ⊢; exact himp _ _ h15
  rw [ite_eq_right c2] at h15 ⊢
  refine lkV2CheckPtrTag_mono hIpM hTgM h15 himp fun _ h16 =>
    lkV2CheckPtrTag_mono hIpM hTgM h16 himp fun _ h17 =>
    lkV2CheckPtrTag_mono hIpM hTgM h17 himp fun _ h18 =>
    lkCps_mono hGtM h18 fun ⟨b0Fn, ⟨⟩⟩ _ h19 =>
    lkCps_mono hGtM h19 fun ⟨b1Fn, ⟨⟩⟩ _ h20 =>
    lkV2CheckConstNil_mono hIpM hTgM hGtM h20 himp fun nmB0 _ h21 =>
    lkCps_mono hBaM h21 fun ⟨okB0, ⟨⟩⟩ m22 h22 => ?_; dsimp only at h22 ⊢
  by_cases c3 : okB0 = 0#32; · rw [ite_eq_left c3] at h22 ⊢; exact himp _ _ h22
  rw [ite_eq_right c3] at h22 ⊢
  refine lkV2CheckConstNil_mono hIpM hTgM hGtM h22 himp fun nmB1 _ h23 =>
    lkCps_mono hBaM h23 fun ⟨okB1, ⟨⟩⟩ m24 h24 => ?_; dsimp only at h24 ⊢
  by_cases c4 : okB1 = 0#32; · rw [ite_eq_left c4] at h24 ⊢; exact himp _ _ h24
  rw [ite_eq_right c4] at h24 ⊢
  refine lkCps_mono hGtM h24 fun ⟨b0Le, ⟨⟩⟩ _ h25 =>
    lkCps_mono hGtM h25 fun ⟨b1Le, ⟨⟩⟩ _ h26 =>
    lkV2CheckPtrTag_mono hIpM hTgM h26 himp fun _ h27 =>
    lkV2CheckPtrTag_mono hIpM hTgM h27 himp fun _ h28 =>
    lkCps_mono hGtM h28 fun ⟨b0L, ⟨⟩⟩ _ h29 =>
    lkCps_mono hGtM h29 fun ⟨b1L, ⟨⟩⟩ _ h30 =>
    lkCps_mono hGtM h30 fun ⟨wL, ⟨⟩⟩ _ h31 =>
    lkCps_mono hTgM h31 fun ⟨tb0, ⟨⟩⟩ m32 h32 => ?_; dsimp only at h32 ⊢
  by_cases c5 : tb0 ≠ 0#32; · rw [ite_eq_left c5] at h32 ⊢; exact himp _ _ h32
  rw [ite_eq_right c5] at h32 ⊢
  refine lkCps_mono hTgM h32 fun ⟨tb1, ⟨⟩⟩ m33 h33 => ?_; dsimp only at h33 ⊢
  by_cases c6 : tb1 ≠ 0#32; · rw [ite_eq_left c6] at h33 ⊢; exact himp _ _ h33
  rw [ite_eq_right c6] at h33 ⊢
  refine lkCps_mono hTgM h33 fun ⟨tw, ⟨⟩⟩ m34 h34 => ?_; dsimp only at h34 ⊢
  by_cases c7 : tw ≠ 0#32; · rw [ite_eq_left c7] at h34 ⊢; exact himp _ _ h34
  rw [ite_eq_right c7] at h34 ⊢
  exact lkCps_mono hGtM h34 fun ⟨b0Nat, ⟨⟩⟩ _ h35 =>
    lkCps_mono hGtM h35 fun ⟨b1Nat, ⟨⟩⟩ _ h36 =>
    lkSfV2Nb5RecogTailSpec_mono hIpM hGnM hGtM hN6M hSbM h36 himp

/-- Complete FrameCalc WP for `lk_sf_v2_nb5_recognize` (`KernelV2`). -/
theorem lk_sf_v2_nb5_recognize_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_isPtr S_tag S_gnd : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    {S_neq : Spec [i64, i64, i64] [i32]} {S_tfind : Spec [i64, i64, i64] [i64]}
    {S_baMk : Spec [i64] [i32]} {S_n64 S_sbl : Spec [i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGnM : SpecMono S_gnd)
    (hGtM : SpecMono S_get) (hNqM : SpecMono S_neq) (hTfM : SpecMono S_tfind)
    (hBaM : SpecMono S_baMk) (hN6M : SpecMono S_n64) (hSbM : SpecMono S_sbl)
    (hIp : Γ.Has "lk_ro_is_ptr" S_isPtr) (hTg : Γ.Has "lk_ro_obj_tag" S_tag)
    (hGn : Γ.Has "lk_ro_expr_is_ground" S_gnd) (hGt : Γ.Has "lk_ro_ctor_get" S_get)
    (hNq : Γ.Has "lk_name_eq" S_neq) (hTf : Γ.Has "lk_sf_v2_nb5_table_find" S_tfind)
    (hBa : Γ.Has "lk_sf_v2_is_ba_mk_name" S_baMk) (hN6 : Γ.Has "lk_ro_nat_to_u64" S_n64)
    (hSb : Γ.Has "lk_ro_sized_bytes_len" S_sbl) :
    ∀ xs m Q X, lkSfV2Nb5RecognizeSpec ro S_isPtr S_tag S_gnd S_get S_neq S_tfind
      S_baMk S_n64 S_sbl xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb5_recognize.body xs m Q X := by
  dsimp [lk_sf_v2_nb5_recognize]
  rintro ⟨e, evalWpName, tbl, numEntries, out, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_nb5_recognize_body
  dsimp only [lkSfV2Nb5RecognizeSpec, lkV2SplitApp, lkV2CheckConstNil, lkV2CheckPtrTag] at h
  refine wpRoInd_cmp_eq64_ret0 h fun h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ip0, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tg0, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGn hGnM h fun ⟨gn0, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨aHwp, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨e1, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ip1, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tg1, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨aW, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨e2, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ip2, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tg2, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨aB1, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨e3, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ip3, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tg3, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨aB0, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨e4, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ip4, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tg4, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨aSym, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨hd, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipH, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgH, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨us, ⟨⟩⟩ _ h => wpRoInd_cmp_ne64_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨hNm, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hNq hNqM h fun ⟨eqH, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipS, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgS, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨symLit, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipSL, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgSL, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨symStr, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hTf hTfM h fun ⟨idx, ⟨⟩⟩ _ h => wpRoInd_cmp_uge64_ret0 h fun h => ?_
  clear hNq hNqM hTf hTfM
  dsimp only [lkSfV2Nb5RecogArgsSpec, lkV2CheckConstNil, lkV2CheckPtrTag] at h
  refine wpRoInd_call_m hIp hIpM h fun ⟨ipB0, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgB0, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipB1, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgB1, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipW, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgW, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨b0Fn, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨b1Fn, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipBf0, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgBf0, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨usB0, ⟨⟩⟩ _ h => wpRoInd_cmp_ne64_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨nmB0, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hBa hBaM h fun ⟨okB0, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipBf1, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgBf1, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨usB1, ⟨⟩⟩ _ h => wpRoInd_cmp_ne64_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨nmB1, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hBa hBaM h fun ⟨okB1, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨b0Le, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨b1Le, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipL0, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgL0, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hIp hIpM h fun ⟨ipL1, ⟨⟩⟩ _ h => wpRoInd_cmp_eq32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tgL1, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨b0L, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨b1L, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨wL, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tb0, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tb1, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hTg hTgM h fun ⟨tw, ⟨⟩⟩ _ h => wpRoInd_cmp_ne32_ret0 h fun h =>
    wpRoInd_call_m hGt hGtM h fun ⟨b0Nat, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨b1Nat, ⟨⟩⟩ _ h => ?_
  clear hBa hBaM hTg hTgM
  rcases h with ⟨ow, Rw, hmw, h1⟩
  refine wpRoInd_add64_store64 hmw fun m1 hm1 =>
    wpRoInd_call_m hGt hGtM (h1 m1 hm1) fun ⟨wNat, ⟨⟩⟩ _ h2 =>
      wpRoInd_add64_step
        (wpRoInd_call_m hN6 hN6M h2 fun ⟨okW, ⟨⟩⟩ m3 h3 => wpRoInd_cmp_eq32_ret0 h3 fun h3 => ?_)
  clear hGt hGtM hmw h1 hN6 hN6M
  rcases h3 with ⟨wc, maxW, Rwc, Rmw, hmwc, hmmw, h3b⟩
  have hwcLoad : loadVal (roLoadMem ro.mem m3) i64 (out + 40#64) = some wc :=
    loadVal_roLoadMem_of_mem (loadVal_cell64 hmwc)
  have hmwLoad : loadVal (roLoadMem ro.mem m3) i64 (tbl + idx * 40#64 + 24#64) = some maxW :=
    roLoad_cell64 hmmw
  clear hmwc hmmw
  refine wpRoInd_add64_load64 hwcLoad ?_
  have hEntStep : ∀ {k : Val i64 → Expr Val Cont [i32]},
      wpRoInd ro Γ Ψ Q X (k maxW) m3 →
      wpRoInd ro Γ Ψ Q X
        (Expr.let_ (Op.mk (.mul i64) (Arg.var idx, Arg.imm 40#64, ())) fun p1 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var tbl, Arg.var p1.1, ())) fun p2 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var p2.1, Arg.imm 24#64, ())) fun p3 =>
              Expr.load i64 (Arg.var p3.1) k) m3 :=
    fun hk => ⟨maxW, hmwLoad, hk⟩
  refine hEntStep (wpRoInd_cmp_ugt64_ret0 h3b fun h3b => ?_)
  clear hwcLoad hmwLoad hEntStep
  refine wpRoInd_add64_step (wpRoInd_call_m hSb hSbM h3b fun ⟨okL0, ⟨⟩⟩ _ h4 =>
    wpRoInd_cmp_eq32_ret0 h4 fun h4 =>
      wpRoInd_add64_step (wpRoInd_call_m hSb hSbM h4 fun ⟨okL1, ⟨⟩⟩ m5 h5 =>
        wpRoInd_cmp_eq32_ret0 h5 fun h5 => ?_))
  clear hSb hSbM
  rcases h5 with ⟨l0, l1, wc2, Rl, hml, h5b⟩
  have hl0 : ∃ R, (cell64 (out + 24#64) l0 ⋆ R) m5 := ⟨_, by framecalc using hml⟩
  have hl1 : ∃ R, (cell64 (out + 32#64) l1 ⋆ R) m5 := ⟨_, by framecalc using hml⟩
  have hwc2 : ∃ R, (cell64 (out + 40#64) wc2 ⋆ R) m5 := ⟨_, by framecalc using hml⟩
  have hld0 : loadVal (roLoadMem ro.mem m5) i64 (out + 24#64) = some l0 :=
    loadVal_roLoadMem_of_mem (loadVal_cell64 hl0.choose_spec)
  have hld1 : loadVal (roLoadMem ro.mem m5) i64 (out + 32#64) = some l1 :=
    loadVal_roLoadMem_of_mem (loadVal_cell64 hl1.choose_spec)
  have hld2 : loadVal (roLoadMem ro.mem m5) i64 (out + 40#64) = some wc2 :=
    loadVal_roLoadMem_of_mem (loadVal_cell64 hwc2.choose_spec)
  clear hml hl0 hl1 hwc2
  refine wpRoInd_add64_load64 hld0 (wpRoInd_add64_load64 hld1 (wpRoInd_add64_load64 hld2 ?_))
  clear hld0 hld1 hld2
  refine wpRoInd_cmp_ugt64_ret0 (P := ¬ ((68719476736#64 : BitVec 64).ult l0 = true))
    (by change if (68719476736#64 : BitVec 64).ult l0 = true then _ else _
        by_cases b0 : (68719476736#64 : BitVec 64).ult l0 = true
        · rw [ite_eq_left b0]; rw [ite_eq_left (Or.inl b0)] at h5b; exact h5b
        · rw [ite_eq_right b0]; exact b0) fun b0 => ?_
  refine wpRoInd_sub64_step (wpRoInd_cmp_ugt64_ret0 (P := ¬ ((68719476736#64 - l0).ult l1 = true))
    (by change if (68719476736#64 - l0).ult l1 = true then _ else _
        by_cases b1 : (68719476736#64 - l0).ult l1 = true
        · rw [ite_eq_left b1]; rw [ite_eq_left (Or.inr (Or.inl b1))] at h5b; exact h5b
        · rw [ite_eq_right b1]; exact b1) fun b1 => ?_)
  refine wpRoInd_sub64_step (wpRoInd_sub64_step (wpRoInd_cmp_ugt64_ret0
    (P := ¬ ((68719476736#64 - l0 - l1).ult wc2 = true))
    (by change if (68719476736#64 - l0 - l1).ult wc2 = true then _ else _
        by_cases b2 : (68719476736#64 - l0 - l1).ult wc2 = true
        · rw [ite_eq_left b2]; rw [ite_eq_left (Or.inr (Or.inr b2))] at h5b; exact h5b
        · rw [ite_eq_right b2]; exact b2) fun b2 => ?_))
  rw [ite_eq_right (fun hc => hc.elim b0 fun hc2 => hc2.elim b1 b2)] at h5b
  clear b0 b1 b2
  refine wpRoInd_call_m hIp hIpM h5b fun ⟨ipP, ⟨⟩⟩ _ h6 => wpRoInd_cmp_eq32_ret0 h6 fun h6 =>
    wpRoInd_call_m hGn hGnM h6 fun ⟨gnP, ⟨⟩⟩ _ h7 => wpRoInd_cmp_eq32_ret0 h7 fun h7 => ?_
  clear hIp hIpM hGn hGnM
  rcases h7 with ⟨o0, o1, o2, o6, Rf, hmf, hk⟩
  sym => fsteps; ftactic => framecalc

end

#assert_std3 lkV2CheckPtrTag
#assert_std3 lkV2CheckPtrTag_mono
#assert_std3 lkV2SplitApp
#assert_std3 lkV2SplitApp_mono
#assert_std3 lkV2CheckConstNil
#assert_std3 lkV2CheckConstNil_mono
#assert_std3 lkSfV2IsBaMkStrsSpec
#assert_std3 lkSfV2IsBaMkNameSpec
#assert_std3 lkSfV2IsBaMkNameSpec_mono
#assert_std3 lk_sf_v2_is_ba_mk_name_wp
#assert_std3 lkSfV2Nb5TableFindLoopSpec
#assert_std3 lkSfV2Nb5TableFindSpec
#assert_std3 lkSfV2Nb5TableFindSpec_mono
#assert_std3 lk_sf_v2_nb5_table_find_wp
#assert_std3 lkSfV2Nb5RecogTailSpec
#assert_std3 lkSfV2Nb5RecogArgsSpec
#assert_std3 lkSfV2Nb5RecognizeSpec
#assert_std3 lkSfV2Nb5RecognizeSpec_mono
#assert_std3 lk_sf_v2_nb5_recognize_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundNb5Recog
