/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
public import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# `FrameCalc.WpRoHeadRules`: Pure SLRO `wpRo` Head-Step & Framing Rules

Pure, zero-`meta` (`<= std3`, `0` ISA imports) single-step `wpRo` head lemmas for `FrameCalc`
(`fstep`/`fsteps`/`fcall`/`fcall_tbl`), covering:
* `.let_` generic & common scalar `OpCode` head rules (`head_wpRo_let`, `head_wpRo_copy`,
  `head_wpRo_add`/`sub`/`mul`/`neg`/`and`/`or`/`xor`/`shl`/`lshr`/`ashr`/`zext`/`sext`/`trunc`/
  `ofBool`/`select`/`cmp_*`).
* `.roAddr` symbol address resolution (`head_wpRo_roAddr`).
* `.load` from mutable `m` (`head_wpRo_load_mem`, unconditional) and immutable `ro.mem`
  (`head_wpRo_load_ro`, `head_wpRo_load_ro_symm`, `head_wpRo_load_ro_sep`).
* `.store` on mutable `m` (`head_wpRo_store`, `head_wpRo_store_of`, `head_wpRo_store_bits_of`,
  `head_wpRo_store_float_of`) with automatic disjointness preservation
  (`storeInt_inter_eq_empty_of_disjoint`).
* `.call` & `.callTable` (`head_wpRo_call`, `head_wpRo_call_ret`, `head_wpRo_callTable`,
  `head_wpRo_callTable_hasTable`, `head_wpRo_callTable_ret`).
* `.stackalloc` (`head_wpRo_stackalloc`, `head_wpRo_stackalloc_tail`,
  `head_wpRo_stackalloc_direct`).
* Control flow & groups (`head_wpRo_jnz`, `head_wpRo_jump`, `head_wpRo_ret`, `head_wpRo_exit`,
  `wpRo_unroll_group`, `wpRo_join_group`).
-/

set_option autoImplicit false

public section

namespace FC.Head

open Std Std.ExtHashMap
open LeanQbe.T

section WpRoHeadLemmas

variable {ro : RoState} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

local notation "WR " e => wpRo ro Γ Q X e m

/-! ## 1. `.let_` Operation Rules -/

theorem head_wpRo_let {ts : List Ty} {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs}
    (h : op.wp (fun r => WR (k r))) : WR (.let_ op k) := h

/-- Constant-depth `.let_` step for pure operations: discharges `op.wp` parametrically in `P`
without forcing the kernel to unfold `wpRo` on the remaining continuation `k`. -/
theorem head_wpRo_let_of {ts : List Ty} {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs}
    {res : Tup Val ts}
    (hop : ∀ (P : Tup Val ts → Prop), P res → op.wp P)
    (hk : WR (k res)) : WR (.let_ op k) :=
  hop (fun r => WR (k r)) hk

/-- Constant-depth `.let_` step for side-conditioned operations (`div`/`rem`/shifts): discharges
`op.wp` parametrically in `P` without forcing the kernel to unfold `wpRo` on `k`. -/
theorem head_wpRo_let_cond_of {ts : List Ty} {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs}
    {Cond : Prop} {res : Tup Val ts}
    (hop : ∀ (P : Tup Val ts → Prop), Cond → P res → op.wp P)
    (hcond : Cond) (hk : WR (k res)) : WR (.let_ op k) :=
  hop (fun r => WR (k r)) hcond hk

theorem head_wpRo_copy {t : Ty} {a : Arg Val t} {va : Val t}
    {k : Tup Val [t] → Expr Val Cont rs}
    (ha : a.val = va) (h : WR (k (va, ()))) :
    WR (.let_ (Op.mk (.copy t) (a, ())) k) := by
  subst ha; exact h

theorem head_wpRo_add {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (va + vb, ()))) :
    WR (.let_ (Op.mk (.add (.bits n)) (a, b, ())) k) := by
  subst ha hb; exact h

theorem head_wpRo_sub {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (va - vb, ()))) :
    WR (.let_ (Op.mk (.sub (.bits n)) (a, b, ())) k) := by
  subst ha hb; exact h

theorem head_wpRo_mul {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (va * vb, ()))) :
    WR (.let_ (Op.mk (.mul (.bits n)) (a, b, ())) k) := by
  subst ha hb; exact h

theorem head_wpRo_neg {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (h : WR (k (-va, ()))) :
    WR (.let_ (Op.mk (.neg (.bits n)) (a, ())) k) := by
  subst ha; exact h

theorem head_wpRo_and {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (va &&& vb, ()))) :
    WR (.let_ (Op.mk (.and (.bits n)) (a, b, ())) k) := by
  subst ha hb; exact h

theorem head_wpRo_or {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (va ||| vb, ()))) :
    WR (.let_ (Op.mk (.or (.bits n)) (a, b, ())) k) := by
  subst ha hb; exact h

theorem head_wpRo_xor {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (va ^^^ vb, ()))) :
    WR (.let_ (Op.mk (.xor (.bits n)) (a, b, ())) k) := by
  subst ha hb; exact h

theorem head_wpRo_shl {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (va <<< (vb.toNat % n), ()))) :
    WR (.let_ (Op.mk (.shl (.bits n)) (a, b, ())) k) := by
  subst ha hb; exact h

theorem head_wpRo_lshr {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (va >>> (vb.toNat % n), ()))) :
    WR (.let_ (Op.mk (.lshr (.bits n)) (a, b, ())) k) := by
  subst ha hb; exact h

theorem head_wpRo_ashr {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (va.sshiftRight (vb.toNat % n), ()))) :
    WR (.let_ (Op.mk (.ashr (.bits n)) (a, b, ())) k) := by
  subst ha hb; exact h

theorem head_wpRo_zext {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n}
    {k : Tup Val [.bits w] → Expr Val Cont rs}
    (ha : a.val = va) (_hle : n ≤ w) (h : WR (k (va.setWidth w, ()))) :
    WR (.let_ (Op.mk (.zext n w) (a, ())) k) := by
  subst ha; exact h

theorem head_wpRo_sext {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n}
    {k : Tup Val [.bits w] → Expr Val Cont rs}
    (ha : a.val = va) (_hle : n ≤ w) (h : WR (k (va.signExtend w, ()))) :
    WR (.let_ (Op.mk (.sext n w) (a, ())) k) := by
  subst ha; exact h

theorem head_wpRo_trunc {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n}
    {k : Tup Val [.bits w] → Expr Val Cont rs}
    (ha : a.val = va) (_hle : w ≤ n) (h : WR (k (va.setWidth w, ()))) :
    WR (.let_ (Op.mk (.trunc n w) (a, ())) k) := by
  subst ha; exact h

theorem head_wpRo_ofBool {n : Nat} {a : Arg Val .bool} {va : Bool}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (h : WR (k (BitVec.ofNat n va.toNat, ()))) :
    WR (.let_ (Op.mk (.ofBool n) (a, ())) k) := by
  subst ha; exact h

theorem head_wpRo_select {t : Ty} {c : Arg Val .bool} {a b : Arg Val t}
    {vc : Bool} {va vb : Val t} {k : Tup Val [t] → Expr Val Cont rs}
    (hc : c.val = vc) (ha : a.val = va) (hb : b.val = vb)
    (h : WR (k (if vc then va else vb, ()))) :
    WR (.let_ (Op.mk (.select t) (c, a, b, ())) k) := by
  subst hc ha hb; exact h

theorem head_wpRo_cmp_bits {o : CmpOp} {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (h : WR (k (o.evalBits va vb, ()))) :
    WR (.let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) k) := by
  subst ha hb; exact h

/-! ## 2. `.roAddr`, `.load`, & `.store` SLRO Head Rules -/

/-- Step `.roAddr sym k` given `ro.addr sym = some p`. -/
theorem head_wpRo_roAddr {sym : Sym} {p : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hp : ro.addr sym = some p) (hk : WR (k p)) : WR (.roAddr sym k) :=
  ⟨p, hp, hk⟩

/-- Step `.load t a k` directly from `loadVal (roLoadMem ro.mem m)`. -/
theorem head_wpRo_load {t : Ty} {a : Arg Val i64} {addr : BitVec 64}
    {k : Val t → Expr Val Cont rs} {v : Val t}
    (ha : a.val = addr) (hl : loadVal (roLoadMem ro.mem m) t addr = some v) (hk : WR (k v)) :
    WR (.load t a k) :=
  ⟨v, ha ▸ hl, hk⟩

/-- Step `.load t a k` from mutable memory `m` (unconditional: no `ro`/`m` disjointness needed
because `roLoadMem ro.mem m = ro.mem.union m` is right-biased on `m`). -/
theorem head_wpRo_load_mem {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val Cont rs}
    {v : Val t} (hl : loadVal m t a.val = some v) (hk : WR (k v)) :
    WR (.load t a k) :=
  ⟨v, loadVal_roLoadMem_of_mem hl, hk⟩

/-- Step `.load t a k` from immutable `.rodata` memory `ro.mem` given `m.inter ro.mem = ∅`. -/
theorem head_wpRo_load_ro {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val Cont rs}
    {v : Val t} (hdisj : m.inter ro.mem = ∅)
    (hl : loadVal ro.mem t a.val = some v) (hk : WR (k v)) :
    WR (.load t a k) :=
  ⟨v, loadVal_roLoadMem_of_ro hdisj hl, hk⟩

/-- Step `.load t a k` from immutable `.rodata` memory `ro.mem` given `ro.mem.inter m = ∅`. -/
theorem head_wpRo_load_ro_symm {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val Cont rs}
    {v : Val t} (hdisj : ro.mem.inter m = ∅)
    (hl : loadVal ro.mem t a.val = some v) (hk : WR (k v)) :
    WR (.load t a k) :=
  head_wpRo_load_ro (disjoint_symm hdisj) hl hk

/-- Step `.load t a k` from a separated immutable `.rodata` byte slice
`(Eq (bs.At p) ⋆ R) ro.mem`. -/
theorem head_wpRo_load_ro_sep {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val Cont rs}
    {bs : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {v : Val t}
    (hdisj : m.inter ro.mem = ∅) (hsep : (Eq (bs.At p) ⋆ R) ro.mem)
    (hl : loadVal (bs.At p) t a.val = some v) (hk : WR (k v)) :
    WR (.load t a k) :=
  ⟨v, loadVal_roLoadMem_of_sep_ro hdisj hsep hl, hk⟩

/-- Step `.store v a k` in `wpRo` (writes strictly to mutable `m`). -/
theorem head_wpRo_store_of (ro : RoState) (Γ : Env) (Q : Post rs) (X : XPost)
    (t : Ty) (v : Arg Val t) (a : Arg Val i64) (k : Expr Val Cont rs) (m : Mem 64)
    (hok : storeOk m t a.val) (hk : wpRo ro Γ Q X k (storeMem m t a.val v.val)) :
    wpRo ro Γ Q X (.store v a k) m :=
  ⟨hok, hk⟩

theorem head_wpRo_store {t : Ty} {v : Arg Val t} {a : Arg Val i64} {val : Val t} {addr : BitVec 64}
    {k : Expr Val Cont rs} {P R : Mem 64 → Prop} (hv : v.val = val) (ha : a.val = addr)
    (hs : storeOk m t addr ∧ (P ⋆ R) (storeMem m t addr val))
    (hk : ∀ m', (P ⋆ R) m' → wpRo ro Γ Q X k m') : WR (.store v a k) :=
  ⟨ha ▸ hs.1, hk _ (hv ▸ ha ▸ hs.2)⟩

theorem head_wpRo_store_bits_of (ro : RoState) (Γ : Env) (Q : Post rs) (X : XPost)
    (n k : Nat) (v : Arg Val (.bits n)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (hn : n = 8 * k) (hok : storeOk m (.bits n) a.val)
    (hk : wpRo ro Γ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wpRo ro Γ Q X (.store v a cont) m :=
  ⟨hok, (FC.C0Stepper.storeMem_bits_eq hn) ▸ hk⟩

theorem head_wpRo_store_float_of (ro : RoState) (Γ : Env) (Q : Post rs) (X : XPost)
    (f : Fmt) (k : Nat) (v : Arg Val (.float f)) (a : Arg Val i64) (cont : Expr Val Cont rs)
    (m : Mem 64) (hf : f.width = 8 * k) (hok : storeOk m (.float f) a.val)
    (hk : wpRo ro Γ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wpRo ro Γ Q X (.store v a cont) m :=
  ⟨hok, (FC.C0Stepper.storeMem_float_eq hf) ▸ hk⟩

theorem head_wpRo_disj_symm {m₁ m₂ : Mem 64} (h : m₁.inter m₂ = ∅) : m₂.inter m₁ = ∅ :=
  disjoint_symm h

theorem storeMem_roDisj_of {m r : Mem 64} (hdisj : m.inter r = ∅)
    {t : Ty} {a : BitVec 64} (v : Val t) (hok : storeOk m t a) :
    (storeMem m t a v).inter r = ∅ :=
  storeMem_inter_eq_empty_of_disjoint hdisj hok

/-- Propagate `m.inter r = ∅` across byte-aligned `Mem.storeInt` updates (for preserving
`m'.inter ro.mem = ∅` across mutable stores in `C0StepperTactics`). -/
theorem storeInt_bits_inter_eq_empty {m r : Mem 64} {n k : Nat} {a : BitVec 64} (v : BitVec n)
    (hn : n = 8 * k) (hdisj : m.inter r = ∅) (hok : storeOk m (.bits n) a) :
    (Mem.storeInt m a k v.toInt).inter r = ∅ := by
  rw [← FC.C0Stepper.storeMem_bits_eq hn]
  exact storeMem_inter_eq_empty_of_disjoint hdisj hok

theorem storeInt_float_inter_eq_empty {m r : Mem 64} {f : Fmt} {k : Nat} {a : BitVec 64}
    (v : BitVec f.width) (hf : f.width = 8 * k) (hdisj : m.inter r = ∅)
    (hok : storeOk m (.float f) a) :
    (Mem.storeInt m a k v.toInt).inter r = ∅ := by
  rw [← FC.C0Stepper.storeMem_float_eq hf]
  exact storeMem_inter_eq_empty_of_disjoint hdisj hok

/-! ## 3. Control Flow, Calls, CallTables, Groups, & `stackalloc` -/

theorem head_wpRo_jnz {c : Arg Val .bool} {vc : Bool} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.val = vc) (h₁ : vc = true → WR e₁) (h₂ : vc = false → WR e₂) :
    WR (.jnz c e₁ e₂) :=
  ⟨fun h => h₁ (hc ▸ h), fun h => h₂ (hc ▸ h)⟩

theorem head_wpRo_jump {ts : List Ty} {L L' : Cont ts} {args : Tup (Arg Val) ts}
    {vs : Tup Val ts} (hL : L = L') (hvs : vals args = vs) (h : L' vs m) :
    WR (.jump L args) := by
  subst hL; subst hvs; exact h

theorem head_wpRo_ret {args : Tup (Arg Val) rs} {vs : Tup Val rs}
    (hvs : vals args = vs) (h : Q vs m) : WR (.ret args) := by
  subst hvs; exact h

theorem head_wpRo_exit {as : List Ty} {f : Sym} {args : Tup (Arg Val) as} {vs : Tup Val as}
    (hvs : vals args = vs) (h : X f as vs m) : WR (.exit f args) := by
  subst hvs; exact h

theorem head_wpRo_call {as bs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {vs : Tup Val as} {k : Tup Val bs → Expr Val Cont rs}
    (hvs : vals args = vs) (h : Γ f as bs vs m (fun r m' => wpRo ro Γ Q X (k r) m') X) :
    WR (.call f (hint := hint) args k) := by
  subst hvs
  exact ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem head_wpRo_call_ret {as bs : List Ty} {hint : InlineHint} {f : Sym}
    {args : Tup (Arg Val) as} {vs : Tup Val as}
    {retK : Tup Val bs → Tup (Arg Val) rs} {outPost : Post bs}
    (hvs : vals args = vs) (hks : (fun r m' => Q (vals (retK r)) m') = outPost)
    (h : Γ f as bs vs m outPost X) :
    WR (.call f (hint := hint) args fun r => .ret (retK r)) := by
  subst hvs; subst hks
  exact ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem head_wpRo_callTable {as bs : List Ty} {tbl : CallTable}
    {idx : Arg Val i32} {vidx : BitVec 32} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {k : Tup Val bs → Expr Val Cont rs}
    (hidx : idx.val = vidx) (hvs : vals args = vs)
    {f : Sym} (hf : tbl.targets[vidx.toNat]? = some f)
    (h : Γ f as bs vs m (fun r m' => wpRo ro Γ Q X (k r) m') X) :
    WR (.callTable tbl idx args k) := by
  subst hidx; subst hvs
  exact ⟨f, hf, _, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem head_wpRo_callTable_hasTable {as bs : List Ty} {tbl : CallTable}
    {specs : Nat → Spec as bs}
    {idx : Arg Val i32} {vidx : BitVec 32} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {k : Tup Val bs → Expr Val Cont rs}
    (hidx : idx.val = vidx) (hvs : vals args = vs)
    (htbl : Γ.HasTable tbl specs)
    (hlt : vidx.toNat < tbl.targets.length)
    (h : specs vidx.toNat vs m (fun r m' => wpRo ro Γ Q X (k r) m') X) :
    WR (.callTable tbl idx args k) := by
  subst hidx; subst hvs
  refine ⟨tbl.targets[idx.val.toNat], List.getElem?_eq_getElem hlt, _, _, ?_,
    fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  exact htbl idx.val.toNat tbl.targets[idx.val.toNat] (List.getElem?_eq_getElem hlt)
    (vals args) m _ X h

theorem head_wpRo_callTable_ret {as bs : List Ty} {tbl : CallTable}
    {specs : Nat → Spec as bs}
    {idx : Arg Val i32} {vidx : BitVec 32} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {retK : Tup Val bs → Tup (Arg Val) rs} {outPost : Post bs}
    (hidx : idx.val = vidx) (hvs : vals args = vs)
    (hks : (fun r m' => Q (vals (retK r)) m') = outPost)
    (htbl : Γ.HasTable tbl specs)
    (hlt : vidx.toNat < tbl.targets.length)
    (h : specs vidx.toNat vs m outPost X) :
    WR (.callTable tbl idx args fun r => .ret (retK r)) := by
  subst hidx; subst hvs; subst hks
  exact head_wpRo_callTable_hasTable rfl rfl htbl hlt h

theorem head_wpRo_stackalloc {ts : List Ty} {size align : Nat}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    {H : Mem 64 → Prop} (hm : H m) (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align → bs.length = size → (bs.At p).inter ro.mem = ∅ →
      ∀ m_all, (H ⋆ bytes p bs) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRo ro Γ Q X (k res) m') →
          done res m_out) →
        wpRo ro Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region p size)
          (body p done) m_all) :
    WR (.stackalloc size align body k) := by
  refine ⟨hok, fun p bs hal hlen hdisj m_all hm_eq done hdone => ?_⟩
  have hm_H : (H ⋆ bytes p bs) m_all :=
    Std.ExtHashMap.sep_mono (fun _ h => h ▸ hm) (fun _ h => h) hm_eq
  exact hbody p bs hal hlen hdisj m_all hm_H done hdone

theorem head_wpRo_stackalloc_tail {ts : List Ty} {size align : Nat}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {retK : Tup Val ts → Tup (Arg Val) rs}
    {outQ : Post ts} {H : Mem 64 → Prop}
    (hm : H m) (hks : (fun r m' => Q (vals (retK r)) m') = outQ)
    (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align → bs.length = size → (bs.At p).inter ro.mem = ∅ →
      ∀ m_all, (H ⋆ bytes p bs) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧ outQ res m') →
          done res m_out) →
        wpRo ro Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region p size)
          (body p done) m_all) :
    WR (.stackalloc size align body fun r => .ret (retK r)) := by
  subst hks
  exact head_wpRo_stackalloc hm hok hbody

/-- Direct `stackalloc` stepper rule without requiring an explicit heap summary `H`: keeps
`(bs.At p).inter ro.mem = ∅` and `(Eq m ⋆ bytes p bs) m_all` directly in context for `fsteps`. -/
theorem head_wpRo_stackalloc_direct {ts : List Ty} {size align : Nat}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align → bs.length = size → (bs.At p).inter ro.mem = ∅ →
      ∀ m_all, (Eq m ⋆ bytes p bs) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRo ro Γ Q X (k res) m') →
          done res m_out) →
        wpRo ro Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region p size)
          (body p done) m_all) :
    WR (.stackalloc size align body k) :=
  ⟨hok, hbody⟩

/-- Unroll a non-recursive single-block `.group` in `wpRo` (mirroring `wp_unroll_group`). -/
theorem wpRo_unroll_group {ts : List Ty}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ (J : Cont ts), (∀ xs m', wpRo ro Γ Q X (b xs) m' → J xs m') →
      wpRo ro Γ Q X (entry (J, ())) m) :
    wpRo ro Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m := by
  dsimp only [wpRo]
  intro ⟨J, ⟨⟩⟩ hc
  exact h J hc.1

/-- Forward join rule for a single-block `.group` in `wpRo` (mirroring `wp_join_group`). -/
theorem wpRo_join_group {ts : List Ty}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wpRo ro Γ Q X (Blocks.get (bodies (J, ())) .here xs) m')
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') →
      wpRo ro Γ Q X (entry (J, ())) m) :
    wpRo ro Γ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRo]
  intro ⟨J, ⟨⟩⟩ hc
  have hcb : ∀ xs m', wpRo ro Γ Q X (Blocks.get (bodies (J, ())) .here xs) m' → J xs m' := by
    rw [closedRo_iff] at hc
    exact fun xs m' h => hc .here xs m' h
  exact hentry J fun xs m' hinv => hcb xs m' (hbody J xs m' hinv)

end WpRoHeadLemmas

section WpRoIndHeadLemmas

variable {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
  {Q : Post rs} {X : XPost} {m : Mem 64}

local notation "WRI " e => wpRoInd ro Γ Ψ Q X e m

/-! ## 4. Unified SLRO + Indirect-Call `wpRoInd` Head Rules -/

theorem head_wpRoInd_let {ts : List Ty} {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs}
    (h : op.wp (fun r => WRI (k r))) : WRI (.let_ op k) := h

theorem head_wpRoInd_let_of {ts : List Ty} {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs}
    {res : Tup Val ts}
    (hop : ∀ (P : Tup Val ts → Prop), P res → op.wp P)
    (hk : WRI (k res)) : WRI (.let_ op k) :=
  hop (fun r => WRI (k r)) hk

theorem head_wpRoInd_let_cond_of {ts : List Ty} {op : Op Val ts}
    {k : Tup Val ts → Expr Val Cont rs} {Cond : Prop} {res : Tup Val ts}
    (hop : ∀ (P : Tup Val ts → Prop), Cond → P res → op.wp P)
    (hcond : Cond) (hk : WRI (k res)) : WRI (.let_ op k) :=
  hop (fun r => WRI (k r)) hcond hk

theorem head_wpRoInd_roAddr {sym : Sym} {p : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hp : ro.addr sym = some p) (hk : WRI (k p)) : WRI (.roAddr sym k) :=
  ⟨p, hp, hk⟩

theorem head_wpRoInd_fnAddr {sym : Sym} {p : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hp : ro.codeAddr sym = some p) (hk : WRI (k p)) : WRI (.fnAddr sym k) :=
  ⟨p, hp, hk⟩

theorem head_wpRoInd_load {t : Ty} {a : Arg Val i64} {addr : BitVec 64}
    {k : Val t → Expr Val Cont rs} {v : Val t}
    (ha : a.val = addr) (hl : loadVal (roLoadMem ro.mem m) t addr = some v) (hk : WRI (k v)) :
    WRI (.load t a k) :=
  ⟨v, ha ▸ hl, hk⟩

theorem head_wpRoInd_load_mem {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val Cont rs}
    {v : Val t} (hl : loadVal m t a.val = some v) (hk : WRI (k v)) :
    WRI (.load t a k) :=
  ⟨v, loadVal_roLoadMem_of_mem hl, hk⟩

theorem head_wpRoInd_load_ro {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val Cont rs}
    {v : Val t} (hdisj : m.inter ro.mem = ∅)
    (hl : loadVal ro.mem t a.val = some v) (hk : WRI (k v)) :
    WRI (.load t a k) :=
  ⟨v, loadVal_roLoadMem_of_ro hdisj hl, hk⟩

theorem head_wpRoInd_load_ro_symm {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val Cont rs}
    {v : Val t} (hdisj : ro.mem.inter m = ∅)
    (hl : loadVal ro.mem t a.val = some v) (hk : WRI (k v)) :
    WRI (.load t a k) :=
  head_wpRoInd_load_ro (disjoint_symm hdisj) hl hk

theorem head_wpRoInd_load_ro_sep {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val Cont rs}
    {bs : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {v : Val t}
    (hdisj : m.inter ro.mem = ∅) (hsep : (Eq (bs.At p) ⋆ R) ro.mem)
    (hl : loadVal (bs.At p) t a.val = some v) (hk : WRI (k v)) :
    WRI (.load t a k) :=
  ⟨v, loadVal_roLoadMem_of_sep_ro hdisj hsep hl, hk⟩

theorem head_wpRoInd_store_of (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (Q : Post rs) (X : XPost)
    (t : Ty) (v : Arg Val t) (a : Arg Val i64) (k : Expr Val Cont rs) (m : Mem 64)
    (hok : storeOk m t a.val) (hk : wpRoInd ro Γ Ψ Q X k (storeMem m t a.val v.val)) :
    wpRoInd ro Γ Ψ Q X (.store v a k) m :=
  ⟨hok, hk⟩

theorem head_wpRoInd_store {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {val : Val t} {addr : BitVec 64} {k : Expr Val Cont rs} {P R : Mem 64 → Prop}
    (hv : v.val = val) (ha : a.val = addr)
    (hs : storeOk m t addr ∧ (P ⋆ R) (storeMem m t addr val))
    (hk : ∀ m', (P ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') : WRI (.store v a k) :=
  ⟨ha ▸ hs.1, hk _ (hv ▸ ha ▸ hs.2)⟩

theorem head_wpRoInd_store_bits_of (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (Q : Post rs)
    (X : XPost) (n k : Nat) (v : Arg Val (.bits n)) (a : Arg Val i64) (cont : Expr Val Cont rs)
    (m : Mem 64) (hn : n = 8 * k) (hok : storeOk m (.bits n) a.val)
    (hk : wpRoInd ro Γ Ψ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wpRoInd ro Γ Ψ Q X (.store v a cont) m :=
  ⟨hok, (FC.C0Stepper.storeMem_bits_eq hn) ▸ hk⟩

theorem head_wpRoInd_store_float_of (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (Q : Post rs)
    (X : XPost) (f : Fmt) (k : Nat) (v : Arg Val (.float f)) (a : Arg Val i64)
    (cont : Expr Val Cont rs) (m : Mem 64) (hf : f.width = 8 * k) (hok : storeOk m (.float f) a.val)
    (hk : wpRoInd ro Γ Ψ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wpRoInd ro Γ Ψ Q X (.store v a cont) m :=
  ⟨hok, (FC.C0Stepper.storeMem_float_eq hf) ▸ hk⟩

theorem head_wpRoInd_jnz {c : Arg Val .bool} {vc : Bool} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.val = vc) (h₁ : vc = true → WRI e₁) (h₂ : vc = false → WRI e₂) :
    WRI (.jnz c e₁ e₂) :=
  ⟨fun h => h₁ (hc ▸ h), fun h => h₂ (hc ▸ h)⟩

theorem head_wpRoInd_jump {ts : List Ty} {L L' : Cont ts} {args : Tup (Arg Val) ts}
    {vs : Tup Val ts} (hL : L = L') (hvs : vals args = vs) (h : L' vs m) :
    WRI (.jump L args) := by
  subst hL; subst hvs; exact h

theorem head_wpRoInd_ret {args : Tup (Arg Val) rs} {vs : Tup Val rs}
    (hvs : vals args = vs) (h : Q vs m) : WRI (.ret args) := by
  subst hvs; exact h

theorem head_wpRoInd_exit {as : List Ty} {f : Sym} {args : Tup (Arg Val) as} {vs : Tup Val as}
    (hvs : vals args = vs) (h : X f as vs m) : WRI (.exit f args) := by
  subst hvs; exact h

theorem head_wpRoInd_call {as bs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {vs : Tup Val as} {k : Tup Val bs → Expr Val Cont rs}
    (hvs : vals args = vs) (h : Γ f as bs vs m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    WRI (.call f (hint := hint) args k) := by
  subst hvs
  exact ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem head_wpRoInd_call_ret {as bs : List Ty} {hint : InlineHint} {f : Sym}
    {args : Tup (Arg Val) as} {vs : Tup Val as}
    {retK : Tup Val bs → Tup (Arg Val) rs} {outPost : Post bs}
    (hvs : vals args = vs) (hks : (fun r m' => Q (vals (retK r)) m') = outPost)
    (h : Γ f as bs vs m outPost X) :
    WRI (.call f (hint := hint) args fun r => .ret (retK r)) := by
  subst hvs; subst hks
  exact ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem head_wpRoInd_callTable {as bs : List Ty} {tbl : CallTable}
    {idx : Arg Val i32} {vidx : BitVec 32} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {k : Tup Val bs → Expr Val Cont rs}
    (hidx : idx.val = vidx) (hvs : vals args = vs)
    {f : Sym} (hf : tbl.targets[vidx.toNat]? = some f)
    (h : Γ f as bs vs m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    WRI (.callTable tbl idx args k) := by
  subst hidx; subst hvs
  exact ⟨f, hf, _, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem head_wpRoInd_callTable_hasTable {as bs : List Ty} {tbl : CallTable}
    {specs : Nat → Spec as bs}
    {idx : Arg Val i32} {vidx : BitVec 32} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {k : Tup Val bs → Expr Val Cont rs}
    (hidx : idx.val = vidx) (hvs : vals args = vs)
    (htbl : Γ.HasTable tbl specs)
    (hlt : vidx.toNat < tbl.targets.length)
    (h : specs vidx.toNat vs m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    WRI (.callTable tbl idx args k) := by
  subst hidx; subst hvs
  refine ⟨tbl.targets[idx.val.toNat], List.getElem?_eq_getElem hlt, _, _, ?_,
    fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  exact htbl idx.val.toNat tbl.targets[idx.val.toNat] (List.getElem?_eq_getElem hlt)
    (vals args) m _ X h

theorem head_wpRoInd_callTable_ret {as bs : List Ty} {tbl : CallTable}
    {specs : Nat → Spec as bs}
    {idx : Arg Val i32} {vidx : BitVec 32} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {retK : Tup Val bs → Tup (Arg Val) rs} {outPost : Post bs}
    (hidx : idx.val = vidx) (hvs : vals args = vs)
    (hks : (fun r m' => Q (vals (retK r)) m') = outPost)
    (htbl : Γ.HasTable tbl specs)
    (hlt : vidx.toNat < tbl.targets.length)
    (h : specs vidx.toNat vs m outPost X) :
    WRI (.callTable tbl idx args fun r => .ret (retK r)) := by
  subst hidx; subst hvs; subst hks
  exact head_wpRoInd_callTable_hasTable rfl rfl htbl hlt h

theorem head_wpRoInd_callInd {as bs : List Ty}
    {fn : Arg Val i64} {vfn : BitVec 64} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {k : Tup Val bs → Expr Val Cont rs}
    (hfn : fn.val = vfn) (hvs : vals args = vs)
    (h : Ψ vfn as bs vs m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    WRI (.callInd fn args k) := by
  subst hfn; subst hvs
  exact ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem head_wpRoInd_callInd_ret {as bs : List Ty}
    {fn : Arg Val i64} {vfn : BitVec 64} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {retK : Tup Val bs → Tup (Arg Val) rs} {outPost : Post bs}
    (hfn : fn.val = vfn) (hvs : vals args = vs)
    (hks : (fun r m' => Q (vals (retK r)) m') = outPost)
    (h : Ψ vfn as bs vs m outPost X) :
    WRI (.callInd fn args fun r => .ret (retK r)) := by
  subst hfn; subst hvs; subst hks
  exact ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem head_wpRoInd_stackalloc {ts : List Ty} {size align : Nat}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    {H : Mem 64 → Prop} (hm : H m) (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align → bs.length = size → (bs.At p).inter ro.mem = ∅ →
      ∀ m_all, (H ⋆ bytes p bs) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRoInd ro Γ Ψ Q X (k res) m') →
          done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region p size)
          (body p done) m_all) :
    WRI (.stackalloc size align body k) := by
  refine ⟨hok, fun p bs hal hlen hdisj m_all hm_eq done hdone => ?_⟩
  have hm_H : (H ⋆ bytes p bs) m_all :=
    Std.ExtHashMap.sep_mono (fun _ h => h ▸ hm) (fun _ h => h) hm_eq
  exact hbody p bs hal hlen hdisj m_all hm_H done hdone

theorem head_wpRoInd_stackalloc_tail {ts : List Ty} {size align : Nat}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {retK : Tup Val ts → Tup (Arg Val) rs}
    {outQ : Post ts} {H : Mem 64 → Prop}
    (hm : H m) (hks : (fun r m' => Q (vals (retK r)) m') = outQ)
    (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align → bs.length = size → (bs.At p).inter ro.mem = ∅ →
      ∀ m_all, (H ⋆ bytes p bs) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧ outQ res m') →
          done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region p size)
          (body p done) m_all) :
    WRI (.stackalloc size align body fun r => .ret (retK r)) := by
  subst hks
  exact head_wpRoInd_stackalloc hm hok hbody

theorem head_wpRoInd_stackalloc_direct {ts : List Ty} {size align : Nat}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align → bs.length = size → (bs.At p).inter ro.mem = ∅ →
      ∀ m_all, (Eq m ⋆ bytes p bs) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRoInd ro Γ Ψ Q X (k res) m') →
          done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region p size)
          (body p done) m_all) :
    WRI (.stackalloc size align body k) :=
  ⟨hok, hbody⟩

theorem wpRoInd_unroll_group {ts : List Ty}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ (J : Cont ts), (∀ xs m', wpRoInd ro Γ Ψ Q X (b xs) m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m := by
  dsimp only [wpRoInd]
  intro ⟨J, ⟨⟩⟩ hc
  exact h J hc.1

theorem wpRoInd_join_group {ts : List Ty}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) m')
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]
  intro ⟨J, ⟨⟩⟩ hc
  have hcb : ∀ xs m', wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) m' → J xs m' := by
    generalize hb : bodies (J, ()) = bs at hc ⊢
    cases bs with
    | cons _ _ => exact hc.1
  exact hentry J fun xs m' hinv => hcb xs m' (hbody J xs m' hinv)

end WpRoIndHeadLemmas

end FC.Head

end
