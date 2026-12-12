module

public import LeanQbe.T.Wasm.Lower
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.LinkLfp
public import LeanQbe.T.Module
public import LeanQbe.T.InlineLemmas
import LeanQbe.T.Wasm.WasmTactics
meta import LeanQbe.T.Wasm.WasmTactics

/-!
# Bulk-Memory & VM-Context Separation Invariants & WP Proofs (`LeanQbe.T.Wasm.BulkSafety`)

Defines control/callee invariants (`LabsSafe`, `WasmCalleeEnvOk`, over `LeanQbe.T.Wasm.Contract`)
and weakest-precondition (`wp`) + `callsOk` proofs for every VM-context and bulk-memory emitter in
`LeanQbe.T.Wasm.BulkLower`:
* `emitLoadMemLen_wp`
* `emitMemBounds_wp`
* `emitMemSize_wp`
* `emitMemZeroPage_wp`
* `emitMemGrowLoop_wp` & `emitMemGrow_wp`
* `emitMemFillLoop_wp` & `emitMemFill_wp`
* `emitMemCopyLoop_wp` & `emitMemCopy_wp`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T LeanQbe.T.LinkScc
open scoped LeanQbe.T.FC

/-! ## Equational `wp` & `Closed` Helpers -/

theorem wp_let_ {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} (op : Op Val ts)
    (k : Tup Val ts → Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.let_ op k) m = op.wp (fun r => wp Γ Q X (k r) m) := rfl

theorem wp_load_ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (t : Ty) (a : Arg Val T.i64)
    (k : Val t → Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.load t a k) m = ∃ v, loadVal m t a.val = some v ∧ wp Γ Q X (k v) m := rfl

theorem wp_store_ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {t : Ty} (v : Arg Val t)
    (a : Arg Val T.i64) (k : Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.store v a k) m = (storeOk m t a.val ∧ wp Γ Q X k (storeMem m t a.val v.val)) := rfl

theorem wp_call_ {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost} (f : Sym)
    (args : Tup (Arg Val) as) (k : Tup Val bs → Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m =
      ∃ (P : Post bs) (E : XPost), Γ f as bs (vals args) m P E ∧
        (∀ r m', P r m' → wp Γ Q X (k r) m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m') := rfl

theorem wp_jnz_ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (c : Arg Val Ty.bool)
    (t e : Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.jnz c t e) m = ((c.val = true → wp Γ Q X t m) ∧ (c.val = false → wp Γ Q X e m)) :=
  rfl

theorem wp_jump_ {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} (j : Cont ts)
    (args : Tup (Arg Val) ts) (m : Mem 64) :
    wp Γ Q X (.jump j args) m = j (vals args) m := rfl

theorem wp_ret_ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (vs : Tup (Arg Val) rs)
    (m : Mem 64) : wp Γ Q X (.ret vs) m = Q (vals vs) m := rfl

theorem wp_group_ {Γ : Env} {rs : List Ty} {sig : List (List Ty)} {Q : Post rs} {X : XPost}
    (bodies : Tup Cont sig → Blocks Val Cont rs sig) (k : Tup Cont sig → Expr Val Cont rs)
    (m : Mem 64) :
    wp Γ Q X (.group bodies k) m = ∀ Js, Closed Γ Q X (bodies Js) Js → wp Γ Q X (k Js) m := rfl

theorem closed_cons_ {Γ : Env} {rs : List Ty} {ts : List Ty} {sig : List (List Ty)} {Q : Post rs}
    {X : XPost} (b : Tup Val ts → Expr Val Cont rs) (bs : Blocks Val Cont rs sig)
    (Js : Tup Cont (ts :: sig)) :
    Closed Γ Q X (.cons b bs) Js =
      ((∀ xs m, wp Γ Q X (b xs) m → Js.1 xs m) ∧ Closed Γ Q X bs Js.2) := rfl

/-! ## Control & Callee Contracts -/

/-- Control-label safety invariant: every label `l ∈ labs` accepts any monotone live length
`curLen ≥ minLen`, fuel bound `≤ fuel`, and valid `WasmMemInv`. -/
@[expose] def LabsSafe (locTys : List WValTy) (hasMem : Bool)
    (vmCtx memBase minLen memCap fuel : BitVec 64)
    (R : Mem 64 → Prop) (labs : List (WLabel Val Cont locTys)) : Prop :=
  ∀ l ∈ labs, ∀ curLen (xs : Tup Val (labelSig (maskedLocTys l.modMask locTys) l.argTys)) mem',
    minLen.toNat ≤ curLen.toNat → xs.1.toNat ≤ fuel.toNat →
    WasmMemInv hasMem vmCtx memBase curLen memCap R mem' → l.lbl xs mem'

theorem LabsSafe.mono {locTys : List WValTy} {hasMem : Bool}
    {vmCtx memBase l₁ l₂ memCap f₁ f₂ : BitVec 64}
    (hleLen : l₁.toNat ≤ l₂.toNat) (hleFuel : f₁.toNat ≤ f₂.toNat)
    {R : Mem 64 → Prop} {labs : List (WLabel Val Cont locTys)}
    (hl : LabsSafe locTys hasMem vmCtx memBase l₁ memCap f₂ R labs) :
    LabsSafe locTys hasMem vmCtx memBase l₂ memCap f₁ R labs :=
  fun l hlmem curLen xs m' hcur hf hm =>
    hl l hlmem curLen xs m' (Nat.le_trans hleLen hcur) (Nat.le_trans hf hleFuel) hm

/-- Callee environment invariant: any valid intra-module call at strictly smaller fuel
`f' < fuelBound` and arbitrary live `curLen` satisfies `WasmPost` while preserving `R`. -/
@[expose] def WasmCalleeEnvOk (Γ : Env) (funcs : List WFunc) (types : List WFuncTy)
    (hasMem : Bool) (vmCtx memBase memCap fuelBound : BitVec 64) (R : Mem 64 → Prop) : Prop :=
  ∀ (fnIdx : Nat) (callee : WFunc) (ft : WFuncTy),
    funcs[fnIdx]? = some callee → types[callee.typeIdx]? = some ft →
    ∀ (curLen f' : BitVec 64) args mem', f'.toNat < fuelBound.toNat →
      WasmMemInv hasMem vmCtx memBase curLen memCap R mem' →
      Γ callee.name (wasmAbiParams ft) (wasmAbiResults ft) (vmCtx, f', args) mem'
        (WasmPost hasMem vmCtx memBase curLen memCap f' ft.results R) (fun _ _ _ _ => False)

theorem WasmCalleeEnvOk.mono_fuel {Γ : Env} {funcs : List WFunc} {types : List WFuncTy}
    {hasMem : Bool} {vmCtx memBase memCap f₁ f₂ : BitVec 64} (hle : f₁.toNat ≤ f₂.toNat)
    {R : Mem 64 → Prop}
    (h : WasmCalleeEnvOk Γ funcs types hasMem vmCtx memBase memCap f₂ R) :
    WasmCalleeEnvOk Γ funcs types hasMem vmCtx memBase memCap f₁ R :=
  fun idx c ft hc hft curLen f' args m' hlt hm =>
    h idx c ft hc hft curLen f' args m' (Nat.lt_of_lt_of_le hlt hle) hm

/-- Canonical lexicographic `(depth, fuel)` recursion index decoupling call-stack depth
(`Prod.fst`) from loop/execution fuel (`Prod.snd`). -/
@[expose] def wasmLexRecIdx : RecIdx (Nat × Nat) :=
  lexNatRecIdx Prod.fst

/-! ## Region Separation & BitVec Arithmetic Helpers -/

private theorem region_focus_eq (base : BitVec 64) (len ea k : Nat) (hlen : len ≤ 2 ^ 64)
    (hbnd : ea + k ≤ len) :
    region base len = (region (base + BitVec.ofNat 64 ea) k ⋆ (region base ea ⋆
      region (base + BitVec.ofNat 64 ea + BitVec.ofNat 64 k) (len - ea - k))) := by
  have h1 := region_split (a := base) (n1 := ea) (n2 := len - ea) (by omega)
  rw [show ea + (len - ea) = len by omega] at h1
  have h2 := region_split (a := base + BitVec.ofNat 64 ea) (n1 := k) (n2 := len - ea - k) (by omega)
  rw [show k + (len - ea - k) = len - ea by omega] at h2; rw [h1, h2]; ac_rfl

private theorem toBytes_ofBytes_w (w : WMemWidth) {bs : List UInt8} (hl : bs.length = w.bytes) :
    Int.toBytes w.memTy.bytes (Int.ofBytes bs) = bs := by
  cases w <;> simp only [WMemWidth.bytes, WMemWidth.memTy, Ty.bytes] at hl ⊢ <;> grind

private theorem region_focus_bytes {base : BitVec 64} {len ea k : Nat} (hlen : len ≤ 2 ^ 64)
    (hbnd : ea + k ≤ len) {R : Mem 64 → Prop} {mem : Mem 64} (hm : (region base len ⋆ R) mem) :
    (region (base + BitVec.ofNat 64 ea) k ⋆ (region base ea ⋆
      region (base + BitVec.ofNat 64 ea + BitVec.ofNat 64 k) (len - ea - k) ⋆ R)) mem := by
  rw [region_focus_eq base len ea k hlen hbnd] at hm; exact sep_cast hm (by ac_rfl)

private theorem region_load_w (w : WMemWidth) {base : BitVec 64} {len ea : Nat}
    (hlen : len ≤ 2 ^ 64) (hbnd : ea + w.bytes ≤ len) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (region base len ⋆ R) mem) :
    ∃ v : Val w.memTy, loadVal mem w.memTy (base + BitVec.ofNat 64 ea) = some v := by
  rcases region_sep_elim (region_focus_bytes hlen hbnd hm) with ⟨bs, hbsLen, hbs⟩
  rw [← toBytes_ofBytes_w w hbsLen] at hbs
  cases w <;> exact ⟨_, loadVal_toBytes_bits (by decide) hbs⟩

private theorem region_store_bits {n : Nat} (hn : n = 8 * (Ty.bits n).bytes)
    (hb64 : (Ty.bits n).bytes ≤ 2 ^ 64) {base : BitVec 64} {len ea : Nat} (hlen : len ≤ 2 ^ 64)
    (hbnd : ea + (Ty.bits n).bytes ≤ len) (v : BitVec n)
    (hbytes : ∀ bs : List UInt8, bs.length = (Ty.bits n).bytes →
      Int.toBytes (Ty.bits n).bytes (Int.ofBytes bs) = bs)
    {R : Mem 64 → Prop} {mem : Mem 64} (hm : (region base len ⋆ R) mem) :
    storeOk mem (.bits n) (base + BitVec.ofNat 64 ea) ∧
      (region base len ⋆ R) (storeMem mem (.bits n) (base + BitVec.ofNat 64 ea) v) := by
  rcases region_sep_elim (region_focus_bytes hlen hbnd hm) with ⟨bs, hbsLen, hbs⟩
  rw [← hbytes bs hbsLen] at hbs
  have hst := store_toBytes_bits (n := n) v hn hb64 hbs
  refine ⟨hst.1, ?_⟩; rw [region_focus_eq base len ea (Ty.bits n).bytes hlen hbnd]
  exact sep_cast (sep_mono (P' := region (base + BitVec.ofNat 64 ea) (Ty.bits n).bytes)
    (fun _ h => ⟨_, Int.toBytes_length _ _, h.symm⟩) hst.2) (by ac_rfl)

private theorem region_store_w (w : WMemWidth) {base : BitVec 64} {len ea : Nat}
    (hlen : len ≤ 2 ^ 64) (hbnd : ea + w.bytes ≤ len) (v : Val w.memTy) {R : Mem 64 → Prop}
    {mem : Mem 64} (hm : (region base len ⋆ R) mem) :
    storeOk mem w.memTy (base + BitVec.ofNat 64 ea) ∧
      (region base len ⋆ R) (storeMem mem w.memTy (base + BitVec.ofNat 64 ea) v) :=
  let hb : ∀ bs : List UInt8, bs.length = w.bytes →
      Int.toBytes w.memTy.bytes (Int.ofBytes bs) = bs := fun _ hl => toBytes_ofBytes_w w hl
  by cases w <;> exact region_store_bits rfl (by decide) hlen hbnd v hb hm

/-! ### `WasmMemFocus`: Separation Focusing on `WasmMemInv` Components -/

theorem WasmMemInv.focus_base {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop}
    {mem : Mem 64} (hm : WasmMemInv true vmCtx memBase curLen memCap R mem) :
    (cell64 vmCtx memBase ⋆ (cell64 (vmCtx + 8#64) curLen ⋆ cell64 (vmCtx + 16#64) memCap ⋆
      region memBase memCap.toNat ⋆ R)) mem := sep_cast hm.2 (by ac_rfl)

theorem WasmMemInv.focus_len {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop}
    {mem : Mem 64} (hm : WasmMemInv true vmCtx memBase curLen memCap R mem) :
    (cell64 (vmCtx + 8#64) curLen ⋆ (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 16#64) memCap ⋆
      region memBase memCap.toNat ⋆ R)) mem := sep_cast hm.2 (by ac_rfl)

private theorem WasmMemInv.focus_cap {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop}
    {mem : Mem 64} (hm : WasmMemInv true vmCtx memBase curLen memCap R mem) :
    (cell64 (vmCtx + 16#64) memCap ⋆ (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) curLen ⋆
      region memBase memCap.toNat ⋆ R)) mem := sep_cast hm.2 (by ac_rfl)

private theorem WasmMemInv.focus_region {vmCtx memBase curLen memCap : BitVec 64}
    {R : Mem 64 → Prop} {mem : Mem 64} (hm : WasmMemInv true vmCtx memBase curLen memCap R mem) :
    (region memBase memCap.toNat ⋆ (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) curLen ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ R)) mem := sep_cast hm.2 (by ac_rfl)

theorem WasmMemInv.load_w {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop}
    {mem : Mem 64} (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (w : WMemWidth) {ea : Nat} (hbnd : ea + w.bytes ≤ memCap.toNat) :
    ∃ v : Val w.memTy, loadVal mem w.memTy (memBase + BitVec.ofNat 64 ea) = some v :=
  region_load_w w (Nat.le_of_lt memCap.isLt) hbnd hm.focus_region

theorem WasmMemInv.store_w {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop}
    {mem : Mem 64} (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (w : WMemWidth) {ea : Nat} (hbnd : ea + w.bytes ≤ memCap.toNat) (v : Val w.memTy) :
    storeOk mem w.memTy (memBase + BitVec.ofNat 64 ea) ∧
      WasmMemInv true vmCtx memBase curLen memCap R
        (storeMem mem w.memTy (memBase + BitVec.ofNat 64 ea) v) := by
  rcases region_store_w w (Nat.le_of_lt memCap.isLt) hbnd v hm.focus_region with ⟨hsok, hreg⟩
  exact ⟨hsok, hm.1, sep_cast hreg (by ac_rfl)⟩

theorem WasmMemInv.store_len {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop}
    {mem : Mem 64} (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (newLen : BitVec 64) (hle : newLen.toNat ≤ memCap.toNat) :
    storeOk mem T.i64 (vmCtx + 8#64) ∧
      WasmMemInv true vmCtx memBase newLen memCap R (storeMem mem T.i64 (vmCtx + 8#64) newLen) := by
  rcases store_cell64 newLen hm.focus_len with ⟨hsok, h8⟩
  exact ⟨hsok, hle, sep_cast h8 (by ac_rfl)⟩

private theorem WasmStateMemInv.focus_auxPtr {hasMem : Bool}
    {vmCtx memBase curLen memCap auxBase : BitVec 64} {auxBytes : Nat}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R mem) :
    (cell64 (vmCtx + 24#64) auxBase ⋆
      (if hasMem then
        cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) curLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
        region auxBase auxBytes ⋆ R
      else region auxBase auxBytes ⋆ R)) mem := by
  cases hasMem <;> simp only [WasmStateMemInv, WasmMemInv, wasmStateFrame, ↓reduceIte,
      Bool.false_eq_true] at hm ⊢
  · exact sep_cast hm (by ac_rfl)
  · exact sep_cast hm.2 (by ac_rfl)

private theorem WasmStateMemInv.focus_auxRegion {hasMem : Bool}
    {vmCtx memBase curLen memCap auxBase : BitVec 64} {auxBytes : Nat}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R mem) :
    (region auxBase auxBytes ⋆
      (if hasMem then
        cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) curLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
        cell64 (vmCtx + 24#64) auxBase ⋆ R
      else cell64 (vmCtx + 24#64) auxBase ⋆ R)) mem := by
  cases hasMem <;> simp only [WasmStateMemInv, WasmMemInv, wasmStateFrame, ↓reduceIte,
      Bool.false_eq_true] at hm ⊢
  · exact sep_cast hm (by ac_rfl)
  · exact sep_cast hm.2 (by ac_rfl)

private theorem WasmStateMemInv.load_valTy {hasMem : Bool}
    {vmCtx memBase curLen memCap auxBase : BitVec 64} {auxBytes : Nat}
    (haux : auxBytes ≤ 2 ^ 32) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R mem)
    (w : WValTy) {ea : Nat} (hbnd : ea + w.bytes ≤ auxBytes) :
    ∃ v : Val w.toTy, loadVal mem w.toTy (auxBase + BitVec.ofNat 64 ea) = some v := by
  have hle : auxBytes ≤ 2 ^ 64 := Nat.le_trans haux (by decide)
  cases w
  · exact region_load_w .w32 hle hbnd hm.focus_auxRegion
  · exact region_load_w .w64 hle hbnd hm.focus_auxRegion

private theorem WasmStateMemInv.store_valTy {hasMem : Bool}
    {vmCtx memBase curLen memCap auxBase : BitVec 64} {auxBytes : Nat}
    (haux : auxBytes ≤ 2 ^ 32) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R mem)
    (w : WValTy) {ea : Nat} (hbnd : ea + w.bytes ≤ auxBytes) (v : Val w.toTy) :
    storeOk mem w.toTy (auxBase + BitVec.ofNat 64 ea) ∧
      WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R
        (storeMem mem w.toTy (auxBase + BitVec.ofNat 64 ea) v) := by
  have hle : auxBytes ≤ 2 ^ 64 := Nat.le_trans haux (by decide)
  have hfoc := hm.focus_auxRegion
  have finish {m' : Mem 64}
      (hreg : (region auxBase auxBytes ⋆
        (if hasMem then cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) curLen ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
          cell64 (vmCtx + 24#64) auxBase ⋆ R
        else cell64 (vmCtx + 24#64) auxBase ⋆ R)) m') :
      WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R m' := by
    cases hasMem <;> simp only [WasmStateMemInv, WasmMemInv, wasmStateFrame, ↓reduceIte,
      Bool.false_eq_true] at hm hreg ⊢
    · exact sep_cast hreg (by ac_rfl)
    · exact ⟨hm.1, sep_cast hreg (by ac_rfl)⟩
  cases w
  · rcases region_store_w .w32 hle hbnd v hfoc with ⟨hsok, hreg⟩; exact ⟨hsok, finish hreg⟩
  · rcases region_store_w .w64 hle hbnd v hfoc with ⟨hsok, hreg⟩; exact ⟨hsok, finish hreg⟩

theorem bv32_toNat_setWidth64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem bv32_setWidth64_eq_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [bv32_toNat_setWidth64, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem auxBounds_toNat {idx32 : BitVec 32} {off32 : UInt32} {bytes auxBytes : Nat}
    (hb : bytes ≤ 8) (haux : auxBytes ≤ 2 ^ 32)
    (hule : ((idx32.setWidth 64 + BitVec.ofNat 64 (off32.toNat + bytes)).ule
      (BitVec.ofNat 64 auxBytes)) = true) :
    idx32.toNat + off32.toNat + bytes ≤ auxBytes := by
  rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_add, bv32_toNat_setWidth64,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hule
  have := idx32.isLt; have : off32.toNat < 2 ^ 32 := off32.toNat_lt_size; omega

private theorem memBounds_end_toNat {idx32 : BitVec 32} {checkEnd : Nat} {memLen : BitVec 64}
    (hEnd : checkEnd ≤ 2 ^ 32 + 8)
    (hule : (idx32.setWidth 64 + BitVec.ofNat 64 checkEnd).ule memLen = true) :
    idx32.toNat + checkEnd ≤ memLen.toNat := by
  rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_add, bv32_toNat_setWidth64,
    BitVec.toNat_ofNat] at hule
  have := idx32.isLt; omega

private theorem u32Add_toNat {a b : BitVec 32} {memLen : BitVec 64}
    (hule : (a.setWidth 64 + b.setWidth 64).ule memLen = true) :
    a.toNat + b.toNat ≤ memLen.toNat := by
  rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_add, bv32_toNat_setWidth64,
    bv32_toNat_setWidth64] at hule
  have := a.isLt; have := b.isLt; omega

theorem bv64_sub_ofNat_eq {x : BitVec 64} {k : Nat} (hk : k ≤ x.toNat) (hlt : k < 2 ^ 64) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := x.isLt; omega

theorem bv64_sub_ofNat_lt {x : BitVec 64} {k : Nat} (hk0 : 0 < k) (hk : k ≤ x.toNat)
    (hlt : k < 2 ^ 64) : (x - BitVec.ofNat 64 k).toNat < x.toNat := by
  rw [bv64_sub_ofNat_eq hk hlt]; omega

theorem bv64_ult_true {x y : BitVec 64} (h : x.ult y = true) : x.toNat < y.toNat := by
  simpa [BitVec.ult_eq_decide] using h

theorem bv64_ult_false {x y : BitVec 64} (h : x.ult y = false) : y.toNat ≤ x.toNat := by
  have h' : ¬x.toNat < y.toNat := of_decide_eq_false (by rwa [← BitVec.ult_eq_decide])
  omega

private theorem bv64_pos_of_ne {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

theorem bv64_sub_one_eq {x : BitVec 64} (hne : x ≠ 0#64) : (x - 1#64).toNat = x.toNat - 1 :=
  bv64_sub_ofNat_eq (k := 1) (bv64_pos_of_ne hne) (by decide)

theorem bv64_sub_one_lt {x : BitVec 64} (hne : x ≠ 0#64) : (x - 1#64).toNat < x.toNat :=
  bv64_sub_ofNat_lt (k := 1) (by decide) (bv64_pos_of_ne hne) (by decide)

theorem vals_wasmAbi (ft : WFuncTy) (vc f : Arg Val T.i64)
    (ca : Tup (Arg Val) (ft.params.map WValTy.toTy)) :
    vals (ts := wasmAbiParams ft) (vc, f, ca) = (vc.val, f.val, vals ca) := rfl
theorem arg_imm_val {t : Ty} (c : Val t) : (Arg.imm c).val = c := rfl
theorem arg_var_val {t : Ty} (v : Val t) : (Arg.var v).val = v := rfl

theorem bv64_ofNat_add_eq {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_add_sub_cancel (x y : BitVec 64) : (x + y) - y = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have := x.isLt; have := y.isLt; omega

theorem bv64_ptr_add {base : BitVec 64} {a k : Nat} :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (a + k) := by
  rw [BitVec.add_assoc, bv64_ofNat_add_eq]

theorem bv64_ptr_sub_ofNat {base : BitVec 64} {a k : Nat} (hk : k ≤ a) (_hklt : k < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) - BitVec.ofNat 64 k = base + BitVec.ofNat 64 (a - k) := by
  have ha : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - k) + BitVec.ofNat 64 k := by
    rw [bv64_ofNat_add_eq, Nat.sub_add_cancel hk]
  rw [ha, ← BitVec.add_assoc, bv64_add_sub_cancel]

theorem bv64_ptr_sub_one {base : BitVec 64} {a : Nat} (ha : 0 < a) :
    (base + BitVec.ofNat 64 a) - 1#64 = base + BitVec.ofNat 64 (a - 1) :=
  bv64_ptr_sub_ofNat (k := 1) ha (by decide)

private theorem ptr_add_nat {base : BitVec 64} {a k b : Nat} (h : a + k = b) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 b := by
  rw [bv64_ptr_add, h]

private theorem ptr_idx32_off (base : BitVec 64) (idx : BitVec 32) (off : Nat) :
    base + (idx.setWidth 64 + BitVec.ofNat 64 off) = base + BitVec.ofNat 64 (idx.toNat + off) := by
  rw [bv32_setWidth64_eq_ofNat, ← BitVec.add_assoc, bv64_ptr_add]

/-! ## Trap, VM-Context & Bulk-Memory WP Lemmas -/

theorem wp_mkTrapExpr {Γ : Env} {X : XPost} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} (retTys : List WValTy)
    (code : BitVec 32) (hc : code = 0#32 ∨ code = 1#32 ∨ code = 2#32)
    {fuel : Arg Val T.i64} (hf : fuel.val.toNat ≤ fuel0.toNat) (hlen : memLen0.toNat ≤ curLen.toNat)
    {R : Mem 64 → Prop} {mem : Mem 64} (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (mkTrapExpr retTys code fuel) mem := by
  dsimp only [mkTrapExpr]; rw [wp_ret_]; exact ⟨hc, hf, curLen, hlen, hm⟩

theorem wp_mkStatusTrapExpr {Γ : Env} {X : XPost} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} (retTys : List WValTy)
    {status : Arg Val T.i32} (hs : status.val = 0#32 ∨ status.val = 1#32 ∨ status.val = 2#32)
    {remFuel : Arg Val T.i64} (hf : remFuel.val.toNat ≤ fuel0.toNat)
    (hlen : memLen0.toNat ≤ curLen.toNat) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (mkStatusTrapExpr retTys status remFuel) mem := by
  dsimp only [mkStatusTrapExpr]; rw [wp_ret_]; exact ⟨hs, hf, curLen, hlen, hm⟩

private theorem bv32_ofNat64_toNat (x : BitVec 32) :
    (BitVec.ofNat 64 x.toNat).toNat = x.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

macro "wasm_wp_let" : tactic => `(tactic| (
  first
    | rw [LeanQbe.T.wp_let_add_eq]
    | rw [LeanQbe.T.wp_let_sub_eq]
    | rw [LeanQbe.T.wp_let_mul_eq]
    | rw [LeanQbe.T.wp_let_and_eq]
    | rw [LeanQbe.T.wp_let_or_eq]
    | rw [LeanQbe.T.wp_let_xor_eq]
    | rw [LeanQbe.T.wp_let_not_eq]
    | rw [LeanQbe.T.wp_let_neg_eq]
    | rw [LeanQbe.T.wp_let_shl_eq]
    | rw [LeanQbe.T.wp_let_lshr_eq]
    | rw [LeanQbe.T.wp_let_ashr_eq]
    | rw [LeanQbe.T.wp_let_rotl_eq]
    | rw [LeanQbe.T.wp_let_rotr_eq]
    | rw [LeanQbe.T.wp_let_clz_eq]
    | rw [LeanQbe.T.wp_let_ctz_eq]
    | rw [LeanQbe.T.wp_let_popcnt_eq]
    | rw [LeanQbe.T.wp_let_cmp_eq]
    | rw [LeanQbe.T.wp_let_select_eq]
    | rw [LeanQbe.T.wp_let_zext_eq]
    | rw [LeanQbe.T.wp_let_sext_eq]
    | rw [LeanQbe.T.wp_let_trunc_eq]
    | rw [LeanQbe.T.wp_let_ofBool_eq]
    | rw [LeanQbe.T.wp_let_copy_eq]
    | (rw [wp_let_]; dsimp only [Op.wp, OpCode.wp, vals])
  try dsimp only [lift1, lift2, liftCmp, CmpOp.evalBits]
  try simp only [cast_eq, arg_imm_val, arg_var_val, lift1, lift2, liftCmp, CmpOp.evalBits]
  try dsimp only []))

macro "wasm_wp_lets" : tactic => `(tactic| repeat wasm_wp_let)

theorem wp_wasm_load_w {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem) (w : WMemWidth) {ea : Nat}
    (hbnd : ea + w.bytes ≤ memCap.toNat) {k : Val w.memTy → Expr Val Cont rs}
    (hk : ∀ raw : Val w.memTy, wp Γ Q X (k raw) mem) :
    wp Γ Q X (.load w.memTy (.var (memBase + BitVec.ofNat 64 ea)) k) mem := by
  rcases hm.load_w w hbnd with ⟨raw, hraw⟩; rw [wp_load_]; exact ⟨raw, hraw, hk raw⟩

theorem wp_wasm_store_w {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem) (w : WMemWidth) {ea : Nat}
    (hbnd : ea + w.bytes ≤ memCap.toNat) (v : Arg Val w.memTy) {k : Expr Val Cont rs}
    (hk : ∀ m', WasmMemInv true vmCtx memBase curLen memCap R m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := w.memTy) v (.var (memBase + BitVec.ofNat 64 ea)) k) mem := by
  rcases hm.store_w w hbnd v.val with ⟨hsok, hm'⟩; rw [wp_store_]; exact ⟨hsok, hk _ hm'⟩

/-! ### `WasmLoopFrame`: Fuel-Metered Countdown Loop Combinators -/

abbrev fuelLoopExpr (retTys : List WValTy) {ts : List Ty}
    (args0 : Tup (Arg Val) (T.i64 :: T.i64 :: ts))
    (exitExpr : Val T.i64 → Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (stepExpr : Cont (T.i64 :: T.i64 :: ts) → Val T.i64 → Val T.i64 →
      Tup Val ts → Expr Val Cont (wasmRetSig retTys)) : Expr Val Cont (wasmRetSig retTys) :=
  .group (sig := [T.i64 :: T.i64 :: ts]) (fun (lLoop, ()) => .cons (fun xs =>
    .let_ (.mk (.cmp .eq T.i64) (.var xs.2.1, .imm 0#64, ())) fun isDone =>
    .jnz (.var isDone.1) (exitExpr xs.1 xs.2.2)
      (.let_ (.mk (.cmp .eq T.i64) (.var xs.1, .imm 0#64, ())) fun outFuel =>
       .jnz (.var outFuel.1) (mkTrapExpr retTys 2#32 (.var xs.1))
         (.let_ (.mk (.sub T.i64) (.var xs.1, .imm 1#64, ())) fun fNext =>
           stepExpr lLoop fNext.1 xs.2.1 xs.2.2))) .nil)
    (fun (lLoop, ()) => .jump lLoop args0)

abbrev chunkLoopExpr (retTys : List WValTy) {ts : List Ty} (step : BitVec 64)
    (args0 : Tup (Arg Val) (T.i64 :: T.i64 :: ts))
    (exitExpr : Val T.i64 → Val T.i64 → Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (stepExpr : Cont (T.i64 :: T.i64 :: ts) → Val T.i64 → Val T.i64 →
      Tup Val ts → Expr Val Cont (wasmRetSig retTys)) : Expr Val Cont (wasmRetSig retTys) :=
  .group (sig := [T.i64 :: T.i64 :: ts]) (fun (lLoop, ()) => .cons (fun xs =>
    .let_ (.mk (.cmp .ult T.i64) (.var xs.2.1, .imm step, ())) fun isTail =>
    .jnz (.var isTail.1) (exitExpr xs.1 xs.2.1 xs.2.2)
      (.let_ (.mk (.cmp .eq T.i64) (.var xs.1, .imm 0#64, ())) fun outFuel =>
       .jnz (.var outFuel.1) (mkTrapExpr retTys 2#32 (.var xs.1))
         (.let_ (.mk (.sub T.i64) (.var xs.1, .imm 1#64, ())) fun fNext =>
           stepExpr lLoop fNext.1 xs.2.1 xs.2.2))) .nil)
    (fun (lLoop, ()) => .jump lLoop args0)

private theorem wp_fuel_loop_group {Γ : Env} {retTys : List WValTy} {Q : Post (wasmRetSig retTys)}
    {X : XPost} {ts : List Ty} (Inv : BitVec 64 → BitVec 64 → Tup Val ts → Mem 64 → Prop)
    (args0 : Tup (Arg Val) (T.i64 :: T.i64 :: ts)) (m0 : Mem 64)
    (exitExpr : Val T.i64 → Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (stepExpr : Cont (T.i64 :: T.i64 :: ts) → Val T.i64 → Val T.i64 →
      Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (hInit : Inv (vals args0).1 (vals args0).2.1 (vals args0).2.2 m0)
    (hExit : ∀ fHdr st m', Inv fHdr 0#64 st m' → wp Γ Q X (exitExpr fHdr st) m')
    (hTrap : ∀ fHdr rem st m', rem ≠ 0#64 → fHdr = 0#64 → Inv fHdr rem st m' →
      wp Γ Q X (mkTrapExpr retTys 2#32 (.var fHdr)) m')
    (hStep : ∀ lLoop (fHdr rem : Val T.i64) st m', rem ≠ 0#64 → fHdr ≠ 0#64 →
      (fHdr - 1#64).toNat < fHdr.toNat → (∀ f' rem' st' m'', rem'.toNat < rem.toNat →
        Inv f' rem' st' m'' → lLoop (f', rem', st') m'') →
      Inv fHdr rem st m' → wp Γ Q X (stepExpr lLoop (fHdr - 1#64) rem st) m') :
    wp Γ Q X (fuelLoopExpr retTys args0 exitExpr stepExpr) m0 := by
  refine wp_loop_group (fun n xs m' => xs.2.1.toNat = n ∧ Inv xs.1 xs.2.1 xs.2.2 m')
    (fun lLoop n xs m' hlLoop ⟨hn, hinv⟩ => ?_) (fun lLoop hlLoop => ?_)
  · rcases xs with ⟨fHdr, rem, st⟩; dsimp only at hn hinv; dsimp only [Blocks.get_here]
    wasm_wp_let; rw [wp_jnz_]; refine ⟨fun hd => ?_, fun hnd => ?_⟩
    · have hrem0 : rem = 0#64 := decide_eq_true_eq.mp hd
      subst hrem0; exact hExit fHdr st m' hinv
    · have hneR : rem ≠ 0#64 := decide_eq_false_iff_not.mp hnd; wasm_wp_let; rw [wp_jnz_]
      refine ⟨fun hf0 => hTrap fHdr rem st m' hneR (decide_eq_true_eq.mp hf0) hinv, fun hnzF => ?_⟩
      have hneF : fHdr ≠ 0#64 := decide_eq_false_iff_not.mp hnzF; wasm_wp_let
      exact hStep lLoop fHdr rem st m' hneR hneF (bv64_sub_one_lt hneF)
        (fun _ _ _ _ hlt hinv' => hlLoop _ (_, _, _) _ (hn ▸ hlt) ⟨rfl, hinv'⟩) hinv
  · rw [wp_jump_]; rcases args0 with ⟨a0, a1, ast⟩
    exact hlLoop (vals (ts := T.i64 :: T.i64 :: ts) (a0, a1, ast)).2.1.toNat _ m0 ⟨rfl, hInit⟩

private theorem wp_wasm_fuel_loop {Γ : Env} {retTys : List WValTy} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {X : XPost}
    {ts : List Ty} (Inv : BitVec 64 → BitVec 64 → Tup Val ts → Mem 64 → Prop)
    (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (hSafe : ∀ f' r' st' m', Inv f' r' st' m' →
      f'.toNat ≤ fuel0.toNat ∧ WasmMemInv hasMem vmCtx memBase curLen memCap R m')
    (args0 : Tup (Arg Val) (T.i64 :: T.i64 :: ts)) (m0 : Mem 64)
    (exitExpr : Val T.i64 → Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (stepExpr : Cont (T.i64 :: T.i64 :: ts) → Val T.i64 → Val T.i64 →
      Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (hInit : Inv (vals args0).1 (vals args0).2.1 (vals args0).2.2 m0)
    (hExit : ∀ fHdr st m', Inv fHdr 0#64 st m' →
      wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X (exitExpr fHdr st) m')
    (hStep : ∀ lLoop (fHdr rem : Val T.i64) st m', rem ≠ 0#64 → fHdr ≠ 0#64 →
      (fHdr - 1#64).toNat < fHdr.toNat → (∀ f' rem' st' m'', rem'.toNat < rem.toNat →
        Inv f' rem' st' m'' → lLoop (f', rem', st') m'') →
      Inv fHdr rem st m' → wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
        (stepExpr lLoop (fHdr - 1#64) rem st) m') :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (fuelLoopExpr retTys args0 exitExpr stepExpr) m0 :=
  wp_fuel_loop_group Inv args0 m0 exitExpr stepExpr hInit hExit
    (fun fHdr _ _ _ _ _ hinv =>
      let ⟨hf, hm⟩ := hSafe _ _ _ _ hinv
      wp_mkTrapExpr retTys 2#32 (Or.inr (Or.inr rfl)) (fuel := .var fHdr) hf hlen0 hm) hStep

theorem wp_fuel_ult_loop_group {Γ : Env} {retTys : List WValTy} {Q : Post (wasmRetSig retTys)}
    {X : XPost} {ts : List Ty} (Inv : BitVec 64 → BitVec 64 → Tup Val ts → Mem 64 → Prop)
    (step : BitVec 64) (args0 : Tup (Arg Val) (T.i64 :: T.i64 :: ts)) (m0 : Mem 64)
    (exitExpr : Val T.i64 → Val T.i64 → Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (stepExpr : Cont (T.i64 :: T.i64 :: ts) → Val T.i64 → Val T.i64 →
      Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (hInit : Inv (vals args0).1 (vals args0).2.1 (vals args0).2.2 m0)
    (hExit : ∀ fHdr rem st m', rem.toNat < step.toNat → Inv fHdr rem st m' →
      wp Γ Q X (exitExpr fHdr rem st) m')
    (hTrap : ∀ fHdr rem st m', step.toNat ≤ rem.toNat → fHdr = 0#64 → Inv fHdr rem st m' →
      wp Γ Q X (mkTrapExpr retTys 2#32 (.var fHdr)) m')
    (hStep : ∀ lLoop (fHdr rem : Val T.i64) st m', step.toNat ≤ rem.toNat → fHdr ≠ 0#64 →
      (fHdr - 1#64).toNat < fHdr.toNat → (∀ f' rem' st' m'', rem'.toNat < rem.toNat →
        Inv f' rem' st' m'' → lLoop (f', rem', st') m'') →
      Inv fHdr rem st m' → wp Γ Q X (stepExpr lLoop (fHdr - 1#64) rem st) m') :
    wp Γ Q X (chunkLoopExpr retTys step args0 exitExpr stepExpr) m0 := by
  refine wp_loop_group (fun n xs m' => xs.2.1.toNat = n ∧ Inv xs.1 xs.2.1 xs.2.2 m')
    (fun lLoop n xs m' hlLoop ⟨hn, hinv⟩ => ?_) (fun lLoop hlLoop => ?_)
  · rcases xs with ⟨fHdr, rem, st⟩; dsimp only at hn hinv; dsimp only [Blocks.get_here]
    wasm_wp_let; rw [wp_jnz_]; refine ⟨fun ht => ?_, fun hnt => ?_⟩
    · exact hExit fHdr rem st m' (bv64_ult_true (by simpa [arg_var_val] using ht)) hinv
    · have hge := bv64_ult_false (by simpa [arg_var_val] using hnt); wasm_wp_let; rw [wp_jnz_]
      refine ⟨fun hf0 => hTrap fHdr rem st m' hge (decide_eq_true_eq.mp hf0) hinv, fun hnzF => ?_⟩
      have hneF : fHdr ≠ 0#64 := decide_eq_false_iff_not.mp hnzF; wasm_wp_let
      exact hStep lLoop fHdr rem st m' hge hneF (bv64_sub_one_lt hneF)
        (fun _ _ _ _ hlt hinv' => hlLoop _ (_, _, _) _ (hn ▸ hlt) ⟨rfl, hinv'⟩) hinv
  · rw [wp_jump_]; rcases args0 with ⟨a0, a1, ast⟩
    exact hlLoop (vals (ts := T.i64 :: T.i64 :: ts) (a0, a1, ast)).2.1.toNat _ m0 ⟨rfl, hInit⟩

private theorem wp_wasm_chunk_loop {Γ : Env} {retTys : List WValTy} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {X : XPost}
    {ts : List Ty} (Inv : BitVec 64 → BitVec 64 → Tup Val ts → Mem 64 → Prop)
    (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (hSafe : ∀ f' r' st' m', Inv f' r' st' m' →
      f'.toNat ≤ fuel0.toNat ∧ WasmMemInv hasMem vmCtx memBase curLen memCap R m')
    (step : BitVec 64) (args0 : Tup (Arg Val) (T.i64 :: T.i64 :: ts)) (m0 : Mem 64)
    (exitExpr : Val T.i64 → Val T.i64 → Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (stepExpr : Cont (T.i64 :: T.i64 :: ts) → Val T.i64 → Val T.i64 →
      Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (hInit : Inv (vals args0).1 (vals args0).2.1 (vals args0).2.2 m0)
    (hExit : ∀ fHdr rem st m', rem.toNat < step.toNat → Inv fHdr rem st m' →
      wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
        (exitExpr fHdr rem st) m')
    (hStep : ∀ lLoop (fHdr rem : Val T.i64) st m', step.toNat ≤ rem.toNat → fHdr ≠ 0#64 →
      (fHdr - 1#64).toNat < fHdr.toNat → (∀ f' rem' st' m'', rem'.toNat < rem.toNat →
        Inv f' rem' st' m'' → lLoop (f', rem', st') m'') →
      Inv fHdr rem st m' → wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
        (stepExpr lLoop (fHdr - 1#64) rem st) m') :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (chunkLoopExpr retTys step args0 exitExpr stepExpr) m0 :=
  wp_fuel_ult_loop_group Inv step args0 m0 exitExpr stepExpr hInit hExit
    (fun fHdr _ _ _ _ _ hinv =>
      let ⟨hf, hm⟩ := hSafe _ _ _ _ hinv
      wp_mkTrapExpr retTys 2#32 (Or.inr (Or.inr rfl)) (fuel := .var fHdr) hf hlen0 hm) hStep

theorem wp_exact_fuel_loop {Γ : Env} {retTys : List WValTy}
    {Q : Post (wasmRetSig retTys)} {X : XPost} {ts : List Ty}
    (Inv : BitVec 64 → BitVec 64 → Tup Val ts → Mem 64 → Prop)
    (hFuelLe : ∀ f' r' st' m', Inv f' r' st' m' → r'.toNat ≤ f'.toNat)
    (args0 : Tup (Arg Val) (T.i64 :: T.i64 :: ts)) (m0 : Mem 64)
    (exitExpr : Val T.i64 → Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (stepExpr : Cont (T.i64 :: T.i64 :: ts) → Val T.i64 → Val T.i64 →
      Tup Val ts → Expr Val Cont (wasmRetSig retTys))
    (hInit : Inv (vals args0).1 (vals args0).2.1 (vals args0).2.2 m0)
    (hExit : ∀ fHdr st m', Inv fHdr 0#64 st m' → wp Γ Q X (exitExpr fHdr st) m')
    (hStep : ∀ lLoop (fHdr rem : Val T.i64) st m', rem ≠ 0#64 → fHdr ≠ 0#64 →
      (fHdr - 1#64).toNat < fHdr.toNat → (∀ f' rem' st' m'', rem'.toNat < rem.toNat →
        Inv f' rem' st' m'' → lLoop (f', rem', st') m'') →
      Inv fHdr rem st m' → wp Γ Q X (stepExpr lLoop (fHdr - 1#64) rem st) m') :
    wp Γ Q X (fuelLoopExpr retTys args0 exitExpr stepExpr) m0 :=
  wp_fuel_loop_group Inv args0 m0 exitExpr stepExpr hInit hExit
    (fun _ _ _ _ hneR hf0 hinv => False.elim <| hneR <| BitVec.eq_of_toNat_eq <| by
      have hle := hFuelLe _ _ _ _ hinv; rw [hf0] at hle; exact Nat.eq_zero_of_le_zero hle) hStep

theorem emitLoadMemLen_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (vc : Arg Val T.i64) (hvc : vc.val = vmCtx)
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (k : Arg Val T.i64 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (.var curLen)) mem) :
    wp Γ Q X (emitLoadMemLen vc k) mem := by
  dsimp only [emitLoadMemLen]; wasm_wp_let; rw [wp_load_]
  exact ⟨curLen, hvc ▸ loadVal_cell64 hm.focus_len, hk⟩

private theorem emitLoadAuxBase_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hasMem : Bool} {vmCtx memBase curLen memCap auxBase : BitVec 64} {auxBytes : Nat}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (vc : Arg Val T.i64) (hvc : vc.val = vmCtx)
    (hm : WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R mem)
    (k : Arg Val T.i64 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (.var auxBase)) mem) :
    wp Γ Q X (emitLoadAuxBase vc k) mem := by
  dsimp only [emitLoadAuxBase]; wasm_wp_let; rw [wp_load_]
  exact ⟨auxBase, hvc ▸ loadVal_cell64 hm.focus_auxPtr, hk⟩

theorem withAuxBase_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hasMem : Bool}
    {vmCtx memBase curLen memCap auxBase : BitVec 64} (ctx : WLowerCtx)
    {R : Mem 64 → Prop} {mem : Mem 64}
    (vc : Arg Val T.i64) (hvc : vc.val = vmCtx)
    (hm : WasmStateMemInv hasMem (decide (0 < ctx.auxBytes)) vmCtx memBase curLen memCap
      auxBase ctx.auxBytes R mem)
    (k : Arg Val T.i64 → Expr Val Cont rs)
    (hk : ∀ ab : Arg Val T.i64, (0 < ctx.auxBytes → ab.val = auxBase) → wp Γ Q X (k ab) mem) :
    wp Γ Q X (withAuxBase ctx vc k) mem := by
  by_cases h0 : ctx.auxBytes = 0
  · dsimp only [withAuxBase]; simp only [beq_iff_eq, h0, ↓reduceIte]
    exact hk (.imm 0#64) (fun h => by omega)
  · have hpos : 0 < ctx.auxBytes := Nat.pos_of_ne_zero h0
    have hb : (ctx.auxBytes == 0) = false := beq_false_of_ne h0
    have hdec : decide (0 < ctx.auxBytes) = true := decide_eq_true hpos
    dsimp only [withAuxBase]; simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact emitLoadAuxBase_wp vc hvc (hdec ▸ hm) k (hk (.var auxBase) (fun _ => rfl))

theorem emitAuxBounds_wp {Γ : Env} {X : XPost} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap auxBase fuel0 : BitVec 64}
    {auxBytes : Nat} (haux : auxBytes ≤ 2 ^ 32) {retTys : List WValTy}
    (ab f : Arg Val T.i64) (hab : ab.val = auxBase) (hf : f.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R mem)
    (idx : Arg Val T.i32) (arg : WMemArg) (bytes : Nat) (hb : bytes ≤ 8)
    (k : Arg Val T.i64 → Expr Val Cont (wasmRetSig retTys))
    (hk : idx.val.toNat + arg.offset.toNat + bytes ≤ auxBytes →
      wp Γ (WasmStatePost hasMem true vmCtx memBase memLen0 memCap auxBase fuel0 auxBytes
        retTys R) X
        (k (.var (auxBase + BitVec.ofNat 64 (idx.val.toNat + arg.offset.toNat)))) mem) :
    wp Γ (WasmStatePost hasMem true vmCtx memBase memLen0 memCap auxBase fuel0 auxBytes
      retTys R) X
      (emitAuxBounds retTys ab f auxBytes idx arg bytes k) mem := by
  dsimp only [emitAuxBounds]; wasm_wp_lets; rw [wp_jnz_]
  refine ⟨fun hin => ?_, fun _ => wp_mkTrapExpr retTys 1#32 (Or.inr (Or.inl rfl)) hf hlen0 hm⟩
  wasm_wp_lets; rw [hab, ptr_idx32_off]
  exact hk (auxBounds_toNat hb haux hin)

theorem wp_wasm_aux_load {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hasMem : Bool}
    {vmCtx memBase curLen memCap auxBase : BitVec 64} {auxBytes : Nat}
    (haux : auxBytes ≤ 2 ^ 32) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R mem)
    (w : WValTy) {ea : Nat} (hbnd : ea + w.bytes ≤ auxBytes)
    {k : Val w.toTy → Expr Val Cont rs} (hk : ∀ raw : Val w.toTy, wp Γ Q X (k raw) mem) :
    wp Γ Q X (.load w.toTy (.var (auxBase + BitVec.ofNat 64 ea)) k) mem := by
  rcases hm.load_valTy haux w hbnd with ⟨raw, hraw⟩; rw [wp_load_]; exact ⟨raw, hraw, hk raw⟩

theorem wp_wasm_aux_store {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hasMem : Bool}
    {vmCtx memBase curLen memCap auxBase : BitVec 64} {auxBytes : Nat}
    (haux : auxBytes ≤ 2 ^ 32) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R mem)
    (w : WValTy) {ea : Nat} (hbnd : ea + w.bytes ≤ auxBytes) (v : Arg Val w.toTy)
    {k : Expr Val Cont rs}
    (hk : ∀ m', WasmStateMemInv hasMem true vmCtx memBase curLen memCap auxBase auxBytes R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := w.toTy) v (.var (auxBase + BitVec.ofNat 64 ea)) k) mem := by
  rcases hm.store_valTy haux w hbnd v.val with ⟨hsok, hm'⟩
  rw [wp_store_]; exact ⟨hsok, hk _ hm'⟩

theorem emitMemAddrUnchecked_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {memBase : BitVec 64} (mb : Arg Val T.i64) (hmb : mb.val = memBase)
    (idx : Arg Val T.i32) (arg : WMemArg) (k : Arg Val T.i64 → Expr Val Cont rs) {mem : Mem 64}
    (hk : wp Γ Q X
      (k (.var (memBase + BitVec.ofNat 64 (idx.val.toNat + arg.offset.toNat)))) mem) :
    wp Γ Q X (emitMemAddrUnchecked mb idx arg k) mem := by
  dsimp only [emitMemAddrUnchecked]; wasm_wp_lets
  rw [hmb, ptr_idx32_off]; exact hk

theorem emitMemBounds_wp {Γ : Env} {X : XPost}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {retTys : List WValTy}
    (vc mb ml0 f : Arg Val T.i64) (hvc : vc.val = vmCtx) (hmb : mb.val = memBase)
    (hml0 : ml0.val.toNat ≤ curLen.toNat)
    (hf : f.val.toNat ≤ fuel0.toNat) (hlen0 : memLen0.toNat ≤ curLen.toNat)
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem) (idx : Arg Val T.i32)
    (arg : WMemArg) (checkEnd : Nat) (hEnd : checkEnd ≤ 2 ^ 32 + 8)
    (k : Arg Val T.i64 → Expr Val Cont (wasmRetSig retTys))
    (hk : idx.val.toNat + checkEnd ≤ curLen.toNat →
      wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
        (k (.var (memBase + BitVec.ofNat 64 (idx.val.toNat + arg.offset.toNat)))) mem) :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitMemBounds retTys vc mb ml0 f idx arg checkEnd k) mem := by
  dsimp only [emitMemBounds]; wasm_wp_lets
  refine wp_join_group (fun _ m' => m' = mem ∧ idx.val.toNat + checkEnd ≤ curLen.toNat)
    (fun _ _ m' ⟨hmEq, hLe⟩ => by
      subst hmEq; dsimp only [Blocks.get_here]; wasm_wp_lets
      rw [hmb, ptr_idx32_off]; exact hk hLe)
    (fun jOk hjOk => ?_)
  wasm_wp_let; rw [wp_jnz_]
  refine ⟨fun hin0 => ?_, fun _ => ?_⟩
  · rw [wp_jump_]
    exact hjOk () mem ⟨rfl, Nat.le_trans (memBounds_end_toNat hEnd hin0) hml0⟩
  · refine emitLoadMemLen_wp vc hvc hm _ ?_; wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun hin => ?_,
      fun _ => wp_mkTrapExpr retTys 1#32 (Or.inr (Or.inl rfl)) hf hlen0 hm⟩
    rw [wp_jump_]; exact hjOk () mem ⟨rfl, memBounds_end_toNat hEnd hin⟩

theorem emitMemSize_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (vc : Arg Val T.i64) (hvc : vc.val = vmCtx)
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem) (k : Arg Val T.i32 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (.var ((curLen >>> 16).setWidth 32))) mem) :
    wp Γ Q X (emitMemSize vc k) mem := by
  dsimp only [emitMemSize]; wasm_wp_let; rw [wp_load_]
  refine ⟨curLen, hvc ▸ loadVal_cell64 hm.focus_len, ?_⟩
  wasm_wp_lets; simp only [show ((16#64 : BitVec 64).toNat % 64) = 16 from rfl] at hk ⊢; exact hk

private theorem emitMemZeroPage_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vmCtx memBase curLen memCap : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (off : Nat) (hbnd : off + 65536 ≤ memCap.toNat) (pagePtr : Arg Val T.i64)
    (hptr : pagePtr.val = memBase + BitVec.ofNat 64 off)
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem) (kDone : Expr Val Cont rs)
    (hk : ∀ m', WasmMemInv true vmCtx memBase curLen memCap R m' → wp Γ Q X kDone m') :
    wp Γ Q X (emitMemZeroPage pagePtr kDone) mem := by
  dsimp only [emitMemZeroPage]
  refine wp_join_group (fun _ m' => WasmMemInv true vmCtx memBase curLen memCap R m')
    (fun _ _ m' hm' => hk m' hm') (fun jDone hjDone => ?_)
  let Inv : Nat → Tup Val [T.i64, T.i64] → Mem 64 → Prop := fun n zxs m' =>
    zxs.1.toNat ≤ 65536 ∧ zxs.1.toNat % 8 = 0 ∧ zxs.1.toNat / 8 = n ∧
      zxs.2.1 = memBase + BitVec.ofNat 64 (off + (65536 - zxs.1.toNat)) ∧
      WasmMemInv true vmCtx memBase curLen memCap R m'
  refine wp_loop_group Inv (fun lZero n (zRem, zPtr, ()) m' hlZero
      ⟨hRemLe, hMod8, hDiv8, hzPtr, hm'⟩ => by
    dsimp only at hRemLe hMod8 hDiv8 hzPtr; dsimp only [Blocks.get_here]; wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => by rw [wp_jump_]; exact hjDone () m' hm', fun hnz => ?_⟩
    have hRemPos := bv64_pos_of_ne (decide_eq_false_iff_not.mp hnz)
    rw [hzPtr]
    refine wp_wasm_store_w hm' .w64 (ea := off + (65536 - zRem.toNat))
      (by dsimp [WMemWidth.bytes]; omega) (.imm 0#64) fun m'' hm'' => ?_
    wasm_wp_lets; rw [wp_jump_]
    refine hlZero (n - 1) (zRem - 8#64, _, ()) m'' (by omega)
      ⟨by dsimp only; wnf_omega, by dsimp only; wnf_omega,
        by dsimp only; wnf_omega, ptr_add_nat (k := 8) (by dsimp only; wnf_omega),
        hm''⟩)
    fun lZero hlZero => by
      rw [wp_jump_]; refine hlZero 8192 (65536#64, pagePtr.val, ()) mem
        ⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, ?_, hm⟩
      dsimp only
      rw [hptr, show (65536#64 : BitVec 64).toNat = 65536 from rfl, Nat.sub_self, Nat.add_zero]

private theorem emitMemGrowLoop_wp {Γ : Env} {X : XPost} {retTys : List WValTy}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (jDone : Cont [T.i64, T.i32]) (pLen newLen f delta64 startPtr : Arg Val T.i64)
    (oldPages32 : Arg Val T.i32) (hf0 : f.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat) (hpLen : pLen.val = vmCtx + 8#64)
    (hNoWrap : curLen.toNat ≤ newLen.val.toNat) (hLeCap : newLen.val.toNat ≤ memCap.toNat)
    (hNewEq : newLen.val.toNat = curLen.toNat + delta64.val.toNat * 65536) (hStart :
      startPtr.val = memBase + BitVec.ofNat 64 (newLen.val.toNat - delta64.val.toNat * 65536))
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (hjDone : ∀ f' res len' m', f'.toNat ≤ f.val.toNat → curLen.toNat ≤ len'.toNat →
      WasmMemInv true vmCtx memBase len' memCap R m' → jDone (f', res, ()) m') :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitMemGrowLoop retTys jDone pLen newLen oldPages32 f delta64 startPtr) mem := by
  dsimp only [emitMemGrowLoop]
  wasm_wp_lets; rw [wp_jnz_]
  refine ⟨fun _ => ?_, fun _ =>
    wp_mkTrapExpr retTys 2#32 (Or.inr (Or.inr rfl)) (Nat.zero_le _) hlen0 hm⟩
  let Inv : BitVec 64 → BitVec 64 → Tup Val [T.i64] → Mem 64 → Prop := fun fHdr pRem st m' =>
    fHdr.toNat ≤ f.val.toNat ∧ pRem.toNat ≤ delta64.val.toNat ∧
      st.1 = memBase + BitVec.ofNat 64 (newLen.val.toNat - pRem.toNat * 65536) ∧
      WasmMemInv true vmCtx memBase curLen memCap R m'
  refine wp_wasm_fuel_loop Inv hlen0 (fun _ _ _ _ h => ⟨Nat.le_trans h.1 hf0, h.2.2.2⟩)
    (f, delta64, startPtr, ()) mem
    (fun fHdr _ => .store (t := T.i64) newLen pLen (.jump jDone (.var fHdr, oldPages32, ())))
    (fun lPage fNext pRem st => emitMemZeroPage (.var st.1)
      (.let_ (.mk (.sub T.i64) (.var pRem, .imm 1#64, ())) fun pRemN =>
       .let_ (.mk (.add T.i64) (.var st.1, .imm 65536#64, ())) fun pPtrN =>
         .jump lPage (.var fNext, .var pRemN.1, .var pPtrN.1, ())))
    ⟨Nat.le_refl _, Nat.le_refl _, hStart, hm⟩
    (fun fHdr _ m' ⟨hfHdr, _, _, hm'⟩ => by
      rcases hm'.store_len newLen.val hLeCap with ⟨hsok, hm''⟩; rw [wp_store_]
      refine ⟨by simpa [hpLen] using hsok, ?_⟩; rw [wp_jump_]
      exact hjDone fHdr oldPages32.val newLen.val _ hfHdr hNoWrap (by simpa [hpLen] using hm''))
    fun lPage fHdr pRem (pPtr, ()) m' hneR _ _ hRec ⟨hfHdr, hpRemLe, hpPtr, hm'⟩ => by
      dsimp only at hpPtr; have hRemPos := bv64_pos_of_ne hneR
      have hmul : 65536 ≤ pRem.toNat * 65536 := Nat.le_mul_of_pos_left 65536 hRemPos
      have hmul2 := Nat.mul_le_mul_right 65536 hpRemLe
      refine emitMemZeroPage_wp (newLen.val.toNat - pRem.toNat * 65536) (by omega) (.var pPtr)
        hpPtr hm' _ fun m'' hm'' => ?_; wasm_wp_lets; rw [wp_jump_]
      have hSub : (pRem - 1#64).toNat = pRem.toNat - 1 := bv64_sub_one_eq hneR
      refine hRec (fHdr - 1#64) (pRem - 1#64) (pPtr + 65536#64, ()) m'' (bv64_sub_one_lt hneR)
        ⟨by omega, by omega, ?_, hm''⟩
      rw [hpPtr]; exact ptr_add_nat (k := 65536) (by rw [hSub, Nat.sub_mul, Nat.one_mul]; omega)

theorem emitMemGrow_wp {Γ : Env} {X : XPost} {retTys : List WValTy}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (memMaxBytes : BitVec 64) (vc mb f : Arg Val T.i64) (delta32 : Arg Val T.i32)
    (hvc : vc.val = vmCtx) (hmb : mb.val = memBase) (hf : f.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (k : Arg Val T.i64 → Arg Val T.i32 → Expr Val Cont (wasmRetSig retTys))
    (hk : ∀ (f' : Arg Val T.i64) (res : Arg Val T.i32) (len' : BitVec 64) (m' : Mem 64),
      f'.val.toNat ≤ f.val.toNat → curLen.toNat ≤ len'.toNat →
      WasmMemInv true vmCtx memBase len' memCap R m' →
      wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X (k f' res) m') :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitMemGrow retTys memMaxBytes vc mb f delta32 k) mem := by
  dsimp only [emitMemGrow]
  let P : Tup Val [T.i64, T.i32] → Mem 64 → Prop := fun xs m' =>
    xs.1.toNat ≤ f.val.toNat ∧ ∃ len', curLen.toNat ≤ len'.toNat ∧
      WasmMemInv true vmCtx memBase len' memCap R m'
  refine wp_join_group P (fun _ xs m' ⟨hf', len', hle, hm'⟩ =>
    hk (.var xs.1) (.var xs.2.1) len' m' hf' hle hm') (fun jDone hjDone => ?_)
  wasm_wp_let; rw [wp_load_]; refine ⟨curLen, hvc ▸ loadVal_cell64 hm.focus_len, ?_⟩
  wasm_wp_let; rw [wp_load_]; refine ⟨memCap, hvc ▸ loadVal_cell64 hm.focus_cap, ?_⟩
  wasm_wp_lets; rw [wp_jnz_]
  refine ⟨fun _ => by rw [wp_jump_]; exact hjDone _ mem ⟨Nat.le_refl _, curLen, Nat.le_refl _, hm⟩,
    fun _ => ?_⟩
  wasm_wp_lets; simp only [show ((16#64 : BitVec 64).toNat % 64) = 16 from rfl]; wasm_wp_lets
  rw [wp_jnz_]
  refine ⟨fun hok => ?_, fun _ => by
    rw [wp_jump_]; exact hjDone _ mem ⟨Nat.le_refl _, curLen, Nat.le_refl _, hm⟩⟩
  simp only [arg_var_val, Bool.and_eq_true, BitVec.ule_eq_decide, decide_eq_true_eq] at hok
  wasm_wp_lets
  have hNoWrap : curLen.toNat ≤ (curLen + (delta32.val.setWidth 64 <<< 16)).toNat := hok.1.1
  have hNewEq : (curLen + (delta32.val.setWidth 64 <<< 16)).toNat =
      curLen.toNat + (delta32.val.setWidth 64).toNat * 65536 := by wnf_omega
  have hStart : mb.val + curLen = memBase + BitVec.ofNat 64
      ((curLen + (delta32.val.setWidth 64 <<< 16)).toNat -
        (delta32.val.setWidth 64).toNat * 65536) := by
    rw [hmb, hNewEq, Nat.add_sub_cancel, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact emitMemGrowLoop_wp jDone (.var (vc.val + 8#64)) _ f _ _ _ hf hlen0 (by simp [hvc])
    hNoWrap hok.1.2 hNewEq hStart hm fun f' res len' m' hf' hle hm' =>
      hjDone _ _ ⟨hf', len', hle, hm'⟩

private def FillLoopInv (vmCtx memBase curLen memCap fVal nVal : BitVec 64)
    (dstOff : Nat) (R : Mem 64 → Prop) :
    BitVec 64 → BitVec 64 → Tup Val [T.i64] → Mem 64 → Prop := fun fHdr rem st m' =>
  fHdr.toNat ≤ fVal.toNat ∧ rem.toNat ≤ nVal.toNat ∧
    st.1 = memBase + BitVec.ofNat 64 (dstOff + (nVal.toNat - rem.toNat)) ∧
    WasmMemInv true vmCtx memBase curLen memCap R m'

private theorem emitMemFillTail_wp {Γ : Env} {X : XPost} {retTys : List WValTy}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (jAfter : Cont [T.i64]) (byteVal : Arg Val T.i8) (f n64 dstPtr0 : Arg Val T.i64)
    (hf0 : f.val.toNat ≤ fuel0.toNat) (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (dstOff : Nat) (hBnd : dstOff + n64.val.toNat ≤ memCap.toNat)
    (hPtr0 : dstPtr0.val = memBase + BitVec.ofNat 64 dstOff)
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (hjAfter : ∀ f' m', f'.toNat ≤ f.val.toNat →
      WasmMemInv true vmCtx memBase curLen memCap R m' → jAfter (f', ()) m') :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitMemFillTail retTys jAfter byteVal f n64 dstPtr0) mem := by
  dsimp only [emitMemFillTail]
  refine wp_wasm_fuel_loop (FillLoopInv vmCtx memBase curLen memCap f.val n64.val dstOff R)
    hlen0 (fun _ _ _ _ h => ⟨Nat.le_trans h.1 hf0, h.2.2.2⟩)
    (f, n64, dstPtr0, ()) mem (fun fHdr _ => .jump jAfter (.var fHdr, ()))
    (fun lLoop fNext rem st => .store (t := T.i8) byteVal (.var st.1)
      (.let_ (.mk (.sub T.i64) (.var rem, .imm 1#64, ())) fun remN =>
       .let_ (.mk (.add T.i64) (.var st.1, .imm 1#64, ())) fun ptrN =>
         .jump lLoop (.var fNext, .var remN.1, .var ptrN.1, ())))
    ⟨Nat.le_refl _, Nat.le_refl _,
      by dsimp only [vals]; simp [hPtr0, Nat.sub_self, Nat.add_zero], hm⟩
    (fun fHdr _ m' ⟨hfHdr, _, _, hm'⟩ => by rw [wp_jump_]; exact hjAfter fHdr m' hfHdr hm')
    (fun _ fHdr rem (ptr, ()) m' hneR _ _ hRec ⟨hfHdr, hRemLe, hPtr, hm'⟩ => by
      dsimp only at hPtr; have := bv64_pos_of_ne hneR
      have := bv64_sub_one_eq hneR; rw [hPtr]
      refine wp_wasm_store_w hm' .w8 (ea := dstOff + (n64.val.toNat - rem.toNat))
        (by dsimp [WMemWidth.bytes]; omega) byteVal fun m'' hm'' => ?_
      wasm_wp_lets; rw [wp_jump_]
      exact hRec (fHdr - 1#64) (rem - 1#64) _ m'' (bv64_sub_one_lt hneR)
        ⟨by omega, by omega, ptr_add_nat (k := 1) (by omega), hm''⟩)

private theorem emitMemFillLoop_wp {Γ : Env} {X : XPost} {retTys : List WValTy}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (jAfter : Cont [T.i64]) (byteVal : Arg Val T.i8) (f n64 dstPtr0 : Arg Val T.i64)
    (hf0 : f.val.toNat ≤ fuel0.toNat) (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (dstOff : Nat) (hBnd : dstOff + n64.val.toNat ≤ memCap.toNat)
    (hPtr0 : dstPtr0.val = memBase + BitVec.ofNat 64 dstOff)
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (hjAfter : ∀ f' m', f'.toNat ≤ f.val.toNat →
      WasmMemInv true vmCtx memBase curLen memCap R m' → jAfter (f', ()) m') :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitMemFillLoop retTys jAfter byteVal f n64 dstPtr0) mem := by
  dsimp only [emitMemFillLoop]
  rw [wp_let_zext_eq, wp_let_mul_eq]
  dsimp only [Arg.val_var, Arg.val_imm, lift2]
  refine wp_wasm_chunk_loop (FillLoopInv vmCtx memBase curLen memCap f.val n64.val dstOff R)
    hlen0 (fun _ _ _ _ h => ⟨Nat.le_trans h.1 hf0, h.2.2.2⟩)
    8#64 (f, n64, dstPtr0, ()) mem
    (fun fHdr rem st =>
      emitMemFillTail retTys jAfter byteVal (.var fHdr) (.var rem) (.var st.1))
    (fun lWord fNext rem st => .store (t := T.i64)
        (.var ((byteVal.val.setWidth 64) * 0x0101010101010101#64)) (.var st.1)
      (.let_ (.mk (.sub T.i64) (.var rem, .imm 8#64, ())) fun remN =>
       .let_ (.mk (.add T.i64) (.var st.1, .imm 8#64, ())) fun ptrN =>
         .jump lWord (.var fNext, .var remN.1, .var ptrN.1, ())))
    ⟨Nat.le_refl _, Nat.le_refl _,
      by dsimp only [vals]; simp [hPtr0, Nat.sub_self, Nat.add_zero], hm⟩
    (fun fHdr rem (ptr, ()) m' _ ⟨hfT, hRemT, hPtrT, hmT⟩ =>
      emitMemFillTail_wp jAfter byteVal (.var fHdr) (.var rem) (.var ptr)
        (Nat.le_trans hfT hf0) hlen0 (dstOff + (n64.val.toNat - rem.toNat))
        (by dsimp only [arg_var_val]; omega) hPtrT hmT
        fun f' m'' hf' hm'' => hjAfter f' m'' (Nat.le_trans hf' hfT) hm'')
    fun _ fHdr rem (ptr, ()) m' hge _ _ hRec ⟨hfHdr, hRemLe, hPtr, hm'⟩ => by
      dsimp only at hPtr; have hRem8 : 8 ≤ rem.toNat := by simpa using hge
      have := bv64_sub_ofNat_eq hRem8 (by decide); rw [hPtr]
      refine wp_wasm_store_w hm' .w64 (ea := dstOff + (n64.val.toNat - rem.toNat))
        (by dsimp [WMemWidth.bytes]; omega) _ fun m'' hm'' => ?_
      wasm_wp_lets; rw [wp_jump_]
      exact hRec (fHdr - 1#64) (rem - 8#64) _ m''
        (bv64_sub_ofNat_lt (by decide) hRem8 (by decide))
        ⟨by omega, by omega, ptr_add_nat (k := 8) (by omega), hm''⟩

private theorem emitBulkFuelCheck_wp {Γ : Env} {X : XPost} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {retTys : List WValTy}
    {f : Arg Val T.i64} (n64 : Arg Val T.i64)
    (hlen0 : memLen0.toNat ≤ curLen.toNat) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem)
    (kOk : Expr Val Cont (wasmRetSig retTys))
    (hk : wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X kOk mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitBulkFuelCheck retTys f n64 kOk) mem := by
  dsimp only [emitBulkFuelCheck]; wasm_wp_lets; rw [wp_jnz_]
  refine ⟨fun _ => hk, fun _ => ?_⟩
  exact wp_mkTrapExpr retTys 2#32 (Or.inr (Or.inr rfl)) (Nat.zero_le _) hlen0 hm

theorem emitMemFill_wp {Γ : Env} {X : XPost} {retTys : List WValTy}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (vc mb f : Arg Val T.i64) (dst32 val32 n32 : Arg Val T.i32) (hvc : vc.val = vmCtx)
    (hmb : mb.val = memBase) (hf : f.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (k : Arg Val T.i64 → Expr Val Cont (wasmRetSig retTys))
    (hk : ∀ (f' : Arg Val T.i64) (m' : Mem 64), f'.val.toNat ≤ f.val.toNat →
      WasmMemInv true vmCtx memBase curLen memCap R m' →
      wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X (k f') m') :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitMemFill retTys vc mb f dst32 val32 n32 k) mem := by
  dsimp only [emitMemFill]; refine emitLoadMemLen_wp vc hvc hm _ ?_; wasm_wp_lets; rw [wp_jnz_]
  refine ⟨fun hin => ?_, fun _ => wp_mkTrapExpr retTys 1#32 (Or.inr (Or.inl rfl)) hf hlen0 hm⟩
  refine emitBulkFuelCheck_wp _ hlen0 hm _ ?_
  wasm_wp_lets
  refine wp_join_group (fun xs m' =>
      xs.1.toNat ≤ f.val.toNat ∧ WasmMemInv true vmCtx memBase curLen memCap R m')
    (fun _ xs m' ⟨hf', hm'⟩ => hk (.var xs.1) m' hf' hm') (fun jAfter hjAfter => ?_)
  exact emitMemFillLoop_wp jAfter _ f _ _ hf hlen0 dst32.val.toNat
    (by simp only [bv32_toNat_setWidth64, arg_var_val]
        exact Nat.le_trans (u32Add_toNat (by simpa using hin)) hm.1)
    (by simp only [arg_var_val, hmb, bv32_setWidth64_eq_ofNat]) hm
    fun f' m' hf' hm' => hjAfter _ m' ⟨hf', hm'⟩

private def CopyLoopInv (fwd : Bool) (vmCtx memBase curLen memCap fVal nVal : BitVec 64)
    (dOff sOff : Nat) (R : Mem 64 → Prop) :
    BitVec 64 → BitVec 64 → Tup Val [T.i64, T.i64] → Mem 64 → Prop := fun fHdr rem st m' =>
  fHdr.toNat ≤ fVal.toNat ∧ rem.toNat ≤ nVal.toNat ∧
    st.1 = memBase +
      BitVec.ofNat 64 (if fwd then dOff + (nVal.toNat - rem.toNat) else dOff + rem.toNat) ∧
    st.2.1 = memBase +
      BitVec.ofNat 64 (if fwd then sOff + (nVal.toNat - rem.toNat) else sOff + rem.toNat) ∧
    WasmMemInv true vmCtx memBase curLen memCap R m'

private def copyStepExpr {rs : List Ty} (w : WMemWidth) (fwd : Bool)
    (lLoop : Cont [T.i64, T.i64, T.i64, T.i64]) (fNext rem : Val T.i64)
    (st : Tup Val [T.i64, T.i64]) : Expr Val Cont rs :=
  let step := BitVec.ofNat 64 w.bytes
  .let_ (.mk (.sub T.i64) (.var rem, .imm step, ())) fun remN =>
    if fwd then .load w.memTy (.var st.2.1) fun v => .store (t := w.memTy) (.var v) (.var st.1)
      (.let_ (.mk (.add T.i64) (.var st.1, .imm step, ())) fun dPtrN =>
       .let_ (.mk (.add T.i64) (.var st.2.1, .imm step, ())) fun sPtrN =>
         .jump lLoop (.var fNext, .var remN.1, .var dPtrN.1, .var sPtrN.1, ()))
    else .let_ (.mk (.sub T.i64) (.var st.1, .imm step, ())) fun dPtrP =>
      .let_ (.mk (.sub T.i64) (.var st.2.1, .imm step, ())) fun sPtrP =>
      .load w.memTy (.var sPtrP.1) fun v => .store (t := w.memTy) (.var v) (.var dPtrP.1)
        (.jump lLoop (.var fNext, .var remN.1, .var dPtrP.1, .var sPtrP.1, ()))

private theorem copy_step_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vmCtx memBase curLen memCap fVal nVal : BitVec 64} {dOff sOff : Nat} {R : Mem 64 → Prop}
    (w : WMemWidth) (hw : 0 < w.bytes ∧ w.bytes < 2 ^ 64) (fwd : Bool)
    (lLoop : Cont [T.i64, T.i64, T.i64, T.i64]) (fHdr rem : BitVec 64)
    (st : Tup Val [T.i64, T.i64]) (m' : Mem 64)
    (hdBnd : dOff + nVal.toNat ≤ memCap.toNat) (hsBnd : sOff + nVal.toNat ≤ memCap.toNat)
    (hge : w.bytes ≤ rem.toNat) (hfLt : (fHdr - 1#64).toNat < fHdr.toNat)
    (hRec : ∀ f' rem' st' m'', rem'.toNat < rem.toNat →
      CopyLoopInv fwd vmCtx memBase curLen memCap fVal nVal dOff sOff R f' rem' st' m'' →
      lLoop (f', rem', st') m'')
    (hinv : CopyLoopInv fwd vmCtx memBase curLen memCap fVal nVal dOff sOff R
      fHdr rem st m') :
    wp Γ Q X (copyStepExpr w fwd lLoop (fHdr - 1#64) rem st) m' := by
  rcases st with ⟨dPtr, sPtr, ⟨⟩⟩
  rcases hinv with ⟨hfHdr, hRemLe, hdP, hsP, hm'⟩
  dsimp only [copyStepExpr] at hdP hsP ⊢
  have hRemSub : (rem - BitVec.ofNat 64 w.bytes).toNat = rem.toNat - w.bytes :=
    bv64_sub_ofNat_eq hge hw.2
  have hlt := bv64_sub_ofNat_lt hw.1 hge hw.2
  wasm_wp_lets; cases fwd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdP hsP ⊢; wasm_wp_lets
    have hdSub := bv64_ptr_sub_ofNat (base := memBase) (a := dOff + rem.toNat) (by omega) hw.2
    have hsSub := bv64_ptr_sub_ofNat (base := memBase) (a := sOff + rem.toNat) (by omega) hw.2
    rw [hsP, hdP, hsSub, hdSub]
    exact wp_wasm_load_w hm' w (by omega) fun v =>
      wp_wasm_store_w hm' w (by omega) (.var v) fun m'' hm'' => by
        rw [wp_jump_]
        exact hRec (fHdr - 1#64) _ _ m'' hlt
          ⟨by omega, by simp only [arg_var_val, hRemSub]; omega,
            by simp only [Bool.false_eq_true, ↓reduceIte, arg_var_val, hRemSub]
               exact congrArg (memBase + BitVec.ofNat 64 ·) (by omega),
            by simp only [Bool.false_eq_true, ↓reduceIte, arg_var_val, hRemSub]
               exact congrArg (memBase + BitVec.ofNat 64 ·) (by omega),
            hm''⟩
  · simp only [↓reduceIte] at hdP hsP ⊢; rw [hsP, hdP]
    exact wp_wasm_load_w hm' w (by omega) fun v =>
      wp_wasm_store_w hm' w (by omega) (.var v) fun m'' hm'' => by
        wasm_wp_lets; rw [wp_jump_]
        exact hRec (fHdr - 1#64) _ _ m'' hlt
          ⟨by omega, by simp only [arg_var_val, hRemSub]; omega,
            ptr_add_nat (k := w.bytes) (by simp only [↓reduceIte, arg_var_val, hRemSub]; omega),
            ptr_add_nat (k := w.bytes) (by simp only [↓reduceIte, arg_var_val, hRemSub]; omega),
            hm''⟩

private theorem emitMemCopyTail_wp {Γ : Env} {X : XPost} (fwd : Bool) (retTys : List WValTy)
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (jAfter : Cont [T.i64]) (f n64 dPtr0 sPtr0 : Arg Val T.i64)
    (hf0 : f.val.toNat ≤ fuel0.toNat) (hlen0 : memLen0.toNat ≤ curLen.toNat) (dOff sOff : Nat)
    (hdBnd : dOff + n64.val.toNat ≤ memCap.toNat) (hsBnd : sOff + n64.val.toNat ≤ memCap.toNat)
    (hdPtr : dPtr0.val = memBase + BitVec.ofNat 64 (if fwd then dOff else dOff + n64.val.toNat))
    (hsPtr : sPtr0.val = memBase + BitVec.ofNat 64 (if fwd then sOff else sOff + n64.val.toNat))
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (hjAfter : ∀ f' m', f'.toNat ≤ f.val.toNat →
      WasmMemInv true vmCtx memBase curLen memCap R m' → jAfter (f', ()) m') :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitMemCopyTail fwd retTys jAfter f n64 dPtr0 sPtr0) mem := by
  dsimp only [emitMemCopyTail]
  refine wp_wasm_fuel_loop (CopyLoopInv fwd vmCtx memBase curLen memCap f.val n64.val dOff sOff R)
    hlen0 (fun _ _ _ _ h => ⟨Nat.le_trans h.1 hf0, h.2.2.2.2⟩)
    (f, n64, dPtr0, sPtr0, ()) mem (fun fHdr _ => .jump jAfter (.var fHdr, ()))
    (copyStepExpr .w8 fwd) ⟨Nat.le_refl _, Nat.le_refl _,
      by cases fwd <;> (dsimp only [vals]; simp [hdPtr, Nat.sub_self, Nat.add_zero]),
      by cases fwd <;> (dsimp only [vals]; simp [hsPtr, Nat.sub_self, Nat.add_zero]), hm⟩
    (fun fHdr _ m' ⟨hfHdr, _, _, _, hm'⟩ => by rw [wp_jump_]; exact hjAfter fHdr m' hfHdr hm')
    fun lLoop fHdr rem st m' hneR _ hfLt hRec hinv =>
      copy_step_wp .w8 ⟨by decide, by decide⟩ fwd lLoop fHdr rem st m'
        hdBnd hsBnd (bv64_pos_of_ne hneR) hfLt hRec hinv

private theorem emitMemCopyLoop_wp {Γ : Env} {X : XPost} (fwd : Bool) (retTys : List WValTy)
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (jAfter : Cont [T.i64]) (f n64 dPtr0 sPtr0 : Arg Val T.i64)
    (hf0 : f.val.toNat ≤ fuel0.toNat) (hlen0 : memLen0.toNat ≤ curLen.toNat) (dOff sOff : Nat)
    (hdBnd : dOff + n64.val.toNat ≤ memCap.toNat) (hsBnd : sOff + n64.val.toNat ≤ memCap.toNat)
    (hdPtr : dPtr0.val = memBase + BitVec.ofNat 64 (if fwd then dOff else dOff + n64.val.toNat))
    (hsPtr : sPtr0.val = memBase + BitVec.ofNat 64 (if fwd then sOff else sOff + n64.val.toNat))
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (hjAfter : ∀ f' m', f'.toNat ≤ f.val.toNat →
      WasmMemInv true vmCtx memBase curLen memCap R m' → jAfter (f', ()) m') :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitMemCopyLoop fwd retTys jAfter f n64 dPtr0 sPtr0) mem := by
  dsimp only [emitMemCopyLoop]
  refine wp_wasm_chunk_loop (CopyLoopInv fwd vmCtx memBase curLen memCap f.val n64.val dOff sOff R)
    hlen0 (fun _ _ _ _ h => ⟨Nat.le_trans h.1 hf0, h.2.2.2.2⟩)
    8#64 (f, n64, dPtr0, sPtr0, ()) mem
    (fun fHdr rem st =>
      emitMemCopyTail fwd retTys jAfter (.var fHdr) (.var rem) (.var st.1) (.var st.2.1))
    (copyStepExpr .w64 fwd) ⟨Nat.le_refl _, Nat.le_refl _,
      by cases fwd <;> (dsimp only [vals]; simp [hdPtr, Nat.sub_self, Nat.add_zero]),
      by cases fwd <;> (dsimp only [vals]; simp [hsPtr, Nat.sub_self, Nat.add_zero]), hm⟩
    (fun fHdr rem (dPtr, sPtr, ()) m' _ ⟨hfT, hRemT, hdPT, hsPT, hmT⟩ => by
      dsimp only at hdPT hsPT
      cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdPT hsPT
      · exact emitMemCopyTail_wp false retTys jAfter (.var fHdr) (.var rem) (.var dPtr) (.var sPtr)
          (Nat.le_trans hfT hf0) hlen0 dOff sOff (by dsimp only [arg_var_val]; omega)
          (by dsimp only [arg_var_val]; omega) (by simpa using hdPT) (by simpa using hsPT) hmT
          fun f' m'' hf' hm'' => hjAfter f' m'' (Nat.le_trans hf' hfT) hm''
      · exact emitMemCopyTail_wp true retTys jAfter (.var fHdr) (.var rem) (.var dPtr) (.var sPtr)
          (Nat.le_trans hfT hf0) hlen0 (dOff + (n64.val.toNat - rem.toNat))
          (sOff + (n64.val.toNat - rem.toNat)) (by dsimp only [arg_var_val]; omega)
          (by dsimp only [arg_var_val]; omega) (by simpa using hdPT) (by simpa using hsPT) hmT
          fun f' m'' hf' hm'' => hjAfter f' m'' (Nat.le_trans hf' hfT) hm'')
    fun lWord fHdr rem st m' hge _ hfLt hRec hinv =>
      copy_step_wp .w64 ⟨by decide, by decide⟩ fwd lWord fHdr rem st m'
        hdBnd hsBnd (by simpa using hge) hfLt hRec hinv

theorem emitMemCopy_wp {Γ : Env} {X : XPost} {retTys : List WValTy}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (vc mb f : Arg Val T.i64) (dst32 src32 n32 : Arg Val T.i32) (hvc : vc.val = vmCtx)
    (hmb : mb.val = memBase) (hf : f.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (k : Arg Val T.i64 → Expr Val Cont (wasmRetSig retTys))
    (hk : ∀ (f' : Arg Val T.i64) (m' : Mem 64), f'.val.toNat ≤ f.val.toNat →
      WasmMemInv true vmCtx memBase curLen memCap R m' →
      wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X (k f') m') :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitMemCopy retTys vc mb f dst32 src32 n32 k) mem := by
  dsimp only [emitMemCopy]; refine emitLoadMemLen_wp vc hvc hm _ ?_; wasm_wp_lets; rw [wp_jnz_]
  refine ⟨fun hin => ?_, fun _ => wp_mkTrapExpr retTys 1#32 (Or.inr (Or.inl rfl)) hf hlen0 hm⟩
  simp only [arg_var_val, Bool.and_eq_true] at hin
  refine emitBulkFuelCheck_wp _ hlen0 hm _ ?_
  refine wp_join_group (fun xs m' =>
      xs.1.toNat ≤ f.val.toNat ∧ WasmMemInv true vmCtx memBase curLen memCap R m')
    (fun _ xs m' ⟨hf', hm'⟩ => hk (.var xs.1) m' hf' hm') (fun jAfter hjAfter => ?_)
  wasm_wp_lets; rw [wp_jnz_]
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> (
    wasm_wp_lets
    refine emitMemCopyLoop_wp _ retTys jAfter f _ _ _ hf hlen0 dst32.val.toNat src32.val.toNat
      (by simp only [bv32_toNat_setWidth64, arg_var_val]
          exact Nat.le_trans (u32Add_toNat hin.1) hm.1)
      (by simp only [bv32_toNat_setWidth64, arg_var_val]
          exact Nat.le_trans (u32Add_toNat hin.2) hm.1)
      (by simp only [arg_var_val, hmb, Bool.false_eq_true, ↓reduceIte, bv32_setWidth64_eq_ofNat,
        bv32_ofNat64_toNat, bv64_ofNat_add_eq])
      (by simp only [arg_var_val, hmb, Bool.false_eq_true, ↓reduceIte, bv32_setWidth64_eq_ofNat,
        bv32_ofNat64_toNat, bv64_ofNat_add_eq])
      hm fun f' m' hf' hm' => hjAfter _ m' ⟨hf', hm'⟩)

/-! ## `callsOk` Preservation for Bulk-Memory Emitters -/

theorem emitLoadMemLen_callsOk (allowed : List SigEntry) (exits : List Sym) {rs : List Ty}
    (vc : Arg (fun _ => Unit) T.i64)
    (k : Arg (fun _ => Unit) T.i64 → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ ml, (k ml).callsOk allowed exits) :
    (emitLoadMemLen vc k).callsOk allowed exits := hk _

private theorem emitLoadAuxBase_callsOk (allowed : List SigEntry) (exits : List Sym) {rs : List Ty}
    (vc : Arg (fun _ => Unit) T.i64)
    (k : Arg (fun _ => Unit) T.i64 → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ ab, (k ab).callsOk allowed exits) :
    (emitLoadAuxBase vc k).callsOk allowed exits := hk _

theorem withAuxBase_callsOk (ctx : WLowerCtx) (allowed : List SigEntry) (exits : List Sym)
    {rs : List Ty} (vc : Arg (fun _ => Unit) T.i64)
    (k : Arg (fun _ => Unit) T.i64 → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ ab, (k ab).callsOk allowed exits) :
    (withAuxBase ctx vc k).callsOk allowed exits := by
  by_cases h0 : ctx.auxBytes == 0
  · dsimp only [withAuxBase]; simp only [h0, ↓reduceIte]; exact hk _
  · dsimp only [withAuxBase]; simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hk _

theorem emitAuxBounds_callsOk (allowed : List SigEntry) (exits : List Sym) (retTys : List WValTy)
    (ab f : Arg (fun _ => Unit) T.i64) (auxBytes : Nat) (idx : Arg (fun _ => Unit) T.i32)
    (arg : WMemArg) (bytes : Nat)
    (k : Arg (fun _ => Unit) T.i64 → Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig retTys))
    (hk : ∀ p, (k p).callsOk allowed exits) :
    (emitAuxBounds retTys ab f auxBytes idx arg bytes k).callsOk allowed exits := by
  dsimp only [emitAuxBounds, mkTrapExpr, Expr.callsOk]; exact ⟨hk _, trivial⟩

theorem emitMemAddrUnchecked_callsOk (allowed : List SigEntry) (exits : List Sym) {rs : List Ty}
    (mb : Arg (fun _ => Unit) T.i64) (idx : Arg (fun _ => Unit) T.i32) (arg : WMemArg)
    (k : Arg (fun _ => Unit) T.i64 → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ p, (k p).callsOk allowed exits) :
    (emitMemAddrUnchecked mb idx arg k).callsOk allowed exits := hk _

theorem emitMemBounds_callsOk (allowed : List SigEntry) (exits : List Sym) (retTys : List WValTy)
    (vc mb ml0 f : Arg (fun _ => Unit) T.i64) (idx : Arg (fun _ => Unit) T.i32) (arg : WMemArg)
    (checkEnd : Nat) (k : Arg (fun _ => Unit) T.i64 → Expr (fun _ => Unit) (fun _ => Unit)
      (wasmRetSig retTys)) (hk : ∀ p, (k p).callsOk allowed exits) :
    (emitMemBounds retTys vc mb ml0 f idx arg checkEnd k).callsOk allowed exits := by
  dsimp only [emitMemBounds, emitLoadMemLen, mkTrapExpr, Expr.callsOk, Blocks.callsOk]
  exact ⟨⟨hk _, trivial⟩, trivial, trivial, trivial⟩

theorem emitMemSize_callsOk (allowed : List SigEntry) (exits : List Sym) {rs : List Ty}
    (vc : Arg (fun _ => Unit) T.i64)
    (k : Arg (fun _ => Unit) T.i32 → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ p, (k p).callsOk allowed exits) :
    (emitMemSize vc k).callsOk allowed exits := hk _

private theorem emitMemGrowLoop_callsOk (allowed : List SigEntry) (exits : List Sym)
    (retTys : List WValTy) (jDone : Unit) (pLen newLen : Arg (fun _ => Unit) T.i64)
    (op32 : Arg (fun _ => Unit) T.i32) (f d64 sp : Arg (fun _ => Unit) T.i64) :
    (emitMemGrowLoop retTys jDone pLen newLen op32 f d64 sp).callsOk allowed exits := by
  dsimp only [emitMemGrowLoop, emitMemZeroPage, mkTrapExpr, Expr.callsOk, Blocks.callsOk]
  repeat (first | exact trivial | apply And.intro)

theorem emitMemGrow_callsOk (allowed : List SigEntry) (exits : List Sym) (retTys : List WValTy)
    (memMaxBytes : BitVec 64) (vc mb f : Arg (fun _ => Unit) T.i64)
    (d32 : Arg (fun _ => Unit) T.i32)
    (k : Arg (fun _ => Unit) T.i64 → Arg (fun _ => Unit) T.i32 →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig retTys))
    (hk : ∀ f' r, (k f' r).callsOk allowed exits) :
    (emitMemGrow retTys memMaxBytes vc mb f d32 k).callsOk allowed exits := by
  dsimp only [emitMemGrow, Expr.callsOk, Blocks.callsOk]
  repeat (first | exact trivial | exact hk _ _ |
    exact emitMemGrowLoop_callsOk allowed exits _ _ _ _ _ _ _ _ | apply And.intro)

private theorem emitMemFillLoop_callsOk (allowed : List SigEntry) (exits : List Sym)
    (retTys : List WValTy) (jAfter : Unit) (bv : Arg (fun _ => Unit) T.i8)
    (f n64 dp0 : Arg (fun _ => Unit) T.i64) :
    (emitMemFillLoop retTys jAfter bv f n64 dp0).callsOk allowed exits := by
  dsimp only [emitMemFillLoop, emitMemFillTail, mkTrapExpr, Expr.callsOk, Blocks.callsOk]
  repeat (first | exact trivial | apply And.intro)

theorem emitMemFill_callsOk (allowed : List SigEntry) (exits : List Sym) (retTys : List WValTy)
    (vc mb f : Arg (fun _ => Unit) T.i64) (d32 v32 n32 : Arg (fun _ => Unit) T.i32)
    (k : Arg (fun _ => Unit) T.i64 → Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig retTys))
    (hk : ∀ f', (k f').callsOk allowed exits) :
    (emitMemFill retTys vc mb f d32 v32 n32 k).callsOk allowed exits := by
  dsimp only [emitMemFill, emitBulkFuelCheck, emitLoadMemLen, mkTrapExpr, Expr.callsOk,
    Blocks.callsOk]
  repeat (first | exact trivial | exact hk _ |
    exact emitMemFillLoop_callsOk allowed exits _ _ _ _ _ _ | apply And.intro)

private theorem emitMemCopyLoop_callsOk (allowed : List SigEntry) (exits : List Sym) (fwd : Bool)
    (retTys : List WValTy) (jAfter : Unit) (f n64 dp0 sp0 : Arg (fun _ => Unit) T.i64) :
    (emitMemCopyLoop fwd retTys jAfter f n64 dp0 sp0).callsOk allowed exits := by
  cases fwd <;> (dsimp only [emitMemCopyLoop, emitMemCopyTail, mkTrapExpr, Expr.callsOk,
    Blocks.callsOk]; simp only [Bool.false_eq_true, ↓reduceIte]) <;>
    repeat (first | exact trivial | apply And.intro)

theorem emitMemCopy_callsOk (allowed : List SigEntry) (exits : List Sym) (retTys : List WValTy)
    (vc mb f : Arg (fun _ => Unit) T.i64) (d32 s32 n32 : Arg (fun _ => Unit) T.i32)
    (k : Arg (fun _ => Unit) T.i64 → Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig retTys))
    (hk : ∀ f', (k f').callsOk allowed exits) :
    (emitMemCopy retTys vc mb f d32 s32 n32 k).callsOk allowed exits := by
  dsimp only [emitMemCopy, emitBulkFuelCheck, emitLoadMemLen, mkTrapExpr, Expr.callsOk,
    Blocks.callsOk]
  repeat (first | exact trivial | exact hk _ |
    exact emitMemCopyLoop_callsOk allowed exits _ _ _ _ _ _ _ | apply And.intro)

end LeanQbe.T.Wasm
