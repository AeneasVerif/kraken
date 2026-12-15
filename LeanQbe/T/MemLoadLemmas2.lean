module

public import LeanQbe.T.MemLoadLemmas1
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassEnvKit

/-!
# `MemLoad` Correctness Part 2: Memory Cache, Summary & Immediate Invariants

* `MemCacheGood`, `InvEntry`, `InvMemGood`, `InvKeysGood`
* `SummaryPreserves`, `KLGood`, `EqG`, `EqD`, `ImmReqSat`, `MLDGood`, `ImmGood`
* `lookupCache_mem`, `trieMap_find?`, `trieMergeWith_find?`, `trieEraseRange_find?`
-/

set_option autoImplicit false

namespace LeanQbe.T

open MemLoadImpl

/-- Semantic agreement of a dominating cache entry with valuation `ρ` and memory `m`. -/
@[expose] public def MemEntryGood (ρ : FEnv) (next : Nat)
    (e : CacheEntry Val) (m : Mem 64) : Prop :=
  e.ak.FLt next ∧ e.valKey.FLt next ∧ e.valKey.fev ρ = e.val.val ∧
    loadVal m e.ty (e.ak.eval ρ) = some e.val.val ∧ LowGood ρ next e.low e.val.val
/-- Dominating cache invariant: every cached entry agrees with `ρ` and `m`. -/
@[expose] public def MemCacheGood (ρ : FEnv) (next : Nat) (cache : List (CacheEntry Val))
    (m : Mem 64) : Prop :=
  ∀ e ∈ cache, MemEntryGood ρ next e m
section InvEntryDef
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
/-- Static invariant entry captured at `.group` entry (`addr` is fixed across inner binders). -/
public structure InvEntry : Type where
  ak : MemAddrKey
  addr : BitVec 64
  ty : Ty
  val : Val ty
end InvEntryDef
/-- Memory-only agreement for group invariant entries (independent of `ρ` and `next`). -/
@[expose] public def InvMemGood (inv : List InvEntry) (m : Mem 64) : Prop :=
  ∀ e ∈ inv, loadVal m e.ty e.addr = some e.val
/-- Static address-key agreement for group invariant entries below `next`. -/
@[expose] public def InvKeysGood (ρ : FEnv) (next : Nat) (inv : List InvEntry) : Prop :=
  ∀ e ∈ inv, e.ak.FLt next ∧ e.ak.eval ρ = e.addr
/-- Summary preservation condition: `s` has no `.call` (`≠ .unknown`) and every write span in `s`
is provably disjoint from every entry in `inv`. -/
@[expose] public def SummaryPreserves (s : MemSummary) (inv : List InvEntry) : Prop :=
  ∀ e ∈ inv, MemSummary.casesOn s (fun ws =>
    ∀ w ∈ ws, e.ak.sameBase w.ak = true ∧
      spanDisjoint w.ak.off w.bytes e.ak.off e.ty.bytes = true) False
/-- Label carrying a unique de Bruijn level alongside its `Cont` continuation. -/
public abbrev LCont : List Ty → Type := fun ts => Nat × Cont ts
namespace MemLoadImpl
/-- Tag a continuation tuple with consecutive de Bruijn levels starting at `nl`. -/
@[expose] public def tagConts (nl : Nat) : {sig : List (List Ty)} → Tup Cont sig → Tup LCont sig
  | [] => fun _ => ()
  | _ :: _ => fun p => ((nl, p.1), tagConts (nl + 1) p.2)
end MemLoadImpl
/-- Context invariant linking `K`-level labels `KL` to `LCont`. -/
@[expose] public def KLGood (nl : Nat) (Dk : Ctx KL LCont) : Prop :=
  ∀ p ∈ Dk, p.2.1 = p.2.2.1 ∧ p.2.2.1 < nl
/-- Context invariant linking `Val` identically between `eL` and `e₂`. -/
@[expose] public def EqG (G₂ : Ctx Val Val) : Prop := ∀ p ∈ G₂, p.2.1 = p.2.2
/-- Context invariant linking `Cont` to `LCont` between `e₂` and `eL`. -/
@[expose] public def EqD (D₂ : Ctx Cont LCont) : Prop := ∀ p ∈ D₂, p.2.1 = p.2.2.2
/-- Static `ImmReqSat` requirement linking symbolic reaching `rt.imm` to fixed `InvEntry`s. -/
@[expose] public def ImmReqSat (imms? : Option (List SymImmEntry)) (req : List InvEntry) : Prop :=
  Option.casesOn imms? (req = []) fun imms =>
    ∀ r ∈ req, (⟨r.ak, r.ty, r.val⟩ : SymImmEntry) ∈ imms
/-- Context level bound `p.2.2.1 < nl` on continuation context `D`. -/
@[expose] public def MLDGood (nl : Nat) (D : Ctx Cont LCont) : Prop := ∀ p ∈ D, p.2.2.1 < nl
/-- Dominating symbolic constant-store invariant under `(ρ, next, m)`. -/
@[expose] public def ImmGood (ρ : FEnv) (next : Nat) (immCache : List SymImmEntry)
    (m : Mem 64) : Prop :=
  ∀ e ∈ immCache, e.ak.FLt next ∧ loadVal m e.ty (e.ak.eval ρ) = some e.val
public theorem MemCacheGood.upd_one {ρ : FEnv} {next : Nat}
    {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) {u : Ty} (v : Val u) :
    MemCacheGood (fupd ρ next v) (next + 1) cache m := fun e he => by
  obtain ⟨hak, hv, hev, hld, hlow⟩ := hc e he
  exact ⟨hak.mono, hv.mono, (FKey.fev_fupd v hv).trans hev,
    (MemAddrKey.eval_fupd v hak).symm ▸ hld, hlow.upd_one v⟩
public theorem MemCacheGood.upd_fupdTup {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)}
    {m : Mem 64} (hc : MemCacheGood ρ next cache m) {ts : List Ty} (xs : Tup Val ts) :
    MemCacheGood (fupdTup ρ next xs) (next + ts.length) cache m := fun e he => by
  obtain ⟨hak, hv, hev, hld, hlow⟩ := hc e he
  exact ⟨hak.add, hv.add, (FKey.fev_fupdTup xs hv).trans hev,
    (MemAddrKey.eval_fupdTup xs hak).symm ▸ hld, hlow.upd_fupdTup xs⟩
public theorem InvKeysGood.upd_one {ρ : FEnv} {next : Nat} {inv : List InvEntry}
    (hi : InvKeysGood ρ next inv) {u : Ty} (v : Val u) :
    InvKeysGood (fupd ρ next v) (next + 1) inv := fun e he =>
  ⟨(hi e he).1.mono, (MemAddrKey.eval_fupd v (hi e he).1).trans (hi e he).2⟩
public theorem InvKeysGood.upd_fupdTup {ρ : FEnv} {next : Nat} {inv : List InvEntry}
    (hi : InvKeysGood ρ next inv) {ts : List Ty} (xs : Tup Val ts) :
    InvKeysGood (fupdTup ρ next xs) (next + ts.length) inv := fun e he =>
  ⟨(hi e he).1.add, (MemAddrKey.eval_fupdTup xs (hi e he).1).trans (hi e he).2⟩
private theorem loadVal_storeMem_disjoint_key {ρ : FEnv} (m : Mem 64) {akW akE : MemAddrKey}
    {tW tE : Ty} {ptr addr : BitVec 64} {vW : Val tW} {vE : Val tE}
    (hptr : akW.eval ρ = ptr) (haddr : akE.eval ρ = addr)
    (hsb : akE.sameBase akW = true) (hsp : spanDisjoint akW.off tW.bytes akE.off tE.bytes = true)
    (hld : loadVal m tE addr = some vE) : loadVal (storeMem m tW ptr vW) tE addr = some vE := by
  have hbase := MemAddrKey.baseEval_eq_of_sameBase ρ hsb
  have hdisj := spanDisjoint_sound hsp (akW.baseEval ρ)
  have heW : akW.baseEval ρ + akW.off = ptr := hptr
  have heE : akW.baseEval ρ + akE.off = addr := by rw [← haddr]; simp only [MemAddrKey.eval, hbase]
  rw [← heW, ← heE, loadVal_storeMem_disjoint m tW tE (akW.baseEval ρ + akW.off)
    (akW.baseEval ρ + akE.off) vW hdisj, heE]; exact hld
public theorem MemCacheGood.store_filter {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)}
    {m : Mem 64} (hc : MemCacheGood ρ next cache m) (akW : MemAddrKey)
    (t : Ty) (ptr : BitVec 64) (v : Val t) (hptr : akW.eval ρ = ptr) :
    MemCacheGood ρ next (filterCacheWrite akW t.bytes cache) (storeMem m t ptr v) := fun e he => by
  dsimp only [filterCacheWrite] at he; rw [List.mem_filter] at he
  dsimp only [entryDisjointWrite] at he; rw [Bool.and_eq_true] at he
  obtain ⟨hakflt, hvflt, hev, hld, hlow⟩ := hc e he.1
  exact ⟨hakflt, hvflt, hev, loadVal_storeMem_disjoint_key m hptr rfl he.2.1 he.2.2 hld, hlow⟩
public theorem MemCacheGood.store_push {ρ : FEnv} {next : Nat}
    {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) {akW : MemAddrKey} {t : Ty}
    {vout : Arg Val t} {vkey : FKey t} {vlow : Option (LowView Val t)}
    {ptr : BitVec 64} {v : Val t} (hakflt : akW.FLt next) (hvflt : vkey.FLt next)
    (hev : vkey.fev ρ = vout.val) (hv : vout.val = v) (hlow : LowGood ρ next vlow vout.val)
    (hptr : akW.eval ρ = ptr) (hbytes : t.bytes ≤ 2 ^ 64) :
    MemCacheGood ρ next (⟨akW, t, vout, vkey, vlow⟩ :: filterCacheWrite akW t.bytes cache)
      (storeMem m t ptr v) := fun e he => by cases he with
  | head =>
    refine ⟨hakflt, hvflt, hev, ?_, hlow⟩; rw [hptr, hv]; exact loadVal_storeMem m t ptr v hbytes
  | tail _ he => exact hc.store_filter akW t ptr v hptr e he
public theorem MemCacheGood.cons_load {ρ : FEnv} {next : Nat}
    {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) {ak : MemAddrKey} {t : Ty} {v : Val t}
    (hakflt : ak.FLt next) (hld : loadVal m t (ak.eval ρ) = some v) :
    MemCacheGood (fupd ρ next v) (next + 1) (⟨ak, t, .var v, .var next, none⟩ :: cache) m :=
  fun e he => by cases he with
  | head => refine ⟨hakflt.mono, Nat.lt_succ_self _, fupd_eq ρ next v,
      by rw [MemAddrKey.eval_fupd v hakflt]; exact hld, trivial⟩
  | tail _ he => exact hc.upd_one v e he
private theorem int_ofBytes_append (xs ys : List UInt8) :
    Int.ofBytes (xs ++ ys) = Int.ofBytes xs + (256 : Int) ^ xs.length * Int.ofBytes ys := by
  induction xs with
  | nil => rw [List.nil_append, List.length_nil, Int.pow_zero, Int.one_mul,
      show Int.ofBytes [] = 0 from rfl, Int.zero_add]
  | cons b xs ih =>
    simp only [List.cons_append, Int.ofBytes_cons, ih, List.length_cons, Int.pow_succ]
    calc (Int.ofBytes xs + (256 : Int) ^ xs.length * Int.ofBytes ys) * 256 + (b.toNat : Int)
        = Int.ofBytes xs * 256 + (256 : Int) ^ xs.length * 256 * Int.ofBytes ys + b.toNat := by
            rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (Int.ofBytes ys) 256, ← Int.mul_assoc]
      _ = Int.ofBytes xs * 256 + b.toNat + (256 : Int) ^ xs.length * 256 * Int.ofBytes ys :=
            Int.add_right_comm _ _ (b.toNat : Int)
private theorem mapM_id_getElem {α : Type} (xs : List (Option α)) (ys : List α)
    (h : xs.mapM id = some ys) :
    ∃ (hlen : ys.length = xs.length),
      ∀ i (hi : i < xs.length), xs[i] = some (ys[i]'(hlen ▸ hi)) := by
  induction xs generalizing ys with
  | nil => cases h; exact ⟨rfl, fun _ hi => nomatch hi⟩
  | cons x xs ih =>
    cases x with
    | none => cases h
    | some a =>
      simp only [List.mapM_cons, id_eq] at h
      cases hrest : xs.mapM id with
      | none => rw [hrest] at h; cases h
      | some ys' =>
        rw [hrest] at h; cases h; obtain ⟨hlen, hget⟩ := ih ys' hrest
        refine ⟨congrArg Nat.succ hlen, fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hi)
private theorem mapM_id_map_some {α : Type} (xs : List α) : (xs.map some).mapM id = some xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.mapM_cons, id_eq, ih]; rfl
private theorem loadBytes_slice {m : Mem 64} {aW aL : BitVec 64} {nW nL delta : Nat}
    {bs : List UInt8} (hld : m.loadBytes aW nW = some bs)
    (hle : delta + nL ≤ nW) (ha : aW + BitVec.ofNat 64 delta = aL) :
    m.loadBytes aL nL = some ((bs.drop delta).take nL) := by
  rw [mem_loadBytes_def] at hld ⊢; obtain ⟨hlen, hget⟩ := mapM_id_getElem _ _ hld
  simp only [List.length_map, List.length_range] at hlen hget
  let mid := (bs.drop delta).take nL
  have hmidlen : mid.length = nL := by
    rw [List.length_take, List.length_drop, hlen]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hle)
  have hmap : (List.range nL).map (fun i => m.get? (aL + BitVec.ofNat 64 i)) = mid.map some := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, List.length_map, hmidlen]
    · intro i hi1 _
      rw [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range]
      rw [show aL + BitVec.ofNat 64 i = aW + BitVec.ofNat 64 (delta + i) from
        by rw [← ha, BitVec.add_assoc, ← BitVec.ofNat_add]]
      have hdi : delta + i < nW := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi1 delta) hle
      have hg := hget (delta + i) hdi; simp only [List.getElem_map, List.getElem_range] at hg
      rw [hg]; simp only [mid, List.getElem_take, List.getElem_drop]
  rw [hmap]; exact mapM_id_map_some mid
private theorem loadVal_subword (m : Mem 64) {mw nw : Nat} (aW aL : BitVec 64) (c : BitVec mw)
    (hmw : 0 < mw ∧ mw = 8 * (Ty.bits mw).bytes)
    (hnw : 0 < nw ∧ nw = 8 * (Ty.bits nw).bytes)
    (delta : Nat) (hdelta : delta + (Ty.bits nw).bytes ≤ (Ty.bits mw).bytes)
    (ha : aW + BitVec.ofNat 64 delta = aL)
    (hld : loadVal m (.bits mw) aW = some c) :
    loadVal m (.bits nw) aL = some ((c >>> (8 * delta)).setWidth nw) := by
  dsimp only [loadVal] at hld ⊢; rw [mem_loadInt_def] at hld ⊢
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at hld
  rcases hld with ⟨iW, ⟨bs, hbs, rfl⟩, rfl⟩
  simp only [loadBytes_slice hbs hdelta ha, Option.bind_some, Option.some.injEq, Option.map_some]
  rw [mem_loadBytes_def] at hbs
  have hlenW := (mapM_id_getElem _ _ hbs).1; simp only [List.length_map, List.length_range] at hlenW
  let bs1 := bs.take delta; let bsMid := (bs.drop delta).take (Ty.bits nw).bytes
  let bs2 := bs.drop (delta + (Ty.bits nw).bytes)
  have hsplit : bs1 ++ (bsMid ++ bs2) = bs := by
    have hd : bsMid ++ bs2 = bs.drop delta := by
      have h0 := List.take_append_drop (Ty.bits nw).bytes (bs.drop delta)
      rw [List.drop_drop] at h0; exact h0
    rw [hd, List.take_append_drop]
  have hlen1 : bs1.length = delta := by
    rw [List.length_take, hlenW]; exact Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) hdelta)
  have hlenMid : bsMid.length = (Ty.bits nw).bytes := by
    rw [List.length_take, List.length_drop, hlenW]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hdelta)
  have h256 (k : Nat) : (256 : Int) ^ k = ((2 ^ (8 * k) : Nat) : Int) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 from rfl, ← Int.pow_mul, Int.natCast_pow]; rfl
  have h256n : (256 : Int) ^ (Ty.bits nw).bytes = ((2 ^ nw : Nat) : Int) := by rw [h256, ← hnw.2]
  have h256m : (256 : Int) ^ (Ty.bits mw).bytes = ((2 ^ mw : Nat) : Int) := by rw [h256, ← hmw.2]
  have hof : Int.ofBytes bs = Int.ofBytes bs1 + (256 : Int) ^ delta *
      (Int.ofBytes bsMid + (256 : Int) ^ (Ty.bits nw).bytes * Int.ofBytes bs2) := by
    rw [← hsplit, int_ofBytes_append, int_ofBytes_append, hlen1, hlenMid]
  have hnn1 := Int.ofBytes_ge_zero bs1
  have hlt1 : Int.ofBytes bs1 < (256 : Int) ^ delta := hlen1 ▸ Int.ofBytes_lt bs1
  have hnnM := Int.ofBytes_ge_zero bsMid
  have hltM : Int.ofBytes bsMid < (256 : Int) ^ (Ty.bits nw).bytes := hlenMid ▸ Int.ofBytes_lt bsMid
  have hnn2 := Int.ofBytes_ge_zero bs2; have hnnB := Int.ofBytes_ge_zero bs
  have hltB : Int.ofBytes bs < ((2 ^ mw : Nat) : Int) := by
    rw [← h256m, ← hlenW]; exact Int.ofBytes_lt bs
  apply BitVec.eq_of_toNat_eq; dsimp only [ofBits, bsMid]
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  rw [Int.emod_eq_of_lt hnnB hltB, Int.emod_eq_of_lt hnnM (h256n ▸ hltM)]
  have hofN : (Int.ofBytes bs).toNat = (Int.ofBytes bs1).toNat +
      2 ^ (8 * delta) * ((Int.ofBytes bsMid).toNat + 2 ^ nw * (Int.ofBytes bs2).toNat) := by
    rw [h256, h256n] at hof; rw [← Int.ofNat_inj, Int.toNat_of_nonneg hnnB]
    simp only [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hnn1,
      Int.toNat_of_nonneg hnnM, Int.toNat_of_nonneg hnn2]; exact hof
  have h1N : (Int.ofBytes bs1).toNat < 2 ^ (8 * delta) := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnn1, ← h256]; exact hlt1
  have hmN : (Int.ofBytes bsMid).toNat < 2 ^ nw := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnnM, ← h256n]; exact hltM
  rw [Nat.shiftRight_eq_div_pow, hofN, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.succ_pos 1)),
    Nat.div_eq_of_lt h1N, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmN]
private theorem MemAddrKey.off_add_sub {aW aL : MemAddrKey} (h : aW.off.toNat ≤ aL.off.toNat) :
    aW.off + BitVec.ofNat 64 (aL.off.toNat - aW.off.toNat) = aL.off := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) aL.off.isLt),
    Nat.add_sub_of_le h, Nat.mod_eq_of_lt aL.off.isLt]
private theorem matchImmSubword_mem {ρ : FEnv} {next : Nat} {e : CacheEntry Val} {m : Mem 64}
    (he : MemEntryGood ρ next e m) {ak : MemAddrKey} {t : Ty} {mv : MVal Val t}
    (hm : matchImmSubword ak t e = some mv) :
    mv.key.FLt next ∧ mv.key.fev ρ = mv.out.val ∧
      LowGood ρ next mv.low mv.out.val ∧ loadVal m t (ak.eval ρ) = some mv.out.val := by
  rcases e with ⟨eak, ety, eval, _, _⟩
  cases ety with
  | bool | float _ | pair _ _ => dsimp only [matchImmSubword] at hm; cases hm
  | bits mw =>
    cases eval with
    | var _ => dsimp only [matchImmSubword] at hm; cases hm
    | imm c =>
      cases t with
      | bool | float _ | pair _ _ => dsimp only [matchImmSubword] at hm; cases hm
      | bits nw =>
        dsimp only [matchImmSubword] at hm
        by_cases hc : (0 < mw && mw == 8 * (Ty.bits mw).bytes && 0 < nw &&
            nw == 8 * (Ty.bits nw).bytes && eak.sameBase ak && eak.off.toNat ≤ ak.off.toNat &&
            ak.off.toNat + (Ty.bits nw).bytes ≤ eak.off.toNat + (Ty.bits mw).bytes &&
            eak.off.toNat + (Ty.bits mw).bytes ≤ 2 ^ 64) = true
        · rw [ite_eq_left hc] at hm; cases hm
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨⟨hmw0, hmw8⟩, hnw0⟩, hnw8⟩, hsb⟩, hleOff⟩, hspan⟩, _⟩
          have haddr : eak.eval ρ + BitVec.ofNat 64 (ak.off.toNat - eak.off.toNat) = ak.eval ρ := by
            simp only [MemAddrKey.eval, ← MemAddrKey.baseEval_eq_of_sameBase ρ hsb,
              BitVec.add_assoc, MemAddrKey.off_add_sub hleOff]
          have hdel : ak.off.toNat - eak.off.toNat + (Ty.bits nw).bytes ≤ (Ty.bits mw).bytes :=
            Nat.le_of_add_le_add_left (a := eak.off.toNat)
              (by rwa [← Nat.add_assoc, Nat.add_sub_of_le hleOff])
          exact ⟨trivial, rfl, trivial, loadVal_subword m _ _ c ⟨hmw0, hmw8⟩ ⟨hnw0, hnw8⟩
            (ak.off.toNat - eak.off.toNat) hdel haddr he.2.2.2.1⟩
        · rw [ite_eq_right hc] at hm; cases hm
private theorem matchLowView_mem {ρ : FEnv} {next : Nat} {e : CacheEntry Val} {m : Mem 64}
    (he : MemEntryGood ρ next e m) {ak : MemAddrKey} {t : Ty} {mv : MVal Val t}
    (hbeq : e.ak = ak) (hm : matchLowView e.low t = some mv) :
    mv.key.FLt next ∧ mv.key.fev ρ = mv.out.val ∧
      LowGood ρ next mv.low mv.out.val ∧ loadVal m t (ak.eval ρ) = some mv.out.val := by
  obtain ⟨_, _, _, hld, hlow⟩ := he; rcases e with ⟨eak, ety, eval, _, elow⟩
  dsimp only at hbeq hld hlow hm; subst hbeq
  cases hel : elow with
  | none => rw [hel] at hm; dsimp only [matchLowView] at hm; cases hm
  | some lv =>
    cases lv with | bits lw mw lout lkey =>
      cases t with
      | bool | float _ | pair _ _ => rw [hel] at hm; dsimp only [matchLowView] at hm; cases hm
      | bits nw =>
        rw [hel] at hm hlow; dsimp only [matchLowView] at hm
        by_cases hln : lw = nw
        · rw [dite_eq_left hln] at hm; subst hln; cases hm
          rcases hlow with ⟨hlw0, hlw8, hmw0, hmw8, hlm, hkflt, hkev, hbv⟩
          have hdel : 0 + (Ty.bits lw).bytes ≤ (Ty.bits mw).bytes := by
            rw [Nat.zero_add]; exact Nat.le_of_mul_le_mul_left (hlw8 ▸ hmw8 ▸ hlm) (Nat.succ_pos 7)
          refine ⟨hkflt, hkev, trivial, ?_⟩
          have hsub := loadVal_subword m (eak.eval ρ) (eak.eval ρ) eval.val ⟨hmw0, hmw8⟩
            ⟨hlw0, hlw8⟩ 0 hdel (BitVec.add_zero _) hld
          rwa [Nat.mul_zero, BitVec.ushiftRight_zero, hbv] at hsub
        · rw [dite_eq_right hln] at hm; cases hm
namespace MemLoadImpl
public theorem lookupCache_mem {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) {ak : MemAddrKey} {t : Ty}
    {mv : MVal Val t} (hl : lookupCache ak t cache = some mv) :
    mv.key.FLt next ∧ mv.key.fev ρ = mv.out.val ∧
      LowGood ρ next mv.low mv.out.val ∧ loadVal m t (ak.eval ρ) = some mv.out.val := by
  induction cache with
  | nil => cases hl
  | cons e _ ih =>
    dsimp only [lookupCache] at hl
    cases hme : matchCacheEntry ak t e with
    | none => rw [hme] at hl; exact ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hl
    | some _ =>
      rw [hme] at hl; cases hl; have he := hc e List.mem_cons_self
      dsimp only [matchCacheEntry] at hme
      by_cases hbo : e.ak.beq ak = true
      · rw [ite_eq_left hbo] at hme
        have hak := MemAddrKey.beq_iff.1 hbo
        cases hty : tyDecEq e.ty t with
        | isTrue heq =>
          rw [hty] at hme; dsimp only at hme; cases hme; subst heq
          obtain ⟨_, hvflt, hvev, hld, hlow⟩ := he; exact ⟨hvflt, hvev, hlow, hak ▸ hld⟩
        | isFalse _ =>
          rw [hty] at hme; dsimp only at hme
          cases hml : matchLowView e.low t with
          | some _ =>
            rw [hml] at hme; dsimp only at hme; cases hme; exact matchLowView_mem he hak hml
          | none => rw [hml] at hme; dsimp only at hme; exact matchImmSubword_mem he hme
      · rw [ite_eq_right hbo] at hme; exact matchImmSubword_mem he hme
/-- Snapshot symbolic immediate facts into `InvEntry`s evaluated under `ρ`. -/
@[expose] public def immToInv (ρ : FEnv) (extra : List SymImmEntry) : List InvEntry :=
  extra.map fun e => ⟨e.ak, e.ak.eval ρ, e.ty, e.val⟩
/-- Snapshot a cache into static `InvEntry`s evaluated under `ρ`. -/
@[expose] public def cacheToInv (ρ : FEnv) (cache : List (CacheEntry Val)) : List InvEntry :=
  cache.map fun e => ⟨e.ak, e.ak.eval ρ, e.ty, e.val.val⟩
end MemLoadImpl
public theorem MemCacheGood.seedImmCache {ρ : FEnv} {next : Nat}
    {extra : List SymImmEntry} {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) (hext : ∀ e ∈ extra, e.ak.FLt next)
    (hinv : InvMemGood (immToInv ρ extra) m) :
    MemCacheGood ρ next (LeanQbe.T.seedImmCache extra cache) m := fun ce hce => by
  dsimp only [LeanQbe.T.seedImmCache] at hce; rw [List.mem_append] at hce
  rcases hce with hce | hce
  · rw [List.mem_map] at hce; rcases hce with ⟨e, he, rfl⟩
    exact ⟨hext e he, trivial, rfl, hinv _ (List.mem_map.2 ⟨e, he, rfl⟩), trivial⟩
  · exact hc ce hce
namespace MemLoadImpl
public theorem invKeys_immToInv {ρ : FEnv} {next : Nat} {extra : List SymImmEntry}
    (hext : ∀ e ∈ extra, e.ak.FLt next) : InvKeysGood ρ next (immToInv ρ extra) := fun _ hr => by
  dsimp only [immToInv] at hr; rw [List.mem_map] at hr
  rcases hr with ⟨e, he, rfl⟩; exact ⟨hext e he, rfl⟩
end MemLoadImpl
public theorem MemCacheGood.filterSummary {ρ : FEnv} {next : Nat}
    {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) (s : MemSummary) :
    MemCacheGood ρ next (filterCacheSummary s cache) m := fun e he => hc e (List.mem_filter.1 he).1
public theorem InvMemGood.of_cache {ρ : FEnv} {next : Nat}
    {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) : InvMemGood (cacheToInv ρ cache) m := fun _ he => by
  dsimp only [cacheToInv] at he; rw [List.mem_map] at he; rcases he with ⟨ce, hce, rfl⟩
  exact (hc ce hce).2.2.2.1
public theorem InvKeysGood.of_cache {ρ : FEnv} {next : Nat}
    {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) : InvKeysGood ρ next (cacheToInv ρ cache) := fun _ he => by
  dsimp only [cacheToInv] at he; rw [List.mem_map] at he; rcases he with ⟨ce, hce, rfl⟩
  exact ⟨(hc ce hce).1, rfl⟩
public theorem MemCacheGood.of_inv {ρ : FEnv} {next : Nat}
    {cache : List (CacheEntry Val)} {m m' : Mem 64}
    (hc : MemCacheGood ρ next cache m) (hi : InvMemGood (cacheToInv ρ cache) m') :
    MemCacheGood ρ next cache m' := fun e he => by
  obtain ⟨hb, hv, hev, _, hlow⟩ := hc e he
  exact ⟨hb, hv, hev, hi _ (List.mem_map.2 ⟨e, he, rfl⟩), hlow⟩
public theorem InvMemGood.append {inv₁ inv₂ : List InvEntry} {m : Mem 64} :
    InvMemGood (inv₁ ++ inv₂) m ↔ InvMemGood inv₁ m ∧ InvMemGood inv₂ m :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩,
   fun h e he => (List.mem_append.1 he).elim (h.1 e) (h.2 e)⟩
public theorem InvKeysGood.append {ρ : FEnv} {next : Nat} {inv₁ inv₂ : List InvEntry} :
    InvKeysGood ρ next (inv₁ ++ inv₂) ↔ InvKeysGood ρ next inv₁ ∧ InvKeysGood ρ next inv₂ :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩,
   fun h e he => (List.mem_append.1 he).elim (h.1 e) (h.2 e)⟩
public theorem SummaryPreserves.join {s₁ s₂ : MemSummary} {inv : List InvEntry} :
    SummaryPreserves (s₁.join s₂) inv ↔ SummaryPreserves s₁ inv ∧ SummaryPreserves s₂ inv := by
  cases s₁ with
  | unknown =>
    cases s₂ <;> dsimp only [SummaryPreserves, MemSummary.join]
    · exact ⟨fun h => ⟨h, fun e he _ _ => (h e he).elim⟩, fun h => h.1⟩
    · exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
  | exact _ =>
    cases s₂ <;> dsimp only [SummaryPreserves, MemSummary.join]
    · exact ⟨fun h => ⟨fun e he w hw => h e he w (List.mem_append_left _ hw),
          fun e he w hw => h e he w (List.mem_append_right _ hw)⟩,
        fun h e he w hw => (List.mem_append.1 hw).elim (h.1 e he w) (h.2 e he w)⟩
    · exact ⟨fun h => ⟨fun e he _ _ => (h e he).elim, h⟩, fun h => h.2⟩
public theorem SummaryPreserves.addWrite {w : WriteSpan} {s : MemSummary} {inv : List InvEntry} :
    SummaryPreserves (s.addWrite w) inv ↔
      (∀ e ∈ inv, e.ak.sameBase w.ak = true ∧
        spanDisjoint w.ak.off w.bytes e.ak.off e.ty.bytes = true) ∧ SummaryPreserves s inv := by
  cases s with
  | unknown =>
    dsimp only [SummaryPreserves, MemSummary.addWrite]
    exact ⟨fun h => ⟨fun e he => False.elim (h e he), h⟩, fun h => h.2⟩
  | exact _ =>
    dsimp only [SummaryPreserves, MemSummary.addWrite]
    exact ⟨fun h => ⟨fun e he => h e he w List.mem_cons_self,
        fun e he w' hw' => h e he w' (List.mem_cons_of_mem _ hw')⟩,
      fun h e he w' hw' => by
        cases hw' with | head => exact h.1 e he | tail _ h' => exact h.2 e he w' h'⟩
public theorem SummaryPreserves.filterSummary (ρ : FEnv) (s : MemSummary)
    (cache : List (CacheEntry Val)) :
    SummaryPreserves s (cacheToInv ρ (filterCacheSummary s cache)) := fun _ he => by
  dsimp only [cacheToInv, filterCacheSummary] at he
  rw [List.mem_map] at he; rcases he with ⟨ce, hce, rfl⟩
  rw [List.mem_filter] at hce; have hdisj := hce.2
  cases s with
  | unknown => dsimp only [summaryDisjointEntry] at hdisj; cases hdisj
  | exact ws =>
    dsimp only [SummaryPreserves]; dsimp only [summaryDisjointEntry] at hdisj
    rw [List.all_eq_true] at hdisj; intro w hw
    exact (Bool.and_eq_true _ _).mp (hdisj w hw)
public theorem SummaryPreserves.append {s : MemSummary} {inv₁ inv₂ : List InvEntry} :
    SummaryPreserves s (inv₁ ++ inv₂) ↔ SummaryPreserves s inv₁ ∧ SummaryPreserves s inv₂ :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩,
   fun h e he => (List.mem_append.1 he).elim (h.1 e) (h.2 e)⟩
public theorem InvMemGood.store_disjoint {ρ : FEnv} {next : Nat} {inv : List InvEntry} {m : Mem 64}
    (hk : InvKeysGood ρ next inv) (hm : InvMemGood inv m)
    {akW : MemAddrKey} {t : Ty} {ptr : BitVec 64} (v : Val t) (hptr : akW.eval ρ = ptr)
    (hdisj : ∀ e ∈ inv, e.ak.sameBase akW = true ∧
      spanDisjoint akW.off t.bytes e.ak.off e.ty.bytes = true) :
    InvMemGood inv (storeMem m t ptr v) := fun e he =>
  loadVal_storeMem_disjoint_key m hptr (hk e he).2 (hdisj e he).1 (hdisj e he).2 (hm e he)
public theorem KLGood.append_levels {nl : Nat} {Dk : Ctx KL LCont} (hKL : KLGood nl Dk)
    {sig : List (List Ty)} (Js : Tup Cont sig) :
    KLGood (nl + sig.length) (Tup.zip (Tup.levels sig nl) (tagConts nl Js) ++ Dk) := by
  induction sig generalizing nl Dk with
  | nil => cases Js; exact hKL
  | cons _ sig ih =>
    rcases Js with ⟨_, Js⟩; intro p hp; dsimp only [Tup.levels, tagConts, Tup.zip] at hp
    cases hp with
    | head => exact ⟨rfl, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
    | tail _ hp =>
      have h1 := ih (fun q hq => ⟨(hKL q hq).1, Nat.lt_succ_of_lt (hKL q hq).2⟩) Js p hp
      dsimp only [List.length_cons]; rwa [Nat.succ_add, ← Nat.add_succ] at h1
public theorem EqD.append_tag {D₂ : Ctx Cont LCont} (hD : EqD D₂)
    {sig : List (List Ty)} (nl : Nat) (Js : Tup Cont sig) :
    EqD (Tup.zip Js (tagConts nl Js) ++ D₂) := by
  induction sig generalizing nl with
  | nil => cases Js; exact hD
  | cons _ _ ih =>
    rcases Js with ⟨_, Js⟩; intro _ hp; cases hp with
    | head => rfl | tail _ hp => exact ih (nl + 1) Js _ hp
namespace MemLoadImpl
public theorem mem_zip_tagConts_bounds {sig : List (List Ty)} (nl : Nat)
    (Js Js' : Tup Cont sig) :
    ∀ p ∈ Tup.zip Js (tagConts nl Js'), nl ≤ p.2.2.1 ∧ p.2.2.1 < nl + sig.length := by
  induction sig generalizing nl with
  | nil => cases Js; cases Js'; exact fun _ hp => nomatch hp
  | cons _ sig ih =>
    rcases Js with ⟨_, Js⟩; rcases Js' with ⟨_, Js'⟩; intro p hp; cases hp with
    | head => exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
    | tail _ hp =>
      have h1 := ih (nl + 1) Js Js' p hp
      dsimp only [List.length_cons]
      exact ⟨Nat.le_of_succ_le h1.1, by rw [Nat.add_comm sig.length 1, ← Nat.add_assoc]; exact h1.2⟩
end MemLoadImpl
public theorem SummaryPreserves.of_filter_join_left {ρ : FEnv} {s₁ s₂ : MemSummary}
    {cache : List (CacheEntry Val)} {e : InvEntry}
    (he : e ∈ cacheToInv ρ (filterCacheSummary (s₁.join s₂) cache)) :
    ∃ ce ∈ filterCacheSummary s₁ cache, e = ⟨ce.ak, ce.ak.eval ρ, ce.ty, ce.val.val⟩ := by
  dsimp only [cacheToInv, filterCacheSummary] at he
  rw [List.mem_map] at he; rcases he with ⟨ce, hce, rfl⟩
  rw [List.mem_filter] at hce; rcases hce with ⟨hmem, hdisj⟩
  refine ⟨ce, List.mem_filter.2 ⟨hmem, ?_⟩, rfl⟩
  cases s₁ with
  | unknown =>
    cases s₂ <;> (dsimp only [MemSummary.join, summaryDisjointEntry] at hdisj; cases hdisj)
  | exact _ => cases s₂ with
    | unknown => dsimp only [MemSummary.join, summaryDisjointEntry] at hdisj; cases hdisj
    | exact _ =>
      dsimp only [MemSummary.join, summaryDisjointEntry] at hdisj ⊢
      rw [List.all_eq_true] at hdisj ⊢; exact fun w hw => hdisj w (List.mem_append_left _ hw)
public theorem MLDGood.append_tag {nl : Nat} {D : Ctx Cont LCont} (hD : MLDGood nl D)
    {sig : List (List Ty)} (Js Js' : Tup Cont sig) :
    MLDGood (nl + sig.length) (Tup.zip Js (tagConts nl Js') ++ D) := fun p hp =>
  (List.mem_append.1 hp).elim (fun h => (mem_zip_tagConts_bounds nl Js Js' p h).2)
    (fun h => Nat.lt_of_lt_of_le (hD p h) (Nat.le_add_right _ _))
namespace MemLoadImpl
public theorem trieMap_find? {α β : Type} (f : α → β) (t : Trie α) (i : Nat) :
    (trieMap f t).find? i = (t.find? i).map f := by
  induction t generalizing i with
  | empty => rfl
  | node _ e o ihe iho =>
    cases i with
    | zero => rfl
    | succ n =>
      dsimp only [trieMap, Trie.find?]
      by_cases hp : (n % 2 == 0) = true
      · rw [ite_eq_left hp, ite_eq_left hp]; exact ihe (n / 2)
      · rw [ite_eq_right hp, ite_eq_right hp]; exact iho (n / 2)
public theorem trieMergeWith_find? {α : Type} (f : α → α → α) (t₁ t₂ : Trie α) (i : Nat) :
    (trieMergeWith f t₁ t₂).find? i =
      match t₁.find? i, t₂.find? i with
      | none, b => b | some a, none => some a | some a, some b => some (f a b) := by
  induction t₁ generalizing t₂ i with
  | empty => rfl
  | node v₁ e₁ o₁ ihe iho =>
    cases t₂ with
    | empty => dsimp only [trieMergeWith]; cases (Trie.node v₁ e₁ o₁).find? i <;> rfl
    | node v₂ e₂ o₂ =>
      cases i with
      | zero => cases v₁ <;> cases v₂ <;> rfl
      | succ n =>
        cases v₁ <;> cases v₂ <;> (
          dsimp only [trieMergeWith, Trie.find?]
          by_cases hp : (n % 2 == 0) = true
          · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp]; exact ihe e₂ (n / 2)
          · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp]; exact iho o₂ (n / 2))
public theorem trieEraseRange_find? {α : Type} (nl k : Nat) (t : Trie α) (i : Nat) :
    (trieEraseRange nl k t).find? i = if nl ≤ i ∧ i < nl + k then none else t.find? i := by
  induction k generalizing nl t with
  | zero =>
    dsimp only [trieEraseRange]
    rw [ite_eq_right (fun h => Nat.not_lt_of_ge h.1 h.2)]
  | succ k ih =>
    dsimp only [trieEraseRange]; rw [ih (nl + 1) (t.erase nl), Trie.find?_erase]
    by_cases h1 : nl + 1 ≤ i ∧ i < nl + 1 + k
    · have h2 : nl ≤ i ∧ i < nl + (k + 1) :=
        ⟨Nat.le_of_succ_le h1.1, by rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact h1.2⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      by_cases hi : i = nl
      · have h2 : nl ≤ i ∧ i < nl + (k + 1) :=
          ⟨hi ▸ Nat.le_refl nl, hi ▸ Nat.lt_add_of_pos_right (Nat.succ_pos k)⟩
        rw [ite_eq_left hi, ite_eq_left h2]
      · have h2 : ¬ (nl ≤ i ∧ i < nl + (k + 1)) := fun h =>
          h1 ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h.1 (Ne.symm hi)),
            by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact h.2⟩
        rw [ite_eq_right hi, ite_eq_right h2]
end MemLoadImpl
public theorem ImmGood.upd_one {ρ : FEnv} {next : Nat} {ic : List SymImmEntry} {m : Mem 64}
    (hi : ImmGood ρ next ic m) {u : Ty} (v : Val u) : ImmGood (fupd ρ next v) (next + 1) ic m :=
  fun e he => ⟨(hi e he).1.mono, (MemAddrKey.eval_fupd v (hi e he).1).symm ▸ (hi e he).2⟩
public theorem ImmGood.upd_fupdTup {ρ : FEnv} {next : Nat} {ic : List SymImmEntry} {m : Mem 64}
    (hi : ImmGood ρ next ic m) {ts : List Ty} (xs : Tup Val ts) :
    ImmGood (fupdTup ρ next xs) (next + ts.length) ic m := fun e he =>
  ⟨(hi e he).1.add, (MemAddrKey.eval_fupdTup xs (hi e he).1).symm ▸ (hi e he).2⟩
public theorem ImmGood.stepImmStore {ρ : FEnv} {next : Nat} {ic : List SymImmEntry} {m : Mem 64}
    (hi : ImmGood ρ next ic m) {akW : MemAddrKey} (hakW : akW.FLt next)
    {t : Ty} (v : Arg K t) (vVal : Val t) (hv : ∀ c, v = .imm c → c = vVal)
    {ptr : BitVec 64} (hptr : akW.eval ρ = ptr) :
    ImmGood ρ next (stepImmStore akW v ic) (storeMem m t ptr vVal) := by
  have hkept : ∀ e ∈ ic.filter (fun e =>
      e.ak.sameBase akW && spanDisjoint akW.off t.bytes e.ak.off e.ty.bytes),
      e.ak.FLt next ∧ loadVal (storeMem m t ptr vVal) e.ty (e.ak.eval ρ) = some e.val := by
    intro e he; simp only [List.mem_filter, Bool.and_eq_true] at he
    exact ⟨(hi e he.1).1, loadVal_storeMem_disjoint_key m hptr rfl he.2.1 he.2.2 (hi e he.1).2⟩
  cases v with | var _ => exact hkept | imm c =>
    dsimp only [LeanQbe.T.stepImmStore]
    by_cases hbytes : t.bytes ≤ 2 ^ 64
    · rw [ite_eq_left hbytes]; intro e he; cases he with
      | head => refine ⟨hakW, ?_⟩; rw [hptr, hv c rfl]; exact loadVal_storeMem m t ptr vVal hbytes
      | tail _ he => exact hkept e he
    · rw [ite_eq_right hbytes]; exact hkept

end LeanQbe.T
