/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRust.CompileWf
public import LeanQbe.T.WPLemmas

/-!
# Memory, Operator & Expression Refinement (`MiniRust.CompileSoundOps`)

Proves byte-level memory, environment, operator, and expression demonic refinement from
AeneasBelt-compatible MiniRust to `LeanQbe.T.WP` (`<= std3`, `0` sorry, `0` warnings):

- **Byte-Level Memory Refinement (`MemRel`)**: connects `MrMem` live allocations (without
  Stacked/Tree Borrows aliasing UB) to `Kraken.Mem 64`, proving `loadBytes`/`storeBytes`
  and `loadVal`/`storeOk`/`storeMem` preservation.
- **Operator & Expression Refinement**: proves `emitLoadScalar`, `emitStoreScalar`,
  `compileValue`, `compilePlaceAddr`, and `compilePlaceLoad` preserve MiniRust evaluation
  under `LeanQbe.T.wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRust

open LeanQbe.T (Ty Arg Tup TRel Sym CmpOp OpCode Expr Blocks Fn Func Module ModuleOk Env
  Cont Post XPost Closed vals loadVal storeOk storeMem toBits ofBits i8 i16 i32 i64)

/-- Alias for `LeanQbe.T.Val`. -/
public abbrev QVal := LeanQbe.T.Val

/-! ## 1. Byte-Level Memory Refinement (`MemRel`) -/

@[expose] public section

/-- A single MiniRust allocation refines `Kraken.Mem 64`: when live, `[base, base + len)`
lies inside `[0, 2^64)`, every byte is mapped in `km`, and every `.init b` byte equals `b`. -/
def AllocRefines (a : MrAlloc) (km : Mem 64) : Prop :=
  a.live = true →
    a.base.toNat + a.bytes.length < 2 ^ 64 ∧
    ∀ i (hi : i < a.bytes.length),
      (∃ b : UInt8, km.get? (a.base + BitVec.ofNat 64 i) = some b) ∧
      (∀ b, a.bytes[i] = .init b → km.get? (a.base + BitVec.ofNat 64 i) = some b)

/-- Distinct live allocations occupy disjoint intervals in `[0, 2^64)`. -/
def LayoutDisjoint (allocs : List MrAlloc) : Prop :=
  ∀ a₁ a₂,
    a₁ ∈ allocs → a₂ ∈ allocs →
    a₁.live = true → a₂.live = true →
    a₁.allocId ≠ a₂.allocId →
    a₁.base.toNat + a₁.bytes.length ≤ a₂.base.toNat ∨
    a₂.base.toNat + a₂.bytes.length ≤ a₁.base.toNat

/-- Full byte-level memory refinement between `MrMem` and `Kraken.Mem 64` (no aliasing UB). -/
def MemRel (mm : MrMem) (km : Mem 64) : Prop :=
  (mm.allocs.map MrAlloc.allocId).Nodup ∧
  (∀ a ∈ mm.allocs, AllocRefines a km) ∧
  LayoutDisjoint mm.allocs

/-! ## 2. Value, Slot & Environment Refinement (`ValRel`, `SlotRel`, `EnvRel`, `ValsRel`) -/

/-- Evaluate a PHOAS `SVal QVal s` to its concrete `Tup QVal s.flatTys`. -/
def SVal.eval {s : STy} (sv : SVal QVal s) : Tup QVal s.flatTys :=
  vals sv.toTup

/-- Value refinement between MiniRust `MrVal` and flat `LeanQbe.T.Val` tuple for `s : STy`. -/
def ValRel : (s : STy) → MrVal → Tup QVal s.flatTys → Prop
  | .unit, .unit, () => True
  | .bool, .bool b, (qb, ()) => qb = b
  | .int it, .int it' v, (qv, ()) => ∃ h : it' = it, qv = h ▸ v
  | .ptr, .ptr p, (qp, ()) => qp = p
  | _, _, _ => False

/-- Slot refinement: dead/uninit/stack locals match any register; live reg locals match `ValRel`. -/
def SlotRel (s : STy) (slot : MrSlot) (sv : SVal QVal s) : Prop :=
  match slot with
  | .dead => True
  | .uninit => True
  | .val v => ValRel s v sv.eval
  | .inMem _ _ => True

/-- Stack-frame refinement connecting `MrSlot.inMem` entries in `mrEnv` to `frame : FrameCtx QVal`:
every `.inMem addr ty` local is mapped in `frame`'s slot table at `fp.val + off`, and no
stack-slot local holds a register `.val`. -/
def FrameRel (frame : FrameCtx QVal) (mrEnv : MrLocalEnv) : Prop :=
  (∀ id addr ty,
    getLocal mrEnv id = some (.inMem addr ty) →
    ∃ fp slots off,
      frame = some (fp, slots) ∧
      lookupStackSlot slots id = some (off, ty) ∧
      addr = fp.val + BitVec.ofNat 64 off) ∧
  (∀ fp slots id off ty,
    frame = some (fp, slots) →
    lookupStackSlot slots id = some (off, ty) →
    getLocal mrEnv id ≠ some .uninit ∧ ∀ v, getLocal mrEnv id ≠ some (.val v))

/-- Pointwise local environment refinement. -/
def EnvRel : (locals : List STy) → MrLocalEnv → SEnv QVal locals → Prop
  | [], [], () => True
  | s :: rest, sl :: sls, (sv, env) => SlotRel s sl sv ∧ EnvRel rest sls env
  | _, _, _ => False

/-- Pointwise function argument refinement. -/
def ValsRel : (tys : List STy) → List MrVal → Tup QVal (flatTysList tys) → Prop
  | [], [], () => True
  | s :: rest, v :: vs, xs =>
      let (hd, tl) := tupSplit s.flatTys xs
      ValRel s v hd ∧ ValsRel rest vs tl
  | _, _, _ => False

end

/-! ## 3. Memory Refinement Proofs (`loadBytes` / `storeBytes` / `loadVal` / `storeMem`) -/

public section

private theorem readInitBytes_getElem {xs : List MrByte} :
    ∀ {bs : List UInt8},
      readInitBytes xs = some bs →
      ∀ i (hi : i < bs.length) (hxi : i < xs.length), xs[i] = .init bs[i] := by
  induction xs with
  | nil => intro bs h i hi _; cases h; nomatch hi
  | cons x rest ih =>
      intro bs h i hi hxi
      cases x with
      | uninit => cases h
      | init b =>
          dsimp only [readInitBytes] at h
          cases hr : readInitBytes rest with
          | none => rw [hr] at h; cases h
          | some tl =>
              rw [hr] at h; cases h
              cases i with
              | zero => rfl
              | succ k =>
                  exact ih hr k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hxi)

private theorem mapM_id_eq_some_of_forall {α : Type} (xs : List (Option α)) :
    ∀ (ys : List α),
      xs.length = ys.length →
      (∀ i (h1 : i < xs.length) (h2 : i < ys.length), xs[i] = some ys[i]) →
      xs.mapM id = some ys := by
  induction xs with
  | nil =>
      intro ys hlen _
      cases ys with
      | nil => rfl
      | cons _ _ => cases hlen
  | cons x xs ih =>
      intro ys hlen hall
      cases ys with
      | nil => cases hlen
      | cons y ys =>
          have h0 : x = some y := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          subst h0
          have htl : xs.mapM id = some ys :=
            ih ys (Nat.succ.inj hlen)
              (fun i h1 h2 => hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
          rw [List.mapM_cons]
          simp only [id_eq, htl]
          rfl

private theorem bv64_add_ofNat_eq {base addr : BitVec 64} {i : Nat}
    (hle : base.toNat ≤ addr.toNat) (hlt : addr.toNat + i < 2 ^ 64) :
    addr + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (addr.toNat - base.toNat + i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  congr 1
  omega

/-- Byte-level load preservation: any valid `MrMem.loadBytes` reads identical bytes from `km`. -/
private theorem memRel_loadBytes {mm : MrMem} {km : Mem 64} {addr : BitVec 64} {n : Nat}
    {bs : List UInt8} (hmem : MemRel mm km) (hload : mm.loadBytes addr n = some bs) :
    km.loadBytes addr n = some bs := by
  unfold MrMem.loadBytes at hload
  cases hf : mm.allocs.find? (fun a => MrMem.inAlloc a addr n) with
  | none => rw [hf] at hload; cases hload
  | some a =>
      rw [hf] at hload
      dsimp only at hload
      have hamem : a ∈ mm.allocs := List.mem_of_find?_eq_some hf
      have hin : MrMem.inAlloc a addr n = true :=
        List.find?_some (p := fun a => MrMem.inAlloc a addr n) hf
      simp only [MrMem.inAlloc, Bool.and_eq_true, decide_eq_true_eq] at hin
      rcases hin with ⟨⟨⟨hlive, hle⟩, hbound⟩, hnowrap⟩
      cases hrs : MrMem.readSlice a.bytes (addr.toNat - a.base.toNat) n with
      | none => rw [hrs] at hload; cases hload
      | some bs' =>
          rw [hrs] at hload
          dsimp only at hload
          by_cases hlen : (bs'.length == n) = true
          · rw [ite_eq_left hlen] at hload
            cases hload
            have hlenEq : bs.length = n := beq_iff_eq.mp hlen
            have href := hmem.2.1 a hamem hlive
            rw [LeanQbe.T.mem_loadBytes_def]
            apply mapM_id_eq_some_of_forall
            · simp only [List.length_map, List.length_range, hlenEq]
            · intro i h1 h2
              simp only [List.length_map, List.length_range] at h1
              simp only [List.getElem_map, List.getElem_range]
              have hidx : addr.toNat - a.base.toNat + i < a.bytes.length := by omega
              have htakeLen : ((a.bytes.drop (addr.toNat - a.base.toNat)).take n).length = n := by
                simp only [List.length_take, List.length_drop]; omega
              have hbi := readInitBytes_getElem hrs i h2 (by rw [htakeLen]; exact h1)
              simp only [List.getElem_take, List.getElem_drop] at hbi
              rw [bv64_add_ofNat_eq (base := a.base) (addr := addr) (i := i) hle (by omega)]
              exact (href.2 (addr.toNat - a.base.toNat + i) hidx).2 bs[i] hbi
          · rw [ite_eq_right hlen] at hload; cases hload

private theorem mem_loadInt_of_loadBytes {km : Mem 64} {addr : BitVec 64} {n : Nat}
    {bs : List UInt8} (h : km.loadBytes addr n = some bs) :
    km.loadInt addr n = some (decodeNat bs : Int) := by
  rw [LeanQbe.T.mem_loadInt_def, h, Option.map_some, intOfBytes_eq_decodeNat]

private theorem mem_loadBytes_of_mapped {km : Mem 64} {addr : BitVec 64} {n : Nat}
    (hmapped : ∀ i, i < n → ∃ b : UInt8, km.get? (addr + BitVec.ofNat 64 i) = some b) :
    ∃ bs, km.loadBytes addr n = some bs := by
  rw [LeanQbe.T.mem_loadBytes_def]
  have go : ∀ (xs : List (Option UInt8)),
      (∀ x ∈ xs, ∃ b, x = some b) → ∃ ys, xs.mapM id = some ys := by
    intro xs hall
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
        obtain ⟨b, rfl⟩ := hall x (List.mem_cons_self ..)
        obtain ⟨ys, hys⟩ := ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))
        exact ⟨b :: ys, by rw [List.mapM_cons]; simp only [id_eq, hys]; rfl⟩
  apply go
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact hmapped i hi

/-- `MrMem.writeSlice` preserves buffer length when the write stays in bounds. -/
theorem writeSlice_length (xs : List MrByte) (off : Nat) (bs : List UInt8)
    (h : off + bs.length ≤ xs.length) :
    (MrMem.writeSlice xs off bs).length = xs.length := by
  unfold MrMem.writeSlice initBytes
  simp only [List.length_append, List.length_take, List.length_drop, List.length_map]
  omega

private theorem writeSlice_getElem_lt {xs : List MrByte} {off i : Nat} {bs : List UInt8}
    (h1 : i < off) (h2 : i < (MrMem.writeSlice xs off bs).length) (_h3 : i < xs.length) :
    (MrMem.writeSlice xs off bs)[i] = xs[i] := by
  unfold MrMem.writeSlice initBytes at h2 ⊢
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_take]; omega)]
  rw [List.getElem_append_left (by simp only [List.length_take]; omega)]
  exact List.getElem_take

private theorem writeSlice_getElem_mid {xs : List MrByte} {off i : Nat} {bs : List UInt8}
    (hlo : off ≤ i) (hhi : i < off + bs.length) (hbound : off + bs.length ≤ xs.length)
    (h2 : i < (MrMem.writeSlice xs off bs).length) :
    (MrMem.writeSlice xs off bs)[i] = .init bs[i - off] := by
  unfold MrMem.writeSlice initBytes at h2 ⊢
  have htake : (xs.take off).length = off := by simp only [List.length_take]; omega
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_map, htake]; omega)]
  rw [List.getElem_append_right (by omega)]
  simp only [List.getElem_map, htake]

private theorem writeSlice_getElem_ge {xs : List MrByte} {off i : Nat} {bs : List UInt8}
    (hge : off + bs.length ≤ i) (_hbound : off + bs.length ≤ xs.length)
    (h2 : i < (MrMem.writeSlice xs off bs).length) (_h3 : i < xs.length) :
    (MrMem.writeSlice xs off bs)[i] = xs[i] := by
  unfold MrMem.writeSlice initBytes at h2 ⊢
  have htake : (xs.take off).length = off := by simp only [List.length_take]; omega
  have hpref : (xs.take off ++ bs.map MrByte.init).length = off + bs.length := by
    simp only [List.length_append, List.length_map, htake]
  rw [List.getElem_append_right (by omega)]
  simp only [hpref, List.getElem_drop, Nat.add_sub_cancel' hge]

private theorem alloc_unique_of_nodup {allocs : List MrAlloc}
    (hnd : (allocs.map MrAlloc.allocId).Nodup) :
    ∀ {a b : MrAlloc}, a ∈ allocs → b ∈ allocs → a.allocId = b.allocId → a = b := by
  induction allocs with
  | nil => intro _ _ hm _ _; nomatch hm
  | cons hd rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      intro a b h1 h2 heq
      rcases List.mem_cons.mp h1 with rfl | hm1 <;> rcases List.mem_cons.mp h2 with rfl | hm2
      · rfl
      · exact absurd (heq ▸ List.mem_map.mpr ⟨b, hm2, rfl⟩) hnd.1
      · exact absurd (heq.symm ▸ List.mem_map.mpr ⟨a, hm1, rfl⟩) hnd.1
      · exact ih hnd.2 hm1 hm2 heq

/-- Byte-level store preservation: any valid `MrMem.storeBytes` ensures `km` is mapped on the
range and preserves `MemRel` after `km.storeBytes addr bs`. -/
private theorem memRel_storeBytes {mm mm' : MrMem} {km : Mem 64} {addr : BitVec 64}
    {bs : List UInt8} (hmem : MemRel mm km) (hstore : mm.storeBytes addr bs = some mm') :
    (∃ i, km.loadInt addr bs.length = some i) ∧ MemRel mm' (km.storeBytes addr bs) := by
  unfold MrMem.storeBytes at hstore
  cases hf : mm.allocs.find? (fun a => MrMem.inAlloc a addr bs.length) with
  | none => rw [hf] at hstore; cases hstore
  | some target =>
      rw [hf] at hstore; dsimp only at hstore; cases hstore
      have htmem : target ∈ mm.allocs := List.mem_of_find?_eq_some hf
      have hin : MrMem.inAlloc target addr bs.length = true :=
        List.find?_some (p := fun a => MrMem.inAlloc a addr bs.length) hf
      simp only [MrMem.inAlloc, Bool.and_eq_true, decide_eq_true_eq] at hin
      rcases hin with ⟨⟨⟨htlive, htle⟩, htbound⟩, htnowrap⟩
      have htref := hmem.2.1 target htmem htlive
      have hbsLenLt : bs.length ≤ 2 ^ 64 := by omega
      let upd (a : MrAlloc) : MrAlloc :=
        if a.allocId == target.allocId then
          { a with bytes := MrMem.writeSlice a.bytes (addr.toNat - target.base.toNat) bs }
        else a
      have hupdMeta : ∀ a ∈ mm.allocs,
          (upd a).allocId = a.allocId ∧
          (upd a).base = a.base ∧
          (upd a).live = a.live ∧
          (upd a).bytes.length = a.bytes.length := by
        intro a ha
        dsimp only [upd]
        by_cases heq : (a.allocId == target.allocId) = true
        · rw [ite_eq_left heq]
          have hsame : a = target := alloc_unique_of_nodup hmem.1 ha htmem (beq_iff_eq.mp heq)
          subst hsame
          exact ⟨rfl, rfl, rfl, writeSlice_length a.bytes _ bs (by omega)⟩
        · rw [ite_eq_right heq]; exact ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · obtain ⟨bs0, hbs0⟩ := mem_loadBytes_of_mapped (km := km) (addr := addr) (n := bs.length)
          (fun i hi => by
            rw [bv64_add_ofNat_eq htle (by omega)]
            exact (htref.2 (addr.toNat - target.base.toNat + i) (by omega)).1)
        exact ⟨decodeNat bs0, mem_loadInt_of_loadBytes hbs0⟩
      · refine ⟨?_, ?_, ?_⟩
        · have hmapIds : (mm.allocs.map upd).map MrAlloc.allocId =
              mm.allocs.map MrAlloc.allocId := by
            rw [List.map_map]
            exact List.map_congr_left (fun a ha => (hupdMeta a ha).1)
          rw [hmapIds]
          exact hmem.1
        · intro a' ha' hlive'
          simp only [List.mem_map] at ha'
          obtain ⟨a, hamem, rfl⟩ := ha'
          by_cases heq : a.allocId = target.allocId
          · have hbeq : (a.allocId == target.allocId) = true := beq_iff_eq.mpr heq
            rw [(hupdMeta a hamem).2.2.1] at hlive'
            rw [ite_eq_left hbeq]
            have haEq : a = target := alloc_unique_of_nodup hmem.1 hamem htmem heq
            subst haEq
            have hwlen : (MrMem.writeSlice a.bytes (addr.toNat - a.base.toNat) bs).length =
                a.bytes.length := writeSlice_length a.bytes _ bs (by omega)
            refine ⟨by rw [hwlen]; exact htref.1, fun i hi => ?_⟩
            have hi' : i < a.bytes.length := hwlen ▸ hi
            let p := a.base + BitVec.ofNat 64 i
            have hp : (km.storeBytes addr bs).get? p =
                ((bs.At addr)[p]?).or (km.get? p) := by
              rw [LeanQbe.T.mem_storeBytes_def]
              simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
                Std.ExtHashMap.getElem?_union]
            have hat : (bs.At addr)[p]? = bs[(p - addr).toNat]? := get?_At bs addr p hbsLenLt
            by_cases hmid : addr.toNat - a.base.toNat ≤ i ∧
                i < addr.toNat - a.base.toNat + bs.length
            · have hsub : (p - addr).toNat = i - (addr.toNat - a.base.toNat) := by
                have hpNat : p.toNat = a.base.toNat + i := by
                  simp only [p, BitVec.toNat_add, BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                have hle' : addr ≤ p := by rw [BitVec.le_def]; omega
                rw [BitVec.toNat_sub_of_le hle', hpNat]; omega
              have hltBs : i - (addr.toNat - a.base.toNat) < bs.length := by omega
              have hgetAt : (bs.At addr)[p]? = some bs[i - (addr.toNat - a.base.toNat)] := by
                rw [hat, hsub, List.getElem?_eq_getElem hltBs]
              rw [hp, hgetAt, Option.some_or]
              refine ⟨⟨_, rfl⟩, fun b hb => ?_⟩
              rw [writeSlice_getElem_mid hmid.1 hmid.2 (by omega) hi] at hb
              cases hb; rfl
            · have hnotMem : ¬ p ∈ bs.At addr := by
                rw [mem_At_iff]
                rintro ⟨j, hj, hpj⟩
                have hpNat := congrArg BitVec.toNat hpj
                simp only [p, BitVec.toNat_add, BitVec.toNat_ofNat] at hpNat
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hpNat
                omega
              have hnone : (bs.At addr)[p]? = none := Std.ExtHashMap.getElem?_eq_none hnotMem
              rw [hp, hnone, Option.none_or]
              refine ⟨(htref.2 i hi').1, fun b hb => ?_⟩
              by_cases hltOff : i < addr.toNat - a.base.toNat
              · rw [writeSlice_getElem_lt hltOff hi hi'] at hb
                exact (htref.2 i hi').2 b hb
              · rw [writeSlice_getElem_ge (by omega) (by omega) hi hi'] at hb
                exact (htref.2 i hi').2 b hb
          · have hbeq : (a.allocId == target.allocId) = false := beq_false_of_ne heq
            have hnotTrue : ¬ (a.allocId == target.allocId) = true := by
              rw [hbeq]; exact Bool.false_ne_true
            rw [(hupdMeta a hamem).2.2.1] at hlive'
            rw [ite_eq_right hnotTrue]
            have haref := hmem.2.1 a hamem hlive'
            have hdisj := hmem.2.2 a target hamem htmem hlive' htlive heq
            refine ⟨haref.1, fun i hi => ?_⟩
            let p := a.base + BitVec.ofNat 64 i
            have hnotMem : ¬ p ∈ bs.At addr := by
              rw [mem_At_iff]
              rintro ⟨j, hj, hpj⟩
              have hpNat := congrArg BitVec.toNat hpj
              simp only [p, BitVec.toNat_add, BitVec.toNat_ofNat] at hpNat
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hpNat
              omega
            have hnone : (bs.At addr)[p]? = none := Std.ExtHashMap.getElem?_eq_none hnotMem
            have hp : (km.storeBytes addr bs).get? p = km.get? p := by
              rw [LeanQbe.T.mem_storeBytes_def]
              simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
                Std.ExtHashMap.getElem?_union, hnone, Option.none_or]
            rw [hp]
            exact haref.2 i hi
        · intro a1' a2' h1 h2 hl1 hl2 hne
          simp only [List.mem_map] at h1 h2
          obtain ⟨a1, hm1, rfl⟩ := h1
          obtain ⟨a2, hm2, rfl⟩ := h2
          obtain ⟨hid1, hb1, hlv1, hlen1⟩ := hupdMeta a1 hm1
          obtain ⟨hid2, hb2, hlv2, hlen2⟩ := hupdMeta a2 hm2
          rw [hb1, hb2, hlen1, hlen2]
          exact hmem.2.2 a1 a2 hm1 hm2 (hlv1 ▸ hl1) (hlv2 ▸ hl2) (hid1 ▸ hid2 ▸ hne)

/-! ## 4. Scalar Load/Store, Environment & Operator Soundness -/

private theorem intType_toQbeTy_bytes (it : IntType) : it.toQbeTy.bytes = it.bytes := by
  rcases it with ⟨_, sz⟩
  cases sz <;>
    simp only [IntType.bytes, IntSize.bits, IntSize.bytes, Ty.bytes, Ty.size] <;> rfl

private theorem valRel_unit_inv {mv : MrVal} (hv : ValRel .unit mv ()) : mv = .unit := by
  cases mv <;> first | rfl | exact hv.elim

private theorem valRel_bool_inv {mv : MrVal} {qb : Arg QVal .bool}
    (hv : ValRel .bool mv (SVal.bool qb).eval) :
    ∃ b, mv = .bool b ∧ qb.val = b := by
  cases mv with
  | bool b => exact ⟨b, rfl, hv⟩
  | _ => exact hv.elim

private theorem valRel_int_inv {it : IntType} {mv : MrVal} {qx : Arg QVal it.toQbeTy}
    (hv : ValRel (.int it) mv (SVal.int qx).eval) :
    ∃ v : BitVec it.bits, mv = .int it v ∧ qx.val = v := by
  cases mv with
  | int it' v =>
      obtain ⟨rfl, h⟩ := hv
      exact ⟨v, rfl, h⟩
  | _ => exact hv.elim

private theorem valRel_ptr_inv {mv : MrVal} {qp : Arg QVal i64}
    (hv : ValRel .ptr mv (SVal.ptr qp).eval) :
    ∃ p, mv = .ptr p ∧ qp.val = p := by
  cases mv with
  | ptr p => exact ⟨p, rfl, hv⟩
  | _ => exact hv.elim

private theorem sty_ofMrType_none_loadMrVal {mm : MrMem} {ty : MrType} {a : BitVec 64}
    {mv : MrVal} (hs : STy.ofMrType ty = none)
    (hld : loadMrVal TargetSpec.x64 mm ty a = some mv) : False := by
  cases ty with
  | int _ | bool | ptr => cases hs
  | tuple fs =>
      cases fs with
      | nil => cases hs
      | cons _ _ => cases hld
  | array _ _ | enum _ _ => cases hld

theorem emitLoadScalar_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mm : MrMem} {km : Mem 64} {ty : MrType} {s : STy} {addr : Arg QVal i64} {mv : MrVal}
    {k : SVal QVal s → Expr QVal Cont rs}
    (hmem : MemRel mm km) (hs : STy.ofMrType ty = some s)
    (hload : loadMrVal TargetSpec.x64 mm ty addr.val = some mv)
    (hk : ∀ sv, ValRel s mv sv.eval → LeanQbe.T.wp Γ Q X (k sv) km) :
    LeanQbe.T.wp Γ Q X (emitLoadScalar s addr k) km := by
  cases ty with
  | int it =>
      cases hs
      dsimp only [loadMrVal] at hload
      cases hlb : mm.loadBytes addr.val it.bytes with
      | none => rw [hlb] at hload; cases hload
      | some bs =>
          rw [hlb] at hload
          dsimp only [Option.bind] at hload
          unfold decodeInt at hload
          by_cases hlen : (bs.length == it.size.bytes) = true
          · rw [ite_eq_left hlen] at hload
            injection hload with hmv; subst hmv
            have hli := mem_loadInt_of_loadBytes (memRel_loadBytes hmem hlb)
            refine ⟨BitVec.ofNat it.bits (decodeNat bs), ?_, hk (.int (.var _)) ⟨rfl, rfl⟩⟩
            unfold loadVal
            rw [intType_toQbeTy_bytes it, hli]
            rfl
          · rw [ite_eq_right hlen] at hload; cases hload
  | bool =>
      cases hs
      dsimp only [loadMrVal] at hload
      cases hlb : mm.loadBytes addr.val 1 with
      | none => rw [hlb] at hload; cases hload
      | some bs =>
          rw [hlb] at hload
          dsimp only [Option.bind] at hload
          cases bs with
          | nil => cases hload
          | cons b rest =>
              cases rest with
              | cons _ _ => cases hload
              | nil =>
                  dsimp only at hload
                  have hli := mem_loadInt_of_loadBytes (memRel_loadBytes hmem hlb)
                  by_cases hb0 : (b == 0) = true
                  · rw [ite_eq_left hb0] at hload
                    injection hload with hmv; subst hmv
                    have hbEq : b = 0 := beq_iff_eq.mp hb0
                    subst hbEq
                    refine ⟨false, ?_, hk (.bool (.var false)) rfl⟩
                    unfold loadVal; rw [show Ty.bool.bytes = 1 from rfl, hli]; rfl
                  · rw [ite_eq_right hb0] at hload
                    by_cases hb1 : (b == 1) = true
                    · rw [ite_eq_left hb1] at hload
                      injection hload with hmv; subst hmv
                      have hbEq : b = 1 := beq_iff_eq.mp hb1
                      subst hbEq
                      refine ⟨true, ?_, hk (.bool (.var true)) rfl⟩
                      unfold loadVal; rw [show Ty.bool.bytes = 1 from rfl, hli]; rfl
                    · rw [ite_eq_right hb1] at hload; cases hload
  | ptr =>
      cases hs
      dsimp only [loadMrVal, TargetSpec.x64] at hload
      cases hlb : mm.loadBytes addr.val 8 with
      | none => rw [hlb] at hload; cases hload
      | some bs =>
          rw [hlb] at hload
          dsimp only [Option.bind] at hload
          unfold decodeInt at hload
          by_cases hlen : (bs.length == IntSize.b64.bytes) = true
          · rw [ite_eq_left hlen] at hload
            injection hload with hmv; subst hmv
            have hli := mem_loadInt_of_loadBytes (memRel_loadBytes hmem hlb)
            refine ⟨BitVec.ofNat 64 (decodeNat bs), ?_, hk (.ptr (.var _)) rfl⟩
            unfold loadVal
            rw [show i64.bytes = 8 from rfl, hli]
            rfl
          · rw [ite_eq_right hlen] at hload; cases hload
  | tuple fs =>
      cases fs with
      | nil =>
          cases hs
          injection hload with hmv; subst hmv
          exact hk .unit trivial
      | cons _ _ => cases hs
  | array _ _ => cases hs
  | enum _ _ => cases hs

theorem emitStoreScalar_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mm mm' : MrMem} {km : Mem 64} {ty : MrType} {s : STy}
    {addr : Arg QVal i64} {mv : MrVal} {sv : SVal QVal s} {k : Expr QVal Cont rs}
    (hmem : MemRel mm km) (hs : STy.ofMrType ty = some s)
    (hv : ValRel s mv sv.eval)
    (hstore : storeMrVal TargetSpec.x64 mm ty addr.val mv = some mm')
    (hk : ∀ km', MemRel mm' km' → LeanQbe.T.wp Γ Q X k km') :
    LeanQbe.T.wp Γ Q X (emitStoreScalar sv addr k) km := by
  cases ty with
  | int it =>
      cases hs
      cases sv with
      | int qv =>
          obtain ⟨bv, rfl, hqv⟩ := valRel_int_inv hv
          dsimp only [storeMrVal] at hstore
          rw [dite_eq_left rfl] at hstore
          obtain ⟨hok, hmem'⟩ := memRel_storeBytes hmem hstore
          have hbytes : it.toQbeTy.bytes = it.bytes := intType_toQbeTy_bytes it
          have hlen : (encodeInt it.size bv).length = it.bytes := encodeInt_length it.size bv
          refine ⟨?_, ?_⟩
          · unfold storeOk; rwa [hbytes, ← hlen]
          · apply hk
            unfold storeMem; rw [LeanQbe.T.mem_storeInt_def]
            have htb : Int.toBytes it.toQbeTy.bytes
                ((toBits it.toQbeTy qv.val).setWidth (8 * it.toQbeTy.bytes)).toInt =
                encodeInt it.size bv := by
              rw [hqv]
              rcases it with ⟨_, sz⟩
              cases sz <;>
                simpa only [IntType.toQbeTy, IntType.bits, IntType.bytes, IntSize.toQbeTy,
                  IntSize.bits, IntSize.bytes, Ty.bytes, Ty.size, toBits, BitVec.setWidth_eq] using
                  intToBytes_bv_eq_encodeInt _ bv
            rw [htb]
            exact hmem'
  | bool =>
      cases hs
      cases sv with
      | bool qb =>
          obtain ⟨b, rfl, hqb⟩ := valRel_bool_inv hv
          dsimp only [storeMrVal] at hstore
          obtain ⟨hok, hmem'⟩ := memRel_storeBytes hmem hstore
          refine ⟨hok, ?_⟩
          apply hk
          unfold storeMem; rw [LeanQbe.T.mem_storeInt_def, hqb]
          cases b <;> exact hmem'
  | ptr =>
      cases hs
      cases sv with
      | ptr qp =>
          obtain ⟨p, rfl, hqp⟩ := valRel_ptr_inv hv
          dsimp only [storeMrVal, TargetSpec.x64] at hstore
          obtain ⟨hok, hmem'⟩ := memRel_storeBytes hmem hstore
          refine ⟨by unfold storeOk; rwa [show i64.bytes = (encodeInt .b64 p).length from
            (encodeInt_length .b64 p).symm], ?_⟩
          apply hk
          unfold storeMem; rw [LeanQbe.T.mem_storeInt_def]
          have htb : Int.toBytes i64.bytes
              ((toBits i64 qp.val).setWidth (8 * i64.bytes)).toInt =
              encodeInt .b64 p := by
            rw [hqp]
            simpa only [i64, Ty.bytes, Ty.size, toBits, BitVec.setWidth_eq] using
              intToBytes_bv_eq_encodeInt .b64 p
          rw [htb]
          exact hmem'
  | tuple fs =>
      cases fs with
      | nil =>
          cases hs
          cases sv
          obtain rfl := valRel_unit_inv hv
          injection hstore with hmm; subst hmm
          exact hk km hmem
      | cons _ _ => cases hs
  | array _ _ => cases hs
  | enum _ _ => cases hs

/-! ### Environment & Tuple Lemmas -/

theorem envRel_get? {locals : List STy} :
    ∀ {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals} (id : LocalId) {v : MrVal},
      EnvRel locals mrEnv qEnv →
      getLocal mrEnv id = some (.val v) →
      ∃ s sv, SEnv.get? qEnv id = some ⟨s, sv⟩ ∧ ValRel s v sv.eval := by
  induction locals with
  | nil =>
      intro mrEnv qEnv _ _ hrel h
      cases mrEnv with
      | nil => cases h
      | cons _ _ => exact hrel.elim
  | cons s rest ih =>
      intro mrEnv qEnv id v hrel h
      cases mrEnv with
      | nil => exact hrel.elim
      | cons sl sls =>
          rcases qEnv with ⟨sv, qrest⟩
          cases id with
          | zero =>
              injection h with hsl; subst hsl
              exact ⟨s, sv, rfl, hrel.1⟩
          | succ k => exact ih k hrel.2 h

theorem envRel_set_val {locals : List STy} :
    ∀ {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      (id : LocalId) {s : STy} {v : MrVal} {sv : SVal QVal s},
      EnvRel locals mrEnv qEnv →
      locals[id]? = some s →
      ValRel s v sv.eval →
      EnvRel locals (setLocal mrEnv id (.val v)) (SEnv.set qEnv id s sv) := by
  induction locals with
  | nil => intro _ _ _ _ _ _ _ hloc _; cases hloc
  | cons s' rest ih =>
      intro mrEnv qEnv id s v sv hrel hloc hv
      cases mrEnv with
      | nil => exact hrel.elim
      | cons sl sls =>
          rcases qEnv with ⟨sv0, qrest⟩
          cases id with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hloc
              subst hloc
              dsimp only [setLocal, List.set, SEnv.set, EnvRel, SlotRel]
              rw [dite_eq_left rfl]
              exact ⟨hv, hrel.2⟩
          | succ k =>
              exact ⟨hrel.1, ih k hrel.2 hloc hv⟩

theorem envRel_set_nonval {locals : List STy} :
    ∀ {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals} (id : LocalId) (slot : MrSlot),
      (slot = .dead ∨ slot = .uninit) →
      EnvRel locals mrEnv qEnv →
      EnvRel locals (setLocal mrEnv id slot) qEnv := by
  induction locals with
  | nil =>
      intro mrEnv _ _ _ _ hrel
      cases mrEnv with
      | nil => trivial
      | cons _ _ => exact hrel.elim
  | cons _ rest ih =>
      intro mrEnv qEnv id slot hne hrel
      cases mrEnv with
      | nil => exact hrel.elim
      | cons _ _ =>
          rcases qEnv with ⟨_, _⟩
          cases id with
          | zero => rcases hne with rfl | rfl <;> exact ⟨trivial, hrel.2⟩
          | succ k => exact ⟨hrel.1, ih k slot hne hrel.2⟩

private theorem envRel_default_uninit (locals : List STy) :
    EnvRel locals (List.replicate locals.length MrSlot.uninit) (SEnv.default locals) := by
  induction locals with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

theorem sVal_ofTup_eval :
    ∀ (s : STy) (xs : Tup QVal s.flatTys), (SVal.ofTup s xs).eval = xs
  | .unit, () => rfl
  | .bool, (_, ()) => rfl
  | .int _, (_, ()) => rfl
  | .ptr, (_, ()) => rfl

theorem sEnv_pack_unpack :
    ∀ (locals : List STy) (xs : Tup QVal (flatTysList locals)),
      vals (SEnv.pack (SEnv.unpack locals xs)) = xs
  | [], () => rfl
  | s :: rest, xs => by
      dsimp only [SEnv.unpack, SEnv.pack]
      rw [tupAppend_vals]
      have h1 : vals (SVal.ofTup s (tupSplit s.flatTys xs).1).toTup = (tupSplit s.flatTys xs).1 :=
        sVal_ofTup_eval s _
      rw [h1, sEnv_pack_unpack rest]
      clear h1
      have hre : ∀ {α : Type} {f : α → Type} (as : List α) {bs : List α} (t : Tup f (as ++ bs)),
          tupAppend (tupSplit as t).1 (tupSplit as t).2 = t := by
        intro α f as
        induction as with
        | nil => intro _ _; rfl
        | cons _ _ ih =>
            intro _ (a, r)
            dsimp only [tupSplit, tupAppend]
            exact congrArg (Prod.mk a) (ih r)
      exact hre s.flatTys xs

theorem envRel_of_pack_eq {locals : List STy} :
    ∀ {mrEnv : MrLocalEnv} {e1 e2 : SEnv QVal locals},
      vals (SEnv.pack e1) = vals (SEnv.pack e2) →
      EnvRel locals mrEnv e1 →
      EnvRel locals mrEnv e2 := by
  induction locals with
  | nil =>
      intro mrEnv _ _ _ h
      cases mrEnv with
      | nil => trivial
      | cons _ _ => exact h.elim
  | cons s rest ih =>
      intro mrEnv e1 e2 hpack h
      cases mrEnv with
      | nil => exact h.elim
      | cons sl sls =>
          rcases e1 with ⟨sv1, r1⟩
          rcases e2 with ⟨sv2, r2⟩
          rcases h with ⟨hsl, hrest⟩
          dsimp only [SEnv.pack] at hpack
          rw [tupAppend_vals, tupAppend_vals] at hpack
          have hsp := congrArg (tupSplit s.flatTys) hpack
          rw [tupSplit_tupAppend, tupSplit_tupAppend] at hsp
          simp only [Prod.mk.injEq] at hsp
          refine ⟨?_, ih hsp.2 hrest⟩
          cases sl with
          | dead | uninit | inMem _ _ => trivial
          | val v =>
              dsimp only [SlotRel, SVal.eval] at hsl ⊢
              rwa [← hsp.1]

private theorem envRel_initFromArgs_go {locals : List STy} (argIds : List LocalId) :
    ∀ (argTys : List STy) (mrArgs : List MrVal)
      (qArgs : Tup QVal (flatTysList argTys))
      (mrEnv : MrLocalEnv) (qEnv : SEnv QVal locals),
      lookupArgTys locals argIds = some argTys →
      ValsRel argTys mrArgs qArgs →
      EnvRel locals mrEnv qEnv →
      EnvRel locals
        ((argIds.zip mrArgs).foldl (fun env (lid, v) => setLocal env lid (.val v)) mrEnv)
        ((argIds.zip (SEnv.unpackArgs argTys qArgs)).foldl
          (fun env (lid, ⟨s, sv⟩) => SEnv.set env lid s sv) qEnv) := by
  induction argIds with
  | nil =>
      intro argTys mrArgs qArgs mrEnv qEnv hlook hvals hrel
      cases argTys with
      | nil =>
          cases mrArgs with
          | nil => exact hrel
          | cons _ _ => exact hvals.elim
      | cons _ _ => cases hlook
  | cons id ids ih =>
      intro argTys mrArgs qArgs mrEnv qEnv hlook hvals hrel
      unfold lookupArgTys at hlook
      cases hget : locals[id]? with
      | none => rw [hget] at hlook; cases hlook
      | some s' =>
          rw [hget] at hlook
          dsimp only [Option.bind] at hlook
          cases hrec : lookupArgTys locals ids with
          | none => rw [hrec] at hlook; cases hlook
          | some rt =>
              rw [hrec] at hlook
              injection hlook with hargEq; subst hargEq
              cases mrArgs with
              | nil => exact hvals.elim
              | cons v vs =>
                  rcases hvals with ⟨hv, hvs⟩
                  dsimp only [SEnv.unpackArgs, List.zip_cons_cons, List.foldl_cons]
                  apply ih rt vs (tupSplit s'.flatTys qArgs).2
                    (setLocal mrEnv id (.val v))
                    (SEnv.set qEnv id s' (SVal.ofTup s' (tupSplit s'.flatTys qArgs).1))
                    hrec hvs
                  apply envRel_set_val id hrel hget
                  rwa [sVal_ofTup_eval]

private theorem parseLocalTysGo_length (stackIds : List LocalId) :
    ∀ (idx : Nat) {mrTys : List MrType} {sTys : List STy},
      parseLocalTysGo stackIds idx mrTys = some sTys → mrTys.length = sTys.length := by
  intro idx mrTys
  induction mrTys generalizing idx with
  | nil => intro _ hp; cases hp; rfl
  | cons t ts ih =>
      intro sTys hp
      unfold parseLocalTysGo at hp
      by_cases hct : stackIds.contains idx = true
      · rw [ite_eq_left hct] at hp
        cases h2 : parseLocalTysGo stackIds (idx + 1) ts with
        | none => rw [h2] at hp; cases hp
        | some rs => rw [h2] at hp; cases hp; exact congrArg Nat.succ (ih (idx + 1) h2)
      · rw [ite_eq_right hct] at hp
        cases h1 : STy.ofMrType t with
        | none => rw [h1] at hp; cases hp
        | some _ =>
            rw [h1] at hp; dsimp only [Option.bind] at hp
            cases h2 : parseLocalTysGo stackIds (idx + 1) ts with
            | none => rw [h2] at hp; cases hp
            | some rs => rw [h2] at hp; cases hp; exact congrArg Nat.succ (ih (idx + 1) h2)

theorem envRel_set_inMem {locals : List STy} :
    ∀ {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      (id : LocalId) (addr : BitVec 64) (ty : MrType),
      EnvRel locals mrEnv qEnv →
      EnvRel locals (setLocal mrEnv id (.inMem addr ty)) qEnv := by
  induction locals with
  | nil =>
      intro mrEnv _ _ _ _ hrel
      cases mrEnv with
      | nil => trivial
      | cons _ _ => exact hrel.elim
  | cons _ rest ih =>
      intro mrEnv qEnv id addr ty hrel
      cases mrEnv with
      | nil => exact hrel.elim
      | cons _ _ =>
          rcases qEnv with ⟨_, _⟩
          cases id with
          | zero => exact ⟨trivial, hrel.2⟩
          | succ k => exact ⟨hrel.1, ih k addr ty hrel.2⟩

private theorem envRel_fold_stack {locals : List STy} (fp : BitVec 64) (slots : List StackSlot) :
    ∀ (mrEnv : MrLocalEnv) (qEnv : SEnv QVal locals),
      EnvRel locals mrEnv qEnv →
      EnvRel locals
        (slots.foldl
          (fun env (lid, off, ty) => setLocal env lid (.inMem (fp + BitVec.ofNat 64 off) ty))
          mrEnv)
        qEnv := by
  induction slots with
  | nil => intro _ _ h; exact h
  | cons hd _ ih =>
      rcases hd with ⟨lid, off, ty⟩
      intro _ qEnv h
      exact ih _ qEnv (envRel_set_inMem lid (fp + BitVec.ofNat 64 off) ty h)

private theorem computeFrameSlotsGo_spec (tgt : TargetSpec) (localTys : List MrType)
    (ids : List LocalId) :
    ∀ (cursor : Nat) (slots : List StackSlot) (tot : Nat),
      computeFrameSlotsGo tgt localTys cursor ids = some (slots, tot) →
      slots.map Prod.fst = ids ∧
      ∀ s ∈ slots, localTys[s.1]? = some s.2.2 ∧ s.1 < localTys.length := by
  induction ids with
  | nil => intro _ _ _ h; cases h; exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons id rest ih =>
      intro cursor slots tot h
      unfold computeFrameSlotsGo at h
      cases ht : localTys[id]? with
      | none => rw [ht] at h; cases h
      | some ty =>
          rw [ht] at h; dsimp only [Option.bind] at h
          cases hr : computeFrameSlotsGo tgt localTys _ rest with
          | none => rw [hr] at h; cases h
          | some p =>
              rcases p with ⟨sl, tot0⟩
              rw [hr] at h; cases h
              obtain ⟨hmap, hall⟩ := ih _ sl tot0 hr
              refine ⟨by rw [List.map_cons, hmap], fun s hs => ?_⟩
              rcases List.mem_cons.mp hs with rfl | htl
              · exact ⟨ht, (List.getElem?_eq_some_iff.mp ht).1⟩
              · exact hall s htl

private theorem parseFunc_inv {f : MrFunc} {pf : ParsedFunc} (hparse : parseFunc f = some pf) :
    pf.func = f ∧
    parseLocalTysGo f.stackLocals 0 f.locals = some pf.localTys ∧
    lookupArgTys pf.localTys f.args = some pf.argTys ∧
    f.stackLocals.Nodup ∧
    (∀ id ∈ f.args, id ∉ f.stackLocals) ∧
    ∃ tot, computeFrameSlotsGo TargetSpec.x64 f.locals 0 f.stackLocals =
      some (pf.frameSlots, tot) := by
  rcases pf with ⟨gf, localTys, argTys, retTy, frameSlots, frameSize⟩
  dsimp only at hparse ⊢
  unfold parseFunc at hparse
  cases hfl : computeFrameLayout TargetSpec.x64 f with
  | none => rw [hfl] at hparse; cases hparse
  | some fl =>
      rw [hfl] at hparse; dsimp only [Option.bind] at hparse
      cases hp : parseLocalTysGo f.stackLocals 0 f.locals with
      | none => rw [hp] at hparse; cases hparse
      | some ltys =>
          rw [hp] at hparse; dsimp only [Option.bind] at hparse
          cases hrm : f.locals[f.retLocal]? with
          | none => rw [hrm] at hparse; cases hparse
          | some rmty =>
              rw [hrm] at hparse; dsimp only [Option.bind] at hparse
              cases hr : STy.ofMrType rmty with
              | none => rw [hr] at hparse; cases hparse
              | some rty =>
                  rw [hr] at hparse; dsimp only [Option.bind] at hparse
                  cases ha : lookupArgTys ltys f.args with
                  | none => rw [ha] at hparse; cases hparse
                  | some atys =>
                      rw [ha] at hparse; dsimp only [Option.bind] at hparse
                      by_cases hcond : (f.start < f.blocks.length &&
                          LeanQbe.T.listNodup f.stackLocals &&
                          f.args.all (fun id => !f.stackLocals.contains id)) = true
                      · rw [ite_eq_left hcond] at hparse
                        simp only [Option.some.injEq, ParsedFunc.mk.injEq] at hparse
                        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hparse
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                          Bool.not_eq_true'] at hcond
                        unfold computeFrameLayout at hfl
                        simp only [Option.map_eq_some_iff] at hfl
                        obtain ⟨⟨sl, tot⟩, hgo, hflEq⟩ := hfl
                        cases hflEq
                        refine ⟨rfl, rfl, ha, LeanQbe.T.listNodup_nodup hcond.1.2,
                          fun id hid hm => ?_, tot, hgo⟩
                        have hc := hcond.2 id hid
                        rw [List.contains_iff_mem.mpr hm] at hc; cases hc
                      · rw [ite_eq_right hcond] at hparse; cases hparse

theorem envRel_initFromArgsWithFrame {pf : ParsedFunc} {args : List MrVal}
    {xs : Tup QVal (flatTysList pf.argTys)} (fp : BitVec 64)
    (hparse : parseFunc pf.func = some pf)
    (hargs : ValsRel pf.argTys args xs) :
    EnvRel pf.localTys (initLocalsWithFrame pf.func pf.frameSlots fp args)
      (SEnv.initFromArgs pf.func.args (SEnv.unpackArgs pf.argTys xs)) := by
  obtain ⟨_, hp, ha, _, _, _⟩ := parseFunc_inv hparse
  unfold initLocalsWithFrame SEnv.initFromArgs
  rw [parseLocalTysGo_length pf.func.stackLocals 0 hp]
  exact envRel_initFromArgs_go pf.func.args pf.argTys args xs _ _ ha hargs
    (envRel_fold_stack fp pf.frameSlots _ _ (envRel_default_uninit pf.localTys))

theorem envRel_initFromArgs {pf : ParsedFunc} {args : List MrVal}
    {xs : Tup QVal (flatTysList pf.argTys)}
    (hparse : parseFunc pf.func = some pf) (hnoFrame : pf.frameSlots = [])
    (hargs : ValsRel pf.argTys args xs) :
    EnvRel pf.localTys (initLocals pf.func args)
      (SEnv.initFromArgs pf.func.args (SEnv.unpackArgs pf.argTys xs)) := by
  have h := envRel_initFromArgsWithFrame (fp := 0#64) hparse hargs
  simpa only [initLocalsWithFrame, initLocals, hnoFrame, List.foldl_nil] using h

private theorem getLocal_setLocal_eq {env : MrLocalEnv} {id : LocalId} {sl : MrSlot}
    (hlt : id < env.length) : getLocal (setLocal env id sl) id = some sl := by
  simp only [getLocal, setLocal, List.getElem?_set_self hlt]

private theorem getLocal_setLocal_ge {env : MrLocalEnv} {id : LocalId} {sl : MrSlot}
    (hge : env.length ≤ id) : getLocal (setLocal env id sl) id = none := by
  unfold getLocal setLocal
  exact List.getElem?_eq_none (by rw [List.length_set]; exact hge)

private theorem getLocal_setLocal_ne {env : MrLocalEnv} {id1 id2 : LocalId} {sl : MrSlot}
    (hne : id1 ≠ id2) : getLocal (setLocal env id1 sl) id2 = getLocal env id2 := by
  simp only [getLocal, setLocal, List.getElem?_set_ne hne]

private theorem lookupStackSlot_of_nodup {slots : List StackSlot}
    (hnd : (slots.map Prod.fst).Nodup) :
    ∀ {id off ty}, (id, off, ty) ∈ slots → lookupStackSlot slots id = some (off, ty) := by
  induction slots with
  | nil => intro _ _ _ h; nomatch h
  | cons hd rest ih =>
      rcases hd with ⟨i0, o0, t0⟩
      rw [List.map_cons, List.nodup_cons] at hnd
      intro id off ty hmem
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq
        simp only [lookupStackSlot, List.find?_cons, beq_self_eq_true, Option.map_some]
      · have hne : i0 ≠ id := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(id, off, ty), htl, rfl⟩)
        have hbeq : (i0 == id) = false := beq_false_of_ne hne
        simp only [lookupStackSlot, List.find?_cons, hbeq]
        exact ih hnd.2 htl

theorem frameRel_initFromArgsWithFrame {pf : ParsedFunc} {args : List MrVal}
    {fp : Arg QVal i64}
    (hparse : parseFunc pf.func = some pf) :
    FrameRel (if pf.hasFrame then some (fp, pf.frameSlots) else none)
      (initLocalsWithFrame pf.func pf.frameSlots fp.val args) := by
  obtain ⟨_, _, _, hndStack, hdisjArgs, tot, hgo⟩ := parseFunc_inv hparse
  obtain ⟨hmapSl, hspecSl⟩ :=
    computeFrameSlotsGo_spec TargetSpec.x64 pf.func.locals pf.func.stackLocals
      0 pf.frameSlots tot hgo
  have hndSl : (pf.frameSlots.map Prod.fst).Nodup := hmapSl ▸ hndStack
  let sl := pf.frameSlots
  let f := pf.func
  have hstep1 : FrameRel
      (if (!sl.isEmpty) = true then some (fp, sl) else none)
      (sl.foldl (fun env (lid, off, ty) =>
        setLocal env lid (.inMem (fp.val + BitVec.ofNat 64 off) ty))
        (List.replicate f.locals.length MrSlot.uninit)) := by
    have hgoFold : ∀ (xs done : List StackSlot) (env0 : MrLocalEnv),
        (∀ x ∈ xs, x ∈ sl) →
        (∀ x ∈ xs, x.1 < env0.length) →
        (∀ id a t, getLocal env0 id = some (.inMem a t) →
          ∃ o, lookupStackSlot sl id = some (o, t) ∧ a = fp.val + BitVec.ofNat 64 o) →
        (∀ s ∈ done, getLocal env0 s.1 ≠ some .uninit ∧
          ∀ v, getLocal env0 s.1 ≠ some (.val v)) →
        (∀ id v, getLocal env0 id ≠ some (.val v)) →
        let env1 := xs.foldl (fun env (lid, off, ty) =>
          setLocal env lid (.inMem (fp.val + BitVec.ofNat 64 off) ty)) env0
        (∀ id a t, getLocal env1 id = some (.inMem a t) →
          ∃ o, lookupStackSlot sl id = some (o, t) ∧ a = fp.val + BitVec.ofNat 64 o) ∧
        (∀ s ∈ done ++ xs, getLocal env1 s.1 ≠ some .uninit ∧
          ∀ v, getLocal env1 s.1 ≠ some (.val v)) := by
      intro xs
      induction xs with
      | nil =>
          intro done env0 _ _ hin hdone _
          exact ⟨hin, fun s hs => hdone s (List.append_nil done ▸ hs)⟩
      | cons s0 xs ih =>
          intro done env0 hsub hltAll hin hdone hnoval
          rcases s0 with ⟨lid, off, ty⟩
          have hmem0 : (lid, off, ty) ∈ sl := hsub _ (List.mem_cons_self ..)
          have hlt0 : lid < env0.length := hltAll _ (List.mem_cons_self ..)
          have hrec := ih ((lid, off, ty) :: done)
            (setLocal env0 lid (.inMem (fp.val + BitVec.ofNat 64 off) ty))
            (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            (fun x hx => by
              simp only [setLocal, List.length_set]
              exact hltAll x (List.mem_cons_of_mem _ hx))
            (fun id a t hg => by
              by_cases heq : lid = id
              · subst heq
                rw [getLocal_setLocal_eq hlt0] at hg; cases hg
                exact ⟨off, lookupStackSlot_of_nodup hndSl hmem0, rfl⟩
              · rw [getLocal_setLocal_ne heq] at hg
                exact hin id a t hg)
            (fun s hs => by
              rcases List.mem_cons.mp hs with rfl | hd
              · rw [getLocal_setLocal_eq hlt0]
                exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
              · by_cases heq : lid = s.1
                · rw [← heq, getLocal_setLocal_eq hlt0]
                  exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
                · rw [getLocal_setLocal_ne heq]
                  exact hdone s hd)
            (fun id v hg => by
              by_cases heq : lid = id
              · subst heq; rw [getLocal_setLocal_eq hlt0] at hg; cases hg
              · rw [getLocal_setLocal_ne heq] at hg; exact hnoval id v hg)
          refine ⟨hrec.1, fun s hs => hrec.2 s ?_⟩
          simp only [List.mem_append, List.mem_cons] at hs ⊢
          rcases hs with h1 | rfl | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h2
    have hallLt : ∀ s ∈ sl, s.1 < (List.replicate f.locals.length MrSlot.uninit).length := by
      intro s hs
      rw [List.length_replicate]
      exact (hspecSl s hs).2
    have hres := hgoFold sl [] (List.replicate f.locals.length MrSlot.uninit)
      (fun _ h => h) hallLt
      (fun id a t hg => by
        simp only [getLocal, List.getElem?_replicate] at hg
        by_cases hlt : id < f.locals.length
        · rw [ite_eq_left hlt] at hg; cases hg
        · rw [ite_eq_right hlt] at hg; cases hg)
      (fun _ hm => nomatch hm)
      (fun id v hg => by
        simp only [getLocal, List.getElem?_replicate] at hg
        by_cases hlt : id < f.locals.length
        · rw [ite_eq_left hlt] at hg; cases hg
        · rw [ite_eq_right hlt] at hg; cases hg)
    constructor
    · intro id a t hg
      obtain ⟨o, hlook, haddr⟩ := hres.1 id a t hg
      have hneEmpty : (!sl.isEmpty) = true := by
        cases hEq : sl with
        | nil => rw [hEq] at hlook; cases hlook
        | cons _ _ => rfl
      exact ⟨fp, sl, o, by rw [ite_eq_left hneEmpty], hlook, haddr⟩
    · intro fp' sl' id o' t' hfr hlook
      have hslEq : sl' = sl := by
        by_cases hne : (!sl.isEmpty) = true
        · rw [ite_eq_left hne] at hfr; cases hfr; rfl
        · rw [ite_eq_right hne] at hfr; cases hfr
      subst hslEq
      unfold lookupStackSlot at hlook
      simp only [Option.map_eq_some_iff] at hlook
      obtain ⟨⟨i0, o0, t0⟩, hfind, _⟩ := hlook
      have hm := List.mem_of_find?_eq_some hfind
      have hi : i0 = id :=
        beq_iff_eq.mp (List.find?_some (p := fun s : StackSlot => s.1 == id) hfind)
      subst hi
      exact hres.2 (i0, o0, t0) (by simpa only [List.nil_append] using hm)
  have hstep2 : ∀ (pairs : List (LocalId × MrVal)) (env0 : MrLocalEnv),
      (∀ p ∈ pairs, p.1 ∉ sl.map Prod.fst) →
      FrameRel (if (!sl.isEmpty) = true then some (fp, sl) else none) env0 →
      FrameRel (if (!sl.isEmpty) = true then some (fp, sl) else none)
        (pairs.foldl (fun env (lid, v) => setLocal env lid (.val v)) env0) := by
    intro pairs
    induction pairs with
    | nil => intro env0 _ h0; exact h0
    | cons p0 ps ih =>
        intro env0 hdisj h0
        rcases p0 with ⟨lid, v0⟩
        apply ih _ (fun p hp => hdisj p (List.mem_cons_of_mem _ hp))
        have hnotMem : lid ∉ sl.map Prod.fst := hdisj _ (List.mem_cons_self ..)
        constructor
        · intro id a t hg
          by_cases heq : lid = id
          · subst heq
            by_cases hlt : lid < env0.length
            · rw [getLocal_setLocal_eq hlt] at hg; cases hg
            · rw [getLocal_setLocal_ge (Nat.le_of_not_lt hlt)] at hg; cases hg
          · rw [getLocal_setLocal_ne heq] at hg
            exact h0.1 id a t hg
        · intro fp' sl' id o' t' hfr hlook
          have hslEq : sl' = sl := by
            by_cases hne : (!sl.isEmpty) = true
            · rw [ite_eq_left hne] at hfr; cases hfr; rfl
            · rw [ite_eq_right hne] at hfr; cases hfr
          subst hslEq
          have hidMem : id ∈ sl.map Prod.fst := by
            unfold lookupStackSlot at hlook
            simp only [Option.map_eq_some_iff] at hlook
            obtain ⟨⟨i0, o0, t0⟩, hfind, _⟩ := hlook
            have hm := List.mem_of_find?_eq_some hfind
            have hi : i0 = id :=
              beq_iff_eq.mp (List.find?_some (p := fun s : StackSlot => s.1 == id) hfind)
            subst hi
            exact List.mem_map.mpr ⟨(i0, o0, t0), hm, rfl⟩
          have hne : lid ≠ id := fun e => hnotMem (e ▸ hidMem)
          rw [getLocal_setLocal_ne hne]
          exact h0.2 fp' sl id o' t' hfr hlook
  exact hstep2 (f.args.zip args) _
    (fun p hp => hmapSl ▸ hdisjArgs p.1 (List.of_mem_zip hp).1) hstep1

/-! ### Operator & Expression WP Lemmas -/

private theorem castArg_val {t u : Ty} (h : t = u) (x : Arg QVal t) :
    (castArg h x).val = h ▸ x.val := by
  subst h; rfl

private theorem emitUnOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {op : UnOp} {s : STy} {mv res : MrVal} {sv : SVal QVal s}
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hv : ValRel s mv sv.eval) (heval : evalUnOp op mv = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X (emitUnOp op sv k) km := by
  cases sv with
  | unit =>
      obtain rfl := valRel_unit_inv hv
      cases op <;> cases heval
  | ptr qp =>
      obtain ⟨_, rfl, _⟩ := valRel_ptr_inv hv
      cases op <;> cases heval
  | bool qb =>
      obtain ⟨b, rfl, hqb⟩ := valRel_bool_inv hv
      cases op with
      | neg _ | bitNot _ => cases heval
      | boolNot =>
          injection heval with hres; subst hres
          dsimp only [emitUnOp]
          exact hk .bool (.bool (.var (!qb.val))) (congrArg Bool.not hqb)
  | @int it' x =>
      obtain ⟨v, rfl, hx⟩ := valRel_int_inv hv
      cases op with
      | boolNot => cases heval
      | neg it =>
          dsimp only [evalUnOp, emitUnOp] at heval ⊢
          by_cases h : it' = it
          · subst it'; rw [dite_eq_left rfl] at heval ⊢
            injection heval with hres; subst hres
            exact hk (.int it) (.int (.var (-x.val))) ⟨rfl, congrArg Neg.neg hx⟩
          · rw [dite_eq_right h] at heval; cases heval
      | bitNot it =>
          dsimp only [evalUnOp, emitUnOp] at heval ⊢
          by_cases h : it' = it
          · subst it'; rw [dite_eq_left rfl] at heval ⊢
            injection heval with hres; subst hres
            exact hk (.int it) (.int (.var (~~~x.val))) ⟨rfl, congrArg Complement.complement hx⟩
          · rw [dite_eq_right h] at heval; cases heval

private theorem emitIntBinOp_pure_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {km : Mem 64} {it1 it2 it : IntType}
    {v1 : BitVec it1.bits} {v2 : BitVec it2.bits} {res : MrVal}
    {x : Arg QVal it1.toQbeTy} {y : Arg QVal it2.toQbeTy}
    (c : OpCode [it.toQbeTy, it.toQbeTy] [it.toQbeTy])
    (f : BitVec it.bits → BitVec it.bits → BitVec it.bits)
    (hstep : ∀ (a b : Arg QVal it.toQbeTy) (k0 : Arg QVal it.toQbeTy → Expr QVal Cont rs),
      LeanQbe.T.wp Γ Q X (letOp2 c a b k0) km =
        LeanQbe.T.wp Γ Q X (k0 (.var (f a.val b.val))) km)
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hx : x.val = v1) (hy : y.val = v2)
    (heval : (if h : it1 = it ∧ it2 = it then
      some (MrVal.int it (f (h.1 ▸ v1) (h.2 ▸ v2))) else none) = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X
      (if h : it1 = it ∧ it2 = it then
        letOp2 c (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt) km := by
  by_cases h : it1 = it ∧ it2 = it
  · rcases h with ⟨rfl, rfl⟩
    rw [dite_eq_left ⟨rfl, rfl⟩] at heval ⊢
    injection heval with hres; subst hres
    rw [hstep, hx, hy]
    exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
  · rw [dite_eq_right h] at heval; cases heval

private theorem emitIntBinOp_divrem_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {km : Mem 64} {it1 it2 it : IntType}
    {v1 : BitVec it1.bits} {v2 : BitVec it2.bits} {res : MrVal}
    {x : Arg QVal it1.toQbeTy} {y : Arg QVal it2.toQbeTy}
    (cs cu : OpCode [it.toQbeTy, it.toQbeTy] [it.toQbeTy])
    (fs fu : BitVec it.bits → BitVec it.bits → BitVec it.bits)
    (hsteps : ∀ (a b : Arg QVal it.toQbeTy) (k0 : Arg QVal it.toQbeTy → Expr QVal Cont rs),
      LeanQbe.T.wp Γ Q X (letOp2 cs a b k0) km =
        (LeanQbe.T.sdivDefined a.val b.val = true ∧
          LeanQbe.T.wp Γ Q X (k0 (.var (fs a.val b.val))) km))
    (hstepu : ∀ (a b : Arg QVal it.toQbeTy) (k0 : Arg QVal it.toQbeTy → Expr QVal Cont rs),
      LeanQbe.T.wp Γ Q X (letOp2 cu a b k0) km =
        (b.val ≠ 0 ∧ LeanQbe.T.wp Γ Q X (k0 (.var (fu a.val b.val))) km))
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hx : x.val = v1) (hy : y.val = v2)
    (heval : (if h : it1 = it ∧ it2 = it then
        let a := h.1 ▸ v1
        let b := h.2 ▸ v2
        if it.isSigned then
          if signedDivSafe it.bits a b then some (MrVal.int it (fs a b)) else none
        else
          if b != 0#it.bits then some (MrVal.int it (fu a b)) else none
      else none) = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X
      (if h : it1 = it ∧ it2 = it then
        let code := if it.isSigned then cs else cu
        letOp2 code (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.int it, .int r⟩
      else .hlt) km := by
  by_cases h : it1 = it ∧ it2 = it
  · rcases h with ⟨h1, h2⟩; subst it1; subst it2
    rw [dite_eq_left ⟨rfl, rfl⟩] at heval ⊢
    dsimp only at heval ⊢
    cases hsgn : it.isSigned with
    | true =>
        rw [hsgn, ite_eq_left rfl] at heval
        by_cases hsafe : signedDivSafe it.bits v1 v2 = true
        · rw [ite_eq_left hsafe] at heval
          injection heval with hres; subst hres
          rw [ite_eq_left rfl, hsteps, hx, hy]
          exact ⟨hsafe, hk _ (.int (.var _)) ⟨rfl, rfl⟩⟩
        · rw [ite_eq_right hsafe] at heval; cases heval
    | false =>
        rw [hsgn, ite_eq_right Bool.false_ne_true] at heval
        by_cases hnz : (v2 != 0#it.bits) = true
        · rw [ite_eq_left hnz] at heval
          injection heval with hres; subst hres
          rw [ite_eq_right Bool.false_ne_true, hstepu, hx, hy]
          exact ⟨bne_iff_ne.mp hnz, hk _ (.int (.var _)) ⟨rfl, rfl⟩⟩
        · rw [ite_eq_right hnz] at heval; cases heval
  · rw [dite_eq_right h] at heval; cases heval

private theorem emitIntBinOp_cmp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {km : Mem 64} {it1 it2 it : IntType}
    {v1 : BitVec it1.bits} {v2 : BitVec it2.bits} {res : MrVal}
    {x : Arg QVal it1.toQbeTy} {y : Arg QVal it2.toQbeTy}
    (o : CmpOp) (f : BitVec it.bits → BitVec it.bits → Bool)
    (heqBits : ∀ a b : BitVec it.bits, o.evalBits a b = f a b)
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hx : x.val = v1) (hy : y.val = v2)
    (heval : (if h : it1 = it ∧ it2 = it then
      some (MrVal.bool (f (h.1 ▸ v1) (h.2 ▸ v2))) else none) = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X
      (if h : it1 = it ∧ it2 = it then
        letOp2 (.cmp o it.toQbeTy) (h.1 ▸ x) (h.2 ▸ y) fun r => k ⟨.bool, .bool r⟩
      else .hlt) km := by
  by_cases h : it1 = it ∧ it2 = it
  · rcases h with ⟨h1, h2⟩; subst it1; subst it2
    rw [dite_eq_left ⟨rfl, rfl⟩] at heval ⊢
    injection heval with hres; subst hres
    exact hk .bool (.bool (.var (o.evalBits x.val y.val)))
      (by dsimp only [ValRel, SVal.eval, SVal.toTup, vals]
          rw [LeanQbe.T.Arg.val_var, hx, hy, heqBits])
  · rw [dite_eq_right h] at heval; cases heval

private theorem emitIntBinOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {op : BinOp} {it1 it2 : IntType} {v1 : BitVec it1.bits} {v2 : BitVec it2.bits} {res : MrVal}
    {x : Arg QVal it1.toQbeTy} {y : Arg QVal it2.toQbeTy}
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hx : x.val = v1) (hy : y.val = v2)
    (heval : evalBinOp op (.int it1 v1) (.int it2 v2) = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X (emitIntBinOp op x y k) km := by
  cases op with
  | add it =>
      exact emitIntBinOp_pure_wp (.add it.toQbeTy) (· + ·) (fun _ _ _ => rfl) hx hy heval hk
  | sub it =>
      exact emitIntBinOp_pure_wp (.sub it.toQbeTy) (· - ·) (fun _ _ _ => rfl) hx hy heval hk
  | mul it =>
      exact emitIntBinOp_pure_wp (.mul it.toQbeTy) (· * ·) (fun _ _ _ => rfl) hx hy heval hk
  | bitAnd it =>
      exact emitIntBinOp_pure_wp (.and it.toQbeTy) (· &&& ·) (fun _ _ _ => rfl) hx hy heval hk
  | bitOr it =>
      exact emitIntBinOp_pure_wp (.or it.toQbeTy) (· ||| ·) (fun _ _ _ => rfl) hx hy heval hk
  | bitXor it =>
      exact emitIntBinOp_pure_wp (.xor it.toQbeTy) (· ^^^ ·) (fun _ _ _ => rfl) hx hy heval hk
  | div it =>
      exact emitIntBinOp_divrem_wp (.sdiv it.bits) (.udiv it.bits) BitVec.sdiv (· / ·)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) hx hy heval hk
  | rem it =>
      exact emitIntBinOp_divrem_wp (.srem it.bits) (.urem it.bits) BitVec.srem (· % ·)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) hx hy heval hk
  | shl it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      by_cases h : it1 = it ∧ it2 = it
      · rcases h with ⟨h1, h2⟩; subst it1; subst it2
        rw [dite_eq_left ⟨rfl, rfl⟩] at heval ⊢
        dsimp only at heval
        by_cases hlt : v2.toNat < it.bits
        · rw [ite_eq_left hlt] at heval
          injection heval with hres; subst hres
          exact hk (.int it) (.int (.var (x.val <<< (y.val.toNat % it.bits))))
            ⟨rfl, by dsimp only [SVal.eval, SVal.toTup, vals]
                     rw [LeanQbe.T.Arg.val_var, hx, hy, Nat.mod_eq_of_lt hlt]⟩
        · rw [ite_eq_right hlt] at heval; cases heval
      · rw [dite_eq_right h] at heval; cases heval
  | shr it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      by_cases h : it1 = it ∧ it2 = it
      · rcases h with ⟨h1, h2⟩; subst it1; subst it2
        rw [dite_eq_left ⟨rfl, rfl⟩] at heval ⊢
        dsimp only at heval ⊢
        by_cases hlt : v2.toNat < it.bits
        · rw [ite_eq_left hlt] at heval
          cases hsgn : it.isSigned with
          | true =>
              rw [hsgn, ite_eq_left rfl] at heval
              injection heval with hres; subst hres
              exact hk (.int it) (.int (.var (x.val.sshiftRight (y.val.toNat % it.bits))))
                ⟨rfl, by dsimp only [SVal.eval, SVal.toTup, vals]
                         rw [LeanQbe.T.Arg.val_var, hx, hy, Nat.mod_eq_of_lt hlt]⟩
          | false =>
              rw [hsgn, ite_eq_right Bool.false_ne_true] at heval
              injection heval with hres; subst hres
              exact hk (.int it) (.int (.var (x.val >>> (y.val.toNat % it.bits))))
                ⟨rfl, by dsimp only [SVal.eval, SVal.toTup, vals]
                         rw [LeanQbe.T.Arg.val_var, hx, hy, Nat.mod_eq_of_lt hlt]⟩
        · rw [ite_eq_right hlt] at heval; cases heval
      · rw [dite_eq_right h] at heval; cases heval
  | eq it =>
      exact emitIntBinOp_cmp_wp .eq (· == ·)
        (fun a b => by
          by_cases h : a = b
          · subst h; simp only [CmpOp.evalBits, decide_true, beq_self_eq_true]
          · simp only [CmpOp.evalBits, decide_eq_false h, beq_false_of_ne h]) hx hy heval hk
  | ne it =>
      exact emitIntBinOp_cmp_wp .ne (· != ·)
        (fun a b => by
          by_cases h : a = b
          · subst h
            simp only [CmpOp.evalBits, ne_eq, not_true_eq_false, decide_false, bne_self_eq_false]
          · rw [CmpOp.evalBits, decide_eq_true h, bne_iff_ne.mpr h]) hx hy heval hk
  | lt it =>
      exact emitIntBinOp_cmp_wp (if it.isSigned then .slt else .ult)
        (fun a b => if it.isSigned then a.slt b else a.ult b)
        (fun _ _ => by cases it.isSigned <;> rfl) hx hy heval hk
  | le it =>
      exact emitIntBinOp_cmp_wp (if it.isSigned then .sle else .ule)
        (fun a b => if it.isSigned then a.sle b else a.ule b)
        (fun _ _ => by cases it.isSigned <;> rfl) hx hy heval hk
  | gt it =>
      exact emitIntBinOp_cmp_wp (if it.isSigned then .sgt else .ugt)
        (fun a b => if it.isSigned then b.slt a else b.ult a)
        (fun _ _ => by cases it.isSigned <;> rfl) hx hy heval hk
  | ge it =>
      exact emitIntBinOp_cmp_wp (if it.isSigned then .sge else .uge)
        (fun a b => if it.isSigned then b.sle a else b.ule a)
        (fun _ _ => by cases it.isSigned <;> rfl) hx hy heval hk
  | ptrAdd => cases heval

private theorem evalBinOp_lhs_unit_none (op : BinOp) (rhs : MrVal) :
    evalBinOp op .unit rhs = none := by
  cases op <;> rfl

private theorem evalBinOp_lhs_bool_none (op : BinOp) (b : Bool) (rhs : MrVal) :
    evalBinOp op (.bool b) rhs = none := by
  cases op <;> rfl

private theorem evalBinOp_rhs_nonInt_none (op : BinOp) (lhs rhs : MrVal)
    (h : ∀ it v, rhs ≠ .int it v) : evalBinOp op lhs rhs = none := by
  cases rhs with
  | int it v => exact absurd rfl (h it v)
  | unit | bool _ | ptr _ | tuple _ => cases op <;> cases lhs <;> rfl

private theorem emitBinOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {op : BinOp} {s1 s2 : STy} {mv1 mv2 res : MrVal} {sv1 : SVal QVal s1} {sv2 : SVal QVal s2}
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hv1 : ValRel s1 mv1 sv1.eval) (hv2 : ValRel s2 mv2 sv2.eval)
    (heval : evalBinOp op mv1 mv2 = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X (emitBinOp op sv1 sv2 k) km := by
  cases sv1 with
  | unit =>
      obtain rfl := valRel_unit_inv hv1
      rw [evalBinOp_lhs_unit_none] at heval; cases heval
  | bool _ =>
      obtain ⟨b, rfl, _⟩ := valRel_bool_inv hv1
      rw [evalBinOp_lhs_bool_none] at heval; cases heval
  | int x =>
      obtain ⟨v1, rfl, hx⟩ := valRel_int_inv hv1
      cases sv2 with
      | int y =>
          obtain ⟨v2, rfl, hy⟩ := valRel_int_inv hv2
          exact emitIntBinOp_wp hx hy heval hk
      | unit =>
          obtain rfl := valRel_unit_inv hv2
          rw [evalBinOp_rhs_nonInt_none _ _ _ (fun _ _ h => by cases h)] at heval; cases heval
      | bool _ =>
          obtain ⟨_, rfl, _⟩ := valRel_bool_inv hv2
          rw [evalBinOp_rhs_nonInt_none _ _ _ (fun _ _ h => by cases h)] at heval; cases heval
      | ptr _ =>
          obtain ⟨_, rfl, _⟩ := valRel_ptr_inv hv2
          rw [evalBinOp_rhs_nonInt_none _ _ _ (fun _ _ h => by cases h)] at heval; cases heval
  | ptr qp =>
      obtain ⟨p, rfl, hqp⟩ := valRel_ptr_inv hv1
      cases sv2 with
      | @int it off =>
          obtain ⟨v2, rfl, hoff⟩ := valRel_int_inv hv2
          cases op with
          | ptrAdd =>
              dsimp only [evalBinOp, emitBinOp] at heval ⊢
              by_cases h : it = IntType.u64 ∨ it = IntType.i64
              · rcases h with rfl | rfl
                · rw [dite_eq_left (Or.inl rfl)] at heval ⊢
                  injection heval with hres; subst hres
                  exact hk .ptr (.ptr (.var (qp.val + off.val)))
                    (by dsimp only [ValRel, SVal.eval, SVal.toTup, vals]
                        rw [LeanQbe.T.Arg.val_var, hqp, hoff])
                · rw [dite_eq_left (Or.inr rfl)] at heval ⊢
                  injection heval with hres; subst hres
                  exact hk .ptr (.ptr (.var (qp.val + off.val)))
                    (by dsimp only [ValRel, SVal.eval, SVal.toTup, vals]
                        rw [LeanQbe.T.Arg.val_var, hqp, hoff])
              · rw [dite_eq_right h] at heval; cases heval
          | _ => cases heval
      | unit =>
          obtain rfl := valRel_unit_inv hv2
          rw [evalBinOp_rhs_nonInt_none _ _ _ (fun _ _ h => by cases h)] at heval; cases heval
      | bool _ =>
          obtain ⟨_, rfl, _⟩ := valRel_bool_inv hv2
          rw [evalBinOp_rhs_nonInt_none _ _ _ (fun _ _ h => by cases h)] at heval; cases heval
      | ptr _ =>
          obtain ⟨_, rfl, _⟩ := valRel_ptr_inv hv2
          rw [evalBinOp_rhs_nonInt_none _ _ _ (fun _ _ h => by cases h)] at heval; cases heval

private theorem intType_bits_le_64 (it : IntType) : it.bits ≤ 64 := by
  rcases it with ⟨_, sz⟩
  cases sz <;> simp only [IntType.bits, IntSize.bits] <;> decide

private theorem emitCast_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {op : CastOp} {s : STy} {mv res : MrVal} {sv : SVal QVal s}
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hv : ValRel s mv sv.eval) (heval : evalCast op mv = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X (emitCast op sv k) km := by
  cases sv with
  | unit =>
      obtain rfl := valRel_unit_inv hv
      cases op <;> cases heval
  | bool qb =>
      obtain ⟨b, rfl, hqb⟩ := valRel_bool_inv hv
      cases op with
      | boolToInt dst =>
          injection heval with hres; subst hres
          dsimp only [emitCast]
          exact hk (.int dst) (.int (.var (BitVec.ofNat dst.bits qb.val.toNat)))
            ⟨rfl, by dsimp only [SVal.eval, SVal.toTup, vals]; rw [hqb]; cases b <;> rfl⟩
      | _ => cases heval
  | @int it x =>
      obtain ⟨v, rfl, hx⟩ := valRel_int_inv hv
      cases op with
      | boolToInt _ | ptrToInt _ => cases heval
      | intToInt src dst =>
          dsimp only [evalCast, emitCast] at heval ⊢
          by_cases h : it = src
          · subst it; rw [dite_eq_left rfl] at heval ⊢
            dsimp only at heval
            unfold emitIntCast
            by_cases hbits : src.bits = dst.bits
            · rw [ite_eq_left hbits] at heval
              rw [dite_eq_left hbits]
              injection heval with hres; subst hres
              refine hk (.int dst) (.int _) ⟨rfl, ?_⟩
              dsimp only [SVal.eval, SVal.toTup, vals]
              rw [castArg_val, hx]
              have hbv : ∀ {m n : Nat} (heq : m = n) (a : BitVec m),
                  (congrArg Ty.bits heq ▸ a : LeanQbe.T.Val (.bits n)) =
                    BitVec.ofNat n a.toNat := by
                intro m n heq a; subst heq
                exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt])
              exact hbv hbits v
            · rw [ite_eq_right hbits] at heval
              rw [dite_eq_right hbits]
              by_cases hlt : src.bits < dst.bits
              · rw [ite_eq_left hlt] at heval ⊢
                cases hsgn : src.isSigned with
                | true =>
                    rw [hsgn, ite_eq_left rfl] at heval
                    injection heval with hres; subst hres
                    exact hk (.int dst) (.int (.var (x.val.signExtend dst.bits)))
                      ⟨rfl, by dsimp only [SVal.eval, SVal.toTup, vals]
                               rw [LeanQbe.T.Arg.val_var, hx]⟩
                | false =>
                    rw [hsgn, ite_eq_right Bool.false_ne_true] at heval
                    injection heval with hres; subst hres
                    exact hk (.int dst) (.int (.var (x.val.setWidth dst.bits)))
                      ⟨rfl, by dsimp only [SVal.eval, SVal.toTup, vals]
                               rw [LeanQbe.T.Arg.val_var, hx]⟩
              · rw [ite_eq_right hlt] at heval ⊢
                injection heval with hres; subst hres
                exact hk (.int dst) (.int (.var (x.val.setWidth dst.bits)))
                  ⟨rfl, by dsimp only [SVal.eval, SVal.toTup, vals]
                           rw [LeanQbe.T.Arg.val_var, hx]⟩
          · rw [dite_eq_right h] at heval; cases heval
      | intToPtr src =>
          dsimp only [evalCast, emitCast] at heval ⊢
          by_cases h : it = src
          · subst it; rw [dite_eq_left rfl] at heval ⊢
            injection heval with hres; subst hres
            by_cases h64 : src.bits = 64
            · rw [dite_eq_left h64]
              apply hk .ptr (.ptr _)
              dsimp only [ValRel, SVal.eval, SVal.toTup, vals]
              rw [castArg_val, hx]
              rcases src with ⟨_, sz⟩
              cases sz <;> simp only [IntType.bits, IntSize.bits] at h64 ⊢
              · exact absurd h64 (by decide)
              · exact absurd h64 (by decide)
              · exact absurd h64 (by decide)
              · exact (BitVec.setWidth_eq _).symm
            · rw [dite_eq_right h64]
              exact hk .ptr (.ptr (.var (x.val.setWidth 64)))
                (by dsimp only [ValRel, SVal.eval, SVal.toTup, vals]
                    rw [LeanQbe.T.Arg.val_var, hx])
          · rw [dite_eq_right h] at heval; cases heval
  | ptr qp =>
      obtain ⟨p, rfl, hqp⟩ := valRel_ptr_inv hv
      cases op with
      | ptrToInt dst =>
          injection heval with hres; subst hres
          dsimp only [emitCast]
          by_cases h64 : dst.bits = 64
          · rw [dite_eq_left h64]
            refine hk (.int dst) (.int _) ⟨rfl, ?_⟩
            dsimp only [SVal.eval, SVal.toTup, vals]
            rw [castArg_val, hqp]
            rcases dst with ⟨_, sz⟩
            cases sz <;> simp only [IntType.bits, IntSize.bits] at h64 ⊢
            · exact absurd h64 (by decide)
            · exact absurd h64 (by decide)
            · exact absurd h64 (by decide)
            · exact (BitVec.setWidth_eq _).symm
          · rw [dite_eq_right h64]
            exact hk (.int dst) (.int (.var (qp.val.setWidth dst.bits)))
              ⟨rfl, by dsimp only [SVal.eval, SVal.toTup, vals]; rw [hqp]; rfl⟩
      | _ => cases heval

private theorem emitIndexBound_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {idx64 : Arg QVal i64} {bound : Option Nat} {k : Expr QVal Cont rs}
    (hb : ∀ n, bound = some n → idx64.val.toNat < n)
    (hk : LeanQbe.T.wp Γ Q X k km) :
    LeanQbe.T.wp Γ Q X (emitIndexBound idx64 bound k) km := by
  cases bound with
  | none => exact hk
  | some n =>
      dsimp only [emitIndexBound]
      by_cases hlt64 : n < 2 ^ 64
      · rw [ite_eq_left hlt64]
        have hlt : idx64.val.toNat < n := hb n rfl
        have hult : idx64.val.ult (BitVec.ofNat 64 n) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
          rwa [Nat.mod_eq_of_lt hlt64]
        exact ⟨fun _ => hk, fun hf => by
          dsimp only [LeanQbe.T.liftCmp, CmpOp.evalBits] at hf
          rw [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, hult] at hf
          cases hf⟩
      · rw [ite_eq_right hlt64]; exact hk

private theorem emitIndexTail_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {it : IntType} {idxVal : BitVec it.bits} {a0 : BitVec 64}
    {qa : Arg QVal i64} {idxArg : Arg QVal it.toQbeTy}
    (hqa : qa.val = a0) (hidx : idxArg.val = idxVal)
    (stride : Nat) (bound : Option Nat)
    (hbd : ∀ n, bound = some n → idxVal.toNat < n)
    {k : Arg QVal i64 → Expr QVal Cont rs}
    (hk : ∀ ea : Arg QVal i64, ea.val = a0 + BitVec.ofNat 64 (idxVal.toNat * stride) →
      LeanQbe.T.wp Γ Q X (k ea) km) :
    LeanQbe.T.wp Γ Q X
      (if h64 : it.bits = 64 then
        let idx64 := castArg (congrArg Ty.bits h64) idxArg
        emitIndexBound idx64 bound
          (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
            letOp2 (.add i64) qa off k)
      else
        letOp1 (.zext it.bits 64) idxArg fun idx64 =>
          emitIndexBound idx64 bound
            (letOp2 (.mul i64) idx64 (.imm (BitVec.ofNat 64 stride)) fun off =>
              letOp2 (.add i64) qa off k)) km := by
  by_cases h64 : it.bits = 64
  · rw [dite_eq_left h64]
    have hidxVal : (castArg (congrArg Ty.bits h64) idxArg).val.toNat = idxVal.toNat := by
      rw [castArg_val, hidx]
      rcases it with ⟨_, sz⟩
      cases sz <;> simp only [IntType.bits, IntSize.bits] at h64
      · exact absurd h64 (by decide)
      · exact absurd h64 (by decide)
      · exact absurd h64 (by decide)
      · rfl
    apply emitIndexBound_wp (fun n hbn => hidxVal.symm ▸ hbd n hbn)
    apply hk (.var (qa.val + (castArg (congrArg Ty.bits h64) idxArg).val * BitVec.ofNat 64 stride))
    rw [LeanQbe.T.Arg.val_var, hqa]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hlt64 : idxVal.toNat < 2 ^ 64 := h64 ▸ idxVal.isLt
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hidxVal,
      Nat.mul_mod idxVal.toNat stride, Nat.mod_eq_of_lt hlt64]
  · rw [dite_eq_right h64]
    have hle : it.bits ≤ 64 := intType_bits_le_64 it
    have hlt64 : idxVal.toNat < 2 ^ 64 := by
      have := idxVal.isLt
      have : 2 ^ it.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hle
      omega
    have hzw : (BitVec.setWidth 64 idxArg.val).toNat = idxVal.toNat := by
      rw [hidx, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
    refine emitIndexBound_wp (fun n hbn => hzw.symm ▸ hbd n hbn) ?_
    apply hk (.var (qa.val + BitVec.setWidth 64 idxArg.val * BitVec.ofNat 64 stride))
    rw [LeanQbe.T.Arg.val_var, hqa]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hzw,
      Nat.mul_mod idxVal.toNat stride, Nat.mod_eq_of_lt hlt64]

private theorem index_eval_inv {n : Nat} {idxVal : BitVec n} {a0 a : BitVec 64} {stride : Nat}
    {bound : Option Nat}
    (heval : (if match bound with | none => true | some m => decide (idxVal.toNat < m) then
      some (a0 + BitVec.ofNat 64 (idxVal.toNat * stride)) else none) = some a) :
    (∀ m, bound = some m → idxVal.toNat < m) ∧
    a = a0 + BitVec.ofNat 64 (idxVal.toNat * stride) := by
  cases bound with
  | none =>
      injection heval with ha
      exact ⟨(fun _ h => by cases h), ha.symm⟩
  | some m =>
      dsimp only at heval
      by_cases hlt : idxVal.toNat < m
      · rw [ite_eq_left (decide_eq_true hlt)] at heval
        injection heval with ha
        exact ⟨(fun _ hm => by injection hm with hmEq; subst hmEq; exact hlt), ha.symm⟩
      · have hnd : ¬ decide (idxVal.toNat < m) = true := fun h => hlt (of_decide_eq_true h)
        rw [ite_eq_right hnd] at heval; cases heval

private theorem compilePlaceAddr_local_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {frame : FrameCtx QVal}
    {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
    {mm : MrMem} {km : Mem 64} {id : LocalId} {a : BitVec 64}
    (hframe : FrameRel frame mrEnv)
    (heval : evalPlaceAddr TargetSpec.x64 mrEnv mm (.local id) = some a)
    {k : Arg QVal i64 → Expr QVal Cont rs}
    (hk : ∀ qa, qa.val = a → LeanQbe.T.wp Γ Q X (k qa) km) :
    LeanQbe.T.wp Γ Q X (compilePlaceAddr frame qEnv (.local id) k) km := by
  rw [evalPlaceAddr] at heval
  cases hg : getLocal mrEnv id with
  | none => rw [hg] at heval; cases heval
  | some sl =>
      rw [hg] at heval
      cases sl with
      | inMem addr ty =>
          injection heval with ha; subst ha
          obtain ⟨fp, slots, off, hfr, hlook, haddr⟩ := hframe.1 id addr ty hg
          subst hfr
          dsimp only [compilePlaceAddr]
          rw [hlook]; dsimp only
          by_cases hoff0 : (off == 0) = true
          · rw [ite_eq_left hoff0]
            have h0 : off = 0 := beq_iff_eq.mp hoff0
            subst h0
            exact hk fp (by rw [haddr]; exact (BitVec.add_zero fp.val).symm)
          · rw [ite_eq_right hoff0]
            exact hk (.var (fp.val + BitVec.ofNat 64 off)) haddr.symm
      | _ => cases heval

private theorem evalPlaceAddr_index_inv {mrEnv : MrLocalEnv} {mm : MrMem}
    {base : PlaceExpr} {idxExpr : ValueExpr} {elemTy : MrType} {bound : Option Nat}
    {a : BitVec 64}
    (heval : evalPlaceAddr TargetSpec.x64 mrEnv mm (.index base idxExpr elemTy bound) = some a) :
    ∃ (a0 : BitVec 64) (it : IntType) (idxVal : BitVec it.bits),
      evalPlaceAddr TargetSpec.x64 mrEnv mm base = some a0 ∧
      evalValue TargetSpec.x64 mrEnv mm idxExpr = some (.int it idxVal) ∧
      (∀ m, bound = some m → idxVal.toNat < m) ∧
      a = a0 + BitVec.ofNat 64 (idxVal.toNat * elemTy.elemStride TargetSpec.x64) := by
  rw [evalPlaceAddr] at heval
  cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm base with
  | none => rw [h1] at heval; cases heval
  | some a0 =>
      rw [h1] at heval; dsimp only [Option.bind] at heval
      cases h2 : evalValue TargetSpec.x64 mrEnv mm idxExpr with
      | none => rw [h2] at heval; cases heval
      | some vi =>
          rw [h2] at heval
          cases vi with
          | int it idxVal =>
              obtain ⟨hbd, haEq⟩ := index_eval_inv heval
              exact ⟨a0, it, idxVal, rfl, rfl, hbd, haEq⟩
          | _ => cases heval

private theorem compilePlaceLoad_local_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {frame : FrameCtx QVal}
    {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
    {mm : MrMem} {km : Mem 64} {id : LocalId} {mv : MrVal}
    (hframe : FrameRel frame mrEnv) (henv : EnvRel locals mrEnv qEnv) (hmem : MemRel mm km)
    (heval : evalPlaceLoad TargetSpec.x64 mrEnv mm (.local id) = some mv)
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hk : ∀ s sv, ValRel s mv sv.eval → LeanQbe.T.wp Γ Q X (k ⟨s, sv⟩) km) :
    LeanQbe.T.wp Γ Q X (compilePlaceLoad frame qEnv (.local id) k) km := by
  rw [evalPlaceLoad] at heval
  cases hg : getLocal mrEnv id with
  | none => rw [hg] at heval; cases heval
  | some sl =>
      rw [hg] at heval
      cases sl with
      | val v =>
          injection heval with hmv; subst hmv
          obtain ⟨s, sv, hqget, hrel⟩ := envRel_get? id henv hg
          cases hfr : frame with
          | none =>
              dsimp only [compilePlaceLoad]
              rw [hqget]; exact hk s sv hrel
          | some pair =>
              rcases pair with ⟨fp, slots⟩
              dsimp only [compilePlaceLoad]
              have hnone : lookupStackSlot slots id = none := by
                cases hl : lookupStackSlot slots id with
                | none => rfl
                | some entry =>
                    rcases entry with ⟨off, ty⟩
                    exact absurd hg ((hframe.2 fp slots id off ty hfr hl).2 v)
              rw [hnone]; dsimp only
              rw [hqget]; exact hk s sv hrel
      | inMem addr ty =>
          obtain ⟨fp, slots, off, hfr, hlook, haddr⟩ := hframe.1 id addr ty hg
          subst hfr
          dsimp only [compilePlaceLoad]
          rw [hlook]; dsimp only
          cases hs : STy.ofMrType ty with
          | none => exact False.elim (sty_ofMrType_none_loadMrVal hs heval)
          | some s =>
              dsimp only
              by_cases hoff0 : (off == 0) = true
              · rw [ite_eq_left hoff0]
                have h0 : off = 0 := beq_iff_eq.mp hoff0
                subst h0
                have hfp : fp.val = addr := by rw [haddr]; exact (BitVec.add_zero fp.val).symm
                exact emitLoadScalar_wp hmem hs (hfp.symm ▸ heval) (hk s)
              · rw [ite_eq_right hoff0]
                exact emitLoadScalar_wp (addr := .var (fp.val + BitVec.ofNat 64 off))
                  hmem hs (haddr.symm ▸ heval) (hk s)
      | _ => cases heval

private theorem evalPlaceLoad_deref_inv {mrEnv : MrLocalEnv} {mm : MrMem}
    {ptrExpr : ValueExpr} {ty : MrType} {mv : MrVal}
    (heval : evalPlaceLoad TargetSpec.x64 mrEnv mm (.deref ptrExpr ty) = some mv) :
    ∃ (a : BitVec 64) (s : STy),
      evalValue TargetSpec.x64 mrEnv mm ptrExpr = some (.ptr a) ∧
      STy.ofMrType ty = some s ∧
      loadMrVal TargetSpec.x64 mm ty a = some mv := by
  rw [evalPlaceLoad] at heval
  cases h1 : evalValue TargetSpec.x64 mrEnv mm ptrExpr with
  | none => rw [h1] at heval; cases heval
  | some v =>
      rw [h1] at heval
      cases v with
      | ptr a =>
          cases hs : STy.ofMrType ty with
          | none => exact False.elim (sty_ofMrType_none_loadMrVal hs heval)
          | some s => exact ⟨a, s, rfl, rfl, heval⟩
      | _ => cases heval

private theorem evalPlaceLoad_field_inv {mrEnv : MrLocalEnv} {mm : MrMem}
    {base : PlaceExpr} {idx : Nat} {ty : MrType} {mv : MrVal}
    (heval : evalPlaceLoad TargetSpec.x64 mrEnv mm (.field base idx ty) = some mv) :
    ∃ (a0 : BitVec 64) (s : STy),
      evalPlaceAddr TargetSpec.x64 mrEnv mm base = some a0 ∧
      STy.ofMrType ty = some s ∧
      loadMrVal TargetSpec.x64 mm ty (a0 + BitVec.ofNat 64 idx) = some mv := by
  rw [evalPlaceLoad, evalPlaceAddr] at heval
  cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm base with
  | none => rw [h1] at heval; cases heval
  | some a0 =>
      rw [h1] at heval; dsimp only [Option.bind] at heval
      cases hs : STy.ofMrType ty with
      | none => exact False.elim (sty_ofMrType_none_loadMrVal hs heval)
      | some s => exact ⟨a0, s, rfl, rfl, heval⟩

private theorem evalPlaceLoad_index_inv {mrEnv : MrLocalEnv} {mm : MrMem}
    {base : PlaceExpr} {idxExpr : ValueExpr} {elemTy : MrType} {bound : Option Nat} {mv : MrVal}
    (heval : evalPlaceLoad TargetSpec.x64 mrEnv mm (.index base idxExpr elemTy bound) = some mv) :
    ∃ (ea a0 : BitVec 64) (it : IntType) (idxVal : BitVec it.bits) (s : STy),
      evalPlaceAddr TargetSpec.x64 mrEnv mm base = some a0 ∧
      evalValue TargetSpec.x64 mrEnv mm idxExpr = some (.int it idxVal) ∧
      (∀ m, bound = some m → idxVal.toNat < m) ∧
      ea = a0 + BitVec.ofNat 64 (idxVal.toNat * elemTy.elemStride TargetSpec.x64) ∧
      STy.ofMrType elemTy = some s ∧
      loadMrVal TargetSpec.x64 mm elemTy ea = some mv := by
  rw [evalPlaceLoad] at heval
  cases hpa : evalPlaceAddr TargetSpec.x64 mrEnv mm (.index base idxExpr elemTy bound) with
  | none => rw [hpa] at heval; cases heval
  | some ea =>
      rw [hpa] at heval; dsimp only [Option.bind] at heval
      obtain ⟨a0, it, idxVal, h1, h2, hbd, haEq⟩ := evalPlaceAddr_index_inv hpa
      cases hs : STy.ofMrType elemTy with
      | none => exact False.elim (sty_ofMrType_none_loadMrVal hs heval)
      | some s => exact ⟨ea, a0, it, idxVal, s, h1, h2, hbd, haEq, rfl, heval⟩

private theorem evalPlaceLoad_downcast_inv {mrEnv : MrLocalEnv} {mm : MrMem}
    {base : PlaceExpr} {tagTy : IntType} {variant : Nat} {payloadTy : MrType} {mv : MrVal}
    (heval : evalPlaceLoad TargetSpec.x64 mrEnv mm
      (.downcast base tagTy variant payloadTy) = some mv) :
    ∃ (a0 : BitVec 64) (s : STy),
      evalPlaceAddr TargetSpec.x64 mrEnv mm base = some a0 ∧
      STy.ofMrType payloadTy = some s ∧
      loadMrVal TargetSpec.x64 mm payloadTy
        (a0 + BitVec.ofNat 64 (enumPayloadOffset TargetSpec.x64 tagTy payloadTy)) = some mv := by
  rw [evalPlaceLoad, evalPlaceAddr] at heval
  cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm base with
  | none => rw [h1] at heval; cases heval
  | some a0 =>
      rw [h1] at heval; dsimp only [Option.map, Option.bind] at heval
      cases hs : STy.ofMrType payloadTy with
      | none => exact False.elim (sty_ofMrType_none_loadMrVal hs heval)
      | some s => exact ⟨a0, s, rfl, rfl, heval⟩

private theorem evalValue_unOp_inv {mrEnv : MrLocalEnv} {mm : MrMem}
    {op : UnOp} {e1 : ValueExpr} {mv : MrVal}
    (heval : evalValue TargetSpec.x64 mrEnv mm (.unOp op e1) = some mv) :
    ∃ v1, evalValue TargetSpec.x64 mrEnv mm e1 = some v1 ∧
      (∀ xs, v1 ≠ .tuple xs) ∧ evalUnOp op v1 = some mv := by
  rw [evalValue] at heval
  cases h1 : evalValue TargetSpec.x64 mrEnv mm e1 with
  | none => rw [h1] at heval; cases heval
  | some v1 =>
      rw [h1] at heval; dsimp only [Option.bind] at heval
      exact ⟨v1, rfl, (fun xs heq => by subst heq; cases op <;> cases heval), heval⟩

private theorem evalValue_binOp_inv {mrEnv : MrLocalEnv} {mm : MrMem}
    {op : BinOp} {e1 e2 : ValueExpr} {mv : MrVal}
    (heval : evalValue TargetSpec.x64 mrEnv mm (.binOp op e1 e2) = some mv) :
    ∃ v1 v2, evalValue TargetSpec.x64 mrEnv mm e1 = some v1 ∧
      evalValue TargetSpec.x64 mrEnv mm e2 = some v2 ∧
      (∀ xs, v1 ≠ .tuple xs) ∧ (∀ xs, v2 ≠ .tuple xs) ∧ evalBinOp op v1 v2 = some mv := by
  rw [evalValue] at heval
  cases h1 : evalValue TargetSpec.x64 mrEnv mm e1 with
  | none => rw [h1] at heval; cases heval
  | some v1 =>
      rw [h1] at heval; dsimp only [Option.bind] at heval
      cases h2 : evalValue TargetSpec.x64 mrEnv mm e2 with
      | none => rw [h2] at heval; cases heval
      | some v2 =>
          rw [h2] at heval; dsimp only [Option.bind] at heval
          refine ⟨v1, v2, rfl, rfl, (fun xs heq => by subst heq; cases op <;> cases heval),
            (fun xs heq => by
              subst heq
              rw [evalBinOp_rhs_nonInt_none _ _ _ (fun _ _ h => by cases h)] at heval
              cases heval), heval⟩

private theorem evalValue_cast_inv {mrEnv : MrLocalEnv} {mm : MrMem}
    {op : CastOp} {e1 : ValueExpr} {mv : MrVal}
    (heval : evalValue TargetSpec.x64 mrEnv mm (.cast op e1) = some mv) :
    ∃ v1, evalValue TargetSpec.x64 mrEnv mm e1 = some v1 ∧
      (∀ xs, v1 ≠ .tuple xs) ∧ evalCast op v1 = some mv := by
  rw [evalValue] at heval
  cases h1 : evalValue TargetSpec.x64 mrEnv mm e1 with
  | none => rw [h1] at heval; cases heval
  | some v1 =>
      rw [h1] at heval; dsimp only [Option.bind] at heval
      exact ⟨v1, rfl, (fun xs heq => by subst heq; cases op <;> cases heval), heval⟩

private theorem evalPlaceAddr_deref_inv {mrEnv : MrLocalEnv} {mm : MrMem}
    {ptrExpr : ValueExpr} {ty : MrType} {a : BitVec 64}
    (heval : evalPlaceAddr TargetSpec.x64 mrEnv mm (.deref ptrExpr ty) = some a) :
    evalValue TargetSpec.x64 mrEnv mm ptrExpr = some (.ptr a) := by
  rw [evalPlaceAddr] at heval
  cases h1 : evalValue TargetSpec.x64 mrEnv mm ptrExpr with
  | none => rw [h1] at heval; cases heval
  | some v =>
      rw [h1] at heval
      cases v with
      | ptr a0 => injection heval with ha; subst ha; rfl
      | _ => cases heval

mutual
  private theorem compileValue_wp_go {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      {locals : List STy} {frame : FrameCtx QVal}
      {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      {mm : MrMem} {km : Mem 64}
      (hframe : FrameRel frame mrEnv) (henv : EnvRel locals mrEnv qEnv) (hmem : MemRel mm km)
      (e : ValueExpr) {mv : MrVal}
      (heval : evalValue TargetSpec.x64 mrEnv mm e = some mv)
      (hnonTup : ∀ xs, mv ≠ .tuple xs)
      {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
      (hk : ∀ s sv, ValRel s mv sv.eval → LeanQbe.T.wp Γ Q X (k ⟨s, sv⟩) km) :
      LeanQbe.T.wp Γ Q X (compileValue frame qEnv e k) km := by
    cases e with
    | constInt it v =>
        rw [evalValue] at heval; injection heval with hmv; subst hmv
        exact hk _ (.int (.imm v)) ⟨rfl, rfl⟩
    | constBool b =>
        rw [evalValue] at heval; injection heval with hmv; subst hmv
        exact hk _ (.bool (.imm b)) rfl
    | load p =>
        rw [evalValue] at heval
        exact compilePlaceLoad_wp_go hframe henv hmem p heval hk
    | addrOf p =>
        rw [evalValue] at heval
        simp only [Option.map_eq_some_iff] at heval
        obtain ⟨a, ha, rfl⟩ := heval
        exact compilePlaceAddr_wp_go hframe henv hmem p ha fun qa hqa => hk .ptr (.ptr qa) hqa
    | readDiscriminant p tagTy =>
        rw [evalValue] at heval
        cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm p with
        | none => rw [h1] at heval; cases heval
        | some a =>
            rw [h1] at heval; dsimp only [Option.bind] at heval
            exact compilePlaceAddr_wp_go hframe henv hmem p h1 fun qa hqa =>
              emitLoadScalar_wp hmem rfl (hqa.symm ▸ heval) (hk (.int tagTy))
    | unOp op e1 =>
        obtain ⟨_, h1, hnt1, hop⟩ := evalValue_unOp_inv heval
        exact compileValue_wp_go hframe henv hmem e1 h1 hnt1 fun _ _ hv1 =>
          emitUnOp_wp hv1 hop hk
    | binOp op e1 e2 =>
        obtain ⟨_, _, h1, h2, hnt1, hnt2, hop⟩ := evalValue_binOp_inv heval
        exact compileValue_wp_go hframe henv hmem e1 h1 hnt1 fun _ _ hv1 =>
          compileValue_wp_go hframe henv hmem e2 h2 hnt2 fun _ _ hv2 =>
            emitBinOp_wp hv1 hv2 hop hk
    | cast op e1 =>
        obtain ⟨_, h1, hnt1, hop⟩ := evalValue_cast_inv heval
        exact compileValue_wp_go hframe henv hmem e1 h1 hnt1 fun _ _ hv1 =>
          emitCast_wp hv1 hop hk
    | tuple es =>
        cases es with
        | nil =>
            rw [evalValue] at heval; injection heval with hmv; subst hmv
            exact hk .unit .unit trivial
        | cons _ _ =>
            rw [evalValue] at heval
            simp only [Option.map_eq_some_iff] at heval
            obtain ⟨xs, _, rfl⟩ := heval
            exact False.elim (hnonTup xs rfl)
  termination_by structural e

  private theorem compilePlaceAddr_wp_go {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      {locals : List STy} {frame : FrameCtx QVal}
      {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      {mm : MrMem} {km : Mem 64}
      (hframe : FrameRel frame mrEnv) (henv : EnvRel locals mrEnv qEnv) (hmem : MemRel mm km)
      (p : PlaceExpr) {a : BitVec 64}
      (heval : evalPlaceAddr TargetSpec.x64 mrEnv mm p = some a)
      {k : Arg QVal i64 → Expr QVal Cont rs}
      (hk : ∀ qa, qa.val = a → LeanQbe.T.wp Γ Q X (k qa) km) :
      LeanQbe.T.wp Γ Q X (compilePlaceAddr frame qEnv p k) km := by
    cases p with
    | «local» id =>
        exact compilePlaceAddr_local_wp hframe heval hk
    | deref ptrExpr _ =>
        dsimp only [compilePlaceAddr]
        exact compileValue_wp_go hframe henv hmem ptrExpr (evalPlaceAddr_deref_inv heval)
          (fun _ h => by cases h)
          fun _ sv hv => by cases sv <;> first | exact hk _ hv | exact hv.elim
    | field base idx _ =>
        dsimp only [compilePlaceAddr]
        rw [evalPlaceAddr] at heval
        cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm base with
        | none => rw [h1] at heval; cases heval
        | some a0 =>
            rw [h1] at heval; injection heval with ha; subst ha
            exact compilePlaceAddr_wp_go hframe henv hmem base h1 fun qa hqa =>
              hk (.var (qa.val + BitVec.ofNat 64 idx)) (congrArg (· + _) hqa)
    | index base idxExpr elemTy bound =>
        dsimp only [compilePlaceAddr]
        obtain ⟨a0, it, idxVal, h1, h2, hbd, haEq⟩ := evalPlaceAddr_index_inv heval
        subst haEq
        exact compilePlaceAddr_wp_go hframe henv hmem base h1 fun qa hqa =>
          compileValue_wp_go hframe henv hmem idxExpr h2 (fun _ h => by cases h)
            fun _ sv hv => by
              cases sv with
              | int idxArg =>
                  obtain ⟨rfl, hidx⟩ := hv
                  dsimp only [SVal.eval, SVal.toTup, vals] at hidx
                  exact emitIndexTail_wp hqa hidx
                    (elemTy.elemStride TargetSpec.x64) bound hbd hk
              | _ => exact hv.elim
    | downcast base tagTy _ payloadTy =>
        dsimp only [compilePlaceAddr]
        rw [evalPlaceAddr] at heval
        simp only [Option.map_eq_some_iff] at heval
        obtain ⟨a0, h1, rfl⟩ := heval
        exact compilePlaceAddr_wp_go hframe henv hmem base h1 fun qa hqa =>
          hk (.var (qa.val + BitVec.ofNat 64 (enumPayloadOffset TargetSpec.x64 tagTy payloadTy)))
            (congrArg (· + _) hqa)
  termination_by structural p

  private theorem compilePlaceLoad_wp_go {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      {locals : List STy} {frame : FrameCtx QVal}
      {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      {mm : MrMem} {km : Mem 64}
      (hframe : FrameRel frame mrEnv) (henv : EnvRel locals mrEnv qEnv) (hmem : MemRel mm km)
      (p : PlaceExpr) {mv : MrVal}
      (heval : evalPlaceLoad TargetSpec.x64 mrEnv mm p = some mv)
      {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
      (hk : ∀ s sv, ValRel s mv sv.eval → LeanQbe.T.wp Γ Q X (k ⟨s, sv⟩) km) :
      LeanQbe.T.wp Γ Q X (compilePlaceLoad frame qEnv p k) km := by
    cases p with
    | «local» id =>
        exact compilePlaceLoad_local_wp hframe henv hmem heval hk
    | deref ptrExpr ty =>
        obtain ⟨a, s, h1, hs, hld⟩ := evalPlaceLoad_deref_inv heval
        dsimp only [compilePlaceLoad]; rw [hs]
        exact compileValue_wp_go hframe henv hmem ptrExpr h1 (fun _ h => by cases h)
          fun _ sv hv => by
            cases sv <;> try exact hv.elim
            rename_i qa
            have hqa : qa.val = a := hv
            exact emitLoadScalar_wp hmem hs (hqa.symm ▸ hld) (hk s)
    | field base idx ty =>
        obtain ⟨a0, s, h1, hs, hld⟩ := evalPlaceLoad_field_inv heval
        dsimp only [compilePlaceLoad]; rw [hs]
        exact compilePlaceAddr_wp_go hframe henv hmem base h1 fun qa hqa =>
          emitLoadScalar_wp (addr := .var (qa.val + BitVec.ofNat 64 idx))
            hmem hs ((congrArg (· + BitVec.ofNat 64 idx) hqa).symm ▸ hld) (hk s)
    | index base idxExpr elemTy bound =>
        obtain ⟨ea, a0, it, idxVal, s, h1, h2, hbd, haEq, hs, hld⟩ :=
          evalPlaceLoad_index_inv heval
        dsimp only [compilePlaceLoad]; rw [hs]
        exact compilePlaceAddr_wp_go hframe henv hmem base h1 fun qa hqa =>
          compileValue_wp_go hframe henv hmem idxExpr h2 (fun _ h => by cases h)
            fun _ sv hv => by
              cases sv with
              | int idxArg =>
                  obtain ⟨rfl, hidx⟩ := hv
                  dsimp only [SVal.eval, SVal.toTup, vals] at hidx
                  exact emitIndexTail_wp hqa hidx
                    (elemTy.elemStride TargetSpec.x64) bound hbd fun qea hqea =>
                      emitLoadScalar_wp hmem hs
                        ((hqea.trans haEq.symm).symm ▸ hld) (hk s)
              | _ => exact hv.elim
    | downcast base tagTy _ payloadTy =>
        obtain ⟨a0, s, h1, hs, hld⟩ := evalPlaceLoad_downcast_inv heval
        dsimp only [compilePlaceLoad]; rw [hs]
        let off := enumPayloadOffset TargetSpec.x64 tagTy payloadTy
        exact compilePlaceAddr_wp_go hframe henv hmem base h1 fun qa hqa =>
          emitLoadScalar_wp (addr := .var (qa.val + BitVec.ofNat 64 off))
            hmem hs ((congrArg (· + BitVec.ofNat 64 off) hqa).symm ▸ hld) (hk s)
  termination_by structural p
end

theorem compileValue_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {frame : FrameCtx QVal}
    {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
    {mm : MrMem} {km : Mem 64}
    (hframe : FrameRel frame mrEnv)
    (henv : EnvRel locals mrEnv qEnv) (hmem : MemRel mm km)
    (e : ValueExpr) {mv : MrVal}
    (heval : evalValue TargetSpec.x64 mrEnv mm e = some mv)
    (hnonTup : ∀ xs, mv ≠ .tuple xs)
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hk : ∀ s sv, ValRel s mv sv.eval → LeanQbe.T.wp Γ Q X (k ⟨s, sv⟩) km) :
    LeanQbe.T.wp Γ Q X (compileValue frame qEnv e k) km :=
  compileValue_wp_go hframe henv hmem e heval hnonTup hk

theorem compilePlaceAddr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {frame : FrameCtx QVal}
    {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
    {mm : MrMem} {km : Mem 64}
    (hframe : FrameRel frame mrEnv)
    (henv : EnvRel locals mrEnv qEnv) (hmem : MemRel mm km)
    (p : PlaceExpr) {a : BitVec 64}
    (heval : evalPlaceAddr TargetSpec.x64 mrEnv mm p = some a)
    {k : Arg QVal i64 → Expr QVal Cont rs}
    (hk : ∀ qa, qa.val = a → LeanQbe.T.wp Γ Q X (k qa) km) :
    LeanQbe.T.wp Γ Q X (compilePlaceAddr frame qEnv p k) km :=
  compilePlaceAddr_wp_go hframe henv hmem p heval hk

theorem valRel_of_evalValue_scalar {s : STy} {mv : MrVal} {sv : SVal QVal s}
    (hv : ValRel s mv sv.eval) {ty : MrType} {expected : STy}
    (hs : STy.ofMrType ty = some expected) {mm mm' : MrMem} {a : BitVec 64}
    (hstore : storeMrVal TargetSpec.x64 mm ty a mv = some mm') : s = expected := by
  cases ty with
  | int it =>
      cases hs
      cases mv with
      | int it' _ =>
          dsimp only [storeMrVal] at hstore
          by_cases h : it' = it
          · subst h
            cases sv <;> try exact hv.elim
            obtain ⟨rfl, _⟩ := hv; rfl
          · rw [dite_eq_right h] at hstore; cases hstore
      | _ => cases hstore
  | bool =>
      cases hs
      cases mv <;> try cases hstore
      cases sv <;> first | rfl | exact hv.elim
  | ptr =>
      cases hs
      cases mv <;> try cases hstore
      cases sv <;> first | rfl | exact hv.elim
  | tuple fs =>
      cases fs with
      | nil =>
          cases hs
          cases mv <;> try cases hstore
          cases sv <;> first | rfl | exact hv.elim
      | cons _ _ => cases hs
  | array _ _ => cases hs
  | enum _ _ => cases hs

end

end LeanQbe.T.Frontend.MiniRust
