/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRust.CompileWf
public import LeanQbe.T.WPLemmas

/-!
# Memory, Operator & Expression Refinement (`MiniRust.CompileSoundOps`)

Proves end-to-end demonic refinement from AeneasBelt-compatible MiniRust (`MrWp`) to
`LeanQbe.T.WP` and `LeanQbe.T.ModuleOk` (`<= std3`, `0` sorry, `0` warnings):

- **Byte-Level Memory Refinement (`MemRel`)**: connects `MrMem` live allocations (without
  Stacked/Tree Borrows aliasing UB) to `Kraken.Mem 64`, proving `loadBytes`/`storeBytes`
  and `loadVal`/`storeOk`/`storeMem` preservation.
- **Expression, Statement & Terminator Refinement**: proves `compileValue`, `compileStmt`,
  and `compileTerm` preserve `evalValue`, `stepStmt`, and `stepTerm` under `LeanQbe.T.wp`.
- **`compileFunc_sound` & `compileProgram_sound`**: if a MiniRust function (or acyclic
  callees-first program) is UB-free under `MrWp` with postcondition `Q` and abort
  postcondition `A`, then the compiled `LeanQbe.T.Fn` / `LeanQbe.T.Module` satisfies
  `LeanQbe.T.Func.wp` / `LeanQbe.T.ModuleOk` with `Q` and `X` at `"mr_abort"`.
- **Verified End-to-End Examples**: `mrCheckedAdd` (checked `u64` addition with `abort` on
  overflow) and `mrSumArray` (basic-block loop summing `n` `u64` words via pointer `deref`
  loads and `ptrAdd`), with `#guard_msgs in #print axioms` strictly `<= std3`.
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

private theorem readInitBytes_length :
    ∀ {xs : List MrByte} {bs : List UInt8},
      readInitBytes xs = some bs → bs.length = xs.length
  | [], _, h => by cases h; rfl
  | .uninit :: _, _, h => by cases h
  | .init b :: rest, bs, h => by
      dsimp only [readInitBytes] at h
      cases hr : readInitBytes rest with
      | none => rw [hr] at h; cases h
      | some tl =>
          rw [hr] at h; cases h
          exact congrArg Nat.succ (readInitBytes_length hr)

private theorem readInitBytes_getElem :
    ∀ {xs : List MrByte} {bs : List UInt8},
      readInitBytes xs = some bs →
      ∀ i (hi : i < bs.length) (hxi : i < xs.length), xs[i] = .init bs[i]
  | [], _, h, i, hi, _ => by cases h; simp at hi
  | .uninit :: _, _, h, _, _, _ => by cases h
  | .init b :: rest, bs, h, i, hi, hxi => by
      dsimp only [readInitBytes] at h
      cases hr : readInitBytes rest with
      | none => rw [hr] at h; cases h
      | some tl =>
          rw [hr] at h; cases h
          cases i with
          | zero => rfl
          | succ k => exact readInitBytes_getElem hr k (by simpa using hi) (by simpa using hxi)

private theorem mapM_id_eq_some_of_forall {α : Type} :
    ∀ (xs : List (Option α)) (ys : List α),
      xs.length = ys.length →
      (∀ i (h1 : i < xs.length) (h2 : i < ys.length), xs[i] = some ys[i]) →
      xs.mapM id = some ys
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hall => by
      have h0 : x = some y := hall 0 (by simp) (by simp)
      subst h0
      have htl : xs.mapM id = some ys :=
        mapM_id_eq_some_of_forall xs ys (by simpa using hlen)
          (fun i h1 h2 => hall (i + 1) (by simpa using h1) (by simpa using h2))
      rw [List.mapM_cons]
      simp only [id_eq, htl]
      rfl

private theorem bv64_add_ofNat_eq {base addr : BitVec 64} {i : Nat}
    (hle : base.toNat ≤ addr.toNat) (hlt : addr.toNat + i < 2 ^ 64) :
    addr + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (addr.toNat - base.toNat + i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have h2 : (addr.toNat - base.toNat + i) % 2 ^ 64 = addr.toNat - base.toNat + i :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  congr 1
  omega

/-- Byte-level load preservation: any valid `MrMem.loadBytes` reads identical bytes from `km`. -/
theorem memRel_loadBytes {mm : MrMem} {km : Mem 64} {addr : BitVec 64} {n : Nat} {bs : List UInt8}
    (hmem : MemRel mm km) (hload : mm.loadBytes addr n = some bs) :
    km.loadBytes addr n = some bs := by
  unfold MrMem.loadBytes at hload
  cases hf : mm.allocs.find? (fun a => MrMem.inAlloc a addr n) with
  | none => rw [hf] at hload; cases hload
  | some a =>
      rw [hf] at hload
      dsimp only at hload
      have hamem : a ∈ mm.allocs := List.mem_of_find?_eq_some hf
      have hin : MrMem.inAlloc a addr n = true := by simpa using List.find?_some hf
      simp only [MrMem.inAlloc, Bool.and_eq_true, decide_eq_true_eq] at hin
      rcases hin with ⟨⟨⟨hlive, hle⟩, hbound⟩, hnowrap⟩
      cases hrs : MrMem.readSlice a.bytes (addr.toNat - a.base.toNat) n with
      | none => rw [hrs] at hload; cases hload
      | some bs' =>
          rw [hrs] at hload
          dsimp only at hload
          split at hload
          · next hlen =>
              cases hload
              have hlenEq : bs.length = n := beq_iff_eq.mp hlen
              have href := hmem.2.1 a hamem hlive
              rw [LeanQbe.T.mem_loadBytes_def]
              apply mapM_id_eq_some_of_forall
              · simp [hlenEq]
              · intro i h1 h2
                simp only [List.length_map, List.length_range] at h1
                simp only [List.getElem_map, List.getElem_range]
                have hidx : addr.toNat - a.base.toNat + i < a.bytes.length := by omega
                have htakeLen : ((a.bytes.drop (addr.toNat - a.base.toNat)).take n).length = n := by
                  simp [List.length_take, List.length_drop]; omega
                have hbi := readInitBytes_getElem hrs i h2 (by rw [htakeLen]; exact h1)
                simp only [List.getElem_take, List.getElem_drop] at hbi
                have haddr := bv64_add_ofNat_eq (base := a.base) (addr := addr) (i := i)
                  hle (by omega)
                rw [haddr]
                exact (href.2 (addr.toNat - a.base.toNat + i) hidx).2 bs[i] hbi
          · cases hload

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
        exact ⟨b :: ys, by
          rw [List.mapM_cons]
          simp only [id_eq, hys]
          rfl⟩
  apply go
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact hmapped i hi

private theorem writeSlice_length (xs : List MrByte) (off : Nat) (bs : List UInt8)
    (h : off + bs.length ≤ xs.length) :
    (MrMem.writeSlice xs off bs).length = xs.length := by
  unfold MrMem.writeSlice initBytes
  simp [List.length_append, List.length_take, List.length_drop]
  omega

private theorem writeSlice_getElem_lt {xs : List MrByte} {off i : Nat} {bs : List UInt8}
    (h1 : i < off) (h2 : i < (MrMem.writeSlice xs off bs).length) (h3 : i < xs.length) :
    (MrMem.writeSlice xs off bs)[i] = xs[i] := by
  unfold MrMem.writeSlice initBytes at h2 ⊢
  rw [List.getElem_append_left (by simp [List.length_take]; omega)]
  rw [List.getElem_append_left (by simp [List.length_take]; omega)]
  simp [List.getElem_take]

private theorem writeSlice_getElem_mid {xs : List MrByte} {off i : Nat} {bs : List UInt8}
    (hlo : off ≤ i) (hhi : i < off + bs.length) (hbound : off + bs.length ≤ xs.length)
    (h2 : i < (MrMem.writeSlice xs off bs).length) :
    (MrMem.writeSlice xs off bs)[i] = .init bs[i - off] := by
  unfold MrMem.writeSlice initBytes at h2 ⊢
  have htake : (xs.take off).length = off := by simp [List.length_take]; omega
  rw [List.getElem_append_left (by simp [List.length_append, htake]; omega)]
  rw [List.getElem_append_right (by omega)]
  simp [htake]

private theorem writeSlice_getElem_ge {xs : List MrByte} {off i : Nat} {bs : List UInt8}
    (hge : off + bs.length ≤ i) (_hbound : off + bs.length ≤ xs.length)
    (h2 : i < (MrMem.writeSlice xs off bs).length) (h3 : i < xs.length) :
    (MrMem.writeSlice xs off bs)[i] = xs[i] := by
  unfold MrMem.writeSlice initBytes at h2 ⊢
  have htake : (xs.take off).length = off := by simp [List.length_take]; omega
  have hpref : (xs.take off ++ bs.map MrByte.init).length = off + bs.length := by
    simp [List.length_append, htake]
  rw [List.getElem_append_right (by omega)]
  simp [hpref, List.getElem_drop, Nat.add_sub_cancel' hge]

private theorem alloc_unique_of_nodup :
    ∀ {allocs : List MrAlloc}, (allocs.map MrAlloc.allocId).Nodup →
      ∀ {a b : MrAlloc}, a ∈ allocs → b ∈ allocs → a.allocId = b.allocId → a = b
  | [], _, _, _, hm, _, _ => nomatch hm
  | _ :: rest, hnd, a, b, h1, h2, heq => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h1 with rfl | hm1 <;> rcases List.mem_cons.mp h2 with rfl | hm2
      · rfl
      · exact absurd (heq ▸ List.mem_map.mpr ⟨b, hm2, rfl⟩) hnd.1
      · exact absurd (heq.symm ▸ List.mem_map.mpr ⟨a, hm1, rfl⟩) hnd.1
      · exact alloc_unique_of_nodup hnd.2 hm1 hm2 heq

/-- Byte-level store preservation: any valid `MrMem.storeBytes` ensures `km` is mapped on the
range and preserves `MemRel` after `km.storeBytes addr bs`. -/
theorem memRel_storeBytes {mm mm' : MrMem} {km : Mem 64} {addr : BitVec 64} {bs : List UInt8}
    (hmem : MemRel mm km) (hstore : mm.storeBytes addr bs = some mm') :
    (∃ i, km.loadInt addr bs.length = some i) ∧ MemRel mm' (km.storeBytes addr bs) := by
  unfold MrMem.storeBytes at hstore
  cases hf : mm.allocs.find? (fun a => MrMem.inAlloc a addr bs.length) with
  | none => rw [hf] at hstore; cases hstore
  | some target =>
      rw [hf] at hstore; dsimp only at hstore; cases hstore
      have htmem : target ∈ mm.allocs := List.mem_of_find?_eq_some hf
      have hin : MrMem.inAlloc target addr bs.length = true := by simpa using List.find?_some hf
      simp only [MrMem.inAlloc, Bool.and_eq_true, decide_eq_true_eq] at hin
      rcases hin with ⟨⟨⟨htlive, htle⟩, htbound⟩, htnowrap⟩
      have htref := hmem.2.1 target htmem htlive
      have hbsLenLt : bs.length ≤ 2 ^ 64 := by omega
      constructor
      · obtain ⟨bs0, hbs0⟩ := mem_loadBytes_of_mapped (km := km) (addr := addr) (n := bs.length)
          (fun i hi => by
            rw [bv64_add_ofNat_eq htle (by omega)]
            exact (htref.2 (addr.toNat - target.base.toNat + i) (by omega)).1)
        exact ⟨decodeNat bs0, mem_loadInt_of_loadBytes hbs0⟩
      · refine ⟨?_, ?_, ?_⟩
        · have hmapIds : (mm.allocs.map fun a =>
              if a.allocId == target.allocId then
                { a with bytes := MrMem.writeSlice a.bytes (addr.toNat - target.base.toNat) bs }
              else a).map MrAlloc.allocId = mm.allocs.map MrAlloc.allocId := by
            rw [List.map_map]
            apply List.map_congr_left
            intro a _
            dsimp only [Function.comp_def]
            split <;> rfl
          rw [hmapIds]
          exact hmem.1
        · intro a' ha' hlive'
          simp only [List.mem_map] at ha'
          obtain ⟨a, hamem, rfl⟩ := ha'
          by_cases heq : a.allocId = target.allocId
          · have hbeq : (a.allocId == target.allocId) = true := beq_iff_eq.mpr heq
            simp only [hbeq, ↓reduceIte] at hlive' ⊢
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
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hlive' ⊢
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
          have hlen1 : (if a1.allocId == target.allocId then
              { a1 with bytes := MrMem.writeSlice a1.bytes (addr.toNat - target.base.toNat) bs }
            else a1).bytes.length = a1.bytes.length := by
            split
            · next heq =>
                have hsame : a1 = target :=
                  alloc_unique_of_nodup hmem.1 hm1 htmem (beq_iff_eq.mp heq)
                subst hsame
                exact writeSlice_length a1.bytes _ bs (by omega)
            · rfl
          have hlen2 : (if a2.allocId == target.allocId then
              { a2 with bytes := MrMem.writeSlice a2.bytes (addr.toNat - target.base.toNat) bs }
            else a2).bytes.length = a2.bytes.length := by
            split
            · next heq =>
                have hsame : a2 = target :=
                  alloc_unique_of_nodup hmem.1 hm2 htmem (beq_iff_eq.mp heq)
                subst hsame
                exact writeSlice_length a2.bytes _ bs (by omega)
            · rfl
          have hb1 : (if a1.allocId == target.allocId then
              { a1 with bytes := MrMem.writeSlice a1.bytes (addr.toNat - target.base.toNat) bs }
            else a1).base = a1.base := by split <;> rfl
          have hb2 : (if a2.allocId == target.allocId then
              { a2 with bytes := MrMem.writeSlice a2.bytes (addr.toNat - target.base.toNat) bs }
            else a2).base = a2.base := by split <;> rfl
          have hl1' : a1.live = true := by split at hl1 <;> exact hl1
          have hl2' : a2.live = true := by split at hl2 <;> exact hl2
          have hne' : a1.allocId ≠ a2.allocId := by
            have hid1 : (if a1.allocId == target.allocId then
                { a1 with bytes := MrMem.writeSlice a1.bytes (addr.toNat - target.base.toNat) bs }
              else a1).allocId = a1.allocId := by split <;> rfl
            have hid2 : (if a2.allocId == target.allocId then
                { a2 with bytes := MrMem.writeSlice a2.bytes (addr.toNat - target.base.toNat) bs }
              else a2).allocId = a2.allocId := by split <;> rfl
            rwa [hid1, hid2] at hne
          rw [hb1, hb2, hlen1, hlen2]
          exact hmem.2.2 a1 a2 hm1 hm2 hl1' hl2' hne'

/-! ## 4. Scalar Load/Store, Environment & Operator Soundness -/

private theorem intType_toQbeTy_bytes (it : IntType) : it.toQbeTy.bytes = it.bytes := by
  rcases it with ⟨_, sz⟩
  cases sz <;> simp [IntType.bytes, IntSize.bits, IntSize.bytes, Ty.bytes, Ty.size]

theorem emitLoadScalar_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mm : MrMem} {km : Mem 64} {ty : MrType} {s : STy} {addr : Arg QVal i64} {mv : MrVal}
    {k : SVal QVal s → Expr QVal Cont rs}
    (hmem : MemRel mm km) (hs : STy.ofMrType ty = some s)
    (hload : loadMrVal TargetSpec.x64 mm ty addr.val = some mv)
    (hk : ∀ sv, ValRel s mv sv.eval → LeanQbe.T.wp Γ Q X (k sv) km) :
    LeanQbe.T.wp Γ Q X (emitLoadScalar s addr k) km := by
  cases ty with
  | int it =>
      simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
      dsimp only [loadMrVal] at hload
      cases hlb : mm.loadBytes addr.val it.bytes with
      | none => rw [hlb] at hload; cases hload
      | some bs =>
          rw [hlb] at hload
          dsimp only [Option.bind] at hload
          unfold decodeInt at hload
          split at hload
          · next hlen =>
              simp only [Option.map_some, Option.some.injEq] at hload; subst hload
              have hkm := memRel_loadBytes hmem hlb
              have hli := mem_loadInt_of_loadBytes hkm
              have hbytes : it.toQbeTy.bytes = it.bytes := intType_toQbeTy_bytes it
              refine ⟨BitVec.ofNat it.bits (decodeNat bs), ?_, hk (.int (.var _)) ⟨rfl, rfl⟩⟩
              unfold loadVal
              rw [hbytes, hli]
              rfl
          · cases hload
  | bool =>
      simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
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
                  have hkm := memRel_loadBytes hmem hlb
                  have hli := mem_loadInt_of_loadBytes hkm
                  by_cases hb0 : (b == 0) = true
                  · simp only [hb0, ↓reduceIte, Option.some.injEq] at hload; subst hload
                    have hbEq : b = 0 := beq_iff_eq.mp hb0
                    subst hbEq
                    refine ⟨false, ?_, hk (.bool (.var false)) rfl⟩
                    unfold loadVal; rw [show Ty.bool.bytes = 1 from rfl, hli]; rfl
                  · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hload
                    by_cases hb1 : (b == 1) = true
                    · simp only [hb1, ↓reduceIte, Option.some.injEq] at hload; subst hload
                      have hbEq : b = 1 := beq_iff_eq.mp hb1
                      subst hbEq
                      refine ⟨true, ?_, hk (.bool (.var true)) rfl⟩
                      unfold loadVal; rw [show Ty.bool.bytes = 1 from rfl, hli]; rfl
                    · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hload; cases hload
  | ptr =>
      simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
      dsimp only [loadMrVal, TargetSpec.x64] at hload
      cases hlb : mm.loadBytes addr.val 8 with
      | none => rw [hlb] at hload; cases hload
      | some bs =>
          rw [hlb] at hload
          dsimp only [Option.bind] at hload
          unfold decodeInt at hload
          split at hload
          · simp only [Option.map_some, Option.some.injEq] at hload; subst hload
            have hkm := memRel_loadBytes hmem hlb
            have hli := mem_loadInt_of_loadBytes hkm
            refine ⟨BitVec.ofNat 64 (decodeNat bs), ?_, hk (.ptr (.var _)) rfl⟩
            unfold loadVal
            rw [show i64.bytes = 8 from rfl, hli]
            rfl
          · cases hload
  | tuple fs =>
      cases fs with
      | nil =>
          simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
          simp only [loadMrVal, Option.some.injEq] at hload; subst hload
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
      simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
      cases sv with
      | int qv =>
          cases mv <;> try exact hv.elim
          rename_i it' bv
          obtain ⟨rfl, hqv⟩ := hv
          dsimp only [SVal.eval, SVal.toTup, vals] at hqv
          simp only [storeMrVal, ↓reduceDIte] at hstore
          obtain ⟨hok, hmem'⟩ := memRel_storeBytes hmem hstore
          have hbytes : it'.toQbeTy.bytes = it'.bytes := intType_toQbeTy_bytes it'
          have hlen : (encodeInt it'.size bv).length = it'.bytes := encodeInt_length it'.size bv
          refine ⟨?_, ?_⟩
          · unfold storeOk; rwa [hbytes, ← hlen]
          · apply hk
            unfold storeMem; rw [LeanQbe.T.mem_storeInt_def]
            have htb : Int.toBytes it'.toQbeTy.bytes
                ((toBits it'.toQbeTy qv.val).setWidth (8 * it'.toQbeTy.bytes)).toInt =
                encodeInt it'.size bv := by
              rw [hqv]
              rcases it' with ⟨_, sz⟩
              cases sz <;>
                simpa [IntType.toQbeTy, IntType.bits, IntType.bytes, IntSize.toQbeTy,
                  IntSize.bits, IntSize.bytes, Ty.bytes, Ty.size, toBits] using
                  intToBytes_bv_eq_encodeInt _ bv
            rw [htb]
            exact hmem'
  | bool =>
      simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
      cases sv with
      | bool qb =>
          cases mv <;> try exact hv.elim
          rename_i b
          dsimp only [SVal.eval, SVal.toTup, vals] at hv
          simp only [storeMrVal] at hstore
          obtain ⟨hok, hmem'⟩ := memRel_storeBytes hmem hstore
          refine ⟨hok, ?_⟩
          apply hk
          unfold storeMem; rw [LeanQbe.T.mem_storeInt_def]
          rw [hv]
          cases b <;> exact hmem'
  | ptr =>
      simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
      cases sv with
      | ptr qp =>
          cases mv <;> try exact hv.elim
          rename_i p
          dsimp only [SVal.eval, SVal.toTup, vals] at hv
          simp only [storeMrVal, TargetSpec.x64] at hstore
          obtain ⟨hok, hmem'⟩ := memRel_storeBytes hmem hstore
          refine ⟨by unfold storeOk; rwa [show i64.bytes = (encodeInt .b64 p).length from
            (encodeInt_length .b64 p).symm], ?_⟩
          apply hk
          unfold storeMem; rw [LeanQbe.T.mem_storeInt_def]
          have htb : Int.toBytes i64.bytes
              ((toBits i64 qp.val).setWidth (8 * i64.bytes)).toInt =
              encodeInt .b64 p := by
            rw [hv]
            simpa [i64, Ty.bytes, Ty.size, toBits] using intToBytes_bv_eq_encodeInt .b64 p
          rw [htb]
          exact hmem'
  | tuple fs =>
      cases fs with
      | nil =>
          simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
          cases sv; cases mv <;> try exact hv.elim
          simp only [storeMrVal, Option.some.injEq] at hstore; subst hstore
          exact hk km hmem
      | cons _ _ => cases hs
  | array _ _ => cases hs
  | enum _ _ => cases hs

/-! ### Environment & Tuple Lemmas -/

theorem envRel_get? :
    ∀ {locals : List STy} {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      (id : LocalId) {v : MrVal},
      EnvRel locals mrEnv qEnv →
      getLocal mrEnv id = some (.val v) →
      ∃ s sv, SEnv.get? qEnv id = some ⟨s, sv⟩ ∧ ValRel s v sv.eval
  | [], [], (), _, _, _, h => by simp [getLocal] at h
  | [], _ :: _, (), _, _, hrel, _ => hrel.elim
  | _ :: _, [], _, _, _, hrel, _ => hrel.elim
  | s :: _, sl :: _, (sv, _), 0, v, ⟨hsl, _⟩, h => by
      simp only [getLocal, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨s, sv, rfl, hsl⟩
  | _ :: rest, _ :: sls, (_, qrest), id + 1, v, ⟨_, hrest⟩, h =>
      envRel_get? (locals := rest) id hrest h

theorem envRel_set_val :
    ∀ {locals : List STy} {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      (id : LocalId) {s : STy} {v : MrVal} {sv : SVal QVal s},
      EnvRel locals mrEnv qEnv →
      locals[id]? = some s →
      ValRel s v sv.eval →
      EnvRel locals (setLocal mrEnv id (.val v)) (SEnv.set qEnv id s sv)
  | [], [], (), _, _, _, _, _, hloc, _ => by simp at hloc
  | [], _ :: _, (), _, _, _, _, hrel, _, _ => hrel.elim
  | _ :: _, [], _, _, _, _, _, hrel, _, _ => hrel.elim
  | s' :: _, _ :: _, (_, _), 0, s, _, _, ⟨_, hrest⟩, hloc, hv => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hloc
      subst hloc
      simp only [setLocal, List.set_cons_zero, SEnv.set, ↓reduceDIte, EnvRel, SlotRel]
      exact ⟨hv, hrest⟩
  | _ :: rest, _ :: _, (_, _), id + 1, s, _, _, ⟨hsl, hrest⟩, hloc, hv =>
      ⟨hsl, envRel_set_val (locals := rest) id hrest hloc hv⟩

theorem envRel_set_nonval :
    ∀ {locals : List STy} {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      (id : LocalId) (slot : MrSlot),
      (slot = .dead ∨ slot = .uninit) →
      EnvRel locals mrEnv qEnv →
      EnvRel locals (setLocal mrEnv id slot) qEnv
  | [], [], (), _, _, _, _ => trivial
  | [], _ :: _, (), _, _, _, hrel => hrel.elim
  | _ :: _, [], _, _, _, _, hrel => hrel.elim
  | _ :: _, _ :: _, (_, _), 0, slot, hne, ⟨_, hrest⟩ => by
      rcases hne with rfl | rfl <;> exact ⟨trivial, hrest⟩
  | _ :: rest, _ :: _, (_, _), id + 1, slot, hne, ⟨hsl, hrest⟩ =>
      ⟨hsl, envRel_set_nonval (locals := rest) id slot hne hrest⟩

private theorem envRel_default_uninit :
    ∀ (locals : List STy),
      EnvRel locals (List.replicate locals.length MrSlot.uninit) (SEnv.default locals)
  | [] => trivial
  | _ :: rest => ⟨trivial, envRel_default_uninit rest⟩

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

private theorem sEnv_unpack_pack :
    ∀ {locals : List STy} (env : SEnv QVal locals),
      EnvRel locals (List.replicate locals.length MrSlot.uninit) env →
      True := fun _ _ => trivial

theorem envRel_of_pack_eq :
    ∀ {locals : List STy} {mrEnv : MrLocalEnv} {e1 e2 : SEnv QVal locals},
      vals (SEnv.pack e1) = vals (SEnv.pack e2) →
      EnvRel locals mrEnv e1 →
      EnvRel locals mrEnv e2
  | [], [], (), (), _, _ => trivial
  | [], _ :: _, (), (), _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim
  | s :: rest, sl :: sls, (sv1, r1), (sv2, r2), hpack, ⟨hsl, hrest⟩ => by
      dsimp only [SEnv.pack] at hpack
      rw [tupAppend_vals, tupAppend_vals] at hpack
      have hsp := congrArg (tupSplit s.flatTys) hpack
      rw [tupSplit_tupAppend, tupSplit_tupAppend] at hsp
      simp only [Prod.mk.injEq] at hsp
      refine ⟨?_, envRel_of_pack_eq hsp.2 hrest⟩
      cases sl with
      | dead | uninit | inMem _ _ => trivial
      | val v =>
          dsimp only [SlotRel, SVal.eval] at hsl ⊢
          rwa [← hsp.1]

theorem envRel_initFromArgs_go {locals : List STy} :
    ∀ (argIds : List LocalId) (argTys : List STy) (mrArgs : List MrVal)
      (qArgs : Tup QVal (flatTysList argTys))
      (mrEnv : MrLocalEnv) (qEnv : SEnv QVal locals),
      lookupArgTys locals argIds = some argTys →
      ValsRel argTys mrArgs qArgs →
      EnvRel locals mrEnv qEnv →
      EnvRel locals
        ((argIds.zip mrArgs).foldl (fun env (lid, v) => setLocal env lid (.val v)) mrEnv)
        ((argIds.zip (SEnv.unpackArgs argTys qArgs)).foldl
          (fun env (lid, ⟨s, sv⟩) => SEnv.set env lid s sv) qEnv)
  | [], [], [], (), mrEnv, qEnv, _, _, hrel => hrel
  | [], _ :: _, _, _, _, _, hlook, _, _ => by cases hlook
  | id :: _, [], _, _, _, _, hlook, _, _ => by
      unfold lookupArgTys at hlook
      cases h1 : locals[id]? with
      | none => rw [h1] at hlook; cases hlook
      | some s =>
          rw [h1] at hlook; dsimp only [Option.bind] at hlook
          cases h2 : lookupArgTys locals _ <;> rw [h2] at hlook <;> cases hlook
  | id :: ids, s :: rest, v :: vs, xs, mrEnv, qEnv, hlook, ⟨hv, hvs⟩, hrel => by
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
              simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hlook
              obtain ⟨hsEq, hrEq⟩ := hlook
              subst hsEq; subst hrEq
              dsimp only [SEnv.unpackArgs, List.zip_cons_cons, List.foldl_cons]
              apply envRel_initFromArgs_go ids rt vs (tupSplit s'.flatTys xs).2
                (setLocal mrEnv id (.val v))
                (SEnv.set qEnv id s' (SVal.ofTup s' (tupSplit s'.flatTys xs).1))
                hrec hvs
              apply envRel_set_val id hrel hget
              rwa [sVal_ofTup_eval]
  | _ :: _, _ :: _, [], _, _, _, _, hvals, _ => hvals.elim

private theorem parseLocalTysGo_length :
    ∀ {stackIds : List LocalId} {idx : Nat} {mrTys : List MrType} {sTys : List STy},
      parseLocalTysGo stackIds idx mrTys = some sTys → mrTys.length = sTys.length
  | _, _, [], _, hp => by cases hp; rfl
  | stackIds, idx, t :: ts, _, hp => by
      unfold parseLocalTysGo at hp
      split at hp
      · cases h2 : parseLocalTysGo stackIds (idx + 1) ts with
        | none => rw [h2] at hp; cases hp
        | some rs => rw [h2] at hp; cases hp; exact congrArg Nat.succ (parseLocalTysGo_length h2)
      · cases h1 : STy.ofMrType t with
        | none => rw [h1] at hp; cases hp
        | some s =>
            rw [h1] at hp; dsimp only [Option.bind] at hp
            cases h2 : parseLocalTysGo stackIds (idx + 1) ts with
            | none => rw [h2] at hp; cases hp
            | some rs =>
                rw [h2] at hp; cases hp; exact congrArg Nat.succ (parseLocalTysGo_length h2)

theorem envRel_set_inMem :
    ∀ {locals : List STy} {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      (id : LocalId) (addr : BitVec 64) (ty : MrType),
      EnvRel locals mrEnv qEnv →
      EnvRel locals (setLocal mrEnv id (.inMem addr ty)) qEnv
  | [], [], (), _, _, _, _ => trivial
  | [], _ :: _, (), _, _, _, hrel => hrel.elim
  | _ :: _, [], _, _, _, _, hrel => hrel.elim
  | _ :: _, _ :: _, (_, _), 0, _, _, ⟨_, hrest⟩ => ⟨trivial, hrest⟩
  | _ :: rest, _ :: _, (_, _), id + 1, addr, ty, ⟨hsl, hrest⟩ =>
      ⟨hsl, envRel_set_inMem (locals := rest) id addr ty hrest⟩

private theorem envRel_fold_stack {locals : List STy} (fp : BitVec 64) :
    ∀ (slots : List StackSlot) (mrEnv : MrLocalEnv) (qEnv : SEnv QVal locals),
      EnvRel locals mrEnv qEnv →
      EnvRel locals
        (slots.foldl
          (fun env (lid, off, ty) => setLocal env lid (.inMem (fp + BitVec.ofNat 64 off) ty))
          mrEnv)
        qEnv
  | [], _, _, h => h
  | (lid, off, ty) :: rest, _mrEnv, qEnv, h =>
      envRel_fold_stack fp rest _ qEnv (envRel_set_inMem lid (fp + BitVec.ofNat 64 off) ty h)

theorem envRel_initFromArgsWithFrame {pf : ParsedFunc} {args : List MrVal}
    {xs : Tup QVal (flatTysList pf.argTys)} (fp : BitVec 64)
    (hparse : parseFunc pf.func = some pf)
    (hargs : ValsRel pf.argTys args xs) :
    EnvRel pf.localTys (initLocalsWithFrame pf.func pf.frameSlots fp args)
      (SEnv.initFromArgs pf.func.args (SEnv.unpackArgs pf.argTys xs)) := by
  rcases pf with ⟨f, localTys, argTys, retTy, frameSlots, frameSize⟩
  dsimp only at hparse hargs ⊢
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
                      split at hparse
                      · simp only [Option.some.injEq, ParsedFunc.mk.injEq] at hparse
                        obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hparse
                        unfold initLocalsWithFrame SEnv.initFromArgs
                        rw [parseLocalTysGo_length hp]
                        exact envRel_initFromArgs_go f.args atys args xs _ _ ha hargs
                          (envRel_fold_stack fp fl.slots _ _ (envRel_default_uninit ltys))
                      · cases hparse

theorem envRel_initFromArgs {pf : ParsedFunc} {args : List MrVal}
    {xs : Tup QVal (flatTysList pf.argTys)}
    (hparse : parseFunc pf.func = some pf) (hnoFrame : pf.frameSlots = [])
    (hargs : ValsRel pf.argTys args xs) :
    EnvRel pf.localTys (initLocals pf.func args)
      (SEnv.initFromArgs pf.func.args (SEnv.unpackArgs pf.argTys xs)) := by
  have h := envRel_initFromArgsWithFrame (fp := 0#64) hparse hargs
  simpa [initLocalsWithFrame, initLocals, hnoFrame] using h

private theorem getLocal_setLocal_eq {env : MrLocalEnv} {id : LocalId} {sl : MrSlot}
    (hlt : id < env.length) : getLocal (setLocal env id sl) id = some sl := by
  simp [getLocal, setLocal, hlt]

private theorem getLocal_setLocal_ge {env : MrLocalEnv} {id : LocalId} {sl : MrSlot}
    (hge : env.length ≤ id) : getLocal (setLocal env id sl) id = none := by
  unfold getLocal setLocal
  exact List.getElem?_eq_none (by rw [List.length_set]; exact hge)

private theorem getLocal_setLocal_ne {env : MrLocalEnv} {id1 id2 : LocalId} {sl : MrSlot}
    (hne : id1 ≠ id2) : getLocal (setLocal env id1 sl) id2 = getLocal env id2 := by
  simp [getLocal, setLocal, List.getElem?_set_ne hne]

private theorem computeFrameSlotsGo_spec (tgt : TargetSpec) (localTys : List MrType) :
    ∀ (cursor : Nat) (ids : List LocalId) (slots : List StackSlot) (tot : Nat),
      computeFrameSlotsGo tgt localTys cursor ids = some (slots, tot) →
      slots.map Prod.fst = ids ∧
      ∀ s ∈ slots, localTys[s.1]? = some s.2.2 ∧ s.1 < localTys.length
  | _, [], _, _, h => by cases h; exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cursor, id :: rest, _, _, h => by
      unfold computeFrameSlotsGo at h
      cases ht : localTys[id]? with
      | none => rw [ht] at h; cases h
      | some ty =>
          rw [ht] at h; dsimp only [Option.bind] at h
          cases hr : computeFrameSlotsGo tgt localTys _ rest with
          | none => rw [hr] at h; cases h
          | some p =>
              rcases p with ⟨sl, tot⟩
              rw [hr] at h; cases h
              obtain ⟨hmap, hall⟩ := computeFrameSlotsGo_spec tgt localTys _ rest sl tot hr
              refine ⟨by simp [hmap], fun s hs => ?_⟩
              rcases List.mem_cons.mp hs with rfl | htl
              · exact ⟨ht, (List.getElem?_eq_some_iff.mp ht).1⟩
              · exact hall s htl

private theorem lookupStackSlot_of_nodup :
    ∀ {slots : List StackSlot}, (slots.map Prod.fst).Nodup →
      ∀ {id off ty}, (id, off, ty) ∈ slots → lookupStackSlot slots id = some (off, ty)
  | [], _, _, _, _, h => nomatch h
  | (i0, o0, t0) :: rest, hnd, id, off, ty, hmem => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq; simp [lookupStackSlot]
      · have hne : i0 ≠ id := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(id, off, ty), htl, rfl⟩)
        have hbeq : (i0 == id) = false := beq_false_of_ne hne
        simp only [lookupStackSlot, List.find?_cons, hbeq]
        exact lookupStackSlot_of_nodup hnd.2 htl

theorem frameRel_initFromArgsWithFrame {pf : ParsedFunc} {args : List MrVal}
    {fp : Arg QVal i64}
    (hparse : parseFunc pf.func = some pf) :
    FrameRel (if pf.hasFrame then some (fp, pf.frameSlots) else none)
      (initLocalsWithFrame pf.func pf.frameSlots fp.val args) := by
  rcases pf with ⟨f, localTys, argTys, retTy, frameSlots, frameSize⟩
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
                      split at hparse
                      · next hcond =>
                          simp only [Option.some.injEq, ParsedFunc.mk.injEq] at hparse
                          obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hparse
                          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                            Bool.not_eq_true'] at hcond
                          have hndStack : f.stackLocals.Nodup :=
                            LeanQbe.T.listNodup_nodup hcond.1.2
                          have hdisjArgs : ∀ id ∈ f.args, id ∉ f.stackLocals := fun id hid hm => by
                            have hc := hcond.2 id hid
                            have hct : f.stackLocals.contains id = true :=
                              List.contains_iff_mem.mpr hm
                            rw [hct] at hc; cases hc
                          unfold computeFrameLayout at hfl
                          simp only [Option.map_eq_some_iff] at hfl
                          obtain ⟨⟨sl, tot⟩, hgo, hflEq⟩ := hfl
                          cases hflEq
                          obtain ⟨hmapSl, _⟩ := computeFrameSlotsGo_spec TargetSpec.x64 f.locals 0
                            f.stackLocals sl tot hgo
                          have hndSl : (sl.map Prod.fst).Nodup := hmapSl ▸ hndStack
                          -- Prove `FrameRel` after folding `sl`, then preserve across `f.args`
                          have hstep1 : FrameRel
                              (if (!sl.isEmpty) = true then some (fp, sl) else none)
                              (sl.foldl (fun env (lid, off, ty) =>
                                setLocal env lid (.inMem (fp.val + BitVec.ofNat 64 off) ty))
                                (List.replicate f.locals.length MrSlot.uninit)) := by
                            -- Strengthen to track covered prefix `done`
                            have hgoFold : ∀ (xs done : List StackSlot) (env0 : MrLocalEnv),
                                (∀ x ∈ xs, x ∈ sl) →
                                (∀ x ∈ xs, x.1 < env0.length) →
                                (∀ id a t, getLocal env0 id = some (.inMem a t) →
                                  ∃ o, lookupStackSlot sl id = some (o, t) ∧
                                    a = fp.val + BitVec.ofNat 64 o) →
                                (∀ s ∈ done, getLocal env0 s.1 ≠ some .uninit ∧
                                  ∀ v, getLocal env0 s.1 ≠ some (.val v)) →
                                (∀ id v, getLocal env0 id ≠ some (.val v)) →
                                let env1 := xs.foldl (fun env (lid, off, ty) =>
                                  setLocal env lid (.inMem (fp.val + BitVec.ofNat 64 off) ty)) env0
                                (∀ id a t, getLocal env1 id = some (.inMem a t) →
                                  ∃ o, lookupStackSlot sl id = some (o, t) ∧
                                    a = fp.val + BitVec.ofNat 64 o) ∧
                                (∀ s ∈ done ++ xs, getLocal env1 s.1 ≠ some .uninit ∧
                                  ∀ v, getLocal env1 s.1 ≠ some (.val v)) := by
                              intro xs
                              induction xs with
                              | nil =>
                                  intro done env0 _ _ hin hdone _
                                  refine ⟨hin, by simpa using hdone⟩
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
                            have hallLt : ∀ s ∈ sl,
                                s.1 < (List.replicate f.locals.length MrSlot.uninit).length := by
                              intro s hs
                              rw [List.length_replicate]
                              exact (computeFrameSlotsGo_spec TargetSpec.x64 f.locals 0
                                f.stackLocals sl tot hgo).2 s hs |>.2
                            have hres :=
                              hgoFold sl [] (List.replicate f.locals.length MrSlot.uninit)
                              (fun _ h => h) hallLt
                              (fun id a t hg => by
                                simp only [getLocal, List.getElem?_replicate] at hg
                                split at hg <;> cases hg)
                              (fun _ hm => nomatch hm)
                              (fun id v hg => by
                                simp only [getLocal, List.getElem?_replicate] at hg
                                split at hg <;> cases hg)
                            constructor
                            · intro id a t hg
                              obtain ⟨o, hlook, haddr⟩ := hres.1 id a t hg
                              have hneEmpty : (!sl.isEmpty) = true := by
                                cases sl with
                                | nil => cases hlook
                                | cons _ _ => rfl
                              exact ⟨fp, sl, o, by simp [hneEmpty], hlook, haddr⟩
                            · intro fp' sl' id o' t' hfr hlook
                              have hslEq : sl' = sl := by
                                split at hfr
                                · cases hfr; rfl
                                · cases hfr
                              subst hslEq
                              unfold lookupStackSlot at hlook
                              simp only [Option.map_eq_some_iff] at hlook
                              obtain ⟨⟨i0, o0, t0⟩, hfind, _⟩ := hlook
                              have hm := List.mem_of_find?_eq_some hfind
                              have hi : i0 = id :=
                                beq_iff_eq.mp (by simpa using List.find?_some hfind)
                              subst hi
                              exact hres.2 (i0, o0, t0) (by simpa using hm)
                          -- Preserve `FrameRel` across `f.args.zip args` (disjoint from `sl`)
                          have hstep2 : ∀ (pairs : List (LocalId × MrVal)) (env0 : MrLocalEnv),
                              (∀ p ∈ pairs, p.1 ∉ sl.map Prod.fst) →
                              FrameRel (if (!sl.isEmpty) = true then some (fp, sl) else none) env0 →
                              FrameRel (if (!sl.isEmpty) = true then some (fp, sl) else none)
                                (pairs.foldl
                                  (fun env (lid, v) => setLocal env lid (.val v)) env0) := by
                            intro pairs
                            induction pairs with
                            | nil => intro env0 _ h0; exact h0
                            | cons p0 ps ih =>
                                intro env0 hdisj h0
                                rcases p0 with ⟨lid, v0⟩
                                apply ih _ (fun p hp => hdisj p (List.mem_cons_of_mem _ hp))
                                have hnotMem : lid ∉ sl.map Prod.fst :=
                                  hdisj _ (List.mem_cons_self ..)
                                constructor
                                · intro id a t hg
                                  by_cases heq : lid = id
                                  · subst heq
                                    by_cases hlt : lid < env0.length
                                    · rw [getLocal_setLocal_eq hlt] at hg; cases hg
                                    · rw [getLocal_setLocal_ge (Nat.le_of_not_lt hlt)] at hg
                                      cases hg
                                  · rw [getLocal_setLocal_ne heq] at hg
                                    exact h0.1 id a t hg
                                · intro fp' sl' id o' t' hfr hlook
                                  have hslEq : sl' = sl := by
                                    split at hfr
                                    · cases hfr; rfl
                                    · cases hfr
                                  subst hslEq
                                  have hidMem : id ∈ sl'.map Prod.fst := by
                                    unfold lookupStackSlot at hlook
                                    simp only [Option.map_eq_some_iff] at hlook
                                    obtain ⟨⟨i0, o0, t0⟩, hfind, _⟩ := hlook
                                    have hm := List.mem_of_find?_eq_some hfind
                                    have hi : i0 = id :=
                                beq_iff_eq.mp (by simpa using List.find?_some hfind)
                                    subst hi
                                    exact List.mem_map.mpr ⟨(i0, o0, t0), hm, rfl⟩
                                  have hne : lid ≠ id := fun e => hnotMem (e ▸ hidMem)
                                  rw [getLocal_setLocal_ne hne]
                                  exact h0.2 fp' sl' id o' t' hfr hlook
                          exact hstep2 (f.args.zip args) _
                            (fun p hp => hmapSl ▸ hdisjArgs p.1 (List.of_mem_zip hp).1) hstep1
                      · cases hparse

/-! ### Operator, Expression, Statement & Terminator WP Lemmas -/

private theorem castArg_val {t u : Ty} (h : t = u) (x : Arg QVal t) :
    (castArg h x).val = h ▸ x.val := by
  subst h; rfl

private theorem emitUnOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {op : UnOp} {s : STy} {mv res : MrVal} {sv : SVal QVal s}
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hv : ValRel s mv sv.eval) (heval : evalUnOp op mv = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X (emitUnOp op sv k) km := by
  cases op with
  | neg it =>
      cases sv with
      | int x =>
          cases mv with
          | int it' v =>
              simp only [ValRel, SVal.eval, SVal.toTup, vals] at hv
              obtain ⟨rfl, hx⟩ := hv
              dsimp only [evalUnOp, emitUnOp] at heval ⊢
              split at heval
              · next h =>
                  subst h; cases heval
                  simp only [↓reduceDIte, letOp1, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op1,
                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift1]
                  rw [hx]
                  exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
              · cases heval
          | _ => exact hv.elim
      | _ => cases mv <;> first | exact hv.elim | cases heval
  | bitNot it =>
      cases sv with
      | int x =>
          cases mv with
          | int it' v =>
              simp only [ValRel, SVal.eval, SVal.toTup, vals] at hv
              obtain ⟨rfl, hx⟩ := hv
              dsimp only [evalUnOp, emitUnOp] at heval ⊢
              split at heval
              · next h =>
                  subst h; cases heval
                  simp only [↓reduceDIte, letOp1, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op1,
                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift1]
                  rw [hx]
                  exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
              · cases heval
          | _ => exact hv.elim
      | _ => cases mv <;> first | exact hv.elim | cases heval
  | boolNot =>
      cases sv with
      | bool qb =>
          cases mv with
          | bool b =>
              simp only [ValRel, SVal.eval, SVal.toTup, vals] at hv
              dsimp only [evalUnOp, emitUnOp] at heval ⊢
              cases heval
              simp only [letOp1, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op1,
                LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift1]
              rw [hv]
              exact hk _ (.bool (.var _)) rfl
          | _ => exact hv.elim
      | _ => cases mv <;> first | exact hv.elim | cases heval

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
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
            LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
          rw [hx, hy]
          exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
      · cases heval
  | sub it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
            LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
          rw [hx, hy]
          exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
      · cases heval
  | mul it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
            LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
          rw [hx, hy]
          exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
      · cases heval
  | div it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h
          simp only [and_self, ↓reduceDIte]
          cases hsgn : IntType.isSigned _ with
          | true =>
              simp only [hsgn, ↓reduceIte] at heval ⊢
              split at heval
              · next hsafe =>
                  cases heval
                  simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.sdivDefined]
                  rw [hx, hy]
                  exact ⟨hsafe, hk _ (.int (.var _)) ⟨rfl, rfl⟩⟩
              · cases heval
          | false =>
              simp only [hsgn, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              split at heval
              · next hnz =>
                  cases heval
                  simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp]
                  rw [hx, hy]
                  exact ⟨bne_iff_ne.mp hnz, hk _ (.int (.var _)) ⟨rfl, rfl⟩⟩
              · cases heval
      · cases heval
  | rem it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h
          simp only [and_self, ↓reduceDIte]
          cases hsgn : IntType.isSigned _ with
          | true =>
              simp only [hsgn, ↓reduceIte] at heval ⊢
              split at heval
              · next hsafe =>
                  cases heval
                  simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.sdivDefined]
                  rw [hx, hy]
                  exact ⟨hsafe, hk _ (.int (.var _)) ⟨rfl, rfl⟩⟩
              · cases heval
          | false =>
              simp only [hsgn, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              split at heval
              · next hnz =>
                  cases heval
                  simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp]
                  rw [hx, hy]
                  exact ⟨bne_iff_ne.mp hnz, hk _ (.int (.var _)) ⟨rfl, rfl⟩⟩
              · cases heval
      · cases heval
  | bitAnd it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
            LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
          rw [hx, hy]
          exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
      · cases heval
  | bitOr it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
            LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
          rw [hx, hy]
          exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
      · cases heval
  | bitXor it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
            LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
          rw [hx, hy]
          exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
      · cases heval
  | shl it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h
          split at heval
          · next hlt =>
              cases heval
              simp only [and_self, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
                LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
              rw [hx, hy, Nat.mod_eq_of_lt hlt]
              exact hk _ (.int (.var _)) ⟨rfl, rfl⟩
          · cases heval
      · cases heval
  | shr it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h
          split at heval
          · next hlt =>
              cases heval
              simp only [and_self, ↓reduceDIte]
              cases hsgn : it2.isSigned with
              | true =>
                  simp only [↓reduceIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
                    LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
                  rw [hx, hy, Nat.mod_eq_of_lt hlt]
                  exact hk _ (.int (.var _)) ⟨rfl, by simp [hsgn]⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, letOp2, LeanQbe.T.wp,
                    LeanQbe.T.Op.wp, LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp,
                    LeanQbe.T.lift2]
                  rw [hx, hy, Nat.mod_eq_of_lt hlt]
                  exact hk _ (.int (.var _)) ⟨rfl, by simp [hsgn]⟩
          · cases heval
      · cases heval
  | eq it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
            LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.liftCmp,
            LeanQbe.T.CmpOp.evalBits, hx, hy]
          exact hk _ (.bool (.var _))
            (by dsimp only [ValRel, SVal.eval, SVal.toTup, vals, Arg.val]
                by_cases hEq : v1 = v2 <;> simp [hEq])
      · cases heval
  | ne it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
            LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.liftCmp,
            LeanQbe.T.CmpOp.evalBits, hx, hy]
          exact hk _ (.bool (.var _))
            (by dsimp only [ValRel, SVal.eval, SVal.toTup, vals, Arg.val]
                by_cases hEq : v1 = v2 <;> simp [hEq])
      · cases heval
  | lt it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte]
          cases hsgn : it2.isSigned <;>
            simp only [↓reduceIte, Bool.false_eq_true, letOp2, LeanQbe.T.wp,
              LeanQbe.T.Op.wp, LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp,
              LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits, hx, hy] <;>
            exact hk _ (.bool (.var _)) (by simp [ValRel, SVal.eval, SVal.toTup, vals, hsgn])
      · cases heval
  | le it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte]
          cases hsgn : it2.isSigned <;>
            simp only [↓reduceIte, Bool.false_eq_true, letOp2, LeanQbe.T.wp,
              LeanQbe.T.Op.wp, LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp,
              LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits, hx, hy] <;>
            exact hk _ (.bool (.var _)) (by simp [ValRel, SVal.eval, SVal.toTup, vals, hsgn])
      · cases heval
  | gt it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte]
          cases hsgn : it2.isSigned <;>
            simp only [↓reduceIte, Bool.false_eq_true, letOp2, LeanQbe.T.wp,
              LeanQbe.T.Op.wp, LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp,
              LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits, hx, hy] <;>
            exact hk _ (.bool (.var _)) (by simp [ValRel, SVal.eval, SVal.toTup, vals, hsgn])
      · cases heval
  | ge it =>
      dsimp only [evalBinOp, emitIntBinOp] at heval ⊢
      split at heval
      · next h =>
          obtain ⟨rfl, rfl⟩ := h; cases heval
          simp only [and_self, ↓reduceDIte]
          cases hsgn : it2.isSigned <;>
            simp only [↓reduceIte, Bool.false_eq_true, letOp2, LeanQbe.T.wp,
              LeanQbe.T.Op.wp, LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp,
              LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits, hx, hy] <;>
            exact hk _ (.bool (.var _)) (by simp [ValRel, SVal.eval, SVal.toTup, vals, hsgn])
      · cases heval
  | ptrAdd => cases heval

private theorem emitBinOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {op : BinOp} {s1 s2 : STy} {mv1 mv2 res : MrVal} {sv1 : SVal QVal s1} {sv2 : SVal QVal s2}
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hv1 : ValRel s1 mv1 sv1.eval) (hv2 : ValRel s2 mv2 sv2.eval)
    (heval : evalBinOp op mv1 mv2 = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X (emitBinOp op sv1 sv2 k) km := by
  cases sv1 <;> cases sv2 <;> cases mv1 <;> cases mv2 <;>
    simp only [ValRel, SVal.eval, SVal.toTup, vals] at hv1 hv2
  all_goals try exact hv1.elim
  all_goals try exact hv2.elim
  all_goals try (cases op <;> cases heval)
  · obtain ⟨rfl, hx⟩ := hv1
    obtain ⟨rfl, hy⟩ := hv2
    exact emitIntBinOp_wp hx hy heval hk
  · subst hv1
    obtain ⟨rfl, hy⟩ := hv2
    cases op <;> try cases heval
    dsimp only [evalBinOp, emitBinOp] at heval ⊢
    split at heval
    · next h =>
        rcases h with rfl | rfl <;> (
          cases heval
          simp only [or_true, true_or, ↓reduceDIte, letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp,
            LeanQbe.T.op2, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
          apply hk _ (.ptr (.var _))
          exact congrArg (_ + ·) hy)
    · cases heval

private theorem emitCast_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {op : CastOp} {s : STy} {mv res : MrVal} {sv : SVal QVal s}
    {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
    (hv : ValRel s mv sv.eval) (heval : evalCast op mv = some res)
    (hk : ∀ s' r, ValRel s' res r.eval → LeanQbe.T.wp Γ Q X (k ⟨s', r⟩) km) :
    LeanQbe.T.wp Γ Q X (emitCast op sv k) km := by
  cases op with
  | intToInt src dst =>
      cases sv <;> cases mv <;> simp only [ValRel, SVal.eval, SVal.toTup, vals] at hv
      all_goals try exact hv.elim
      all_goals try cases heval
      obtain ⟨rfl, hx⟩ := hv
      dsimp only [evalCast, emitCast] at heval ⊢
      split at heval
      · next h =>
          subst h
          simp only [↓reduceDIte]
          unfold emitIntCast
          split at heval
          · next hbits =>
              cases heval
              simp only [hbits, ↓reduceDIte]
              apply hk _ (.int _)
              refine ⟨rfl, ?_⟩
              dsimp only [SVal.eval, SVal.toTup, vals]
              rw [castArg_val, hx]
              have hbv : ∀ {m n : Nat} (heq : m = n) (a : BitVec m),
                  (congrArg Ty.bits heq ▸ a : Val (.bits n)) = BitVec.ofNat n a.toNat := by
                intro m n heq a; subst heq; simp
              exact hbv hbits _
          · next hne =>
              simp only [hne, ↓reduceDIte]
              split at heval
              · next hlt =>
                  cases heval
                  simp only [hlt, ↓reduceIte]
                  cases hsgn : IntType.isSigned _ <;>
                    simp only [↓reduceIte, Bool.false_eq_true, letOp1, LeanQbe.T.wp,
                      LeanQbe.T.Op.wp, LeanQbe.T.op1, LeanQbe.T.vals, LeanQbe.T.OpCode.wp, hx]
                  · exact ⟨by omega, hk _ (.int (.var _)) ⟨rfl, by simp [hsgn]⟩⟩
                  · exact ⟨by omega, hk _ (.int (.var _)) ⟨rfl, by simp [hsgn]⟩⟩
              · next hge =>
                  cases heval
                  simp only [hge, ↓reduceIte, letOp1, LeanQbe.T.wp, LeanQbe.T.Op.wp,
                    LeanQbe.T.op1, LeanQbe.T.vals, LeanQbe.T.OpCode.wp]
                  rw [hx]
                  exact ⟨by omega, hk _ (.int (.var _)) ⟨rfl, rfl⟩⟩
      · cases heval
  | boolToInt dst =>
      cases sv with
      | bool qb =>
          cases mv with
          | bool b =>
              simp only [ValRel, SVal.eval, SVal.toTup, vals] at hv
              dsimp only [evalCast, emitCast] at heval ⊢
              cases heval
              simp only [letOp1, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op1,
                LeanQbe.T.vals, LeanQbe.T.OpCode.wp]
              rw [hv]
              exact hk _ (.int (.var _)) ⟨rfl, by cases b <;> rfl⟩
          | _ => exact hv.elim
      | _ => cases mv <;> first | exact hv.elim | cases heval
  | intToPtr src =>
      cases sv with
      | int x =>
          cases mv with
          | int it v =>
              simp only [ValRel, SVal.eval, SVal.toTup, vals] at hv
              obtain ⟨rfl, hx⟩ := hv
              dsimp only [evalCast, emitCast] at heval ⊢
              split at heval
              · next h =>
                  subst h; cases heval
                  simp only [↓reduceDIte]
                  split
                  · next h64 =>
                      apply hk _ (.ptr _)
                      dsimp only [SVal.eval, SVal.toTup, vals]
                      rw [castArg_val, hx]
                      rcases it with ⟨_, sz⟩
                      cases sz <;> simp [IntType.bits, IntSize.bits] at h64 ⊢
                      exact (BitVec.eq_of_toNat_eq (by simp)).symm
                  · next hne =>
                      have hle : it.bits ≤ 64 := by
                        rcases it with ⟨_, sz⟩; cases sz <;> simp [IntType.bits, IntSize.bits]
                      simp only [letOp1, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op1,
                        LeanQbe.T.vals, LeanQbe.T.OpCode.wp]
                      rw [hx]
                      exact ⟨hle, hk _ (.ptr (.var _)) rfl⟩
              · cases heval
          | _ => exact hv.elim
      | _ => cases mv <;> first | exact hv.elim | cases heval
  | ptrToInt dst =>
      cases sv with
      | ptr qp =>
          cases mv with
          | ptr p =>
              simp only [ValRel, SVal.eval, SVal.toTup, vals] at hv
              dsimp only [evalCast, emitCast] at heval ⊢
              cases heval
              split
              · next h64 =>
                  apply hk _ (.int _)
                  refine ⟨rfl, ?_⟩
                  dsimp only [SVal.eval, SVal.toTup, vals]
                  rw [castArg_val, hv]
                  rcases dst with ⟨_, sz⟩
                  cases sz <;> simp [IntType.bits, IntSize.bits] at h64 ⊢
              · next hne =>
                  have hle : dst.bits ≤ 64 := by
                    rcases dst with ⟨_, sz⟩; cases sz <;> simp [IntType.bits, IntSize.bits]
                  simp only [letOp1, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op1,
                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp]
                  rw [hv]
                  exact ⟨hle, hk _ (.int (.var _)) ⟨rfl, rfl⟩⟩
          | _ => exact hv.elim
      | _ => cases mv <;> first | exact hv.elim | cases heval

private theorem emitIndexBound_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {km : Mem 64}
    {idx64 : Arg QVal i64} {bound : Option Nat} {k : Expr QVal Cont rs}
    (hb : ∀ n, bound = some n → idx64.val.toNat < n)
    (hk : LeanQbe.T.wp Γ Q X k km) :
    LeanQbe.T.wp Γ Q X (emitIndexBound idx64 bound k) km := by
  cases bound with
  | none => exact hk
  | some n =>
      dsimp only [emitIndexBound]
      split
      · next hlt64 =>
          have hlt : idx64.val.toNat < n := hb n rfl
          have hult : idx64.val.ult (BitVec.ofNat 64 n) = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
            rwa [Nat.mod_eq_of_lt hlt64]
          simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2, LeanQbe.T.vals,
            LeanQbe.T.OpCode.wp, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits, Arg.val_imm, hult]
          exact ⟨fun _ => hk, fun hf => by cases hf⟩
      · exact hk

mutual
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
      LeanQbe.T.wp Γ Q X (compileValue frame qEnv e k) km := by
    cases e with
    | constInt it v =>
        rw [compileValue]; rw [evalValue] at heval; cases heval
        exact hk _ (.int (.imm v)) ⟨rfl, rfl⟩
    | constBool b =>
        rw [compileValue]; rw [evalValue] at heval; cases heval
        exact hk _ (.bool (.imm b)) rfl
    | load p =>
        rw [compileValue]; rw [evalValue] at heval
        exact compilePlaceLoad_wp hframe henv hmem p heval hk
    | addrOf p =>
        rw [compileValue]; rw [evalValue] at heval
        simp only [Option.map_eq_some_iff] at heval
        obtain ⟨a, ha, rfl⟩ := heval
        exact compilePlaceAddr_wp hframe henv hmem p ha fun qa hqa =>
          hk .ptr (.ptr qa) hqa
    | readDiscriminant p tagTy =>
        rw [compileValue]; rw [evalValue] at heval
        cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm p with
        | none => rw [h1] at heval; cases heval
        | some a =>
            rw [h1] at heval; dsimp only [Option.bind] at heval
            exact compilePlaceAddr_wp hframe henv hmem p h1 fun qa hqa =>
              emitLoadScalar_wp hmem rfl (hqa.symm ▸ heval) (hk (.int tagTy))
    | unOp op e1 =>
        rw [compileValue]; rw [evalValue] at heval
        cases h1 : evalValue TargetSpec.x64 mrEnv mm e1 with
        | none => rw [h1] at heval; cases heval
        | some v1 =>
            rw [h1] at heval; dsimp only [Option.bind] at heval
            have hnt1 : ∀ xs, v1 ≠ .tuple xs := fun xs heq => by
              subst heq; cases op <;> cases heval
            exact compileValue_wp hframe henv hmem e1 h1 hnt1 fun _ sv1 hv1 =>
              emitUnOp_wp hv1 heval hk
    | binOp op e1 e2 =>
        rw [compileValue]; rw [evalValue] at heval
        cases h1 : evalValue TargetSpec.x64 mrEnv mm e1 with
        | none => rw [h1] at heval; cases heval
        | some v1 =>
            rw [h1] at heval; dsimp only [Option.bind] at heval
            cases h2 : evalValue TargetSpec.x64 mrEnv mm e2 with
            | none => rw [h2] at heval; cases heval
            | some v2 =>
                rw [h2] at heval; dsimp only [Option.bind] at heval
                have hnt1 : ∀ xs, v1 ≠ .tuple xs := fun xs heq => by
                  subst heq; cases op <;> cases heval
                have hnt2 : ∀ xs, v2 ≠ .tuple xs := fun xs heq => by
                  subst heq; cases op <;> cases v1 <;> cases heval
                exact compileValue_wp hframe henv hmem e1 h1 hnt1 fun _ sv1 hv1 =>
                  compileValue_wp hframe henv hmem e2 h2 hnt2 fun _ sv2 hv2 =>
                    emitBinOp_wp hv1 hv2 heval hk
    | cast op e1 =>
        rw [compileValue]; rw [evalValue] at heval
        cases h1 : evalValue TargetSpec.x64 mrEnv mm e1 with
        | none => rw [h1] at heval; cases heval
        | some v1 =>
            rw [h1] at heval; dsimp only [Option.bind] at heval
            have hnt1 : ∀ xs, v1 ≠ .tuple xs := fun xs heq => by
              subst heq; cases op <;> cases heval
            exact compileValue_wp hframe henv hmem e1 h1 hnt1 fun _ sv1 hv1 =>
              emitCast_wp hv1 heval hk
    | tuple es =>
        cases es with
        | nil =>
            rw [compileValue]; rw [evalValue] at heval; cases heval
            exact hk .unit .unit trivial
        | cons hd tl =>
            rw [evalValue] at heval
            simp only [Option.map_eq_some_iff] at heval
            obtain ⟨xs, _, rfl⟩ := heval
            exact False.elim (hnonTup xs rfl)
  termination_by 2 * sizeOf e + 1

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
      LeanQbe.T.wp Γ Q X (compilePlaceAddr frame qEnv p k) km := by
    cases p with
    | «local» id =>
        rw [evalPlaceAddr] at heval
        cases hg : getLocal mrEnv id with
        | none => rw [hg] at heval; cases heval
        | some sl =>
            rw [hg] at heval
            cases sl with
            | inMem addr ty =>
                cases heval
                obtain ⟨fp, slots, off, hfr, hlook, haddr⟩ := hframe.1 id a ty hg
                subst hfr
                rw [compilePlaceAddr, hlook]
                dsimp only
                split
                · next hoff0 =>
                    have h0 : off = 0 := beq_iff_eq.mp hoff0
                    subst h0
                    exact hk fp (by rw [haddr]; simp)
                · simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
                  exact hk (.var _) haddr.symm
            | _ => cases heval
    | deref ptrExpr _ =>
        rw [compilePlaceAddr]; rw [evalPlaceAddr] at heval
        cases h1 : evalValue TargetSpec.x64 mrEnv mm ptrExpr with
        | none => rw [h1] at heval; cases heval
        | some v =>
            rw [h1] at heval
            cases v with
            | ptr a =>
                cases heval
                exact compileValue_wp hframe henv hmem ptrExpr h1 (fun _ h => by cases h)
                  fun s sv hv => by
                    cases sv <;> try exact hv.elim
                    exact hk _ hv
            | _ => cases heval
    | field base idx _ =>
        rw [compilePlaceAddr]; rw [evalPlaceAddr] at heval
        cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm base with
        | none => rw [h1] at heval; cases heval
        | some a0 =>
            rw [h1] at heval; cases heval
            exact compilePlaceAddr_wp hframe henv hmem base h1 fun qa hqa => by
              simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
                LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
              exact hk (.var _) (by rw [hqa]; rfl)
    | index base idxExpr elemTy bound =>
        rw [compilePlaceAddr]; rw [evalPlaceAddr] at heval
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
                    dsimp only at heval
                    have hbd : ∀ n, bound = some n → idxVal.toNat < n := by
                      intro n hbn
                      subst hbn
                      dsimp only at heval
                      split at heval
                      · next hd => exact of_decide_eq_true hd
                      · cases heval
                    have haEq : a = a0 + BitVec.ofNat 64
                        (idxVal.toNat * elemTy.elemStride TargetSpec.x64) := by
                      cases bound with
                      | none => cases heval; rfl
                      | some n =>
                          dsimp only at heval
                          split at heval
                          · cases heval; rfl
                          · cases heval
                    subst haEq
                    exact compilePlaceAddr_wp hframe henv hmem base h1 fun qa hqa =>
                      compileValue_wp hframe henv hmem idxExpr h2 (fun _ h => by cases h)
                        fun s sv hv => by
                          cases sv with
                          | int idxArg =>
                              obtain ⟨rfl, hidx⟩ := hv
                              dsimp only [SVal.eval, SVal.toTup, vals] at hidx
                              simp only
                              split
                              · next h64 =>
                                  have hidxVal : (castArg (congrArg Ty.bits h64) idxArg).val.toNat =
                                      idxVal.toNat := by
                                    rw [castArg_val, hidx]
                                    rcases it with ⟨_, sz⟩
                                    cases sz <;> simp [IntType.bits, IntSize.bits] at h64
                                    rfl
                                  apply emitIndexBound_wp (fun n hbn => hidxVal.symm ▸ hbd n hbn)
                                  simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
                                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
                                  apply hk (.var _)
                                  show qa.val + (castArg (congrArg Ty.bits h64) idxArg).val *
                                      BitVec.ofNat 64 (elemTy.elemStride TargetSpec.x64) =
                                    a0 + BitVec.ofNat 64
                                      (idxVal.toNat * elemTy.elemStride TargetSpec.x64)
                                  rw [hqa, castArg_val, hidx]
                                  rcases it with ⟨_, sz⟩
                                  cases sz <;> simp [IntType.bits, IntSize.bits] at h64
                                  congr 1
                                  apply BitVec.eq_of_toNat_eq
                                  simp [Nat.mul_mod]
                              · next hne =>
                                  have hle : it.bits ≤ 64 := by
                                    rcases it with ⟨_, sz⟩
                                    cases sz <;> simp [IntType.bits, IntSize.bits]
                                  have hlt64 : idxVal.toNat < 2 ^ 64 := by
                                    have := idxVal.isLt
                                    have : 2 ^ it.bits ≤ 2 ^ 64 :=
                                      Nat.pow_le_pow_right (by omega) hle
                                    omega
                                  simp only [letOp1, LeanQbe.T.wp, LeanQbe.T.Op.wp,
                                    LeanQbe.T.op1, LeanQbe.T.vals, LeanQbe.T.OpCode.wp,
                                    hle, true_and]
                                  have hzw :
                                      (BitVec.setWidth 64 idxArg.val).toNat = idxVal.toNat := by
                                    rw [hidx, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
                                  apply emitIndexBound_wp (fun n hbn => hzw.symm ▸ hbd n hbn)
                                  simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
                                    LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2,
                                    LeanQbe.T.Ty.hasFloat, LeanQbe.T.i64, Bool.false_eq_true,
                                    ↓reduceIte]
                                  apply hk (.var _)
                                  show qa.val + BitVec.setWidth 64 idxArg.val *
                                      BitVec.ofNat 64 (elemTy.elemStride TargetSpec.x64) =
                                    a0 + BitVec.ofNat 64
                                      (idxVal.toNat * elemTy.elemStride TargetSpec.x64)
                                  rw [hqa, hidx]
                                  congr 1
                                  apply BitVec.eq_of_toNat_eq
                                  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64, Nat.mul_mod]
                          | _ => exact hv.elim
                | _ => cases heval
    | downcast base tagTy _ payloadTy =>
        rw [compilePlaceAddr]; rw [evalPlaceAddr] at heval
        simp only [Option.map_eq_some_iff] at heval
        obtain ⟨a0, h1, rfl⟩ := heval
        exact compilePlaceAddr_wp hframe henv hmem base h1 fun qa hqa => by
          simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
            LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
          exact hk (.var _) (by rw [hqa]; rfl)
  termination_by 2 * sizeOf p

  theorem compilePlaceLoad_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
      {locals : List STy} {frame : FrameCtx QVal}
      {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
      {mm : MrMem} {km : Mem 64}
      (hframe : FrameRel frame mrEnv)
      (henv : EnvRel locals mrEnv qEnv) (hmem : MemRel mm km)
      (p : PlaceExpr) {mv : MrVal}
      (heval : evalPlaceLoad TargetSpec.x64 mrEnv mm p = some mv)
      {k : ((s : STy) × SVal QVal s) → Expr QVal Cont rs}
      (hk : ∀ s sv, ValRel s mv sv.eval → LeanQbe.T.wp Γ Q X (k ⟨s, sv⟩) km) :
      LeanQbe.T.wp Γ Q X (compilePlaceLoad frame qEnv p k) km := by
    cases p with
    | «local» id =>
        rw [evalPlaceLoad] at heval
        cases hg : getLocal mrEnv id with
        | none => rw [hg] at heval; cases heval
        | some sl =>
            rw [hg] at heval
            cases sl with
            | val v =>
                cases heval
                obtain ⟨s, sv, hqget, hrel⟩ := envRel_get? id henv hg
                cases hfr : frame with
                | none =>
                    rw [compilePlaceLoad, hqget]
                    exact hk s sv hrel
                | some pair =>
                    rcases pair with ⟨fp, slots⟩
                    rw [compilePlaceLoad]
                    have hnone : lookupStackSlot slots id = none := by
                      cases hl : lookupStackSlot slots id with
                      | none => rfl
                      | some entry =>
                          rcases entry with ⟨off, ty⟩
                          exact absurd hg ((hframe.2 fp slots id off ty hfr hl).2 mv)
                    rw [hnone, hqget]
                    exact hk s sv hrel
            | inMem addr ty =>
                obtain ⟨fp, slots, off, hfr, hlook, haddr⟩ := hframe.1 id addr ty hg
                subst hfr
                rw [compilePlaceLoad, hlook]
                dsimp only
                cases hs : STy.ofMrType ty with
                | none =>
                    cases ty with
                    | tuple fs => cases fs <;> simp [STy.ofMrType, loadMrVal] at hs heval
                    | _ => simp [STy.ofMrType, loadMrVal] at hs heval
                | some s =>
                    dsimp only
                    split
                    · next hoff0 =>
                        have h0 : off = 0 := beq_iff_eq.mp hoff0
                        subst h0
                        have hfp : fp.val = addr := by simp [haddr]
                        exact emitLoadScalar_wp hmem hs (hfp.symm ▸ heval) (hk s)
                    · simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2,
                        LeanQbe.T.vals, LeanQbe.T.OpCode.wp, LeanQbe.T.lift2]
                      exact emitLoadScalar_wp hmem hs (haddr.symm ▸ heval) (hk s)
            | _ => cases heval
    | deref ptrExpr ty =>
        rw [compilePlaceLoad]; rw [evalPlaceLoad] at heval
        cases h1 : evalValue TargetSpec.x64 mrEnv mm ptrExpr with
        | none => rw [h1] at heval; cases heval
        | some v =>
            rw [h1] at heval
            cases v <;> try cases heval
            rename_i a
            cases hs : STy.ofMrType ty with
            | none =>
                cases ty with
                | tuple fs => cases fs <;> simp [STy.ofMrType, loadMrVal] at hs heval
                | _ => simp [STy.ofMrType, loadMrVal] at hs heval
            | some s =>
                exact compileValue_wp hframe henv hmem ptrExpr h1 (fun _ h => by cases h)
                  fun s' sv hv => by
                    cases sv <;> try exact hv.elim
                    rename_i qa
                    have hqa : qa.val = a := hv
                    exact emitLoadScalar_wp hmem hs (hqa.symm ▸ heval) (hk s)
    | field base idx ty =>
        rw [compilePlaceLoad]; rw [evalPlaceLoad] at heval
        cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm (.field base idx ty) with
        | none => rw [h1] at heval; cases heval
        | some a =>
            rw [h1] at heval; dsimp only [Option.bind] at heval
            cases hs : STy.ofMrType ty with
            | none =>
                cases ty with
                | tuple fs => cases fs <;> simp [STy.ofMrType, loadMrVal] at hs heval
                | _ => simp [STy.ofMrType, loadMrVal] at hs heval
            | some s =>
                exact compilePlaceAddr_wp hframe henv hmem (.field base idx ty) h1 fun qa hqa =>
                  emitLoadScalar_wp hmem hs (hqa.symm ▸ heval) (hk s)
    | index base idxExpr elemTy bound =>
        rw [compilePlaceLoad]; rw [evalPlaceLoad] at heval
        cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm (.index base idxExpr elemTy bound) with
        | none => rw [h1] at heval; cases heval
        | some a =>
            rw [h1] at heval; dsimp only [Option.bind] at heval
            cases hs : STy.ofMrType elemTy with
            | none =>
                cases elemTy with
                | tuple fs => cases fs <;> simp [STy.ofMrType, loadMrVal] at hs heval
                | _ => simp [STy.ofMrType, loadMrVal] at hs heval
            | some s =>
                exact compilePlaceAddr_wp hframe henv hmem (.index base idxExpr elemTy bound) h1
                  fun qa hqa => emitLoadScalar_wp hmem hs (hqa.symm ▸ heval) (hk s)
    | downcast base tagTy variant payloadTy =>
        rw [compilePlaceLoad]; rw [evalPlaceLoad] at heval
        cases h1 : evalPlaceAddr TargetSpec.x64 mrEnv mm
            (.downcast base tagTy variant payloadTy) with
        | none => rw [h1] at heval; cases heval
        | some a =>
            rw [h1] at heval; dsimp only [Option.bind] at heval
            cases hs : STy.ofMrType payloadTy with
            | none =>
                cases payloadTy with
                | tuple fs => cases fs <;> simp [STy.ofMrType, loadMrVal] at hs heval
                | _ => simp [STy.ofMrType, loadMrVal] at hs heval
            | some s =>
                exact compilePlaceAddr_wp hframe henv hmem
                  (.downcast base tagTy variant payloadTy) h1 fun qa hqa =>
                    emitLoadScalar_wp hmem hs (hqa.symm ▸ heval) (hk s)
  termination_by 2 * sizeOf p + 1
end

private theorem valRel_unique_ty {s1 s2 : STy} {mv : MrVal}
    {q1 : Tup QVal s1.flatTys} {q2 : Tup QVal s2.flatTys}
    (h1 : ValRel s1 mv q1) (h2 : ValRel s2 mv q2) : s1 = s2 := by
  cases s1 <;> cases s2 <;> cases mv <;> simp only [ValRel] at h1 h2
  all_goals try exact h1.elim
  all_goals try exact h2.elim
  all_goals try rfl
  obtain ⟨rfl, _⟩ := h1
  obtain ⟨rfl, _⟩ := h2
  rfl

theorem valRel_of_evalValue_scalar {s : STy} {mv : MrVal} {sv : SVal QVal s}
    (hv : ValRel s mv sv.eval) {ty : MrType} {expected : STy}
    (hs : STy.ofMrType ty = some expected) {mm mm' : MrMem} {a : BitVec 64}
    (hstore : storeMrVal TargetSpec.x64 mm ty a mv = some mm') : s = expected := by
  cases ty with
  | int it =>
      simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
      cases mv <;> try cases hstore
      rename_i it' _
      simp only [storeMrVal] at hstore
      split at hstore
      · next h =>
          subst h
          cases s <;> try exact hv.elim
          obtain ⟨rfl, _⟩ := hv; rfl
      · cases hstore
  | bool =>
      simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
      cases mv <;> try cases hstore
      cases s <;> cases sv <;> simp only [ValRel] at hv <;> first | rfl | exact hv.elim
  | ptr =>
      simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
      cases mv <;> try cases hstore
      cases s <;> cases sv <;> simp only [ValRel] at hv <;> first | rfl | exact hv.elim
  | tuple fs =>
      cases fs with
      | nil =>
          simp only [STy.ofMrType, Option.some.injEq] at hs; subst hs
          cases mv <;> try cases hstore
          cases s <;> cases sv <;> simp only [ValRel] at hv <;> first | rfl | exact hv.elim
      | cons _ _ => cases hs
  | array _ _ => cases hs
  | enum _ _ => cases hs

end

end LeanQbe.T.Frontend.MiniRust
