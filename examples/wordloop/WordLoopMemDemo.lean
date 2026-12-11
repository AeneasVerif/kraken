module

public import WordLoopMem

/-!
# End-to-End Demo for `WordLoopMem` (`WordLoopMemDemo`)

Demonstrates a complete `PModuleTy byteArraySig` module exercising all module and body constructs:
- `letconst` (including an internally nondeterministic overshift `1#64 <<< 64#64`),
- `letmemLiteral` (`saltBytes` storing `7#64`),
- `letmemUninit` (8-byte `scratchPtr` overwritten before read),
- helper `letfn` `addSalt`,
- exported `letfn` `entry` with bounds checks, loads, call, scratch store/reload, 3-round `loop`,
  and little-endian store to the third buffer.

Proves `demoMod_wf`, `demoMod_callSpec`, and `demoMod_ref_eq_any_sound`.
-/

set_option autoImplicit false

@[expose] public section

namespace WordLoopMem.Demo

open Std Std.ExtHashMap
open WordLoopMem

/-! ## 1. Demo Module and Pure Specification -/

def saltBytes : ByteArray :=
  ByteArray.mk #[7, 0, 0, 0, 0, 0, 0, 0]

def demoMod : PModuleTy byteArraySig :=
  fun _ _ _ =>
    .letconst [] () (.const 1#64) fun c1 =>
    .letconst [] () (.const 64#64) fun c64 =>
    .letconst [.word, .word] (c1, c64, ()) .shl fun ndShift =>
    .letconst [] () (.const 0#64) fun c0 =>
    .letconst [] () (.const 3#64) fun c3 =>
    .letconst [] () (.const 8#64) fun c8 =>
    .letconst [] () (.const (-1#64)) fun cNeg1 =>
    .letmemLiteral saltBytes fun saltPtr =>
    .letmemUninit c8 fun scratchPtr =>
    .letfn [.word] (fun (x, ()) =>
      .memop [.word] (saltPtr, ()) .load fun (salt, ()) =>
      .ifnz ndShift
        (.letin [.word, .word] (x, salt, ()) .add fun sum => .ret sum)
        (.letin [.word, .word] (salt, x, ()) .add fun sum => .ret sum)) fun addSalt =>
    .letfn [.word, .word, .word, .word, .word, .word]
      (fun (a₁, l₁, a₂, l₂, a₃, l₃, ()) =>
        .letin [.word, .word] (l₁, c8, ()) .cult fun lt1 =>
        .ifnz lt1 (.ret c0) (
        .letin [.word, .word] (l₂, c8, ()) .cult fun lt2 =>
        .ifnz lt2 (.ret c0) (
        .letin [.word, .word] (l₃, c8, ()) .cult fun lt3 =>
        .ifnz lt3 (.ret c0) (
        .memop [.word] (a₁, ()) .load fun (w₁, ()) =>
        .memop [.word] (a₂, ()) .load fun (w₂, ()) =>
        .call addSalt (w₁, ()) fun salted =>
        .memop [.word, .word] (scratchPtr, salted, ()) .store fun () =>
        .memop [.word] (scratchPtr, ()) .load fun (initAcc, ()) =>
        .loop (t_c := [.word, .word]) (t_b := [.word]) (c3, initAcc, ())
          (fun cont brk (cnt, acc, ()) =>
            .ifnz cnt
              (.letin [.word, .word] (acc, w₂, ()) .add fun acc' =>
               .letin [.word, .word] (cnt, cNeg1, ()) .add fun cnt' =>
               .goto (cnt', acc', ()) cont)
              (.goto (acc, ()) brk))
          (fun (acc, ()) =>
            .memop [.word, .word] (a₃, acc, ()) .store fun () =>
            .ret acc))))) fun entry =>
    .export_ (entry, ())

def readWord64 (bs : ByteArray) : BitVec 64 :=
  BitVec.ofInt 64 (ofBytes (bs.data.toList.take 8))

def writeWord64 (bs : ByteArray) (v : BitVec 64) : ByteArray :=
  ByteArray.mk ((toBytes 8 v.toInt ++ bs.data.toList.drop 8).toArray)

def demoExpected (bs₁ bs₂ bs₃ : ByteArray) : ByteArrayRetTy :=
  if bs₁.size < 8 ∨ bs₂.size < 8 ∨ bs₃.size < 8 then
    (bs₁, bs₂, bs₃, 0#64)
  else
    let w₁ := readWord64 bs₁
    let w₂ := readWord64 bs₂
    let acc := (((w₁ + 7#64) + w₂) + w₂) + w₂
    (bs₁, bs₂, writeWord64 bs₃ acc, acc)

/-! ## 2. Well-Formedness (`demoMod_wf`) -/

theorem demoMod_wf : demoMod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂
  dsimp only [demoMod]
  wf_auto

/-! ## 3. Memory Helper Lemmas -/

private theorem loadBytes_of_get? {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ i (hi : i < bs.length), m.get? (a + BitVec.ofNat 64 i) = some bs[i]) :
    loadBytes m a bs.length = some bs := by
  unfold loadBytes
  have hmap : (List.range bs.length).map (fun i => m.get? (a + BitVec.ofNat 64 i)) =
      (List.range bs.length).map (fun i => bs[i]?) := by
    apply List.map_congr_left
    intro i hi
    have hlt : i < bs.length := List.mem_range.mp hi
    rw [h i hlt, List.getElem?_eq_getElem hlt]
  rw [hmap, list_map_range_getElem, mapM_id_map_some]

private theorem mapM_id_some_getElem {l : List (Option UInt8)} {rs : List UInt8}
    (h : l.mapM id = some rs) :
    ∀ i (hi : i < l.length) (hr : i < rs.length), l[i] = some rs[i] := by
  induction l generalizing rs with
  | nil => intro i hi; cases hi
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons] at h
    | some b =>
      simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some] at h
      cases hxs : xs.mapM id with
      | none => rw [hxs] at h; cases h
      | some rest =>
        rw [hxs] at h
        cases h
        intro i hi hr
        cases i with
        | zero => rfl
        | succ i =>
          exact ih hxs i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hr)

private theorem loadBytes_get? {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : loadBytes m a n = some bs) {i : Nat} (hi : i < n) :
    m.get? (a + BitVec.ofNat 64 i) = some (bs[i]'(by rw [loadBytes_length h]; exact hi)) := by
  have hlen : bs.length = n := loadBytes_length h
  have hget := mapM_id_some_getElem h i (by simp [hi]) (by omega)
  simpa [List.getElem_map, List.getElem_range] using hget

private theorem loadBytes_take {m : Mem 64} {a : BitVec 64} {n k : Nat} {bs : List UInt8}
    (h : loadBytes m a n = some bs) (hk : k ≤ n) :
    loadBytes m a k = some (bs.take k) := by
  have hlen : bs.length = n := loadBytes_length h
  have htlen : (bs.take k).length = k := by simp [hlen, hk]
  conv => lhs; rw [← htlen]
  apply loadBytes_of_get?
  intro i hi
  have hi' : i < k := by omega
  rw [loadBytes_get? h (Nat.lt_of_lt_of_le hi' hk)]
  simp [List.getElem_take]

private theorem loadBytes_storeBytes_disjoint {m : Mem 64} {a₁ a₂ : BitVec 64}
    {n : Nat} {bs₁ newBs : List UInt8}
    (hload : loadBytes m a₁ n = some bs₁)
    (hdisj : ∀ i < n, a₁ + BitVec.ofNat 64 i ∉ atBytes newBs a₂) :
    loadBytes (storeBytes m a₂ newBs) a₁ n = some bs₁ := by
  have hlen : bs₁.length = n := loadBytes_length hload
  rw [← hlen]
  apply loadBytes_of_get?
  intro i hi
  have hnot : a₁ + BitVec.ofNat 64 i ∉ atBytes newBs a₂ := hdisj i (by omega)
  have hnone : (atBytes newBs a₂)[a₁ + BitVec.ofNat 64 i]? = none :=
    ExtHashMap.getElem?_eq_none hnot
  rw [storeBytes, get?_eq_getElem?, union_eq, getElem?_union, hnone, Option.none_or,
    ← get?_eq_getElem?]
  exact loadBytes_get? hload (by omega)

private theorem loadBytes_storeBytes_prefix {m : Mem 64} {a : BitVec 64} {n : Nat}
    {bs newBs : List UInt8}
    (hload : loadBytes m a n = some bs)
    (hle : newBs.length ≤ n) (hw : n ≤ 2 ^ 64) :
    loadBytes (storeBytes m a newBs) a n = some (newBs ++ bs.drop newBs.length) := by
  have hlen : bs.length = n := loadBytes_length hload
  have hreslen : (newBs ++ bs.drop newBs.length).length = n := by
    simp [hlen]; omega
  rw [← hreslen]
  apply loadBytes_of_get?
  intro i hi
  have hi_n : i < n := by omega
  have hget_new := get?_atBytes_idx newBs a i (by omega) (by omega)
  rw [storeBytes, get?_eq_getElem?, union_eq, getElem?_union, ← get?_eq_getElem?, hget_new]
  by_cases hlt : i < newBs.length
  · rw [List.getElem?_eq_getElem hlt, Option.some_or, List.getElem_append_left hlt]
  · rw [List.getElem?_eq_none (by omega), Option.none_or, ← get?_eq_getElem?,
      loadBytes_get? hload hi_n, List.getElem_append_right (by omega), List.getElem_drop]
    congr 2
    omega

private theorem inter_subset_left {m₁ m₂ m₃ : Mem 64} (h : (m₁.union m₂).inter m₃ = ∅) :
    m₁.inter m₃ = ∅ ∧ m₂.inter m₃ = ∅ := by
  simp only [eq_empty_iff_forall_not_mem, inter_eq, mem_inter_iff, union_eq, mem_union_iff] at h ⊢
  exact ⟨fun k ⟨h1, h3⟩ => h k ⟨Or.inl h1, h3⟩, fun k ⟨h2, h3⟩ => h k ⟨Or.inr h2, h3⟩⟩

private theorem not_mem_of_inter_empty {m₁ m₂ : Mem 64} (h : m₁.inter m₂ = ∅) {k : BitVec 64}
    (hk : k ∈ m₁) : k ∉ m₂ := by
  intro hk2
  exact eq_empty_iff_forall_not_mem.mp h k (by rw [inter_eq, mem_inter_iff]; exact ⟨hk, hk2⟩)

private theorem mem_atBytes_of_lt {bs : List UInt8} {a : BitVec 64} {i : Nat}
    (hi : i < bs.length) : a + BitVec.ofNat 64 i ∈ atBytes bs a :=
  (mem_atBytes_iff bs a _).mpr ⟨i, hi, rfl⟩

private theorem not_mem_prefix_atBytes {bs newBs : List UInt8} {a k : BitVec 64}
    (hle : newBs.length ≤ bs.length) (hnot : k ∉ atBytes bs a) :
    k ∉ atBytes newBs a := by
  intro hk
  obtain ⟨j, hj, rfl⟩ := (mem_atBytes_iff newBs a k).mp hk
  exact hnot (mem_atBytes_of_lt (Nat.lt_of_lt_of_le hj hle))

private theorem salt_ofBytes : ofBytes saltBytes.data.toList = 7 := by
  decide

/-! ## 4. Functional Specification Proof (`demoMod_callSpec`) -/

theorem demoMod_callSpec (bs₁ bs₂ bs₃ : ByteArray)
    (hfit : 16 + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64) :
    CallSpec demoMod bs₁ bs₂ bs₃ (Eq (demoExpected bs₁ bs₂ bs₃)) := by
  unfold CallSpec
  dsimp only [demoMod, Module.Wp]
  -- 1. `letconst` chain (including nondeterministic overshift `1#64 <<< 64#64`)
  refine ⟨Eq 1#64, rfl, ?_⟩; rintro _ rfl
  refine ⟨Eq 64#64, rfl, ?_⟩; rintro _ rfl
  refine ⟨fun _ => True, fun _ _ => trivial, ?_⟩; intro ndShift _
  refine ⟨Eq 0#64, rfl, ?_⟩; rintro _ rfl
  refine ⟨Eq 3#64, rfl, ?_⟩; rintro _ rfl
  refine ⟨Eq 8#64, rfl, ?_⟩; rintro _ rfl
  refine ⟨Eq (-1#64), rfl, ?_⟩; rintro _ rfl
  -- 2. `letmemLiteral saltBytes`
  refine ⟨by decide, fun saltPtr hwrap_salt hdisj_salt => ?_⟩
  -- 3. `letmemUninit 8#64`
  refine ⟨by decide, fun scratchPtr scratchInit hsz_sc hwrap_sc hdisj_sc => ?_⟩
  -- 4. `letfn addSalt` (live branch on `ndShift`: FastInterp takes `then`, refInterp takes `else`)
  refine ⟨fun m (x, ()) Q =>
      loadBytes m saltPtr 8 = some saltBytes.data.toList ∧ Q m (x + 7#64),
    ?_, ?_⟩
  · rintro m ⟨x, ⟨⟩⟩ Q ⟨hsalt, hQ⟩
    wlm_mem
    refine ⟨ofBytes saltBytes.data.toList, ?_, ?_⟩
    · simp [loadInt, hsalt]
    · refine .ifnz (fun _ => ?_) (fun _ => ?_)
      · wlm_let
        rw [salt_ofBytes]
        exact .ret hQ
      · wlm_let
        rw [salt_ofBytes, BitVec.add_comm]
        exact .ret hQ
  -- 5. `letfn entry`
  refine ⟨fun m (a₁, l₁, a₂, l₂, a₃, l₃, ()) Q =>
      ∃ (b₁ b₂ b₃ : ByteArray),
        l₁ = BitVec.ofNat 64 b₁.size ∧
        l₂ = BitVec.ofNat 64 b₂.size ∧
        l₃ = BitVec.ofNat 64 b₃.size ∧
        16 + b₁.size + b₂.size + b₃.size < 2 ^ 64 ∧
        loadBytes m saltPtr 8 = some saltBytes.data.toList ∧
        (∃ sb, loadBytes m scratchPtr 8 = some sb) ∧
        loadBytes m a₁ b₁.size = some b₁.data.toList ∧
        loadBytes m a₂ b₂.size = some b₂.data.toList ∧
        loadBytes m a₃ b₃.size = some b₃.data.toList ∧
        (∀ i < b₁.size, a₁ + BitVec.ofNat 64 i ∉ atBytes scratchInit.data.toList scratchPtr) ∧
        (∀ i < b₂.size, a₂ + BitVec.ofNat 64 i ∉ atBytes scratchInit.data.toList scratchPtr) ∧
        (∀ i < b₃.size, a₃ + BitVec.ofNat 64 i ∉ atBytes scratchInit.data.toList scratchPtr) ∧
        (∀ i < b₁.size, a₁ + BitVec.ofNat 64 i ∉ atBytes b₃.data.toList a₃) ∧
        (∀ i < b₂.size, a₂ + BitVec.ofNat 64 i ∉ atBytes b₃.data.toList a₃) ∧
        ∀ m' val,
          (if b₁.size < 8 ∨ b₂.size < 8 ∨ b₃.size < 8 then
            m' = m ∧ val = 0#64
          else
            let acc := (((readWord64 b₁ + 7#64) + readWord64 b₂) + readWord64 b₂) + readWord64 b₂
            loadBytes m' a₁ b₁.size = some b₁.data.toList ∧
            loadBytes m' a₂ b₂.size = some b₂.data.toList ∧
            loadBytes m' a₃ b₃.size = some (writeWord64 b₃ acc).data.toList ∧
            val = acc) →
          Q m' val,
    ?_, ?_⟩
  · -- Proof of `entry` body WP
    rintro m ⟨a₁, l₁, a₂, l₂, a₃, l₃, ⟨⟩⟩ Q
      ⟨b₁, b₂, b₃, rfl, rfl, rfl, hfit_b, hsalt, ⟨sb, hsc⟩, hb1, hb2, hb3,
       hd1_sc, hd2_sc, hd3_sc, hd1_3, hd2_3, hpost⟩
    have hlt_iff : ∀ n : Nat, n < 2 ^ 64 → (BitVec.ofNat 64 n < 8#64 ↔ n < 8) := by
      intro n hn
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      rfl
    wlm_let
    refine .ifnz (fun h1 => ?_) (fun h1 => ?_)
    · have h1' : b₁.size < 8 := (hlt_iff _ (by omega)).mp (flag_ne_zero.mp h1)
      refine .ret (hpost m 0#64 ?_)
      rw [ite_eq_left (Or.inl h1')]
      exact ⟨rfl, rfl⟩
    · have h1' : ¬ b₁.size < 8 := fun h => (flag_eq_zero.mp h1) ((hlt_iff _ (by omega)).mpr h)
      wlm_let
      refine .ifnz (fun h2 => ?_) (fun h2 => ?_)
      · have h2' : b₂.size < 8 := (hlt_iff _ (by omega)).mp (flag_ne_zero.mp h2)
        refine .ret (hpost m 0#64 ?_)
        rw [ite_eq_left (Or.inr (Or.inl h2'))]
        exact ⟨rfl, rfl⟩
      · have h2' : ¬ b₂.size < 8 := fun h => (flag_eq_zero.mp h2) ((hlt_iff _ (by omega)).mpr h)
        wlm_let
        refine .ifnz (fun h3 => ?_) (fun h3 => ?_)
        · have h3' : b₃.size < 8 := (hlt_iff _ (by omega)).mp (flag_ne_zero.mp h3)
          refine .ret (hpost m 0#64 ?_)
          rw [ite_eq_left (Or.inr (Or.inr h3'))]
          exact ⟨rfl, rfl⟩
        · have h3' : ¬ b₃.size < 8 :=
            fun h => (flag_eq_zero.mp h3) ((hlt_iff _ (by omega)).mpr h)
          have hnot_lt : ¬ (b₁.size < 8 ∨ b₂.size < 8 ∨ b₃.size < 8) := by omega
          -- Load `w₁` from `a₁`
          wlm_mem
          have hload1 : loadBytes m a₁ 8 = some (b₁.data.toList.take 8) :=
            loadBytes_take hb1 (by omega)
          refine ⟨ofBytes (b₁.data.toList.take 8), by simp [loadInt, hload1], ?_⟩
          -- Load `w₂` from `a₂`
          wlm_mem
          have hload2 : loadBytes m a₂ 8 = some (b₂.data.toList.take 8) :=
            loadBytes_take hb2 (by omega)
          refine ⟨ofBytes (b₂.data.toList.take 8), by simp [loadInt, hload2], ?_⟩
          -- Call `addSalt w₁`
          let w₁ := readWord64 b₁
          let w₂ := readWord64 b₂
          refine .call (Q' := fun m' r => m = m' ∧ r = w₁ + 7#64) ⟨hsalt, rfl, rfl⟩ ?_
          rintro _ _ ⟨rfl, rfl⟩
          -- Store `w₁ + 7#64` to `scratchPtr`
          wlm_mem
          refine ⟨⟨ofBytes sb, by simp [loadInt, hsc]⟩, ?_⟩
          let m_sc := storeInt m scratchPtr 8 (w₁ + 7#64).toInt
          have hsc' : loadBytes m_sc scratchPtr 8 = some (toBytes 8 (w₁ + 7#64).toInt) := by
            have h := loadBytes_storeBytes_prefix hsc (newBs := toBytes 8 (w₁ + 7#64).toInt)
              (by simp [toBytes_length]) (by decide)
            have hsb_len : sb.length = 8 := loadBytes_length hsc
            have hdrop : sb.drop (toBytes 8 (w₁ + 7#64).toInt).length = [] := by
              rw [toBytes_length, List.drop_eq_nil_iff]; omega
            rw [hdrop, List.append_nil] at h
            exact h
          -- Reload `initAcc` from `scratchPtr`
          wlm_mem
          refine ⟨ofBytes (toBytes 8 (w₁ + 7#64).toInt), by rw [loadInt, hsc']; rfl, ?_⟩
          have hreload : BitVec.ofInt 64 (ofBytes (toBytes 8 (w₁ + 7#64).toInt)) = w₁ + 7#64 :=
            ofInt_ofBytes_toBytes 64 8 rfl (w₁ + 7#64)
          rw [hreload]
          -- 3-iteration loop adding `w₂` each round
          let acc3 := (((w₁ + 7#64) + w₂) + w₂) + w₂
          let I : Nat → Pre [.word, .word] := fun k m_c (cnt, acc, ()) =>
            m_c = m_sc ∧
            ((k = 3 ∧ cnt = 3#64 ∧ acc = w₁ + 7#64) ∨
             (k = 2 ∧ cnt = 2#64 ∧ acc = (w₁ + 7#64) + w₂) ∨
             (k = 1 ∧ cnt = 1#64 ∧ acc = ((w₁ + 7#64) + w₂) + w₂) ∨
             (k = 0 ∧ cnt = 0#64 ∧ acc = acc3))
          let P_b : Pre [.word] := fun m_b (acc, ()) => m_b = m_sc ∧ acc = acc3
          refine Body.Wp.loop_measure I P_b (n := 3) ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩ ?_ ?_
          · rintro k m_c ⟨cnt, acc, ⟨⟩⟩ ⟨rfl, hk⟩
            rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · refine .ifnz (fun _ => ?_) (fun h => by cases h)
              wlm_let; wlm_let
              exact .goto ⟨2, by omega, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
            · refine .ifnz (fun _ => ?_) (fun h => by cases h)
              wlm_let; wlm_let
              exact .goto ⟨1, by omega, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
            · refine .ifnz (fun _ => ?_) (fun h => by cases h)
              wlm_let; wlm_let
              exact .goto ⟨0, by omega, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
            · refine .ifnz (fun h => absurd rfl h) (fun _ => ?_)
              exact .goto ⟨rfl, rfl⟩
          · rintro m_b ⟨acc, ⟨⟩⟩ ⟨rfl, rfl⟩
            -- Preserve `b₁`, `b₂`, `b₃` across `m_sc`
            have hsc_len : (toBytes 8 (w₁ + 7#64).toInt).length ≤
                scratchInit.data.toList.length := by
              have hlen_sc : scratchInit.data.toList.length = 8 :=
                (Array.length_toList (xs := scratchInit.data)).trans hsz_sc
              rw [toBytes_length, hlen_sc]
              exact Nat.le_refl 8
            have hb1_sc : loadBytes m_sc a₁ b₁.size = some b₁.data.toList :=
              loadBytes_storeBytes_disjoint hb1 fun i hi =>
                not_mem_prefix_atBytes hsc_len (hd1_sc i hi)
            have hb2_sc : loadBytes m_sc a₂ b₂.size = some b₂.data.toList :=
              loadBytes_storeBytes_disjoint hb2 fun i hi =>
                not_mem_prefix_atBytes hsc_len (hd2_sc i hi)
            have hb3_sc : loadBytes m_sc a₃ b₃.size = some b₃.data.toList :=
              loadBytes_storeBytes_disjoint hb3 fun i hi =>
                not_mem_prefix_atBytes hsc_len (hd3_sc i hi)
            -- Store `acc3` to `a₃`
            wlm_mem
            have hb3_8 : loadBytes m_sc a₃ 8 = some (b₃.data.toList.take 8) :=
              loadBytes_take hb3_sc (by omega)
            refine ⟨⟨ofBytes (b₃.data.toList.take 8), by simp [loadInt, hb3_8]⟩, ?_⟩
            let m_fin := storeInt m_sc a₃ 8 acc3.toInt
            have ha3_len : (toBytes 8 acc3.toInt).length ≤ b₃.data.toList.length := by
              have hlen_b3 : b₃.data.toList.length = b₃.size := Array.length_toList
              rw [toBytes_length, hlen_b3]; omega
            have hb1_fin : loadBytes m_fin a₁ b₁.size = some b₁.data.toList :=
              loadBytes_storeBytes_disjoint hb1_sc fun i hi =>
                not_mem_prefix_atBytes ha3_len (hd1_3 i hi)
            have hb2_fin : loadBytes m_fin a₂ b₂.size = some b₂.data.toList :=
              loadBytes_storeBytes_disjoint hb2_sc fun i hi =>
                not_mem_prefix_atBytes ha3_len (hd2_3 i hi)
            have hb3_fin : loadBytes m_fin a₃ b₃.size = some (writeWord64 b₃ acc3).data.toList := by
              have h := loadBytes_storeBytes_prefix hb3_sc (newBs := toBytes 8 acc3.toInt)
                (by rw [toBytes_length]; omega) (by omega)
              simpa [m_fin, storeInt, writeWord64, toBytes_length] using h
            refine .ret (hpost m_fin acc3 ?_)
            rw [ite_eq_right hnot_lt]
            exact ⟨hb1_fin, hb2_fin, hb3_fin, rfl⟩
  -- 6. `export_` and 3-ByteArray `CallSpec` obligation
  have hsalt_sz : saltBytes.size = 8 := rfl
  refine ⟨by rw [hsalt_sz]; exact hfit, ?_⟩
  dsimp only [AdjoinBytes, AdjoinAt]
  intro a₁ hwrap1 hd1 a₂ hwrap2 hd2 a₃ hwrap3 hd3
  let saltM := atBytes saltBytes.data.toList saltPtr
  let scM := atBytes scratchInit.data.toList scratchPtr
  let b1M := atBytes bs₁.data.toList a₁
  let b2M := atBytes bs₂.data.toList a₂
  let b3M := atBytes bs₃.data.toList a₃
  let m1 := (∅ : Mem 64).union saltM
  let m2 := m1.union scM
  let m3 := m2.union b1M
  let m4 := m3.union b2M
  let m5 := m4.union b3M
  have h1_d := inter_subset_left hd1
  have h2_d := inter_subset_left hd2
  have h2_d1 := inter_subset_left h2_d.1
  have h3_d := inter_subset_left hd3
  have h3_d1 := inter_subset_left h3_d.1
  have h3_d2 := inter_subset_left h3_d1.1
  have hsalt_load : loadBytes m5 saltPtr 8 = some saltBytes.data.toList := by
    have h0 : loadBytes saltM saltPtr 8 = some saltBytes.data.toList :=
      loadBytes_atBytes saltBytes.data.toList saltPtr (by decide)
    have h1 := loadBytes_union_right (∅ : Mem 64) saltM saltPtr 8 h0
    have h2 := loadBytes_union_left m1 scM hdisj_sc saltPtr 8 h1
    have h3 := loadBytes_union_left m2 b1M hd1 saltPtr 8 h2
    have h4 := loadBytes_union_left m3 b2M hd2 saltPtr 8 h3
    exact loadBytes_union_left m4 b3M hd3 saltPtr 8 h4
  have hsc_load : loadBytes m5 scratchPtr 8 = some scratchInit.data.toList := by
    have hlen : scratchInit.data.toList.length = 8 :=
      (Array.length_toList (xs := scratchInit.data)).trans hsz_sc
    have h0 : loadBytes scM scratchPtr 8 = some scratchInit.data.toList := by
      rw [← hlen]; exact loadBytes_atBytes scratchInit.data.toList scratchPtr (by omega)
    have h2 := loadBytes_union_right m1 scM scratchPtr 8 h0
    have h3 := loadBytes_union_left m2 b1M hd1 scratchPtr 8 h2
    have h4 := loadBytes_union_left m3 b2M hd2 scratchPtr 8 h3
    exact loadBytes_union_left m4 b3M hd3 scratchPtr 8 h4
  have hb1_load : loadBytes m5 a₁ bs₁.size = some bs₁.data.toList := by
    have hlen : bs₁.data.toList.length = bs₁.size := Array.length_toList
    have h0 : loadBytes b1M a₁ bs₁.size = some bs₁.data.toList := by
      rw [← hlen]; exact loadBytes_atBytes bs₁.data.toList a₁ (by omega)
    have h3 := loadBytes_union_right m2 b1M a₁ bs₁.size h0
    have h4 := loadBytes_union_left m3 b2M hd2 a₁ bs₁.size h3
    exact loadBytes_union_left m4 b3M hd3 a₁ bs₁.size h4
  have hb2_load : loadBytes m5 a₂ bs₂.size = some bs₂.data.toList := by
    have hlen : bs₂.data.toList.length = bs₂.size := Array.length_toList
    have h0 : loadBytes b2M a₂ bs₂.size = some bs₂.data.toList := by
      rw [← hlen]; exact loadBytes_atBytes bs₂.data.toList a₂ (by omega)
    have h4 := loadBytes_union_right m3 b2M a₂ bs₂.size h0
    exact loadBytes_union_left m4 b3M hd3 a₂ bs₂.size h4
  have hb3_load : loadBytes m5 a₃ bs₃.size = some bs₃.data.toList := by
    have hlen : bs₃.data.toList.length = bs₃.size := Array.length_toList
    have h0 : loadBytes b3M a₃ bs₃.size = some bs₃.data.toList := by
      rw [← hlen]; exact loadBytes_atBytes bs₃.data.toList a₃ (by omega)
    exact loadBytes_union_right m4 b3M a₃ bs₃.size h0
  have hd_sym : ∀ {p q : Mem 64}, p.inter q = ∅ → q.inter p = ∅ := by
    intro p q h
    simpa only [eq_empty_iff_forall_not_mem, inter_eq, mem_inter_iff, and_comm] using h
  refine ⟨fun m' val =>
      if bs₁.size < 8 ∨ bs₂.size < 8 ∨ bs₃.size < 8 then
        m' = m5 ∧ val = 0#64
      else
        let acc := (((readWord64 bs₁ + 7#64) + readWord64 bs₂) + readWord64 bs₂) + readWord64 bs₂
        loadBytes m' a₁ bs₁.size = some bs₁.data.toList ∧
        loadBytes m' a₂ bs₂.size = some bs₂.data.toList ∧
        loadBytes m' a₃ bs₃.size = some (writeWord64 bs₃ acc).data.toList ∧
        val = acc,
    ?_, ?_⟩
  · refine ⟨bs₁, bs₂, bs₃, rfl, rfl, rfl, hfit, hsalt_load, ⟨scratchInit.data.toList, hsc_load⟩,
      hb1_load, hb2_load, hb3_load, ?_, ?_, ?_, ?_, ?_, fun _ _ h => h⟩
    · intro i hi
      exact not_mem_of_inter_empty (hd_sym h1_d.2)
        (mem_atBytes_of_lt (by rw [Array.length_toList]; exact hi))
    · intro i hi
      exact not_mem_of_inter_empty (hd_sym h2_d1.2)
        (mem_atBytes_of_lt (by rw [Array.length_toList]; exact hi))
    · intro i hi
      exact not_mem_of_inter_empty (hd_sym h3_d2.2)
        (mem_atBytes_of_lt (by rw [Array.length_toList]; exact hi))
    · intro i hi
      exact not_mem_of_inter_empty h3_d1.2
        (mem_atBytes_of_lt (by rw [Array.length_toList]; exact hi))
    · intro i hi
      exact not_mem_of_inter_empty h3_d.2
        (mem_atBytes_of_lt (by rw [Array.length_toList]; exact hi))
  · intro m' val hpost
    by_cases hlt : bs₁.size < 8 ∨ bs₂.size < 8 ∨ bs₃.size < 8
    · rw [ite_eq_left hlt] at hpost
      obtain ⟨rfl, rfl⟩ := hpost
      refine ⟨bs₁, bs₂, bs₃, hb1_load, hb2_load, hb3_load, ?_⟩
      simp [demoExpected, hlt]
    · rw [ite_eq_right hlt] at hpost
      obtain ⟨hr1, hr2, hr3, rfl⟩ := hpost
      let acc := (((readWord64 bs₁ + 7#64) + readWord64 bs₂) + readWord64 bs₂) + readWord64 bs₂
      refine ⟨bs₁, bs₂, writeWord64 bs₃ acc, hr1, hr2, hr3, ?_⟩
      simp [demoExpected, hlt, acc]

/-! ## 5. Determinism Corollary (`demoMod_ref_eq_any_sound`) -/

theorem demoMod_ref_eq_any_sound (I : SoundCallInterp)
    (bs₁ bs₂ bs₃ : ByteArray)
    (hfit : 16 + bs₁.size + bs₂.size + bs₃.size < 2 ^ 64)
    (hsafe : CallSafe demoMod bs₁ bs₂ bs₃)
    (hdom : I.Dom demoMod bs₁ bs₂ bs₃) :
    refEvalCall demoMod demoMod_wf.toParametric bs₁ bs₂ bs₃ hsafe =
      I.run demoMod demoMod_wf bs₁ bs₂ bs₃ hsafe hdom :=
  refInterp_eq_soundCallInterp I demoMod_wf bs₁ bs₂ bs₃ hsafe hdom
    ⟨demoExpected bs₁ bs₂ bs₃, demoMod_callSpec bs₁ bs₂ bs₃ hfit⟩

/-- info:
'WordLoopMem.Demo.demoMod_wf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.Demo.demoMod_wf

/-- info:
'WordLoopMem.Demo.demoMod_callSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.Demo.demoMod_callSpec

/-- info:
'WordLoopMem.Demo.demoMod_ref_eq_any_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WordLoopMem.Demo.demoMod_ref_eq_any_sound

end WordLoopMem.Demo
