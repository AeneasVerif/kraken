module

public import WordLoopMem

/-!
# End-to-End Demo for `WordLoopMem` (`WordLoopMemDemo`)

Demonstrates a complete `PModuleTy byteArraySig` module exercising all module and body constructs:
- `letconst` (including an internally nondeterministic overshift `1#64 <<< 64#64`),
- `letmemLiteral` (`saltBytes` storing `7#64`),
- `letmemUninit` (8-byte `scratchPtr` overwritten before read),
- helper `letfn` `addSalt` (live branch on `ndShift`: `FastInterp` `then`, `refInterp` `else`),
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

private theorem loadBytes_take {m : Mem 64} {a : BitVec 64} {n k : Nat} {bs : List UInt8}
    (h : loadBytes m a n = some bs) (hk : k ≤ n) :
    loadBytes m a k = some (bs.take k) := by
  obtain ⟨rfl, hget⟩ := loadBytes_iff_get?.mp h
  have htlen : (bs.take k).length = k := by simp [hk]
  conv => lhs; rw [← htlen]
  refine loadBytes_of_get? fun i hi => ?_
  simpa [List.getElem_take] using hget i (by omega)

private theorem loadBytes_storeBytes_disjoint {m : Mem 64} {a₁ a₂ : BitVec 64}
    {n : Nat} {bs₁ newBs : List UInt8}
    (hload : loadBytes m a₁ n = some bs₁)
    (hdisj : ∀ i < n, a₁ + BitVec.ofNat 64 i ∉ atBytes newBs a₂) :
    loadBytes (storeBytes m a₂ newBs) a₁ n = some bs₁ := by
  obtain ⟨rfl, hget⟩ := loadBytes_iff_get?.mp hload
  refine loadBytes_of_get? fun i hi => ?_
  rw [storeBytes, get?_eq_getElem?, union_eq, getElem?_union,
    ExtHashMap.getElem?_eq_none (hdisj i hi), Option.none_or, ← get?_eq_getElem?]
  exact hget i hi

private theorem loadBytes_storeBytes_prefix {m : Mem 64} {a : BitVec 64} {n : Nat}
    {bs newBs : List UInt8}
    (hload : loadBytes m a n = some bs)
    (hle : newBs.length ≤ n) (hw : n ≤ 2 ^ 64) :
    loadBytes (storeBytes m a newBs) a n = some (newBs ++ bs.drop newBs.length) := by
  obtain ⟨rfl, hget⟩ := loadBytes_iff_get?.mp hload
  have hreslen : (newBs ++ bs.drop newBs.length).length = bs.length := by simp; omega
  rw [← hreslen]
  refine loadBytes_of_get? fun i hi => ?_
  have hi_n : i < bs.length := by omega
  rw [storeBytes, get?_eq_getElem?, union_eq, getElem?_union, ← get?_eq_getElem?,
    get?_atBytes_idx newBs a i (by omega) (by omega)]
  by_cases hlt : i < newBs.length
  · rw [List.getElem?_eq_getElem hlt, Option.some_or, List.getElem_append_left hlt]
  · rw [List.getElem?_eq_none (by omega), Option.none_or, ← get?_eq_getElem?,
      hget i hi_n, List.getElem_append_right (by omega), List.getElem_drop]
    congr 2; omega

private theorem inter_subset_left {m₁ m₂ m₃ : Mem 64} (h : (m₁.union m₂).inter m₃ = ∅) :
    m₁.inter m₃ = ∅ ∧ m₂.inter m₃ = ∅ := by
  simp only [eq_empty_iff_forall_not_mem, inter_eq, mem_inter_iff, union_eq, mem_union_iff] at h ⊢
  exact ⟨fun k ⟨h1, h3⟩ => h k ⟨Or.inl h1, h3⟩, fun k ⟨h2, h3⟩ => h k ⟨Or.inr h2, h3⟩⟩

private theorem not_mem_of_inter_empty {m₁ m₂ : Mem 64} (h : m₁.inter m₂ = ∅) {k : BitVec 64}
    (hk : k ∈ m₁) : k ∉ m₂ :=
  fun hk2 => eq_empty_iff_forall_not_mem.mp h k (by rw [inter_eq, mem_inter_iff]; exact ⟨hk, hk2⟩)

private theorem not_mem_prefix_atBytes {bs newBs : List UInt8} {a k : BitVec 64}
    (hle : newBs.length ≤ bs.length) (hnot : k ∉ atBytes bs a) :
    k ∉ atBytes newBs a := fun hk => by
  obtain ⟨j, hj, rfl⟩ := (mem_atBytes_iff newBs a k).mp hk
  exact hnot ((mem_atBytes_iff bs a _).mpr ⟨j, Nat.lt_of_lt_of_le hj hle, rfl⟩)

private theorem salt_ofBytes : ofBytes saltBytes.data.toList = 7 := by decide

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
  -- 2. `letmemLiteral saltBytes` & `letmemUninit 8#64`
  refine ⟨by decide, fun saltPtr hwrap_salt hdisj_salt => ?_⟩
  refine ⟨by decide, fun scratchPtr scratchInit hsz_sc hwrap_sc hdisj_sc => ?_⟩
  -- 3. `letfn addSalt` (live branch on `ndShift`: FastInterp takes `then`, refInterp takes `else`)
  refine ⟨fun m (x, ()) Q =>
      loadBytes m saltPtr 8 = some saltBytes.data.toList ∧ Q m (x + 7#64),
    ?_, ?_⟩
  · rintro m ⟨x, ⟨⟩⟩ Q ⟨hsalt, hQ⟩
    wlm_mem
    refine ⟨ofBytes saltBytes.data.toList, by simp [loadInt, hsalt],
      .ifnz (fun _ => ?_) (fun _ => ?_)⟩
    · wlm_let; rw [salt_ofBytes]; exact .ret hQ
    · wlm_let; rw [salt_ofBytes, BitVec.add_comm]; exact .ret hQ
  -- 4. `letfn entry`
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
    have hlt_iff : ∀ n : Nat, n < 2 ^ 64 → (BitVec.ofNat 64 n < 8#64 ↔ n < 8) := fun n hn => by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; rfl
    wlm_let; refine .ifnz (fun h1 => ?_) (fun h1 => ?_)
    · exact .ret (hpost m 0#64 (by
        rw [ite_eq_left (Or.inl ((hlt_iff _ (by omega)).mp (flag_ne_zero.mp h1)))]
        exact ⟨rfl, rfl⟩))
    · have h1' : ¬ b₁.size < 8 := fun h => (flag_eq_zero.mp h1) ((hlt_iff _ (by omega)).mpr h)
      wlm_let; refine .ifnz (fun h2 => ?_) (fun h2 => ?_)
      · exact .ret (hpost m 0#64 (by
          rw [ite_eq_left (Or.inr (Or.inl ((hlt_iff _ (by omega)).mp (flag_ne_zero.mp h2))))]
          exact ⟨rfl, rfl⟩))
      · have h2' : ¬ b₂.size < 8 := fun h => (flag_eq_zero.mp h2) ((hlt_iff _ (by omega)).mpr h)
        wlm_let; refine .ifnz (fun h3 => ?_) (fun h3 => ?_)
        · exact .ret (hpost m 0#64 (by
            rw [ite_eq_left (Or.inr (Or.inr ((hlt_iff _ (by omega)).mp (flag_ne_zero.mp h3))))]
            exact ⟨rfl, rfl⟩))
        · have h3' : ¬ b₃.size < 8 := fun h => (flag_eq_zero.mp h3) ((hlt_iff _ (by omega)).mpr h)
          have hnot_lt : ¬ (b₁.size < 8 ∨ b₂.size < 8 ∨ b₃.size < 8) := by omega
          -- Load `w₁`, `w₂`, call `addSalt`, store/reload `scratchPtr`
          wlm_mem
          refine ⟨ofBytes (b₁.data.toList.take 8),
            by simp [loadInt, loadBytes_take hb1 (k := 8) (by omega)], ?_⟩
          wlm_mem
          refine ⟨ofBytes (b₂.data.toList.take 8),
            by simp [loadInt, loadBytes_take hb2 (k := 8) (by omega)], ?_⟩
          let w₁ := readWord64 b₁
          let w₂ := readWord64 b₂
          refine .call (Q' := fun m' r => m = m' ∧ r = w₁ + 7#64) ⟨hsalt, rfl, rfl⟩ ?_
          rintro _ _ ⟨rfl, rfl⟩
          wlm_mem
          refine ⟨⟨ofBytes sb, by simp [loadInt, hsc]⟩, ?_⟩
          let m_sc := storeInt m scratchPtr 8 (w₁ + 7#64).toInt
          have hsc' : loadBytes m_sc scratchPtr 8 = some (toBytes 8 (w₁ + 7#64).toInt) := by
            have h := loadBytes_storeBytes_prefix hsc (newBs := toBytes 8 (w₁ + 7#64).toInt)
              (by simp [toBytes_length]) (by decide)
            have hsb_len : sb.length = 8 := loadBytes_length hsc
            have hdrop : sb.drop (toBytes 8 (w₁ + 7#64).toInt).length = [] := by
              rw [toBytes_length, List.drop_eq_nil_iff]; omega
            rwa [hdrop, List.append_nil] at h
          wlm_mem
          refine ⟨ofBytes (toBytes 8 (w₁ + 7#64).toInt), by rw [loadInt, hsc']; rfl, ?_⟩
          rw [ofInt_ofBytes_toBytes 64 8 rfl (w₁ + 7#64)]
          -- 3-iteration loop adding `w₂` each round (arithmetic invariant)
          let acc3 := (((w₁ + 7#64) + w₂) + w₂) + w₂
          let I : Nat → Pre [.word, .word] := fun k m_c (cnt, acc, ()) =>
            m_c = m_sc ∧ k ≤ 3 ∧ cnt = BitVec.ofNat 64 k ∧ acc + BitVec.ofNat 64 k * w₂ = acc3
          let P_b : Pre [.word] := fun m_b (acc, ()) => m_b = m_sc ∧ acc = acc3
          have hinit_acc : (w₁ + 7#64) + 3#64 * w₂ = acc3 := by
            change (w₁ + 7#64) + (1#64 + 1#64 + 1#64) * w₂ = _
            simp only [acc3, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]
          refine Body.Wp.loop_measure I P_b (n := 3) ⟨rfl, Nat.le_refl 3, rfl, hinit_acc⟩ ?_ ?_
          · rintro k m_c ⟨cnt, acc, ⟨⟩⟩ ⟨rfl, hk, rfl, hacc⟩
            cases k with
            | zero =>
              refine .ifnz (fun h => absurd rfl h) (fun _ => .goto ⟨rfl, ?_⟩)
              simpa using hacc
            | succ k' =>
              have hne : BitVec.ofNat 64 (k' + 1) ≠ 0#64 := fun h => by
                have := congrArg BitVec.toNat h
                simp [Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at this
              refine .ifnz (fun _ => ?_) (fun h => absurd h hne)
              wlm_let; wlm_let
              refine .goto ⟨k', by omega, rfl, by omega, ?_, ?_⟩
              · rw [BitVec.ofNat_add, BitVec.add_assoc,
                  show BitVec.ofNat 64 1 + (-1#64) = 0#64 from rfl, BitVec.add_zero]
              · rw [← hacc, BitVec.ofNat_add, BitVec.add_mul,
                  show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.one_mul, BitVec.add_assoc]
                exact congrArg (acc + ·) (BitVec.add_comm _ _)
          · rintro m_b ⟨acc, ⟨⟩⟩ ⟨rfl, rfl⟩
            have hsc_len : (toBytes 8 (w₁ + 7#64).toInt).length ≤
                scratchInit.data.toList.length := by
              rw [toBytes_length, Array.length_toList]; change 8 ≤ scratchInit.size
              rw [hsz_sc]; decide
            have hb1_sc : loadBytes m_sc a₁ b₁.size = some b₁.data.toList :=
              loadBytes_storeBytes_disjoint hb1 fun i hi =>
                not_mem_prefix_atBytes hsc_len (hd1_sc i hi)
            have hb2_sc : loadBytes m_sc a₂ b₂.size = some b₂.data.toList :=
              loadBytes_storeBytes_disjoint hb2 fun i hi =>
                not_mem_prefix_atBytes hsc_len (hd2_sc i hi)
            have hb3_sc : loadBytes m_sc a₃ b₃.size = some b₃.data.toList :=
              loadBytes_storeBytes_disjoint hb3 fun i hi =>
                not_mem_prefix_atBytes hsc_len (hd3_sc i hi)
            wlm_mem
            refine ⟨⟨ofBytes (b₃.data.toList.take 8),
              by simp [loadInt, loadBytes_take hb3_sc (k := 8) (by omega)]⟩, ?_⟩
            let m_fin := storeInt m_sc a₃ 8 acc3.toInt
            have ha3_len : (toBytes 8 acc3.toInt).length ≤ b₃.data.toList.length := by
              rw [toBytes_length, Array.length_toList]; change 8 ≤ b₃.size; omega
            refine .ret (hpost m_fin acc3 ?_)
            rw [ite_eq_right hnot_lt]
            refine ⟨loadBytes_storeBytes_disjoint hb1_sc fun i hi =>
                not_mem_prefix_atBytes ha3_len (hd1_3 i hi),
              loadBytes_storeBytes_disjoint hb2_sc fun i hi =>
                not_mem_prefix_atBytes ha3_len (hd2_3 i hi),
              ?_, rfl⟩
            have h := loadBytes_storeBytes_prefix hb3_sc (newBs := toBytes 8 acc3.toInt)
              (by rw [toBytes_length]; omega) (by omega)
            rw [toBytes_length] at h
            simpa only [m_fin, storeInt, writeWord64, List.toList_toArray] using h
  -- 5. `export_` and 3-ByteArray `CallSpec` obligation
  have hsalt_sz : saltBytes.size = 8 := rfl
  refine ⟨by rw [hsalt_sz]; exact hfit, ?_⟩
  dsimp only [AdjoinBytes, AdjoinAt]
  intro a₁ _ hd1 a₂ _ hd2 a₃ _ hd3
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
  have hload_ba : ∀ (bs : ByteArray) (a : BitVec 64), bs.size ≤ 2 ^ 64 →
      loadBytes (atBytes bs.data.toList a) a bs.size = some bs.data.toList := fun bs a h => by
    have hl : bs.data.toList.length = bs.size := Array.length_toList
    rw [← hl]; exact loadBytes_atBytes bs.data.toList a (by omega)
  have hsalt_load : loadBytes m5 saltPtr 8 = some saltBytes.data.toList :=
    loadBytes_union_left m4 b3M hd3 _ _ (loadBytes_union_left m3 b2M hd2 _ _
      (loadBytes_union_left m2 b1M hd1 _ _ (loadBytes_union_left m1 scM hdisj_sc _ _
        (loadBytes_union_right ∅ saltM _ _ (hload_ba saltBytes saltPtr (by decide))))))
  have hsc_load : loadBytes m5 scratchPtr 8 = some scratchInit.data.toList :=
    loadBytes_union_left m4 b3M hd3 _ _ (loadBytes_union_left m3 b2M hd2 _ _
      (loadBytes_union_left m2 b1M hd1 _ _
        (loadBytes_union_right m1 scM _ _
          (by simpa [hsz_sc] using hload_ba scratchInit scratchPtr (by omega)))))
  have hb1_load : loadBytes m5 a₁ bs₁.size = some bs₁.data.toList :=
    loadBytes_union_left m4 b3M hd3 _ _ (loadBytes_union_left m3 b2M hd2 _ _
      (loadBytes_union_right m2 b1M _ _ (hload_ba bs₁ a₁ (by omega))))
  have hb2_load : loadBytes m5 a₂ bs₂.size = some bs₂.data.toList :=
    loadBytes_union_left m4 b3M hd3 _ _
      (loadBytes_union_right m3 b2M _ _ (hload_ba bs₂ a₂ (by omega)))
  have hb3_load : loadBytes m5 a₃ bs₃.size = some bs₃.data.toList :=
    loadBytes_union_right m4 b3M _ _ (hload_ba bs₃ a₃ (by omega))
  have h1_d := inter_subset_left hd1
  have h2_d := inter_subset_left hd2
  have h2_d1 := inter_subset_left h2_d.1
  have h3_d := inter_subset_left hd3
  have h3_d1 := inter_subset_left h3_d.1
  have h3_d2 := inter_subset_left h3_d1.1
  have hd_sym : ∀ {p q : Mem 64}, p.inter q = ∅ → q.inter p = ∅ := fun h => by
    simpa only [eq_empty_iff_forall_not_mem, inter_eq, mem_inter_iff, and_comm] using h
  have hmem_ba : ∀ {bs : ByteArray} {a : BitVec 64} {i}, i < bs.size →
      a + BitVec.ofNat 64 i ∈ atBytes bs.data.toList a := fun hi =>
    (mem_atBytes_iff _ _ _).mpr ⟨_, by rw [Array.length_toList]; exact hi, rfl⟩
  refine ⟨bs₁, bs₂, bs₃, rfl, rfl, rfl, hfit, hsalt_load, ⟨scratchInit.data.toList, hsc_load⟩,
    hb1_load, hb2_load, hb3_load,
    fun _ hi => not_mem_of_inter_empty (hd_sym h1_d.2) (hmem_ba hi),
    fun _ hi => not_mem_of_inter_empty (hd_sym h2_d1.2) (hmem_ba hi),
    fun _ hi => not_mem_of_inter_empty (hd_sym h3_d2.2) (hmem_ba hi),
    fun _ hi => not_mem_of_inter_empty h3_d1.2 (hmem_ba hi),
    fun _ hi => not_mem_of_inter_empty h3_d.2 (hmem_ba hi), ?_⟩
  intro m' val hpost
  by_cases hlt : bs₁.size < 8 ∨ bs₂.size < 8 ∨ bs₃.size < 8
  · rw [ite_eq_left hlt] at hpost; obtain ⟨rfl, rfl⟩ := hpost
    exact ⟨bs₁, bs₂, bs₃, hb1_load, hb2_load, hb3_load, by simp [demoExpected, hlt]⟩
  · rw [ite_eq_right hlt] at hpost; obtain ⟨hr1, hr2, hr3, rfl⟩ := hpost
    exact ⟨bs₁, bs₂, writeWord64 bs₃ _, hr1, hr2, hr3, by simp [demoExpected, hlt]⟩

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
