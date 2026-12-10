module

public import LeanQbe.T.Arm64.IselVecLemmas1
import LeanQbe.T.Arm64.NeonLemmas

/-!
# AArch64 NEON Vector Target Verification — Part 2

* Exact type classification (`v4i32`, `v2i64`, `v2i32`) and pure 128-bit `BitVec` semantic bridges
  for `VADD`/`VSUB`, `VBIT2`/`VMVN`, uniform-splat `SHL_I`/`USHR_I`/3-insn `rotr`, 1-insn
  `EXT_16B` dword rotations (`0x39`/`0x4E`/`0x93`/`0xE4`), full 256-imm `BSL_16B` `blendw`, and
  `mkpair`/`unpair` pack-unpack bridges.
* Single-instruction `armDirFallsTo` lemmas and generic `armEmitVBin3_wp` / `armEmitVUnarySeq_wp` /
  `armEmitBlendw_wp` / `armEmitMkpair_spec` / `armEmitUnpair_spec` combinators.
* `armVop_spec`, `armVop_noLab`, and certified `armVecSpec : VecTarget`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T
open LeanQbe.T.Arm64.Neon

/-! ## 1. Type Classification & Pure 128-Bit `BitVec` Bridges -/

section BitVecBridges

theorem armIsI32Vec_size_pos {t : Ty} (h : armIsI32Vec t = true) : 32 ≤ t.size := by
  induction t with
  | bool | float _ => simp [armIsI32Vec] at h
  | bits n =>
    by_cases hn : n = 32
    · subst hn; decide
    · simp [armIsI32Vec, hn] at h
  | pair a b iha _ =>
    simp only [armIsI32Vec, Bool.and_eq_true, beq_iff_eq] at h
    have := iha h.2; simp only [Ty.size]; omega

theorem armIsI64Vec_size_pos {t : Ty} (h : armIsI64Vec t = true) : 64 ≤ t.size := by
  induction t with
  | bool | float _ => simp [armIsI64Vec] at h
  | bits n =>
    by_cases hn : n = 64
    · subst hn; decide
    · simp [armIsI64Vec, hn] at h
  | pair a b iha _ =>
    simp only [armIsI64Vec, Bool.and_eq_true, beq_iff_eq] at h
    have := iha h.2; simp only [Ty.size]; omega

theorem armIsI32Vec_64_eq {t : Ty} (hi : armIsI32Vec t = true) (hsz : t.size = 64) :
    t = .pair i32 i32 := by
  cases t with
  | bool | float _ => simp [armIsI32Vec] at hi
  | bits n =>
    by_cases hn : n = 32
    · subst hn; simp [Ty.size] at hsz
    · simp [armIsI32Vec, hn] at hi
  | pair a b =>
    simp only [armIsI32Vec, Bool.and_eq_true, beq_iff_eq] at hi
    rcases hi with ⟨rfl, ha⟩
    have ha32 : a.size = 32 := by simp only [Ty.size] at hsz; omega
    cases a with
    | bool | float _ => simp [armIsI32Vec] at ha
    | bits n =>
      by_cases hn : n = 32
      · subst hn; rfl
      · simp [armIsI32Vec, hn] at ha
    | pair c d =>
      simp only [armIsI32Vec, Bool.and_eq_true, beq_iff_eq] at ha
      have := armIsI32Vec_size_pos ha.2; simp only [Ty.size, ← ha.1] at ha32; omega

theorem armIsI32Vec_128_eq {t : Ty} (hi : armIsI32Vec t = true) (hsz : t.size = 128) :
    t = v4i32 := by
  cases t with
  | bool | float _ => simp [armIsI32Vec] at hi
  | bits n =>
    by_cases hn : n = 32
    · subst hn; simp [Ty.size] at hsz
    · simp [armIsI32Vec, hn] at hi
  | pair a b =>
    simp only [armIsI32Vec, Bool.and_eq_true, beq_iff_eq] at hi
    rcases hi with ⟨rfl, ha⟩
    have ha64 := armIsI32Vec_64_eq ha (by simp only [Ty.size] at hsz; omega)
    rw [ha64]

theorem armIsI64Vec_128_eq {t : Ty} (hi : armIsI64Vec t = true) (hsz : t.size = 128) :
    t = .pair i64 i64 := by
  cases t with
  | bool | float _ => simp [armIsI64Vec] at hi
  | bits n =>
    by_cases hn : n = 64
    · subst hn; simp [Ty.size] at hsz
    · simp [armIsI64Vec, hn] at hi
  | pair a b =>
    simp only [armIsI64Vec, Bool.and_eq_true, beq_iff_eq] at hi
    rcases hi with ⟨rfl, ha⟩
    have ha64 : a.size = 64 := by simp only [Ty.size] at hsz; omega
    cases a with
    | bool | float _ => simp [armIsI64Vec] at ha
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rfl
      · simp [armIsI64Vec, hn] at ha
    | pair c d =>
      simp only [armIsI64Vec, Bool.and_eq_true, beq_iff_eq] at ha
      have := armIsI64Vec_size_pos ha.2; simp only [Ty.size, ← ha.1] at ha64; omega

theorem armIsBridgeSubVec_eq {t : Ty} (hb : armIsBridgeSubVec t = true) :
    t = .pair i32 i32 := by
  cases t with
  | bool | bits _ | float _ => simp [armIsBridgeSubVec] at hb
  | pair a b =>
    simp only [armIsBridgeSubVec, Bool.and_eq_true, beq_iff_eq] at hb
    exact armIsI32Vec_64_eq hb.1 hb.2

theorem armArrOf128_spec {t : Ty} {arr : NeonArr} (h : armArrOf128? t = some arr) :
    match arr with
    | .v4s => t = v4i32
    | .v2d => t = .pair i64 i64 := by
  dsimp only [armArrOf128?] at h
  split at h
  · rename_i h32
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h32
    exact armIsI32Vec_128_eq h32.1 h32.2
  · split at h
    · rename_i h64
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h64
      exact armIsI64Vec_128_eq h64.1 h64.2
    · cases h

theorem armIs128Vec_cases {t : Ty} (h : armIs128Vec t = true) :
    t = v4i32 ∨ t = .pair i64 i64 := by
  cases t with
  | bool | bits _ | float _ => simp [armIs128Vec] at h
  | pair a b =>
    simp only [armIs128Vec, armIsVecBits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.1 with h32 | h64
    · exact Or.inl (armIsI32Vec_128_eq h32 h.2)
    · exact Or.inr (armIsI64Vec_128_eq h64 h.2)

private theorem armUniformI32Splat_v4i32 {cb : Val v4i32} {cnt : Nat}
    (h : armUniformI32Splat? v4i32 cb = some cnt) :
    cnt < 32 ∧ cb.1.1.toNat % 32 = cnt ∧ cb.1.2.toNat % 32 = cnt ∧
      cb.2.1.toNat % 32 = cnt ∧ cb.2.2.toNat % 32 = cnt := by
  have hpair : ∀ {x : Ty} {p : Val (.pair x x)} {k : Nat},
      armUniformI32Splat? (.pair x x) p = some k →
      armUniformI32Splat? x p.1 = some k ∧ armUniformI32Splat? x p.2 = some k := by
    intro x p k hp
    simp only [armUniformI32Splat?, Bind.bind, Option.bind_eq_some_iff] at hp
    obtain ⟨c1, h1, c2, h2, h3⟩ := hp
    by_cases he : c1 = c2
    · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h3
      subst h3; exact ⟨h1, h2⟩
    · simp [beq_eq_false_iff_ne.mpr he] at h3
  obtain ⟨h1, h2⟩ := hpair h
  obtain ⟨h00, h01⟩ := hpair h1
  obtain ⟨h10, h11⟩ := hpair h2
  simp only [armUniformI32Splat?, Option.some.injEq] at h00 h01 h10 h11
  exact ⟨by omega, h00, h01, h10, h11⟩

private theorem armUniformI64Splat_v2i64 {cb : Val (.pair i64 i64)} {cnt : Nat}
    (h : armUniformI64Splat? (.pair i64 i64) cb = some cnt) :
    cnt < 64 ∧ cb.1.toNat % 64 = cnt ∧ cb.2.toNat % 64 = cnt := by
  simp only [armUniformI64Splat?, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨c1, rfl, c2, rfl, h3⟩ := h
  by_cases he : cb.1.toNat % 64 = cb.2.toNat % 64
  · simp only [he, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h3
    subst h3; exact ⟨by omega, he, rfl⟩
  · simp [beq_eq_false_iff_ne.mpr he] at h3

theorem armUniformShiftSplat_spec {t : Ty} {cb : Val t} {arr : NeonArr} {cnt : Nat}
    (h : armUniformShiftSplat? t cb = some (arr, cnt)) :
    match arr with
    | .v4s => ∃ ht : t = v4i32, cnt < 32 ∧ armUniformI32Splat? v4i32 (ht ▸ cb) = some cnt
    | .v2d => ∃ ht : t = .pair i64 i64, cnt < 64 ∧
        armUniformI64Splat? (.pair i64 i64) (ht ▸ cb) = some cnt := by
  dsimp only [armUniformShiftSplat?] at h
  split at h
  · rename_i h32
    simp only [Bool.and_eq_true, beq_iff_eq] at h32
    have ht := armIsI32Vec_128_eq h32.1 h32.2
    subst ht
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨c, hc, rfl, rfl⟩ := h
    exact ⟨rfl, (armUniformI32Splat_v4i32 hc).1, hc⟩
  · split at h
    · rename_i h64
      simp only [Bool.and_eq_true, beq_iff_eq] at h64
      have ht := armIsI64Vec_128_eq h64.1 h64.2
      subst ht
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨c, hc, rfl, rfl⟩ := h
      exact ⟨rfl, (armUniformI64Splat_v2i64 hc).1, hc⟩
    · cases h

private theorem bvOfLanes_eq (w c : Nat) (f : Nat → BitVec c) :
    bvOfLanes w c f = BitVec.ofLanes w c f := rfl

private theorem bvLane_eq {w : Nat} (c i : Nat) (v : BitVec w) :
    bvLane c i v = v.lane c i := rfl

private theorem take64_eq_setWidth_l2 {w : Nat} (x : BitVec w) :
    x.take 64 = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, show i < 64 from hi]

private theorem lane32_v4i32 (x : Val v4i32) :
    (toBits v4i32 x).lane 32 0 = x.1.1 ∧ (toBits v4i32 x).lane 32 1 = x.1.2 ∧
    (toBits v4i32 x).lane 32 2 = x.2.1 ∧ (toBits v4i32 x).lane 32 3 = x.2.2 := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.lane, toBits, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.getLsbD_append, show i < 32 from hi, decide_true, Bool.true_and]
    grind

private theorem lane64_v2i64 (x : Val (.pair i64 i64)) :
    (toBits (.pair i64 i64) x).lane 64 0 = x.1 ∧ (toBits (.pair i64 i64) x).lane 64 1 = x.2 := by
  rcases x with ⟨x0, x1⟩
  refine ⟨?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.lane, toBits, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.getLsbD_append, show i < 64 from hi, decide_true, Bool.true_and]
    grind

private theorem ofLanes_v4i32 (f : Nat → BitVec 32) :
    BitVec.ofLanes 128 32 f = toBits v4i32 ((f 0, f 1), (f 2, f 3)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ofLanes f (by decide) (by decide) i hi]
  have hq : i / 32 = 0 ∨ i / 32 = 1 ∨ i / 32 = 2 ∨ i / 32 = 3 := by omega
  rcases hq with h | h | h | h <;>
    simp only [toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append, h] <;> grind

private theorem ofLanes_v2i64 (f : Nat → BitVec 64) :
    BitVec.ofLanes 128 64 f = toBits (.pair i64 i64) (f 0, f 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ofLanes f (by decide) (by decide) i hi]
  have hq : i / 64 = 0 ∨ i / 64 = 1 := by omega
  rcases hq with h | h <;>
    simp only [toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append, h] <;> grind

private theorem ofLanes_v4i32_bin (op : BitVec 32 → BitVec 32 → BitVec 32)
    (a b : Val v4i32) :
    (BitVec.ofLanes 128 32 fun i => op ((toBits v4i32 a).lane 32 i) ((toBits v4i32 b).lane 32 i)) =
      toBits v4i32 ((op a.1.1 b.1.1, op a.1.2 b.1.2), (op a.2.1 b.2.1, op a.2.2 b.2.2)) := by
  rw [ofLanes_v4i32]
  have ⟨ha0, ha1, ha2, ha3⟩ := lane32_v4i32 a
  have ⟨hb0, hb1, hb2, hb3⟩ := lane32_v4i32 b
  rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]

private theorem ofLanes_v2i64_bin (op : BitVec 64 → BitVec 64 → BitVec 64)
    (a b : Val (.pair i64 i64)) :
    (BitVec.ofLanes 128 64 fun i =>
        op ((toBits (.pair i64 i64) a).lane 64 i) ((toBits (.pair i64 i64) b).lane 64 i)) =
      toBits (.pair i64 i64) (op a.1 b.1, op a.2 b.2) := by
  rw [ofLanes_v2i64]
  have ⟨ha0, ha1⟩ := lane64_v2i64 a
  have ⟨hb0, hb1⟩ := lane64_v2i64 b
  rw [ha0, ha1, hb0, hb1]

private theorem ofLanes_v4i32_un (op : BitVec 32 → BitVec 32) (a : Val v4i32) :
    (BitVec.ofLanes 128 32 fun i => op ((toBits v4i32 a).lane 32 i)) =
      toBits v4i32 ((op a.1.1, op a.1.2), (op a.2.1, op a.2.2)) := by
  rw [ofLanes_v4i32]
  have ⟨ha0, ha1, ha2, ha3⟩ := lane32_v4i32 a
  rw [ha0, ha1, ha2, ha3]

private theorem ofLanes_v2i64_un (op : BitVec 64 → BitVec 64) (a : Val (.pair i64 i64)) :
    (BitVec.ofLanes 128 64 fun i => op ((toBits (.pair i64 i64) a).lane 64 i)) =
      toBits (.pair i64 i64) (op a.1, op a.2) := by
  rw [ofLanes_v2i64]
  have ⟨ha0, ha1⟩ := lane64_v2i64 a
  rw [ha0, ha1]

private theorem toBits_lift2_bitwise_128
    (op : ∀ {n}, BitVec n → BitVec n → BitVec n) (opb : Bool → Bool → Bool)
    (hop : ∀ {n} (u v : BitVec n) i, i < n →
      (op u v).getLsbD i = opb (u.getLsbD i) (v.getLsbD i))
    {t : Ty} (ht : armIs128Vec t = true) (g : Bool → Bool → Bool) (a b : Val t) :
    toBits t (lift2 op g t a b) = op (toBits t a) (toBits t b) := by
  rcases armIs128Vec_cases ht with rfl | rfl
  · rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi128 : i < 128 := hi
    rw [hop _ _ i hi]
    simp only [lift2, toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    change (if i < 64 then _ else _) = opb (if i < 64 then _ else _) (if i < 64 then _ else _)
    by_cases h64 : i < 64
    · simp only [h64, ↓reduceIte]
      change (if i < 32 then _ else _) = opb (if i < 32 then _ else _) (if i < 32 then _ else _)
      by_cases h32 : i < 32
      · simp only [h32, ↓reduceIte]; exact hop _ _ i h32
      · simp only [h32, ↓reduceIte]; exact hop _ _ (i - 32) (by omega)
    · simp only [h64, ↓reduceIte]
      change (if i - 64 < 32 then _ else _) =
        opb (if i - 64 < 32 then _ else _) (if i - 64 < 32 then _ else _)
      by_cases h96 : i - 64 < 32
      · simp only [h96, ↓reduceIte]; exact hop _ _ (i - 64) h96
      · simp only [h96, ↓reduceIte]; exact hop _ _ (i - 64 - 32) (by omega)
  · rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi128 : i < 128 := hi
    rw [hop _ _ i hi]
    simp only [lift2, toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    change (if i < 64 then _ else _) = opb (if i < 64 then _ else _) (if i < 64 then _ else _)
    by_cases h64 : i < 64
    · simp only [h64, ↓reduceIte]; exact hop _ _ i h64
    · simp only [h64, ↓reduceIte]; exact hop _ _ (i - 64) (by omega)

private theorem toBits_lift1_not_128 {t : Ty} (ht : armIs128Vec t = true)
    (g : Bool → Bool) (a : Val t) :
    toBits t (lift1 (~~~ ·) g t a) = ~~~(toBits t a) := by
  rcases armIs128Vec_cases ht with rfl | rfl
  · rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi128 : i < 128 := hi
    simp only [lift1, toBits, v4i32, Ty.vec, Ty.size, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_not, hi128, decide_true, Bool.true_and]
    by_cases h64 : i < 64
    · by_cases h32 : i < 32 <;> simp [h64, h32, show ¬i < 32 → i - 32 < 32 by omega]
    · by_cases h96 : i - 64 < 32
      · simp [h64, h96]
      · simp [h64, h96, show i - 64 - 32 < 32 by omega]
  · rcases a with ⟨a0, a1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi128 : i < 128 := hi
    simp only [lift1, toBits, Ty.size, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_not, hi128, decide_true, Bool.true_and]
    by_cases h64 : i < 64
    · simp [h64]
    · simp [h64, show i - 64 < 64 by omega]

private theorem rotr_eq_shl_or_ushr {w : Nat} (x : BitVec w) (cnt : Nat)
    (_h1 : 1 ≤ cnt) (h2 : cnt < w) :
    (x <<< (w - cnt)) ||| (x >>> cnt) = x.rotateRight cnt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_rotateRight, show i < w from hi, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt h2]
  by_cases hlt : i < w - cnt
  · simp [hlt]
  · have hus : x.getLsbD (cnt + i) = false := BitVec.getLsbD_of_ge x _ (by omega)
    simp [hlt, hus]

private theorem ofLanes_or_128 {c : Nat} (hpos : 0 < c) (hdvd : c ∣ 128)
    (f g : Nat → BitVec c) :
    BitVec.ofLanes 128 c f ||| BitVec.ofLanes 128 c g =
      BitVec.ofLanes 128 c (fun i => f i ||| g i) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, getLsbD_ofLanes _ hpos hdvd i hi]

/-- Operational helper matching `NeonOp.EXT_16B` semantics. -/
@[expose] def neonExt16b (a b : BitVec 128) (imm4 : Nat) : BitVec 128 :=
  BitVec.ofLanes 128 8 fun i =>
    if i + imm4 < 16 then a.lane 8 (i + imm4) else b.lane 8 (i + imm4 - 16)

private theorem ext16b_self_eq_shufd (a : BitVec 128) (k : Nat) (imm : BitVec 8)
    (hk : k < 4)
    (himm : ∀ d, d < 4 → (imm.toNat >>> (2 * d)) % 4 = (d + k) % 4) :
    neonExt16b a a (4 * k) = shuffleDwords a imm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [neonExt16b, shuffleDwords]
  rw [bvOfLanes_eq, getLsbD_ofLanes (c := 8) _ (by decide) (by decide) i hi,
    getLsbD_ofLanes (c := 32) _ (by decide) (by decide) i hi, bvLane_eq]
  have hd : i / 32 < 4 := by omega
  have hdiv : i / 32 / 4 = 0 := by omega
  have hmod : i / 32 % 4 = i / 32 := Nat.mod_eq_of_lt hd
  rw [hdiv, hmod, himm (i / 32) hd, getLsbD_lane (c := 32) _ _ _ (Nat.mod_lt i (by decide))]
  have hbyte : i / 8 = 4 * (i / 32) + (i % 32) / 8 := by omega
  have hbit : i % 8 = (i % 32) % 8 := by omega
  by_cases hlt : i / 8 + 4 * k < 16
  · simp only [hlt, ↓reduceIte]
    rw [getLsbD_lane (c := 8) _ _ _ (Nat.mod_lt i (by decide))]
    have hidx : 8 * (i / 8 + 4 * k) + i % 8 = 32 * (4 * 0 + (i / 32 + k) % 4) + i % 32 := by
      have : i / 32 + k < 4 := by omega
      rw [Nat.mod_eq_of_lt this]; omega
    rw [hidx]
  · simp only [hlt, ↓reduceIte]
    rw [getLsbD_lane (c := 8) _ _ _ (Nat.mod_lt i (by decide))]
    have hidx : 8 * (i / 8 + 4 * k - 16) + i % 8 = 32 * (4 * 0 + (i / 32 + k) % 4) + i % 32 := by
      have hrem : (i % 32) / 8 < 4 := by omega
      have hge4 : 4 ≤ i / 32 + k := by omega
      have hlt8 : i / 32 + k < 8 := by omega
      have hmod4 : (i / 32 + k) % 4 = i / 32 + k - 4 := by omega
      have hdiv8 : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
      have hdiv32 : 32 * (i / 32) + i % 32 = i := Nat.div_add_mod i 32
      rw [hmod4]; omega
    rw [hidx]

private theorem ext16b_4_eq_shufd_0x39 (a : BitVec 128) :
    neonExt16b a a 4 = shuffleDwords a 0x39#8 :=
  ext16b_self_eq_shufd a 1 0x39#8 (by decide) fun d hd => by
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem ext16b_8_eq_shufd_0x4E (a : BitVec 128) :
    neonExt16b a a 8 = shuffleDwords a 0x4E#8 :=
  ext16b_self_eq_shufd a 2 0x4E#8 (by decide) fun d hd => by
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem ext16b_12_eq_shufd_0x93 (a : BitVec 128) :
    neonExt16b a a 12 = shuffleDwords a 0x93#8 :=
  ext16b_self_eq_shufd a 3 0x93#8 (by decide) fun d hd => by
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem shufd_0xE4_self (a : BitVec 128) :
    a = shuffleDwords a 0xE4#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [shuffleDwords]
  rw [bvOfLanes_eq, getLsbD_ofLanes (c := 32) _ (by decide) (by decide) i hi,
    bvLane_eq, getLsbD_lane (c := 32) _ _ _ (Nat.mod_lt i (by decide))]
  have hsel : 4 * (i / 32 / 4) + (0xE4#8 : BitVec 8).toNat >>> (2 * (i / 32 % 4)) % 4 = i / 32 := by
    rcases (show i / 32 = 0 ∨ i / 32 = 1 ∨ i / 32 = 2 ∨ i / 32 = 3 by omega) with h | h | h | h <;>
      (rw [h]; decide)
  rw [hsel]; congr 1; omega

private theorem bsl_blendwMask_eq (a b : BitVec 128) (imm : BitVec 8) :
    (b &&& armBlendwMask128 imm) ||| (a &&& ~~~(armBlendwMask128 imm)) = blendWords a b imm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [armBlendwMask128, blendWords]
  rw [bvOfLanes_eq]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    show i < 128 from hi, decide_true, Bool.true_and]
  rw [getLsbD_ofLanes (c := 16) _ (by decide) (by decide) i hi,
    getLsbD_ofLanes (c := 16) _ (by decide) (by decide) i hi]
  have hm : i % 16 < 16 := Nat.mod_lt i (by decide)
  cases hbit : imm.getLsbD (i / 16 % 8) with
  | true =>
    have h1 : (0xFFFF#16 : BitVec 16).getLsbD (i % 16) = true := by
      change (BitVec.allOnes 16).getLsbD (i % 16) = true
      rw [BitVec.getLsbD_allOnes]; simp [hm]
    simp only [↓reduceIte, h1, Bool.and_true, Bool.not_true, Bool.and_false, Bool.or_false,
      bvLane_eq, getLsbD_lane (c := 16) _ _ _ hm]
    congr 1; omega
  | false =>
    have h0 : (0x0000#16 : BitVec 16).getLsbD (i % 16) = false := by simp
    simp only [Bool.false_eq_true, ↓reduceIte, h0, Bool.and_false, Bool.not_false,
      Bool.and_true, Bool.false_or, bvLane_eq, getLsbD_lane (c := 16) _ _ _ hm]
    congr 1; omega

private theorem ext16b_8_lo64 (hi64 lo64 : BitVec 64) :
    (neonExt16b (hi64 ++ lo64) (hi64 ++ lo64) 8).setWidth 64 = hi64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [neonExt16b]
  rw [BitVec.getLsbD_setWidth, getLsbD_ofLanes (c := 8) _ (by decide) (by decide) i (by omega)]
  have hlt : i / 8 + 8 < 16 := by omega
  simp only [show i < 64 from hi, decide_true, Bool.true_and, hlt, ↓reduceIte]
  rw [getLsbD_lane (c := 8) _ _ _ (Nat.mod_lt i (by decide)), BitVec.getLsbD_append]
  have hge : ¬(8 * (i / 8 + 8) + i % 8 < 64) := by omega
  have hsub : 8 * (i / 8 + 8) + i % 8 - 64 = i := by omega
  simp [hge, hsub]

private theorem mkpair32_orr_lsl32 (a b : BitVec 32) :
    (a.setWidth 64 ||| (b.setWidth 64 <<< 32)) = toBits (.pair i32 i32) (a, b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [toBits, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, show i < 64 from hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      BitVec.getLsbD_of_ge a i (by omega)]

private theorem lane32_v2i32_0 (a b : BitVec 32) (x : BitVec 128)
    (hx : x.setWidth 64 = toBits (.pair i32 i32) (a, b)) :
    x.lane 32 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h := congrArg (fun bv => bv.getLsbD i) hx
  simp only [BitVec.getLsbD_setWidth, toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    show i < 64 by omega, show i < 32 from hi, decide_true, Bool.true_and, ↓reduceIte] at h
  simp [BitVec.lane, show i < 32 from hi, h]

private theorem lane32_v2i32_1 (a b : BitVec 32) (x : BitVec 128)
    (hx : x.setWidth 64 = toBits (.pair i32 i32) (a, b)) :
    x.lane 32 1 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h := congrArg (fun bv => bv.getLsbD (32 + i)) hx
  simp only [BitVec.getLsbD_setWidth, toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, decide_true, Bool.true_and,
    ↓reduceIte, show 32 + i - 32 = i by omega] at h
  simp [BitVec.lane, show i < 32 from hi, h]

end BitVecBridges

/-! ## 2. Single-Instruction NEON `armDirFallsTo` Lemmas -/

section SingleIns

theorem armNeon_vadd_fallsTo (arr : NeonArr) (vd vn vm : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.VADD arr vd vn vm)) s
      (· = wrV s vd (BitVec.ofLanes 128 arr.laneBits fun i =>
        (s.vregs.get128 vn).lane arr.laneBits i + (s.vregs.get128 vm).lane arr.laneBits i)) := by
  intro _ p next jmp P hk; simp only [t_step_simp, NeonOp.interp]; exact hk _ rfl

theorem armNeon_vsub_fallsTo (arr : NeonArr) (vd vn vm : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.VSUB arr vd vn vm)) s
      (· = wrV s vd (BitVec.ofLanes 128 arr.laneBits fun i =>
        (s.vregs.get128 vn).lane arr.laneBits i - (s.vregs.get128 vm).lane arr.laneBits i)) := by
  intro _ p next jmp P hk; simp only [t_step_simp, NeonOp.interp]; exact hk _ rfl

theorem armNeon_vbit2_fallsTo (bop : NeonBit2) (vd vn vm : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.VBIT2 bop vd vn vm)) s
      (· = wrV s vd (match bop with
        | .and => s.vregs.get128 vn &&& s.vregs.get128 vm
        | .orr => s.vregs.get128 vn ||| s.vregs.get128 vm
        | .eor => s.vregs.get128 vn ^^^ s.vregs.get128 vm)) := by
  intro _ p next jmp P hk; simp only [t_step_simp, NeonOp.interp]; exact hk _ rfl

theorem armNeon_vmvn_fallsTo (vd vn : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.VMVN vd vn)) s
      (· = wrV s vd (~~~(s.vregs.get128 vn))) := by
  intro _ p next jmp P hk; simp only [t_step_simp, NeonOp.interp]; exact hk _ rfl

private theorem armNeon_mov_fallsTo (vd vn : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.VBIT2 .orr vd vn vn)) s
      (· = wrV s vd (s.vregs.get128 vn)) := by
  intro _ p next jmp P hk
  exact armNeon_orr_fallsTo vd vn vn s p next jmp P fun s' hs' =>
    hk s' (by rwa [BitVec.or_self] at hs')

theorem armNeon_shlI_fallsTo (arr : NeonArr) (vd vn : VReg) (sh : Nat)
    (hsh : sh < arr.laneBits) (s : MachineData) :
    armDirFallsTo (armNeonD (.SHL_I arr vd vn sh)) s
      (· = wrV s vd (BitVec.ofLanes 128 arr.laneBits fun i =>
        (s.vregs.get128 vn).lane arr.laneBits i <<< sh)) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, NeonOp.interp, hsh, ↓reduceIte]
  exact hk _ rfl

theorem armNeon_ushrI_fallsTo (arr : NeonArr) (vd vn : VReg) (sh : Nat)
    (h1 : 1 ≤ sh) (h2 : sh ≤ arr.laneBits) (s : MachineData) :
    armDirFallsTo (armNeonD (.USHR_I arr vd vn sh)) s
      (· = wrV s vd (BitVec.ofLanes 128 arr.laneBits fun i =>
        (s.vregs.get128 vn).lane arr.laneBits i >>> sh)) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, NeonOp.interp, h1, h2, and_self, ↓reduceIte]
  exact hk _ rfl

theorem armNeon_ext16b_fallsTo (vd vn vm : VReg) (imm4 : Nat) (himm : imm4 < 16)
    (s : MachineData) :
    armDirFallsTo (armNeonD (.EXT_16B vd vn vm imm4)) s
      (· = wrV s vd (neonExt16b (s.vregs.get128 vn) (s.vregs.get128 vm) imm4)) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, NeonOp.interp, himm, ↓reduceIte]
  exact hk _ rfl

theorem armNeon_bsl16b_fallsTo (vd vn vm : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.BSL_16B vd vn vm)) s
      (· = wrV s vd ((s.vregs.get128 vn &&& s.vregs.get128 vd) |||
        (s.vregs.get128 vm &&& ~~~(s.vregs.get128 vd)))) := by
  intro _ p next jmp P hk; simp only [t_step_simp, NeonOp.interp]; exact hk _ rfl

theorem armNeon_zip12d_fallsTo (vd vn vm : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.ZIP1_2D vd vn vm)) s
      (· = wrV s vd ((s.vregs.get128 vm).take 64 ++ (s.vregs.get128 vn).take 64)) := by
  intro _ p next jmp P hk; simp only [t_step_simp, NeonOp.interp]; exact hk _ rfl

theorem armNeon_fmovXD_fallsTo (xd : XReg) (vn : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.FMOV_X_D (zr xd .W64) vn)) s
      (· = wr s xd ((s.vregs.get128 vn).take 64)) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, NeonOp.interp, MachineData.setRegOrZr, Reg64s.setRegOrZr,
    Reg64s.setRegOrZr64]
  exact hk _ rfl

theorem armNeon_umovWS_fallsTo (xd : XReg) (vn : VReg) (idx : Nat) (hidx : idx < 4)
    (s : MachineData) :
    armDirFallsTo (armNeonD (.UMOV_W_S (zr xd .W32) vn idx)) s
      (· = wr s xd (((s.vregs.get128 vn).lane 32 idx).setWidth 64)) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, NeonOp.interp, hidx, ↓reduceIte, MachineData.setRegOrZr,
    Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  exact hk _ rfl

theorem armNeon_umovXD1_fallsTo (xd : XReg) (vn : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.UMOV_X_D1 (zr xd .W64) vn)) s
      (· = wr s xd ((s.vregs.get128 vn).lane 64 1)) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, NeonOp.interp, MachineData.setRegOrZr, Reg64s.setRegOrZr,
    Reg64s.setRegOrZr64]
  exact hk _ rfl

private theorem armOrrW32_zext_fallsTo (rd rs : XReg) (s : MachineData) :
    armDirFallsTo (.instr (armIselInsI (w := .W32) (.ORR_s (zr rd .W32) (xzr .W32) (sh rs)))) s
      (· = wr s rd (((s.regs.getXReg rs).toBitVec.setWidth 32).setWidth 64)) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
    BitVec.zero_or, RegWidth.bits, MemWidth.bits]
  exact hk _ rfl

private theorem armOrr64_lsl32_fallsTo (s : MachineData) :
    armDirFallsTo (.instr (armIselInsI (w := .W64) (.ORR_s (zr .X16 .W64) (zr .X16 .W64)
      { reg := zr .X17 .W64, amount := 32, shift := .LSL }))) s
      (· = wr s .X16 ((s.regs.getXReg .X16).toBitVec |||
        ((s.regs.getXReg .X17).toBitVec <<< 32))) := by
  intro _ p next jmp P hk
  simp only [t_step_simp]
  exact hk _ rfl

/-- Exact postcondition of `armVmovi64Ins`: modifies ONLY `.X16` and `vd`, preserving all other
GPRs, all other `VReg`s (including scratch), `dmem`, and `status`. -/
private theorem armVmovi64_exact_wp [Host] (vd : VReg) (lo : BitVec 64) (s : MachineData) :
    _root_.Program.wp (emitClean (armVmovi64Ins vd lo))
      (fun b' => b' = wrV (wr s .X16 lo) vd (lo.setWidth 128))
      (fun _ _ => False) s := by
  dsimp only [armVmovi64Ins]
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append (armMovImm_wp .X16 lo s) ?_
  rintro b1 rfl
  refine armWp_mono (armDirFallsTo_wp (armNeon_fmovDX_fallsTo vd .X16 _)) ?_
  rintro b2 rfl
  simp [wrV]

/-- Exact postcondition of `armVmovi128Ins`: modifies ONLY `.X16` and `vd`, preserving all other
`VReg`s (including `.V30`/`.V31`), `dmem`, and `status`. -/
private theorem armVmovi128_exact_wp [Host] (vd : VReg) (c : BitVec 128) (s : MachineData) :
    _root_.Program.wp (emitClean (armVmovi128Ins vd c))
      (fun b' => b'.dmem = s.dmem ∧ b'.status = s.status ∧
        (∀ r, r ≠ .reg .X16 → get b' r = get s r) ∧
        (∀ vr, vr ≠ vd → b'.vregs.get128 vr = s.vregs.get128 vr) ∧
        b'.vregs.get128 vd = c)
      (fun _ _ => False) s := by
  have hsplit : c.extractLsb' 64 64 ++ c.extractLsb' 0 64 = c := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h64 : i < 64
    · simp [h64, show i < 128 from hi]
    · simp [h64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
  have hzero : c.extractLsb' 64 64 = 0#64 → (c.extractLsb' 0 64).setWidth 128 = c := by
    intro hz
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, show i < 128 from hi, decide_true, Bool.true_and,
      BitVec.getLsbD_extractLsb', Nat.zero_add]
    by_cases h64 : i < 64
    · simp only [h64, decide_true, Bool.true_and]
    · simp only [h64, decide_false, Bool.false_and]
      have hbit := congrArg (fun bv => bv.getLsbD (i - 64)) hz
      simp only [BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, decide_true, Bool.true_and,
        show 64 + (i - 64) = i by omega, BitVec.getLsbD_zero] at hbit
      exact hbit.symm
  have hlo64 : ((c.extractLsb' 0 64).setWidth 128).extractLsb' 0 64 = c.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [show (i : Nat) < 64 from hi, show (i : Nat) < 128 by omega]
  dsimp only [armVmovi128Ins]
  by_cases hz : (c.extractLsb' 64 64 == 0#64) = true
  · simp only [hz, ↓reduceIte, emitClean_append, emitClean_cons, emitClean_nil]
    refine armWp_append (armMovImm_wp .X16 (c.extractLsb' 0 64) s) ?_
    rintro b1 rfl
    refine armWp_mono (armDirFallsTo_wp (armNeon_fmovDX_fallsTo vd .X16 _)) ?_
    rintro b2 rfl
    refine ⟨rfl, rfl, fun r hr => get_wr_of_ne s .X16 _ r hr,
      fun vr hvr => RegVs.get128_set128_of_ne _ _ _ _ hvr.symm, ?_⟩
    simp [RegVs.get128_set128_same, hzero (beq_iff_eq.mp hz)]
  · have hzf : (c.extractLsb' 64 64 == 0#64) = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : (c.extractLsb' 64 64 == c.extractLsb' 0 64) = true
    · simp only [heq, ↓reduceIte, emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armMovImm_wp .X16 (c.extractLsb' 0 64) s) ?_
      rintro b1 rfl
      refine arm_wp_step_dir (armNeon_fmovDX_fallsTo vd .X16 _) ?_
      rintro b2 rfl
      refine armWp_mono (armDirFallsTo_wp (armNeon_insD1X_fallsTo vd .X16 _)) ?_
      rintro b3 rfl
      refine ⟨rfl, rfl, fun r hr => get_wr_of_ne s .X16 _ r hr,
        fun vr hvr => by
          rw [RegVs.get128_set128_of_ne _ _ _ _ hvr.symm,
            RegVs.get128_set128_of_ne _ _ _ _ hvr.symm], ?_⟩
      simp only [RegVs.get128_set128_same, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, hlo64]
      rw [show c.extractLsb' 0 64 ++ c.extractLsb' 0 64 =
        c.extractLsb' 64 64 ++ c.extractLsb' 0 64 by rw [beq_iff_eq.mp heq], hsplit]
    · have heqf : (c.extractLsb' 64 64 == c.extractLsb' 0 64) = false := Bool.eq_false_iff.mpr heq
      simp only [heqf, Bool.false_eq_true, ↓reduceIte, emitClean_append, emitClean_cons,
        emitClean_nil, List.append_assoc, List.singleton_append]
      refine armWp_append (armMovImm_wp .X16 (c.extractLsb' 0 64) s) ?_
      rintro b1 rfl
      refine arm_wp_step_dir (armNeon_fmovDX_fallsTo vd .X16 _) ?_
      rintro b2 rfl
      refine armWp_append (armMovImm_wp .X16 (c.extractLsb' 64 64) _) ?_
      rintro b3 rfl
      refine armWp_mono (armDirFallsTo_wp (armNeon_insD1X_fallsTo vd .X16 _)) ?_
      rintro b4 rfl
      refine ⟨rfl, rfl,
        fun r hr => by
          change get (wr (wrV (wr s .X16 _) vd _) .X16 _) r = get s r
          rw [get_wr_of_ne _ .X16 _ r hr]
          exact get_wr_of_ne s .X16 _ r hr,
        fun vr hvr => by
          rw [RegVs.get128_set128_of_ne _ _ _ _ hvr.symm,
            RegVs.get128_set128_of_ne _ _ _ _ hvr.symm], ?_⟩
      simp only [RegVs.get128_set128_same, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, hlo64, hsplit]

end SingleIns

/-! ## 3. Generic Combinators & `mkpair`/`unpair` Soundness -/

section Combinators

private theorem xreg_beq_true {a b : XReg} (h : a = b) : (a == b) = true := by
  subst h; cases a <;> rfl

private theorem xreg_eq_of_beq {a b : XReg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem xreg_beq_false {a b : XReg} (h : a ≠ b) : (a == b) = false := by
  cases he : (a == b) with
  | false => rfl
  | true => exact absurd (xreg_eq_of_beq he) h

private theorem vreg_beq_true {a b : VReg} (h : a = b) : (a == b) = true := by
  subst h; cases a <;> rfl

private theorem vreg_eq_of_beq {a b : VReg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem vreg_beq_false {a b : VReg} (h : a ≠ b) : (a == b) = false := by
  cases he : (a == b) with
  | false => rfl
  | true => exact absurd (vreg_eq_of_beq he) h

private theorem vreg_ne_of_bne {a b : VReg} (h : (a != b) = true) : a ≠ b :=
  fun e => by rw [bne, vreg_beq_true e] at h; cases h

/-- Local transparent step frame matching `ArmVecStepFrame` (opaque outside Part 1). -/
private abbrev NeonStepFrame (vd : VReg) (s s' : MachineData) : Prop :=
  s'.dmem = s.dmem ∧ s'.status = s.status ∧
  (∀ r, r ∉ armScratch → get s' r = get s r) ∧
  (∀ vr, vr ≠ vd → vr ∉ armVecScratch → s'.vregs.get128 vr = s.vregs.get128 vr)

private theorem NeonStepFrame.refl (vd : VReg) (s : MachineData) : NeonStepFrame vd s s :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem NeonStepFrame.trans {vd : VReg} {s₁ s₂ s₃ : MachineData}
    (h1 : NeonStepFrame vd s₁ s₂) (h2 : NeonStepFrame vd s₂ s₃) :
    NeonStepFrame vd s₁ s₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
   fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
   fun vr h1d h2s => (h2.2.2.2 vr h1d h2s).trans (h1.2.2.2 vr h1d h2s)⟩

private theorem NeonStepFrame.of_wr_x16 (vd : VReg) (s : MachineData) (v : BitVec 64) :
    NeonStepFrame vd s (wr s .X16 v) :=
  ⟨rfl, rfl,
   fun r hr => get_wr_of_ne s .X16 v r (ne_of_not_mem_armScratch hr).1,
   fun _ _ _ => rfl⟩

private theorem NeonStepFrame.of_wrV (vd d : VReg) (s : MachineData) (v : BitVec 128)
    (hd : d = vd ∨ d ∈ armVecScratch) :
    NeonStepFrame vd s (wrV s d v) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun vr h1 h2 => by
    have hne : d ≠ vr := by rcases hd with rfl | hm <;> intro e <;> subst e <;> contradiction
    exact RegVs.get128_set128_of_ne _ _ _ _ hne⟩

private theorem NeonStepFrame.toFrame {vd : VReg} {s : ArmNeonMData} {b' : MachineData}
    (h : NeonStepFrame vd s.base b') :
    armNeonMach.Frame armCondReads s ⟨b', s.hi⟩ armScratch (vd :: armVecScratch) FlagMask.none :=
  armNeonFrame_upd_base h.2.2.1
    (fun vr hvr => by rw [List.mem_cons, not_or] at hvr; exact h.2.2.2 vr hvr.1 hvr.2)
    h.2.1

private theorem armNeon_vecHolds_get128 {s : ArmNeonMData} {t : Ty} (ht : t.size = 128)
    {vr : VReg} {v : Val t} (hh : armNeonMach.PArgHolds s t (.vec vr) v) :
    s.base.vregs.get128 vr = (toBits t v).cast ht := by
  have h1 := hh.2
  dsimp only [armNeonMach] at h1
  rw [bv_append_setWidth_le (by omega)] at h1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h2 := congrArg (fun bv => bv.getLsbD i) h1
  simp only [BitVec.getLsbD_setWidth, show i < t.size by omega, decide_true, Bool.true_and] at h2
  rw [BitVec.getLsbD_cast, ← h2]

private theorem armNeon_vecHolds_get64 {s : ArmNeonMData} {t : Ty} (ht : t.size = 64)
    {vr : VReg} {v : Val t} (hh : armNeonMach.PArgHolds s t (.vec vr) v) :
    (s.base.vregs.get128 vr).take 64 = (toBits t v).cast ht := by
  have h1 := hh.2
  dsimp only [armNeonMach] at h1
  rw [bv_append_setWidth_le (by omega)] at h1
  rw [take64_eq_setWidth_l2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h2 := congrArg (fun bv => bv.getLsbD i) h1
  simp only [BitVec.getLsbD_setWidth, show i < t.size by omega, decide_true, Bool.true_and] at h2
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, show i < 64 from hi, decide_true,
    Bool.true_and, ← h2]

private theorem armVecOp128_fallsTo {h : Host} {k : Nat} {t : Ty} (ht : t.size = 128)
    {vd : VReg} {c : List Instr} {out : Val t} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hp : P (out, ()))
    (hwp : ∀ [Host], _root_.Program.wp (emitClean c)
      (fun b' => NeonStepFrame vd s.base b' ∧ b'.vregs.get128 vd = (toBits t out).cast ht)
      (fun _ _ => False) s.base) :
    armNeonMach.FallsTo armCondReads h k (emitClean c)
      (tupDstGprs (V := VReg) (C := ArmCond) (ts := [t]) (.vec vd, ()) ++ armScratch)
      (tupDstVecs (R := Reg) (C := ArmCond) (ts := [t]) (.vec vd, ()) ++ armVecScratch)
      maskNone s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') (.vec vd, ()) rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  simp only [tupDstGprs, tupDstVecs, tupFlatMap, PDst.gprs, PDst.vecs, List.nil_append,
    List.singleton_append]
  refine armNeonFallsTo_of_wp (emitClean_noWideSentinel c) fun {_} =>
    armWp_mono (@hwp _) ?_
  rintro b' ⟨hfr, hvd⟩
  refine ⟨⟨⟨(out, ()), hp, .cons ⟨by omega, ?_⟩ .nil⟩, hfr.1⟩, hfr.toFrame⟩
  dsimp only [armNeonMach]
  rw [bv_append_setWidth_le (by omega), hvd]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [show i < t.size from hi]

private theorem stepFrame_of_vmovi128 {vd d : VReg} {s b' : MachineData}
    (hd : d = vd ∨ d ∈ armVecScratch)
    (h : b'.dmem = s.dmem ∧ b'.status = s.status ∧
      (∀ r, r ≠ .reg .X16 → get b' r = get s r) ∧
      (∀ vr, vr ≠ d → b'.vregs.get128 vr = s.vregs.get128 vr)) :
    NeonStepFrame vd s b' :=
  ⟨h.1, h.2.1, fun r hr => h.2.2.1 r (ne_of_not_mem_armScratch hr).1,
   fun vr h1 h2 =>
     h.2.2.2 vr (by rcases hd with rfl | hm <;> intro e <;> subst e <;> contradiction)⟩

private theorem setWidth_128_eq_cast {t : Ty} (ht : t.size = 128) (v : Val t) :
    (toBits t v).setWidth 128 = (toBits t v).cast ht := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast]
  simp [show i < 128 from hi]

private theorem armEmitVBin3_wp [Host] {t : Ty} (ht : t.size = 128) {vd : VReg}
    {pa pb : PArg Reg VReg ArmCond t} {va vb : Val t} {c : List Instr}
    {emit : VReg → VReg → VReg → Instr} {f : BitVec 128 → BitVec 128 → BitVec 128}
    {s : ArmNeonMData}
    (hemit : ∀ d a b st, armDirFallsTo (.instr (emit d a b)) st
      (· = wrV st d (f (st.vregs.get128 a) (st.vregs.get128 b))))
    (hc : armEmitVBin3Ins t vd pa pb emit = some c)
    (hpaV : ∀ vr ∈ pa.vecs, vr ∉ armVecScratch)
    (hpbV : ∀ vr ∈ pb.vecs, vr ∉ armVecScratch)
    (hha : armNeonMach.PArgHolds s t pa va) (hhb : armNeonMach.PArgHolds s t pb vb) :
    _root_.Program.wp (emitClean c)
      (fun b' => NeonStepFrame vd s.base b' ∧
        b'.vregs.get128 vd = f ((toBits t va).cast ht) ((toBits t vb).cast ht))
      (fun _ _ => False) s.base := by
  have hsw := setWidth_128_eq_cast ht
  cases pa with
  | gpr _ | flag _ => dsimp only [armEmitVBin3Ins] at hc; cases hc
  | vec r1 =>
    have hr1 := ne_of_not_mem_armVecScratch (hpaV r1 List.mem_cons_self)
    have hv1 := armNeon_vecHolds_get128 ht hha
    cases pb with
    | gpr _ | flag _ => dsimp only [armEmitVBin3Ins] at hc; cases hc
    | vec r2 =>
      dsimp only [armEmitVBin3Ins] at hc; simp only [Option.some.injEq] at hc; subst hc
      have hv2 := armNeon_vecHolds_get128 ht hhb
      refine armWp_mono (armDirFallsTo_wp (hemit vd r1 r2 s.base)) ?_
      rintro b' rfl
      exact ⟨NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl), by
        simp [RegVs.get128_set128_same, hv1, hv2]⟩
    | imm cb =>
      rcases hhb with rfl
      dsimp only [armEmitVBin3Ins] at hc; simp only [Option.some.injEq] at hc; subst hc
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armVmovi128_exact_wp .V30 ((toBits t cb).setWidth 128) s.base) ?_
      rintro b1 ⟨hd1, hs1, hg1, hv1', h30⟩
      have hf1 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
        ⟨hd1, hs1, hg1, hv1'⟩
      refine armWp_mono (armDirFallsTo_wp (hemit vd r1 .V30 b1)) ?_
      rintro b' rfl
      refine ⟨hf1.trans (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
      simp [RegVs.get128_set128_same, hv1' r1 hr1.1, hv1, h30, hsw]
  | imm ca =>
    rcases hha with rfl
    cases pb with
    | gpr _ | flag _ => dsimp only [armEmitVBin3Ins] at hc; cases hc
    | vec r2 =>
      have hr2 := ne_of_not_mem_armVecScratch (hpbV r2 List.mem_cons_self)
      have hv2 := armNeon_vecHolds_get128 ht hhb
      dsimp only [armEmitVBin3Ins] at hc; simp only [Option.some.injEq] at hc; subst hc
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armVmovi128_exact_wp .V30 ((toBits t ca).setWidth 128) s.base) ?_
      rintro b1 ⟨hd1, hs1, hg1, hv1', h30⟩
      have hf1 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
        ⟨hd1, hs1, hg1, hv1'⟩
      refine armWp_mono (armDirFallsTo_wp (hemit vd .V30 r2 b1)) ?_
      rintro b' rfl
      refine ⟨hf1.trans (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
      simp [RegVs.get128_set128_same, hv1' r2 hr2.1, hv2, h30, hsw]
    | imm cb =>
      rcases hhb with rfl
      dsimp only [armEmitVBin3Ins] at hc; simp only [Option.some.injEq] at hc; subst hc
      simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
      refine armWp_append (armVmovi128_exact_wp .V30 ((toBits t ca).setWidth 128) s.base) ?_
      rintro b1 ⟨hd1, hs1, hg1, hv1', h30⟩
      have hf1 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
        ⟨hd1, hs1, hg1, hv1'⟩
      refine armWp_append (armVmovi128_exact_wp .V31 ((toBits t cb).setWidth 128) b1) ?_
      rintro b2 ⟨hd2, hs2, hg2, hv2', h31⟩
      have hf2 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
        ⟨hd2, hs2, hg2, hv2'⟩
      refine armWp_mono (armDirFallsTo_wp (hemit vd .V30 .V31 b2)) ?_
      rintro b' rfl
      refine ⟨(hf1.trans hf2).trans (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
      simp [RegVs.get128_set128_same, hv2' .V30 (by decide), h30, h31, hsw]

private theorem armEmitVUnarySeq_wp [Host] {t : Ty} (ht : t.size = 128) {vd : VReg}
    {pa : PArg Reg VReg ArmCond t} {va : Val t} {c : List Instr}
    {emit : VReg → VReg → List Instr} {f : BitVec 128 → BitVec 128}
    {s : ArmNeonMData}
    (hemit : ∀ d a st, d ∉ armVecScratch → a ≠ .V30 →
      _root_.Program.wp (emitClean (emit d a))
        (fun b' => NeonStepFrame d st b' ∧ b'.vregs.get128 d = f (st.vregs.get128 a))
        (fun _ _ => False) st)
    (hc : armEmitVUnarySeqIns t vd pa emit = some c)
    (hvd : vd ∉ armVecScratch)
    (hpaV : ∀ vr ∈ pa.vecs, vr ∉ armVecScratch)
    (hha : armNeonMach.PArgHolds s t pa va) :
    _root_.Program.wp (emitClean c)
      (fun b' => NeonStepFrame vd s.base b' ∧
        b'.vregs.get128 vd = f ((toBits t va).cast ht))
      (fun _ _ => False) s.base := by
  have hsw := setWidth_128_eq_cast ht va
  cases pa with
  | gpr _ | flag _ => dsimp only [armEmitVUnarySeqIns] at hc; cases hc
  | vec r1 =>
    have hr1 := ne_of_not_mem_armVecScratch (hpaV r1 List.mem_cons_self)
    have hv1 := armNeon_vecHolds_get128 ht hha
    dsimp only [armEmitVUnarySeqIns] at hc; simp only [Option.some.injEq] at hc; subst hc
    refine armWp_mono (hemit vd r1 s.base hvd hr1.1) ?_
    rintro b' ⟨hfr, hval⟩; exact ⟨hfr, by rw [hval, hv1]⟩
  | imm ca =>
    rcases hha with rfl
    dsimp only [armEmitVUnarySeqIns] at hc; simp only [Option.some.injEq] at hc; subst hc
    rw [emitClean_append]
    refine armWp_append (armVmovi128_exact_wp .V31 ((toBits t ca).setWidth 128) s.base) ?_
    rintro b1 ⟨hd1, hs1, hg1, hv1', h31⟩
    have hf1 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
      ⟨hd1, hs1, hg1, hv1'⟩
    refine armWp_mono (hemit vd .V31 b1 hvd (by decide)) ?_
    rintro b' ⟨hfr2, hval⟩
    exact ⟨hf1.trans hfr2, by rw [hval, h31, hsw]⟩

private theorem armEmitSingleUnary_wp [Host] {d a : VReg} {ins : Instr}
    {f : BitVec 128 → BitVec 128} {st : MachineData}
    (h : armDirFallsTo (.instr ins) st (· = wrV st d (f (st.vregs.get128 a)))) :
    _root_.Program.wp (emitClean [ins])
      (fun b' => NeonStepFrame d st b' ∧ b'.vregs.get128 d = f (st.vregs.get128 a))
      (fun _ _ => False) st := by
  simp only [emitClean_cons, emitClean_nil]
  refine armWp_mono (armDirFallsTo_wp h) ?_
  rintro b' rfl
  exact ⟨NeonStepFrame.of_wrV d d _ _ (Or.inl rfl), RegVs.get128_set128_same ..⟩

private theorem armEmitBlendw_wp [Host] {t : Ty} (ht : t.size = 128) {vd : VReg} {imm : BitVec 8}
    {pa pb : PArg Reg VReg ArmCond t} {va vb : Val t} {c : List Instr} {s : ArmNeonMData}
    (hc : armEmitBlendwIns t vd imm pa pb = some c)
    (hpaV : ∀ vr ∈ pa.vecs, vr ∉ armVecScratch)
    (hpbV : ∀ vr ∈ pb.vecs, vr ∉ armVecScratch)
    (hha : armNeonMach.PArgHolds s t pa va) (hhb : armNeonMach.PArgHolds s t pb vb) :
    _root_.Program.wp (emitClean c)
      (fun b' => NeonStepFrame vd s.base b' ∧
        b'.vregs.get128 vd = blendWords ((toBits t va).cast ht) ((toBits t vb).cast ht) imm)
      (fun _ _ => False) s.base := by
  have hsw := setWidth_128_eq_cast ht
  cases pa with
  | gpr _ | flag _ => dsimp only [armEmitBlendwIns] at hc; cases hc
  | vec r1 =>
    have hr1 := ne_of_not_mem_armVecScratch (hpaV r1 List.mem_cons_self)
    have hv1 := armNeon_vecHolds_get128 ht hha
    cases pb with
    | gpr _ | flag _ => dsimp only [armEmitBlendwIns] at hc; cases hc
    | vec r2 =>
      have hr2 := ne_of_not_mem_armVecScratch (hpbV r2 List.mem_cons_self)
      have hv2 := armNeon_vecHolds_get128 ht hhb
      dsimp only [armEmitBlendwIns] at hc
      split at hc
      · rename_i hne
        simp only [Option.some.injEq] at hc; subst hc
        have hne1 : vd ≠ r1 := vreg_ne_of_bne (Bool.and_eq_true_iff.mp hne).1
        have hne2 : vd ≠ r2 := vreg_ne_of_bne (Bool.and_eq_true_iff.mp hne).2
        rw [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armVmovi128_exact_wp vd (armBlendwMask128 imm) s.base) ?_
        rintro b1 ⟨hd1, hs1, hg1, hv1', hvd1⟩
        have hf1 := stepFrame_of_vmovi128 (vd := vd) (Or.inl rfl) ⟨hd1, hs1, hg1, hv1'⟩
        refine armWp_mono (armDirFallsTo_wp (armNeon_bsl16b_fallsTo vd r2 r1 b1)) ?_
        rintro b' rfl
        refine ⟨hf1.trans (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
        rw [RegVs.get128_set128_same, hvd1, hv1' r1 hne1.symm, hv1' r2 hne2.symm, hv1, hv2,
          bsl_blendwMask_eq]
      · simp only [Option.some.injEq] at hc; subst hc
        rw [emitClean_append, emitClean_cons, emitClean_cons, emitClean_nil]
        refine armWp_append (armVmovi128_exact_wp .V30 (armBlendwMask128 imm) s.base) ?_
        rintro b1 ⟨hd1, hs1, hg1, hv1', h30⟩
        have hf1 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
          ⟨hd1, hs1, hg1, hv1'⟩
        refine arm_wp_step_dir (armNeon_bsl16b_fallsTo .V30 r2 r1 b1) ?_
        rintro b2 rfl
        refine armWp_mono (armDirFallsTo_wp (armNeon_vbit2_fallsTo .orr vd .V30 .V30 _)) ?_
        rintro b' rfl
        refine ⟨(hf1.trans (NeonStepFrame.of_wrV vd .V30 _ _
          (Or.inr (by simp [armVecScratch])))).trans (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)),
          ?_⟩
        simp only [RegVs.get128_set128_same, BitVec.or_self, h30, hv1' r1 hr1.1, hv1' r2 hr2.1,
          hv1, hv2, bsl_blendwMask_eq]
    | imm cb =>
      rcases hhb with rfl
      dsimp only [armEmitBlendwIns] at hc; simp only [Option.some.injEq] at hc; subst hc
      simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
      refine armWp_append (armVmovi128_exact_wp .V31 ((toBits t cb).setWidth 128) s.base) ?_
      rintro b1 ⟨hd1, hs1, hg1, hv1', h31⟩
      have hf1 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
        ⟨hd1, hs1, hg1, hv1'⟩
      refine armWp_append (armVmovi128_exact_wp .V30 (armBlendwMask128 imm) b1) ?_
      rintro b2 ⟨hd2, hs2, hg2, hv2', h30⟩
      have hf2 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
        ⟨hd2, hs2, hg2, hv2'⟩
      refine arm_wp_step_dir (armNeon_bsl16b_fallsTo .V30 .V31 r1 b2) ?_
      rintro b3 rfl
      refine armWp_mono (armDirFallsTo_wp (armNeon_vbit2_fallsTo .orr vd .V30 .V30 _)) ?_
      rintro b' rfl
      refine ⟨((hf1.trans hf2).trans (NeonStepFrame.of_wrV vd .V30 _ _
        (Or.inr (by simp [armVecScratch])))).trans (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)),
        ?_⟩
      simp only [RegVs.get128_set128_same, BitVec.or_self, h30, hv2' .V31 (by decide), h31,
        hv2' r1 hr1.1, hv1' r1 hr1.2, hv1, hsw, bsl_blendwMask_eq]
  | imm ca =>
    rcases hha with rfl
    cases pb with
    | gpr _ | flag _ => dsimp only [armEmitBlendwIns] at hc; cases hc
    | vec r2 =>
      have hr2 := ne_of_not_mem_armVecScratch (hpbV r2 List.mem_cons_self)
      have hv2 := armNeon_vecHolds_get128 ht hhb
      dsimp only [armEmitBlendwIns] at hc; simp only [Option.some.injEq] at hc; subst hc
      simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
      refine armWp_append (armVmovi128_exact_wp .V31 ((toBits t ca).setWidth 128) s.base) ?_
      rintro b1 ⟨hd1, hs1, hg1, hv1', h31⟩
      have hf1 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
        ⟨hd1, hs1, hg1, hv1'⟩
      refine armWp_append (armVmovi128_exact_wp .V30 (armBlendwMask128 imm) b1) ?_
      rintro b2 ⟨hd2, hs2, hg2, hv2', h30⟩
      have hf2 := stepFrame_of_vmovi128 (vd := vd) (Or.inr (by simp [armVecScratch]))
        ⟨hd2, hs2, hg2, hv2'⟩
      refine arm_wp_step_dir (armNeon_bsl16b_fallsTo .V30 r2 .V31 b2) ?_
      rintro b3 rfl
      refine armWp_mono (armDirFallsTo_wp (armNeon_vbit2_fallsTo .orr vd .V30 .V30 _)) ?_
      rintro b' rfl
      refine ⟨((hf1.trans hf2).trans (NeonStepFrame.of_wrV vd .V30 _ _
        (Or.inr (by simp [armVecScratch])))).trans (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)),
        ?_⟩
      simp only [RegVs.get128_set128_same, BitVec.or_self, h30, hv2' .V31 (by decide), h31,
        hv2' r2 hr2.1, hv1' r2 hr2.2, hv2, hsw, bsl_blendwMask_eq]
    | imm cb =>
      rcases hhb with rfl
      dsimp only [armEmitBlendwIns] at hc; simp only [Option.some.injEq] at hc; subst hc
      refine armWp_mono (armVmovi128_exact_wp vd _ s.base) ?_
      rintro b' ⟨hd1, hs1, hg1, hv1', hvd1⟩
      refine ⟨stepFrame_of_vmovi128 (vd := vd) (Or.inl rfl) ⟨hd1, hs1, hg1, hv1'⟩, ?_⟩
      rw [hvd1, hsw, hsw]

private theorem armLoadI32ToGpr_wp [Host] (rd : XReg) {pa : PArg Reg VReg ArmCond i32}
    {va : BitVec 32} {l : List Instr} {b : MachineData}
    (hl : armLoadI32ToGprIns rd pa = some l)
    (hg : ∀ r, pa = .gpr (.reg r) → (b.regs.getXReg r).toBitVec.setWidth 32 = va)
    (hi : ∀ c, pa = .imm c → c = va) :
    _root_.Program.wp (emitClean l) (· = wr b rd (va.setWidth 64)) (fun _ _ => False) b := by
  cases pa with
  | vec _ => dsimp only [armLoadI32ToGprIns] at hl; cases hl
  | imm c =>
    have hEq := hi c rfl; subst hEq
    dsimp only [armLoadI32ToGprIns] at hl; simp only [Option.some.injEq] at hl; subst hl
    exact armMovImm_wp rd (c.setWidth 64) b
  | gpr r =>
    cases r with
    | SP => dsimp only [armLoadI32ToGprIns] at hl; cases hl
    | reg rx =>
      dsimp only [armLoadI32ToGprIns] at hl; simp only [Option.some.injEq] at hl; subst hl
      simp only [emitClean_cons, emitClean_nil]
      refine armWp_mono (armDirFallsTo_wp (armOrrW32_zext_fallsTo rd rx b)) ?_
      rintro b' rfl
      rw [hg rx rfl]

private theorem armLoadI64ToGpr_wp [Host] (tmp : XReg) {pa : PArg Reg VReg ArmCond i64}
    {va : BitVec 64} {l : List Instr} {rx : XReg} {b : MachineData}
    (hl : armLoadI64ToGprIns tmp pa = some (l, rx))
    (hpa : ∀ r ∈ pa.gprs, r ∉ armScratch)
    (hg : ∀ r, pa = .gpr (.reg r) → (b.regs.getXReg r).toBitVec = va)
    (hi : ∀ c, pa = .imm c → c = va) :
    (rx = tmp ∨ .reg rx ∉ armScratch) ∧
    _root_.Program.wp (emitClean l)
      (fun b' => (b' = b ∨ b' = wr b tmp va) ∧ (b'.regs.getXReg rx).toBitVec = va)
      (fun _ _ => False) b := by
  cases pa with
  | vec _ => dsimp only [armLoadI64ToGprIns] at hl; cases hl
  | imm c =>
    have hEq := hi c rfl; subst hEq
    dsimp only [armLoadI64ToGprIns] at hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl⟩
    refine ⟨Or.inl rfl, armWp_mono (armMovImm_wp tmp c b) ?_⟩
    rintro b' rfl
    exact ⟨Or.inr rfl, by simp⟩
  | gpr r =>
    cases r with
    | SP => dsimp only [armLoadI64ToGprIns] at hl; cases hl
    | reg x =>
      dsimp only [armLoadI64ToGprIns] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      have hx : .reg x ∉ armScratch := hpa (.reg x) List.mem_cons_self
      exact ⟨Or.inr hx, armWp_nil ⟨Or.inl rfl, hg x rfl⟩⟩

/-- Clean case decomposition of `armEmitMkpairIns = some (c, clob)` into its 3 supported shapes. -/
private theorem armEmitMkpair_cases {a b : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [a, b]}
    {dsts : Tup (PDst Reg VReg ArmCond) [.pair a b]}
    {c : List Instr} {clob : FlagMask}
    (hc : armEmitMkpairIns pas dsts = some (c, clob)) :
    (∃ (ha : a = i32) (hb : b = i32) (vd : VReg) (la lb : List Instr),
      dsts = (.vec vd, ()) ∧ clob = maskNone ∧
      armLoadI32ToGprIns .X16 (ha ▸ pas.1) = some la ∧
      armLoadI32ToGprIns .X17 (hb ▸ pas.2.1) = some lb ∧
      c = la ++ lb ++
        [ armIselInsI (w := .W64) (.ORR_s (zr .X16 .W64) (zr .X16 .W64)
            { reg := zr .X17 .W64, amount := 32, shift := .LSL })
        , armNeonI (.FMOV_D_X vd (zr .X16 .W64)) ]) ∨
    (∃ (ha : a = i64) (hb : b = i64) (vd : VReg) (la lb : List Instr) (ra rb : XReg),
      dsts = (.vec vd, ()) ∧ clob = maskNone ∧
      armLoadI64ToGprIns .X16 (ha ▸ pas.1) = some (la, ra) ∧
      armLoadI64ToGprIns .X17 (hb ▸ pas.2.1) = some (lb, rb) ∧
      c = la ++ lb ++
        [ armNeonI (.FMOV_D_X vd (zr ra .W64))
        , armNeonI (.INS_D1_X vd (zr rb .W64)) ]) ∨
    (∃ (ha : a = .pair i32 i32) (hb : b = .pair i32 i32) (vd : VReg),
      dsts = (.vec vd, ()) ∧ clob = maskNone ∧
      match ha ▸ pas.1, hb ▸ pas.2.1 with
      | .vec va, .vec vb => c = [armNeonI (.ZIP1_2D vd va vb)]
      | .vec va, .imm cb =>
        c = armVmovi64Ins .V30 ((toBits (.pair i32 i32) cb).setWidth 64) ++
          [armNeonI (.ZIP1_2D vd va .V30)]
      | .imm ca, .vec vb =>
        c = armVmovi64Ins .V30 ((toBits (.pair i32 i32) ca).setWidth 64) ++
          [armNeonI (.ZIP1_2D vd .V30 vb)]
      | .imm ca, .imm cb =>
        c = armVmovi128Ins vd ((toBits (.pair i32 i32) cb).setWidth 64 ++
          (toBits (.pair i32 i32) ca).setWidth 64)
      | _, _ => False) := by
  unfold armEmitMkpairIns at hc
  split at hc
  · simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨la, hla, lb, hlb, rfl, rfl⟩ := hc
    exact Or.inl ⟨rfl, rfl, _, la, lb, rfl, rfl, hla, hlb, rfl⟩
  · simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨⟨la, ra⟩, hla, ⟨lb, rb⟩, hlb, rfl, rfl⟩ := hc
    exact Or.inr (Or.inl ⟨rfl, rfl, _, la, lb, ra, rb, rfl, rfl, hla, hlb, rfl⟩)
  · split at hc
    · rename_i vd pa pb _ _ hcond
      have haeq := armIsBridgeSubVec_eq hcond.2.1
      have hbeq : b = Ty.pair i32 i32 := hcond.1.symm.trans haeq
      subst haeq; subst hbeq
      right; right
      refine ⟨rfl, rfl, vd, rfl, ?_⟩
      cases pa <;> cases pb <;> simp only [Option.some.injEq, Prod.mk.injEq] at hc <;>
        first | (cases hc; done) | (rcases hc with ⟨h1, h2⟩; dsimp only; exact ⟨h2.symm, h1.symm⟩)
    · cases hc
  · cases hc

private theorem armEmitMkpair_spec {h : Host} {k : Nat} {a b : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [a, b]}
    {dsts : Tup (PDst Reg VReg ArmCond) [.pair a b]}
    {c : List Instr} {clob : FlagMask} {va : Val a} {vb : Val b}
    {P : Tup Val [.pair a b] → Prop} {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armEmitMkpairIns pas dsts = some (c, clob))
    (hpaG : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas (va, vb, ()))
    (hwp : P ((va, vb), ())) :
    armNeonMach.FallsTo armCondReads h k (emitClean c) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  rcases armEmitMkpair_cases hc with
    ⟨rfl, rfl, vd, la, lb, rfl, rfl, hla, hlb, rfl⟩ |
    ⟨rfl, rfl, vd, la, lb, ra, rb, rfl, rfl, hla, hlb, rfl⟩ |
    ⟨rfl, rfl, vd, rfl, rfl, hbr⟩
  · -- i32 × i32 → v2i32
    rcases pas with ⟨pa, pb, ⟨⟩⟩
    rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
    simp only [tupDstGprs, tupDstVecs, tupFlatMap, PDst.gprs, PDst.vecs,
      List.nil_append, List.singleton_append]
    refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) fun {_} => ?_
    simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
    refine armWp_append (armLoadI32ToGpr_wp .X16 hla
      (fun r hr => by subst hr; exact hha.2)
      (fun c hc' => by subst hc'; exact hha)) ?_
    rintro b1 rfl
    refine armWp_append (armLoadI32ToGpr_wp .X17 hlb
      (fun r hr => by
        subst hr
        have hne := (ne_of_not_mem_armScratch (hpaG (.reg r) (by simp [tupArgGprs, PArg.gprs]))).1
        have hwr := get_wr_of_ne s.base .X16 (va.setWidth 64) (.reg r) hne
        simpa [get, Reg64s.getRegOrSp64] using congrArg (BitVec.setWidth 32) hwr |>.trans hhb.2)
      (fun c hc' => by subst hc'; exact hhb)) ?_
    rintro b2 rfl
    refine arm_wp_step_dir (armOrr64_lsl32_fallsTo _) ?_
    rintro b3 rfl
    refine armWp_mono (armDirFallsTo_wp (armNeon_fmovDX_fallsTo vd .X16 _)) ?_
    rintro b4 rfl
    refine ⟨⟨⟨((va, vb), ()), hwp, .cons ⟨by decide, ?_⟩ .nil⟩, rfl⟩,
      armNeonFrame_upd_base
        (fun r hr => by
          have ⟨h16, h17⟩ := ne_of_not_mem_armScratch hr
          change get (wr (wr (wr s.base .X16 _) .X17 _) .X16 _) r = get s.base r
          rw [get_wr_of_ne _ _ _ _ h16, get_wr_of_ne _ _ _ _ h17, get_wr_of_ne _ _ _ _ h16])
        (fun vr hvr => by
          rw [List.mem_cons, not_or] at hvr
          exact RegVs.get128_set128_of_ne _ _ _ _ (Ne.symm hvr.1)) rfl⟩
    dsimp only [armNeonMach]
    rw [bv_append_setWidth_le (by decide), RegVs.get128_set128_same]
    simp only [Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _
      (by decide : XReg.X17 ≠ .X16), UInt64.toBitVec_ofBitVec]
    change BitVec.setWidth 64 (BitVec.setWidth 128 _) = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq]
    exact mkpair32_orr_lsl32 va vb
  · -- i64 × i64 → v2i64
    rcases pas with ⟨pa, pb, ⟨⟩⟩
    rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
    refine armVecOp128_fallsTo (t := .pair i64 i64) rfl hwp fun {_} => ?_
    simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
    have ⟨hra_ok, hwpa⟩ := armLoadI64ToGpr_wp (b := s.base) (va := va) .X16 hla
      (fun r hr => hpaG r (by simpa [tupArgGprs] using Or.inl hr))
      (fun r hr => by
        subst hr; simpa [armNeonMach, get, Reg64s.getRegOrSp64, BitVec.setWidth_eq] using hha.2)
      (fun c hc' => by subst hc'; exact hha)
    refine armWp_append hwpa ?_
    rintro b1 ⟨hb1, hra1⟩
    have ⟨_, hwpb⟩ := armLoadI64ToGpr_wp (b := b1) (va := vb) .X17 hlb
      (fun r hr => hpaG r (by simpa [tupArgGprs] using Or.inr hr))
      (fun r hr => by
        subst hr
        have hne := (ne_of_not_mem_armScratch (hpaG (.reg r) (by simp [tupArgGprs, PArg.gprs]))).1
        rcases hb1 with rfl | rfl
        · simpa [armNeonMach, get, Reg64s.getRegOrSp64, BitVec.setWidth_eq] using hhb.2
        · have hwr := get_wr_of_ne s.base .X16 va (.reg r) hne
          simpa [armNeonMach, get, Reg64s.getRegOrSp64, BitVec.setWidth_eq] using hwr.trans (by
            simpa [armNeonMach, get, Reg64s.getRegOrSp64, BitVec.setWidth_eq] using hhb.2))
      (fun c hc' => by subst hc'; exact hhb)
    refine armWp_append hwpb ?_
    rintro b2 ⟨hb2, hrb2⟩
    have hra2 : (b2.regs.getXReg ra).toBitVec = va := by
      have hne17 : XReg.X17 ≠ ra := by
        rcases hra_ok with rfl | hns
        · decide
        · intro e; subst e; exact hns (by simp [armScratch])
      rcases hb2 with rfl | rfl
      · exact hra1
      · simpa [wr, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne17] using hra1
    refine arm_wp_step_dir (armNeon_fmovDX_fallsTo vd ra b2) ?_
    rintro b3 rfl
    refine armWp_mono (armDirFallsTo_wp (armNeon_insD1X_fallsTo vd rb _)) ?_
    rintro b4 rfl
    have hfr12 : NeonStepFrame vd s.base b2 := by
      have hf1 : NeonStepFrame vd s.base b1 := by
        rcases hb1 with rfl | rfl
        · exact NeonStepFrame.refl vd s.base
        · exact NeonStepFrame.of_wr_x16 vd s.base va
      have hf2 : NeonStepFrame vd b1 b2 := by
        rcases hb2 with rfl | rfl
        · exact NeonStepFrame.refl vd _
        · exact ⟨rfl, rfl, fun r hr => get_wr_of_ne b1 .X17 vb r
            (ne_of_not_mem_armScratch hr).2, fun _ _ _ => rfl⟩
      exact hf1.trans hf2
    refine ⟨(hfr12.trans (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl))).trans
      (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
    simp only [RegVs.get128_set128_same, hra2, hrb2]
    have hlo : (va.setWidth 128).extractLsb' 0 64 = va := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [show i < 64 from hi, show i < 128 by omega]
    rw [hlo]; rfl
  · -- v2i32 × v2i32 → v4i32
    rcases pas with ⟨pa, pb, ⟨⟩⟩
    rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
    have hv64 : ∀ (vr : VReg) (v : Val (.pair i32 i32)),
        armNeonMach.PArgHolds s (.pair i32 i32) (.vec vr) v →
        (s.base.vregs.get128 vr).take 64 = toBits (.pair i32 i32) v :=
      fun vr v hh => armNeon_vecHolds_get64 rfl hh
    have hpack : ∀ (u w : Val (.pair i32 i32)),
        (toBits (.pair i32 i32) w) ++ (toBits (.pair i32 i32) u) =
          BitVec.cast (by decide : v4i32.size = 128) (toBits v4i32 (u, w)) := fun _ _ => rfl
    cases pa with
    | gpr _ => cases pb <;> cases hbr
    | vec r1 =>
      have hr1 := ne_of_not_mem_armVecScratch (hpaV r1 (by simp [tupArgVecs]))
      have hv1 := hv64 r1 va hha
      cases pb with
      | gpr _ => cases hbr
      | vec r2 =>
        rcases hbr with rfl
        have hv2 := hv64 r2 vb hhb
        refine armVecOp128_fallsTo (t := v4i32) rfl hwp fun {_} => ?_
        simp only [emitClean_cons, emitClean_nil]
        refine armWp_mono (armDirFallsTo_wp (armNeon_zip12d_fallsTo vd r1 r2 s.base)) ?_
        rintro b' rfl
        exact ⟨NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl), by
          simp only [RegVs.get128_set128_same, hv1, hv2]; rfl⟩
      | imm cb =>
        rcases hhb with rfl; rcases hbr with rfl
        refine armVecOp128_fallsTo (t := v4i32) rfl hwp fun {_} => ?_
        rw [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armVmovi64_exact_wp .V30
          ((toBits (.pair i32 i32) cb).setWidth 64) s.base) ?_
        rintro b1 rfl
        refine armWp_mono (armDirFallsTo_wp (armNeon_zip12d_fallsTo vd r1 .V30 _)) ?_
        rintro b' rfl
        refine ⟨((NeonStepFrame.of_wr_x16 vd s.base _).trans
          (NeonStepFrame.of_wrV vd .V30 _ _ (Or.inr (by simp [armVecScratch])))).trans
          (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
        simp only [RegVs.get128_set128_same, RegVs.get128_set128_of_ne _ _ _ _ hr1.1.symm]
        rw [hv1, take64_eq_setWidth_l2, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
          BitVec.setWidth_eq]
        rw [show (toBits (.pair i32 i32) cb).setWidth 64 = toBits (.pair i32 i32) cb from
          BitVec.setWidth_eq _]
        exact hpack va cb
    | imm ca =>
      rcases hha with rfl
      cases pb with
      | gpr _ => cases hbr
      | vec r2 =>
        rcases hbr with rfl
        have hr2 := ne_of_not_mem_armVecScratch (hpaV r2 (by simp [tupArgVecs]))
        have hv2 := hv64 r2 vb hhb
        refine armVecOp128_fallsTo (t := v4i32) rfl hwp fun {_} => ?_
        rw [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armVmovi64_exact_wp .V30
          ((toBits (.pair i32 i32) ca).setWidth 64) s.base) ?_
        rintro b1 rfl
        refine armWp_mono (armDirFallsTo_wp (armNeon_zip12d_fallsTo vd .V30 r2 _)) ?_
        rintro b' rfl
        refine ⟨((NeonStepFrame.of_wr_x16 vd s.base _).trans
          (NeonStepFrame.of_wrV vd .V30 _ _ (Or.inr (by simp [armVecScratch])))).trans
          (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
        simp only [RegVs.get128_set128_same, RegVs.get128_set128_of_ne _ _ _ _ hr2.1.symm]
        rw [hv2, take64_eq_setWidth_l2, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
          BitVec.setWidth_eq]
        rw [show (toBits (.pair i32 i32) ca).setWidth 64 = toBits (.pair i32 i32) ca from
          BitVec.setWidth_eq _]
        exact hpack ca vb
      | imm cb =>
        rcases hhb with rfl; rcases hbr with rfl
        refine armVecOp128_fallsTo (t := v4i32) rfl hwp fun {_} => ?_
        refine armWp_mono (armVmovi128_exact_wp vd _ s.base) ?_
        rintro b' ⟨hd1, hs1, hg1, hv1', hvd1⟩
        refine ⟨stepFrame_of_vmovi128 (vd := vd) (Or.inl rfl) ⟨hd1, hs1, hg1, hv1'⟩, ?_⟩
        rw [hvd1]
        rw [show (toBits (.pair i32 i32) cb).setWidth 64 = toBits (.pair i32 i32) cb from
          BitVec.setWidth_eq _]
        rw [show (toBits (.pair i32 i32) ca).setWidth 64 = toBits (.pair i32 i32) ca from
          BitVec.setWidth_eq _]
        exact hpack ca cb

/-- Clean case decomposition of `armEmitUnpairIns = some (c, clob)` into its 3 supported shapes. -/
private theorem armEmitUnpair_cases {a b : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [.pair a b]}
    {dsts : Tup (PDst Reg VReg ArmCond) [a, b]}
    {c : List Instr} {clob : FlagMask}
    (hc : armEmitUnpairIns pas dsts = some (c, clob)) :
    (∃ (ha : a = i32) (hb : b = i32) (x0 x1 : XReg),
      x0 ≠ x1 ∧ dsts = (ha ▸ .gpr (.reg x0), hb ▸ .gpr (.reg x1), ()) ∧ clob = maskNone ∧
      match ha ▸ hb ▸ pas.1 with
      | .vec vs =>
        c = [armNeonI (.UMOV_W_S (zr x0 .W32) vs 0), armNeonI (.UMOV_W_S (zr x1 .W32) vs 1)]
      | .imm cc => c = armMovImmI x0 (cc.1.setWidth 64) ++ armMovImmI x1 (cc.2.setWidth 64)
      | _ => False) ∨
    (∃ (ha : a = i64) (hb : b = i64) (x0 x1 : XReg),
      x0 ≠ x1 ∧ dsts = (ha ▸ .gpr (.reg x0), hb ▸ .gpr (.reg x1), ()) ∧ clob = maskNone ∧
      match ha ▸ hb ▸ pas.1 with
      | .vec vs =>
        c = [armNeonI (.FMOV_X_D (zr x0 .W64) vs), armNeonI (.UMOV_X_D1 (zr x1 .W64) vs)]
      | .imm cc => c = armMovImmI x0 cc.1 ++ armMovImmI x1 cc.2
      | _ => False) ∨
    (∃ (ha : a = .pair i32 i32) (hb : b = .pair i32 i32) (v0 v1 : VReg),
      v0 ≠ v1 ∧ dsts = (ha ▸ .vec v0, hb ▸ .vec v1, ()) ∧ clob = maskNone ∧
      match ha ▸ hb ▸ pas.1 with
      | .vec vs =>
        c = (if v0 == vs then [] else [armNeonI (.VBIT2 .orr v0 vs vs)]) ++
          [armNeonI (.EXT_16B v1 vs vs 8)]
      | .imm cc =>
        c = armVmovi64Ins v0 ((toBits (.pair i32 i32) cc.1).setWidth 64) ++
          armVmovi64Ins v1 ((toBits (.pair i32 i32) cc.2).setWidth 64)
      | _ => False) := by
  unfold armEmitUnpairIns at hc
  split at hc
  · rename_i pa d0 d1
    by_cases hne : d0 = d1
    · rw [xreg_beq_true hne] at hc; cases hc
    · simp only [xreg_beq_false hne, Bool.false_eq_true, ↓reduceIte] at hc
      left; refine ⟨rfl, rfl, d0, d1, hne, rfl, ?_⟩
      cases pa <;> simp only [Option.some.injEq, Prod.mk.injEq] at hc <;>
        first | (cases hc; done) | (rcases hc with ⟨h1, h2⟩; dsimp only; exact ⟨h2.symm, h1.symm⟩)
  · rename_i pa d0 d1
    by_cases hne : d0 = d1
    · rw [xreg_beq_true hne] at hc; cases hc
    · simp only [xreg_beq_false hne, Bool.false_eq_true, ↓reduceIte] at hc
      right; left; refine ⟨rfl, rfl, d0, d1, hne, rfl, ?_⟩
      cases pa <;> simp only [Option.some.injEq, Prod.mk.injEq] at hc <;>
        first | (cases hc; done) | (rcases hc with ⟨h1, h2⟩; dsimp only; exact ⟨h2.symm, h1.symm⟩)
  · rename_i v0 v1 pa
    by_cases hne : v0 = v1
    · rw [vreg_beq_true hne] at hc; cases hc
    · simp only [vreg_beq_false hne, Bool.false_eq_true, ↓reduceIte] at hc
      split at hc
      · rename_i hcond
        have haeq := armIsBridgeSubVec_eq hcond.2.1
        have hbeq : b = Ty.pair i32 i32 := hcond.1.symm.trans haeq
        subst haeq; subst hbeq
        right; right; refine ⟨rfl, rfl, v0, v1, hne, rfl, ?_⟩
        cases pa <;> simp only [Option.some.injEq, Prod.mk.injEq] at hc <;>
          first | (cases hc; done) | (rcases hc with ⟨h1, h2⟩; dsimp only; exact ⟨h2.symm, h1.symm⟩)
      · cases hc
  · cases hc

private theorem armEmitUnpair_spec {h : Host} {k : Nat} {a b : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [.pair a b]}
    {dsts : Tup (PDst Reg VReg ArmCond) [a, b]}
    {c : List Instr} {clob : FlagMask} {v : Val (.pair a b)}
    {P : Tup Val [a, b] → Prop} {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armEmitUnpairIns pas dsts = some (c, clob))
    (hhold : TRel (armNeonMach.PArgHolds s) pas (v, ()))
    (hwp : P (v.1, v.2, ())) :
    armNeonMach.FallsTo armCondReads h k (emitClean c) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  rcases armEmitUnpair_cases hc with
    ⟨rfl, rfl, x0, x1, hne, rfl, rfl, hbr⟩ |
    ⟨rfl, rfl, x0, x1, hne, rfl, rfl, hbr⟩ |
    ⟨rfl, rfl, v0, v1, hne, rfl, rfl, hbr⟩
  · -- v2i32 → i32 × i32
    rcases pas with ⟨pa, ⟨⟩⟩; rcases hhold with _ | ⟨hhv, _⟩
    have hreg_ne : (.reg x0 : Reg) ≠ .reg x1 := fun e => by cases e; exact hne rfl
    cases pa with
    | gpr _ => cases hbr
    | vec vs =>
      rcases hbr with rfl
      have h64 : (s.base.vregs.get128 vs).setWidth 64 = toBits (.pair i32 i32) v := by
        rw [← take64_eq_setWidth_l2]; exact armNeon_vecHolds_get64 rfl hhv
      refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) fun {_} => ?_
      simp only [emitClean_cons, emitClean_nil]
      refine arm_wp_step_dir (armNeon_umovWS_fallsTo x0 vs 0 (by decide) s.base) ?_
      rintro b1 rfl
      refine armWp_mono (armDirFallsTo_wp (armNeon_umovWS_fallsTo x1 vs 1 (by decide) _)) ?_
      rintro b2 rfl
      have hl0 := lane32_v2i32_0 v.1 v.2 _ h64
      have hl1 := lane32_v2i32_1 v.1 v.2 _ h64
      refine ⟨⟨⟨(v.1, v.2, ()), hwp, .cons ⟨by decide, ?_⟩ (.cons ⟨by decide, ?_⟩ .nil)⟩,
        rfl⟩, armNeonFrame_upd_base
        (fun r hr => by
          have hn0 : r ≠ .reg x0 := fun e => hr (by simp [e, tupDstGprs, tupFlatMap, PDst.gprs])
          have hn1 : r ≠ .reg x1 := fun e => hr (by simp [e, tupDstGprs, tupFlatMap, PDst.gprs])
          rw [get_wr_of_ne _ _ _ _ hn1, get_wr_of_ne _ _ _ _ hn0])
        (fun _ _ => rfl) rfl⟩
      · dsimp only [armNeonMach]
        rw [get_wr_of_ne _ _ _ _ hreg_ne, get_wr_same, hl0,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      · dsimp only [armNeonMach]
        rw [get_wr_same, hl1, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
          BitVec.setWidth_eq]
    | imm cc =>
      rcases hhv with rfl; rcases hbr with rfl
      refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) fun {_} => ?_
      rw [emitClean_append]
      refine armWp_append (armMovImm_wp x0 (cc.1.setWidth 64) s.base) ?_
      rintro b1 rfl
      refine armWp_mono (armMovImm_wp x1 (cc.2.setWidth 64) _) ?_
      rintro b2 rfl
      refine ⟨⟨⟨(cc.1, cc.2, ()), hwp, .cons ⟨by decide, ?_⟩ (.cons ⟨by decide, ?_⟩ .nil)⟩,
        rfl⟩, armNeonFrame_upd_base
        (fun r hr => by
          have hn0 : r ≠ .reg x0 := fun e => hr (by simp [e, tupDstGprs, tupFlatMap, PDst.gprs])
          have hn1 : r ≠ .reg x1 := fun e => hr (by simp [e, tupDstGprs, tupFlatMap, PDst.gprs])
          rw [get_wr_of_ne _ _ _ _ hn1, get_wr_of_ne _ _ _ _ hn0])
        (fun _ _ => rfl) rfl⟩
      · dsimp only [armNeonMach]
        rw [get_wr_of_ne _ _ _ _ hreg_ne, get_wr_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      · dsimp only [armNeonMach]
        rw [get_wr_same, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
          BitVec.setWidth_eq]
  · -- v2i64 → i64 × i64
    rcases pas with ⟨pa, ⟨⟩⟩; rcases hhold with _ | ⟨hhv, _⟩
    have hreg_ne : (.reg x0 : Reg) ≠ .reg x1 := fun e => by cases e; exact hne rfl
    cases pa with
    | gpr _ => cases hbr
    | vec vs =>
      rcases hbr with rfl
      have h128 : s.base.vregs.get128 vs = toBits (.pair i64 i64) v :=
        armNeon_vecHolds_get128 rfl hhv
      have ⟨hl0, hl1⟩ := lane64_v2i64 v
      have ht0 : (toBits (.pair i64 i64) v).take 64 = v.1 := by
        simpa [BitVec.lane, BitVec.take] using hl0
      refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) fun {_} => ?_
      simp only [emitClean_cons, emitClean_nil]
      refine arm_wp_step_dir (armNeon_fmovXD_fallsTo x0 vs s.base) ?_
      rintro b1 rfl
      refine armWp_mono (armDirFallsTo_wp (armNeon_umovXD1_fallsTo x1 vs _)) ?_
      rintro b2 rfl
      refine ⟨⟨⟨(v.1, v.2, ()), hwp, .cons ⟨by decide, ?_⟩ (.cons ⟨by decide, ?_⟩ .nil)⟩,
        rfl⟩, armNeonFrame_upd_base
        (fun r hr => by
          have hn0 : r ≠ .reg x0 := fun e => hr (by simp [e, tupDstGprs, tupFlatMap, PDst.gprs])
          have hn1 : r ≠ .reg x1 := fun e => hr (by simp [e, tupDstGprs, tupFlatMap, PDst.gprs])
          rw [get_wr_of_ne _ _ _ _ hn1, get_wr_of_ne _ _ _ _ hn0])
        (fun _ _ => rfl) rfl⟩
      · dsimp only [armNeonMach]
        rw [get_wr_of_ne _ _ _ _ hreg_ne, get_wr_same, h128, ht0, BitVec.setWidth_eq]
      · dsimp only [armNeonMach]
        rw [get_wr_same, h128, hl1, BitVec.setWidth_eq]
    | imm cc =>
      rcases hhv with rfl; rcases hbr with rfl
      refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) fun {_} => ?_
      rw [emitClean_append]
      refine armWp_append (armMovImm_wp x0 cc.1 s.base) ?_
      rintro b1 rfl
      refine armWp_mono (armMovImm_wp x1 cc.2 _) ?_
      rintro b2 rfl
      refine ⟨⟨⟨(cc.1, cc.2, ()), hwp, .cons ⟨by decide, ?_⟩ (.cons ⟨by decide, ?_⟩ .nil)⟩,
        rfl⟩, armNeonFrame_upd_base
        (fun r hr => by
          have hn0 : r ≠ .reg x0 := fun e => hr (by simp [e, tupDstGprs, tupFlatMap, PDst.gprs])
          have hn1 : r ≠ .reg x1 := fun e => hr (by simp [e, tupDstGprs, tupFlatMap, PDst.gprs])
          rw [get_wr_of_ne _ _ _ _ hn1, get_wr_of_ne _ _ _ _ hn0])
        (fun _ _ => rfl) rfl⟩
      · dsimp only [armNeonMach]
        rw [get_wr_of_ne _ _ _ _ hreg_ne, get_wr_same, BitVec.setWidth_eq]
      · dsimp only [armNeonMach]
        rw [get_wr_same, BitVec.setWidth_eq]
  · -- v4i32 → v2i32 × v2i32
    rcases pas with ⟨pa, ⟨⟩⟩; rcases hhold with _ | ⟨hhv, _⟩
    cases pa with
    | gpr _ => cases hbr
    | vec vs =>
      rcases hbr with rfl
      have h128 : s.base.vregs.get128 vs =
          toBits (.pair i32 i32) v.2 ++ toBits (.pair i32 i32) v.1 :=
        armNeon_vecHolds_get128 rfl hhv
      have hlo : (toBits (.pair i32 i32) v.2 ++ toBits (.pair i32 i32) v.1).setWidth 64 =
          toBits (.pair i32 i32) v.1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hsz : (i32.pair i32).size = 64 := rfl
        simp [BitVec.getLsbD_append, show i < 64 from hi, hsz]
      refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) fun {_} => ?_
      by_cases hvs : v0 = vs
      · subst hvs
        rw [vreg_beq_true rfl]
        simp only [↓reduceIte, List.nil_append, emitClean_cons, emitClean_nil]
        refine armWp_mono (armDirFallsTo_wp (armNeon_ext16b_fallsTo v1 v0 v0 8
          (by decide) s.base)) ?_
        rintro b' rfl
        refine ⟨⟨⟨(v.1, v.2, ()), hwp, .cons ⟨by decide, ?_⟩ (.cons ⟨by decide, ?_⟩ .nil)⟩,
          rfl⟩, armNeonFrame_upd_base (fun _ _ => rfl) (fun vr hvr => by
            have hn1 : vr ≠ v1 := fun e => hvr (by simp [e, tupDstVecs, tupFlatMap, PDst.vecs])
            exact RegVs.get128_set128_of_ne _ _ _ _ hn1.symm) rfl⟩
        · dsimp only [armNeonMach]
          rw [bv_append_setWidth_le (by decide),
            RegVs.get128_set128_of_ne _ _ _ _ (Ne.symm hne), h128]
          exact hlo
        · dsimp only [armNeonMach]
          rw [bv_append_setWidth_le (by decide), RegVs.get128_set128_same, h128]
          exact ext16b_8_lo64 _ _
      · rw [vreg_beq_false hvs]
        simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, emitClean_cons,
          emitClean_nil]
        refine arm_wp_step_dir (armNeon_vbit2_fallsTo .orr v0 vs vs s.base) ?_
        rintro b1 rfl
        refine armWp_mono (armDirFallsTo_wp (armNeon_ext16b_fallsTo v1 vs vs 8
          (by decide) _)) ?_
        rintro b2 rfl
        refine ⟨⟨⟨(v.1, v.2, ()), hwp, .cons ⟨by decide, ?_⟩ (.cons ⟨by decide, ?_⟩ .nil)⟩,
          rfl⟩, armNeonFrame_upd_base (fun _ _ => rfl) (fun vr hvr => by
            have hn0 : vr ≠ v0 := fun e => hvr (by simp [e, tupDstVecs, tupFlatMap, PDst.vecs])
            have hn1 : vr ≠ v1 := fun e => hvr (by simp [e, tupDstVecs, tupFlatMap, PDst.vecs])
            rw [RegVs.get128_set128_of_ne _ _ _ _ hn1.symm,
              RegVs.get128_set128_of_ne _ _ _ _ hn0.symm]) rfl⟩
        · dsimp only [armNeonMach]
          rw [bv_append_setWidth_le (by decide),
            RegVs.get128_set128_of_ne _ _ _ _ (Ne.symm hne), RegVs.get128_set128_same,
            BitVec.or_self, h128]
          exact hlo
        · dsimp only [armNeonMach]
          rw [bv_append_setWidth_le (by decide), RegVs.get128_set128_same,
            RegVs.get128_set128_of_ne _ _ _ _ hvs, h128]
          exact ext16b_8_lo64 _ _
    | imm cc =>
      rcases hhv with rfl; rcases hbr with rfl
      refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) fun {_} => ?_
      rw [emitClean_append]
      refine armWp_append (armVmovi64_exact_wp v0
        ((toBits (.pair i32 i32) cc.1).setWidth 64) s.base) ?_
      rintro b1 rfl
      refine armWp_mono (armVmovi64_exact_wp v1
        ((toBits (.pair i32 i32) cc.2).setWidth 64) _) ?_
      rintro b2 rfl
      refine ⟨⟨⟨(cc.1, cc.2, ()), hwp, .cons ⟨by decide, ?_⟩ (.cons ⟨by decide, ?_⟩ .nil)⟩,
        rfl⟩, armNeonFrame_upd_base
        (fun r hr => by
          have h16 : r ≠ .reg .X16 := fun e => hr (by simp [e, tupDstGprs, armScratch])
          change get (wr (wrV (wr s.base .X16 _) v0 _) .X16 _) r = get s.base r
          rw [get_wr_of_ne _ _ _ _ h16]
          exact get_wr_of_ne s.base .X16 _ r h16)
        (fun vr hvr => by
          have hn0 : vr ≠ v0 := fun e => hvr (by simp [e, tupDstVecs, tupFlatMap, PDst.vecs])
          have hn1 : vr ≠ v1 := fun e => hvr (by simp [e, tupDstVecs, tupFlatMap, PDst.vecs])
          rw [RegVs.get128_set128_of_ne _ _ _ _ hn1.symm,
            RegVs.get128_set128_of_ne _ _ _ _ hn0.symm]) rfl⟩
      · dsimp only [armNeonMach]
        rw [bv_append_setWidth_le (by decide),
          RegVs.get128_set128_of_ne _ _ _ _ (Ne.symm hne), RegVs.get128_set128_same]
        change BitVec.setWidth 64 (BitVec.setWidth 128 (BitVec.setWidth 64 _)) = _
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq]
        exact BitVec.setWidth_eq _
      · dsimp only [armNeonMach]
        rw [bv_append_setWidth_le (by decide), RegVs.get128_set128_same]
        change BitVec.setWidth 64 (BitVec.setWidth 128 (BitVec.setWidth 64 _)) = _
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq]
        exact BitVec.setWidth_eq _

end Combinators

/-! ## 4. Per-Opcode Specs, `armVop_spec`, `armVop_noLab`, and `armVecSpec` -/

section MainSpec

private theorem armVop_copy_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [t]} {dsts : Tup (PDst Reg VReg ArmCond) [t]}
    {ci : List Instr} {clob : FlagMask} {va : Val t} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armVopIns (.copy t) pas dsts = some (ci, clob))
    (hhold : TRel (armNeonMach.PArgHolds s) pas (va, ())) (hwp : P (va, ())) :
    armNeonMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  rcases hhold with _ | ⟨hha, _⟩
  dsimp only [armVopIns] at hc
  cases hw : armVecSlotWidth t with
  | none => rw [hw] at hc; cases d <;> cases hc
  | some sw =>
    rw [hw] at hc
    have hbits := armVecSlotWidth_bits_eq hw
    cases d with
    | gpr _ | flag _ => cases sw <;> cases hc
    | vec vd =>
      cases sw with
      | w64 =>
        dsimp only [SlotWidth.bits] at hbits
        cases pa with
        | gpr _ | flag _ => cases hc
        | vec vs =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) fun {_} => ?_
          simp only [armVmov128Ins, emitClean_cons, emitClean_nil]
          refine armWp_mono (armDirFallsTo_wp (armNeon_orr_fallsTo vd vs vs s.base)) ?_
          rintro b' rfl
          refine ⟨⟨⟨(va, ()), hwp, .cons ⟨by omega, ?_⟩ .nil⟩, rfl⟩,
            (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl)).toFrame⟩
          dsimp only [armNeonMach]
          rw [bv_append_setWidth_le (by omega), RegVs.get128_set128_same, BitVec.or_self]
          have h2 := hha.2; dsimp only [armNeonMach] at h2
          rwa [bv_append_setWidth_le (by omega)] at h2
        | imm ca =>
          rcases hha with rfl
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) fun {_} => ?_
          refine armWp_mono (armVmovi64_exact_wp vd ((toBits t ca).setWidth 64) s.base) ?_
          rintro b' rfl
          refine ⟨⟨⟨(ca, ()), hwp, .cons ⟨by omega, ?_⟩ .nil⟩, rfl⟩,
            ((NeonStepFrame.of_wr_x16 vd s.base _).trans
              (NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl))).toFrame⟩
          dsimp only [armNeonMach]
          rw [bv_append_setWidth_le (by omega), RegVs.get128_set128_same,
            BitVec.setWidth_setWidth_of_le _ (by omega : t.size ≤ 128),
            BitVec.setWidth_setWidth_of_le _ (by omega : t.size ≤ 64), BitVec.setWidth_eq]
      | w128 =>
        dsimp only [SlotWidth.bits] at hbits
        cases pa with
        | gpr _ | flag _ => cases hc
        | vec vs =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          refine armVecOp128_fallsTo hbits.symm hwp fun {_} => ?_
          simp only [armVmov128Ins, emitClean_cons, emitClean_nil]
          refine armWp_mono (armDirFallsTo_wp (armNeon_orr_fallsTo vd vs vs s.base)) ?_
          rintro b' rfl
          exact ⟨NeonStepFrame.of_wrV vd vd _ _ (Or.inl rfl), by
            rw [RegVs.get128_set128_same, BitVec.or_self]
            exact armNeon_vecHolds_get128 hbits.symm hha⟩
        | imm ca =>
          rcases hha with rfl
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          refine armVecOp128_fallsTo hbits.symm hwp fun {_} => ?_
          refine armWp_mono (armVmovi128_exact_wp vd ((toBits t ca).setWidth 128) s.base) ?_
          rintro b' ⟨hd1, hs1, hg1, hv1', hvd1⟩
          refine ⟨stepFrame_of_vmovi128 (vd := vd) (Or.inl rfl) ⟨hd1, hs1, hg1, hv1'⟩,
            hvd1.trans (setWidth_128_eq_cast hbits.symm ca)⟩
      | w256 | w512 => cases hc

private theorem armVop_addSub_spec {h : Host} {k : Nat} (isSub : Bool) {t : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [t, t]} {dsts : Tup (PDst Reg VReg ArmCond) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armVopIns (if isSub then .sub t else .add t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas vs)
    (hwp : (if isSub then OpCode.sub t else OpCode.add t).wp vs P) :
    armNeonMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  cases ha : armArrOf128? t with
  | none => cases isSub <;> simp [armVopIns, ha] at hc
  | some arr =>
    have ht := armArrOf128_spec ha
    cases isSub with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      dsimp only [armVopIns] at hc; rw [ha] at hc
      cases arr with
      | v4s =>
        have ht' : t = v4i32 := ht; clear ht ha; subst ht'
        rcases vs with ⟨va, vb, ⟨⟩⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
        rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
        cases d with
        | gpr _ => cases hc
        | vec vd =>
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := v4i32) rfl hwp fun {_} => ?_
          refine armWp_mono (armEmitVBin3_wp (t := v4i32) rfl
            (f := fun x y => BitVec.ofLanes 128 32 fun i => x.lane 32 i + y.lane 32 i)
            (fun d a b st => armNeon_vadd_fallsTo .v4s d a b st)
            hc0 (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inl hr))
            (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inr hr)) hha hhb) ?_
          rintro b' ⟨hfr, hval⟩
          exact ⟨hfr, hval.trans
            (by simpa [BitVec.cast_eq, lift2] using ofLanes_v4i32_bin (· + ·) va vb)⟩
      | v2d =>
        have ht' : t = .pair i64 i64 := ht; clear ht ha; subst ht'
        rcases vs with ⟨va, vb, ⟨⟩⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
        rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
        cases d with
        | gpr _ => cases hc
        | vec vd =>
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := .pair i64 i64) rfl hwp fun {_} => ?_
          refine armWp_mono (armEmitVBin3_wp (t := .pair i64 i64) rfl
            (f := fun x y => BitVec.ofLanes 128 64 fun i => x.lane 64 i + y.lane 64 i)
            (fun d a b st => armNeon_vadd_fallsTo .v2d d a b st)
            hc0 (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inl hr))
            (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inr hr)) hha hhb) ?_
          rintro b' ⟨hfr, hval⟩
          exact ⟨hfr, hval.trans
            (by simpa [BitVec.cast_eq, lift2] using ofLanes_v2i64_bin (· + ·) va vb)⟩
    | true =>
      simp only [↓reduceIte] at hc
      dsimp only [armVopIns] at hc; rw [ha] at hc
      cases arr with
      | v4s =>
        have ht' : t = v4i32 := ht; clear ht ha; subst ht'
        rcases vs with ⟨va, vb, ⟨⟩⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
        rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
        cases d with
        | gpr _ => cases hc
        | vec vd =>
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := v4i32) rfl hwp fun {_} => ?_
          refine armWp_mono (armEmitVBin3_wp (t := v4i32) rfl
            (f := fun x y => BitVec.ofLanes 128 32 fun i => x.lane 32 i - y.lane 32 i)
            (fun d a b st => armNeon_vsub_fallsTo .v4s d a b st)
            hc0 (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inl hr))
            (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inr hr)) hha hhb) ?_
          rintro b' ⟨hfr, hval⟩
          exact ⟨hfr, hval.trans
            (by simpa [BitVec.cast_eq, lift2] using ofLanes_v4i32_bin (· - ·) va vb)⟩
      | v2d =>
        have ht' : t = .pair i64 i64 := ht; clear ht ha; subst ht'
        rcases vs with ⟨va, vb, ⟨⟩⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
        rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
        cases d with
        | gpr _ => cases hc
        | vec vd =>
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := .pair i64 i64) rfl hwp fun {_} => ?_
          refine armWp_mono (armEmitVBin3_wp (t := .pair i64 i64) rfl
            (f := fun x y => BitVec.ofLanes 128 64 fun i => x.lane 64 i - y.lane 64 i)
            (fun d a b st => armNeon_vsub_fallsTo .v2d d a b st)
            hc0 (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inl hr))
            (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inr hr)) hha hhb) ?_
          rintro b' ⟨hfr, hval⟩
          exact ⟨hfr, hval.trans
            (by simpa [BitVec.cast_eq, lift2] using ofLanes_v2i64_bin (· - ·) va vb)⟩

private theorem armVop_bitwise_spec {h : Host} {k : Nat} {t : Ty} (bop : NeonBit2)
    {fv : ∀ {m : Nat}, BitVec m → BitVec m → BitVec m} {gb : Bool → Bool → Bool}
    (hbop : ∀ (a b : BitVec 128),
      (match bop with | .and => a &&& b | .orr => a ||| b | .eor => a ^^^ b) = fv a b)
    (hbit : ∀ {n} (u v : BitVec n) i, i < n →
      (fv u v).getLsbD i = gb (u.getLsbD i) (v.getLsbD i))
    {pas : Tup (PArg Reg VReg ArmCond) [t, t]} {dsts : Tup (PDst Reg VReg ArmCond) [t]}
    {c : List Instr} {clob : FlagMask} {va vb : Val t} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : (if !armIs128Vec t then none else match pas, dsts with
      | (pa, pb, ()), (.vec vd, ()) =>
        (armEmitVBin3Ins t vd pa pb fun d a b => armNeonI (.VBIT2 bop d a b)).map (·, maskNone)
      | _, _ => none) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas (va, vb, ()))
    (hwp : P (lift2 fv gb t va vb, ())) :
    armNeonMach.FallsTo armCondReads h k (emitClean c) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  cases h128 : armIs128Vec t with
  | false => simp [h128] at hc
  | true =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
    simp only [h128, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨c0, hc0, rfl, rfl⟩ := hc
      rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
      have ht := armIs128Vec_size h128
      refine armVecOp128_fallsTo ht hwp fun {_} => ?_
      refine armWp_mono (armEmitVBin3_wp ht (f := fun x y => fv x y)
        (fun d a b st => by rw [← hbop]; exact armNeon_vbit2_fallsTo bop d a b st)
        hc0 (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inl hr))
        (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inr hr)) hha hhb) ?_
      rintro b' ⟨hfr, hval⟩
      refine ⟨hfr, ?_⟩
      rw [hval, toBits_lift2_bitwise_128 fv gb hbit h128]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_cast, hbit _ _ i hi, hbit _ _ i (by omega),
        BitVec.getLsbD_cast, BitVec.getLsbD_cast]

private theorem armVop_not_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [t]} {dsts : Tup (PDst Reg VReg ArmCond) [t]}
    {ci : List Instr} {clob : FlagMask} {va : Val t} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armVopIns (.not t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas (va, ()))
    (hwp : P (lift1 (~~~ ·) (! ·) t va, ())) :
    armNeonMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  rcases hhold with _ | ⟨hha, _⟩
  dsimp only [armVopIns] at hc
  cases h128 : armIs128Vec t with
  | false => simp [h128] at hc
  | true =>
    simp only [h128, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨c0, hc0, rfl, rfl⟩ := hc
      have ht := armIs128Vec_size h128
      refine armVecOp128_fallsTo ht hwp fun {_} => ?_
      refine armWp_mono (armEmitVUnarySeq_wp ht (f := (~~~ ·))
        (fun d a st _ _ => armEmitSingleUnary_wp (armNeon_vmvn_fallsTo d a st))
        hc0 (hdV vd (by simp [tupDstVecs]))
        (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
      rintro b' ⟨hfr, hval⟩
      refine ⟨hfr, ?_⟩
      rw [hval, toBits_lift1_not_128 h128]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [show i < 128 from hi]

private theorem armVop_shl_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [t, t]} {dsts : Tup (PDst Reg VReg ArmCond) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armVopIns (.shl t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas vs) (hwp : (OpCode.shl t).wp vs P) :
    armNeonMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  dsimp only [armVopIns] at hc
  cases pb with
  | gpr _ | vec _ | flag _ => cases d <;> cases hc
  | imm cb =>
    cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      dsimp only at hc
      cases hsp : armUniformShiftSplat? t cb with
      | none => rw [hsp] at hc; cases hc
      | some pr =>
        rcases pr with ⟨arr, cnt⟩
        have hspec := armUniformShiftSplat_spec hsp
        cases arr with
        | v4s =>
          obtain ⟨rfl, hcnt, hsp32⟩ := hspec
          rw [hsp] at hc
          simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          rcases vs with ⟨va, vb, ⟨⟩⟩; rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
          rcases hhb with rfl
          have ⟨_, hc0', hc1', hc2', hc3'⟩ := armUniformI32Splat_v4i32 hsp32
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := v4i32) rfl hwp fun {_} => ?_
          refine armWp_mono (armEmitVUnarySeq_wp (t := v4i32) rfl
            (f := fun x => BitVec.ofLanes 128 32 fun i => x.lane 32 i <<< cnt)
            (fun d a st _ _ => armEmitSingleUnary_wp
              (f := fun x => BitVec.ofLanes 128 32 fun i => x.lane 32 i <<< cnt)
              (armNeon_shlI_fallsTo .v4s d a cnt hcnt st))
            hc0 (hdV vd (by simp [tupDstVecs]))
            (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
          rintro b' ⟨hfr, hval⟩
          refine ⟨hfr, hval.trans ?_⟩
          simpa [BitVec.cast_eq, lift2, hc0', hc1', hc2', hc3'] using
            ofLanes_v4i32_un (· <<< cnt) va
        | v2d =>
          obtain ⟨rfl, hcnt, hsp64⟩ := hspec
          rw [hsp] at hc
          simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          rcases vs with ⟨va, vb, ⟨⟩⟩; rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
          rcases hhb with rfl
          have ⟨_, hc0', hc1'⟩ := armUniformI64Splat_v2i64 hsp64
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := .pair i64 i64) rfl hwp fun {_} => ?_
          refine armWp_mono (armEmitVUnarySeq_wp (t := .pair i64 i64) rfl
            (f := fun x => BitVec.ofLanes 128 64 fun i => x.lane 64 i <<< cnt)
            (fun d a st _ _ => armEmitSingleUnary_wp
              (f := fun x => BitVec.ofLanes 128 64 fun i => x.lane 64 i <<< cnt)
              (armNeon_shlI_fallsTo .v2d d a cnt hcnt st))
            hc0 (hdV vd (by simp [tupDstVecs]))
            (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
          rintro b' ⟨hfr, hval⟩
          refine ⟨hfr, hval.trans ?_⟩
          simpa [BitVec.cast_eq, lift2, hc0', hc1'] using ofLanes_v2i64_un (· <<< cnt) va

private theorem armVop_lshr_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [t, t]} {dsts : Tup (PDst Reg VReg ArmCond) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armVopIns (.lshr t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas vs) (hwp : (OpCode.lshr t).wp vs P) :
    armNeonMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  dsimp only [armVopIns] at hc
  cases pb with
  | gpr _ | vec _ | flag _ => cases d <;> cases hc
  | imm cb =>
    cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      dsimp only at hc
      cases hsp : armUniformShiftSplat? t cb with
      | none => rw [hsp] at hc; cases hc
      | some pr =>
        rcases pr with ⟨arr, cnt⟩
        have hspec := armUniformShiftSplat_spec hsp
        cases arr with
        | v4s =>
          obtain ⟨rfl, hcnt, hsp32⟩ := hspec
          rw [hsp] at hc
          simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          rcases vs with ⟨va, vb, ⟨⟩⟩; rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
          rcases hhb with rfl
          have ⟨_, hc0', hc1', hc2', hc3'⟩ := armUniformI32Splat_v4i32 hsp32
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := v4i32) rfl hwp fun {_} => ?_
          by_cases hz : cnt = 0
          · subst hz
            refine armWp_mono (armEmitVUnarySeq_wp (t := v4i32) rfl (f := id)
              (fun d a st _ _ => armEmitSingleUnary_wp (f := id) (armNeon_mov_fallsTo d a st))
              hc0 (hdV vd (by simp [tupDstVecs]))
              (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
            rintro b' ⟨hfr, hval⟩
            exact ⟨hfr, by simpa [lift2, hc0', hc1', hc2', hc3'] using hval⟩
          · have hzf : (cnt == 0) = false := beq_eq_false_iff_ne.mpr hz
            refine armWp_mono (armEmitVUnarySeq_wp (t := v4i32) rfl
              (f := fun x => BitVec.ofLanes 128 32 fun i => x.lane 32 i >>> cnt)
              (fun d a st _ _ => by
                simp only [hzf, Bool.false_eq_true, ↓reduceIte]
                exact armEmitSingleUnary_wp
                  (f := fun x => BitVec.ofLanes 128 32 fun i => x.lane 32 i >>> cnt)
                  (armNeon_ushrI_fallsTo .v4s d a cnt (by omega) (Nat.le_of_lt hcnt) st))
              hc0 (hdV vd (by simp [tupDstVecs]))
              (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
            rintro b' ⟨hfr, hval⟩
            refine ⟨hfr, hval.trans ?_⟩
            simpa [BitVec.cast_eq, lift2, hc0', hc1', hc2', hc3'] using
              ofLanes_v4i32_un (· >>> cnt) va
        | v2d =>
          obtain ⟨rfl, hcnt, hsp64⟩ := hspec
          rw [hsp] at hc
          simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          rcases vs with ⟨va, vb, ⟨⟩⟩; rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
          rcases hhb with rfl
          have ⟨_, hc0', hc1'⟩ := armUniformI64Splat_v2i64 hsp64
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := .pair i64 i64) rfl hwp fun {_} => ?_
          by_cases hz : cnt = 0
          · subst hz
            refine armWp_mono (armEmitVUnarySeq_wp (t := .pair i64 i64) rfl (f := id)
              (fun d a st _ _ => armEmitSingleUnary_wp (f := id) (armNeon_mov_fallsTo d a st))
              hc0 (hdV vd (by simp [tupDstVecs]))
              (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
            rintro b' ⟨hfr, hval⟩
            exact ⟨hfr, by simpa [lift2, hc0', hc1'] using hval⟩
          · have hzf : (cnt == 0) = false := beq_eq_false_iff_ne.mpr hz
            refine armWp_mono (armEmitVUnarySeq_wp (t := .pair i64 i64) rfl
              (f := fun x => BitVec.ofLanes 128 64 fun i => x.lane 64 i >>> cnt)
              (fun d a st _ _ => by
                simp only [hzf, Bool.false_eq_true, ↓reduceIte]
                exact armEmitSingleUnary_wp
                  (f := fun x => BitVec.ofLanes 128 64 fun i => x.lane 64 i >>> cnt)
                  (armNeon_ushrI_fallsTo .v2d d a cnt (by omega) (Nat.le_of_lt hcnt) st))
              hc0 (hdV vd (by simp [tupDstVecs]))
              (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
            rintro b' ⟨hfr, hval⟩
            refine ⟨hfr, hval.trans ?_⟩
            simpa [BitVec.cast_eq, lift2, hc0', hc1'] using ofLanes_v2i64_un (· >>> cnt) va

private theorem bv_rotateRight_zero {w : Nat} (x : BitVec w) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [show i < w from hi]

private theorem armVop_rotr_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg VReg ArmCond) [t, t]} {dsts : Tup (PDst Reg VReg ArmCond) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armVopIns (.rotr t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas vs) (hwp : (OpCode.rotr t).wp vs P) :
    armNeonMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  dsimp only [armVopIns] at hc
  cases pb with
  | gpr _ | vec _ | flag _ => cases d <;> cases hc
  | imm cb =>
    cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      dsimp only at hc
      cases hsp : armUniformShiftSplat? t cb with
      | none => rw [hsp] at hc; cases hc
      | some pr =>
        rcases pr with ⟨arr, cnt⟩
        have hspec := armUniformShiftSplat_spec hsp
        cases arr with
        | v4s =>
          obtain ⟨rfl, hcnt, hsp32⟩ := hspec
          rw [hsp] at hc
          simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          rcases vs with ⟨va, vb, ⟨⟩⟩; rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
          rcases hhb with rfl
          have ⟨_, hc0', hc1', hc2', hc3'⟩ := armUniformI32Splat_v4i32 hsp32
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := v4i32) rfl hwp fun {_} => ?_
          by_cases hz : cnt = 0
          · subst hz
            refine armWp_mono (armEmitVUnarySeq_wp (t := v4i32) rfl (f := id)
              (fun d a st _ _ => armEmitSingleUnary_wp (f := id) (armNeon_mov_fallsTo d a st))
              hc0 (hdV vd (by simp [tupDstVecs]))
              (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
            rintro b' ⟨hfr, hval⟩
            refine ⟨hfr, hval.trans ?_⟩
            simp only [id_eq, lift2, hc0', hc1', hc2', hc3', bv_rotateRight_zero]
          · have hzf : (cnt == 0) = false := beq_eq_false_iff_ne.mpr hz
            refine armWp_mono (armEmitVUnarySeq_wp (t := v4i32) rfl
              (f := fun x => BitVec.ofLanes 128 32 fun i => (x.lane 32 i).rotateRight cnt)
              (fun d a st hd ha30 => by
                have hd30 : d ≠ .V30 := (ne_of_not_mem_armVecScratch hd).1
                simp only [hzf, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
                refine arm_wp_step_dir (armNeon_ushrI_fallsTo .v4s .V30 a cnt
                  (by omega) (Nat.le_of_lt hcnt) st) ?_
                rintro b1 rfl
                refine arm_wp_step_dir (armNeon_shlI_fallsTo .v4s d a (32 - cnt)
                  (show 32 - cnt < 32 by omega) _) ?_
                rintro b2 rfl
                refine armWp_mono (armDirFallsTo_wp (armNeon_orr_fallsTo d d .V30 _)) ?_
                rintro b3 rfl
                refine ⟨((NeonStepFrame.of_wrV d .V30 _ _
                  (Or.inr (by simp [armVecScratch]))).trans
                  (NeonStepFrame.of_wrV d d _ _ (Or.inl rfl))).trans
                  (NeonStepFrame.of_wrV d d _ _ (Or.inl rfl)), ?_⟩
                simp only [RegVs.get128_set128_same,
                  RegVs.get128_set128_of_ne _ _ _ _ hd30,
                  RegVs.get128_set128_of_ne _ _ _ _ ha30.symm,
                  ofLanes_or_128 (by decide : 0 < 32) (by decide : 32 ∣ 128)]
                congr 1; funext i
                exact rotr_eq_shl_or_ushr _ cnt (by omega) hcnt)
              hc0 (hdV vd (by simp [tupDstVecs]))
              (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
            rintro b' ⟨hfr, hval⟩
            refine ⟨hfr, hval.trans ?_⟩
            simpa [BitVec.cast_eq, lift2, hc0', hc1', hc2', hc3'] using
              ofLanes_v4i32_un (·.rotateRight cnt) va
        | v2d =>
          obtain ⟨rfl, hcnt, hsp64⟩ := hspec
          rw [hsp] at hc
          simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hc
          obtain ⟨c0, hc0, rfl, rfl⟩ := hc
          rcases vs with ⟨va, vb, ⟨⟩⟩; rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
          rcases hhb with rfl
          have ⟨_, hc0', hc1'⟩ := armUniformI64Splat_v2i64 hsp64
          dsimp only [OpCode.wp, Ty.hasFloat, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hwp
          refine armVecOp128_fallsTo (t := .pair i64 i64) rfl hwp fun {_} => ?_
          by_cases hz : cnt = 0
          · subst hz
            refine armWp_mono (armEmitVUnarySeq_wp (t := .pair i64 i64) rfl (f := id)
              (fun d a st _ _ => armEmitSingleUnary_wp (f := id) (armNeon_mov_fallsTo d a st))
              hc0 (hdV vd (by simp [tupDstVecs]))
              (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
            rintro b' ⟨hfr, hval⟩
            refine ⟨hfr, hval.trans ?_⟩
            simp only [id_eq, lift2, hc0', hc1', bv_rotateRight_zero]
          · have hzf : (cnt == 0) = false := beq_eq_false_iff_ne.mpr hz
            refine armWp_mono (armEmitVUnarySeq_wp (t := .pair i64 i64) rfl
              (f := fun x => BitVec.ofLanes 128 64 fun i => (x.lane 64 i).rotateRight cnt)
              (fun d a st hd ha30 => by
                have hd30 : d ≠ .V30 := (ne_of_not_mem_armVecScratch hd).1
                simp only [hzf, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
                refine arm_wp_step_dir (armNeon_ushrI_fallsTo .v2d .V30 a cnt
                  (by omega) (Nat.le_of_lt hcnt) st) ?_
                rintro b1 rfl
                refine arm_wp_step_dir (armNeon_shlI_fallsTo .v2d d a (64 - cnt)
                  (show 64 - cnt < 64 by omega) _) ?_
                rintro b2 rfl
                refine armWp_mono (armDirFallsTo_wp (armNeon_orr_fallsTo d d .V30 _)) ?_
                rintro b3 rfl
                refine ⟨((NeonStepFrame.of_wrV d .V30 _ _
                  (Or.inr (by simp [armVecScratch]))).trans
                  (NeonStepFrame.of_wrV d d _ _ (Or.inl rfl))).trans
                  (NeonStepFrame.of_wrV d d _ _ (Or.inl rfl)), ?_⟩
                simp only [RegVs.get128_set128_same,
                  RegVs.get128_set128_of_ne _ _ _ _ hd30,
                  RegVs.get128_set128_of_ne _ _ _ _ ha30.symm,
                  ofLanes_or_128 (by decide : 0 < 64) (by decide : 64 ∣ 128)]
                congr 1; funext i
                exact rotr_eq_shl_or_ushr _ cnt (by omega) hcnt)
              hc0 (hdV vd (by simp [tupDstVecs]))
              (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
            rintro b' ⟨hfr, hval⟩
            refine ⟨hfr, hval.trans ?_⟩
            simpa [BitVec.cast_eq, lift2, hc0', hc1'] using
              ofLanes_v2i64_un (·.rotateRight cnt) va

private theorem armVop_shufd_spec {h : Host} {k : Nat} {t : Ty} {imm : BitVec 8}
    {pas : Tup (PArg Reg VReg ArmCond) [t]} {dsts : Tup (PDst Reg VReg ArmCond) [t]}
    {ci : List Instr} {clob : FlagMask} {va : Val t} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armVopIns (.shufd t imm) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas (va, ()))
    (hwp : (OpCode.shufd t imm).wp (va, ()) P) :
    armNeonMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  rcases hhold with _ | ⟨hha, _⟩
  dsimp only [armVopIns] at hc
  cases h128 : armIs128Vec t with
  | false => simp [h128] at hc
  | true =>
    simp only [h128, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      have ht := armIs128Vec_size h128
      dsimp only [OpCode.wp] at hwp
      have finish : ∀ (emit : VReg → VReg → List Instr)
          (hemit : ∀ [Host] (d a : VReg) (st : MachineData), d ∉ armVecScratch → a ≠ .V30 →
            _root_.Program.wp (emitClean (emit d a))
              (fun b' => NeonStepFrame d st b' ∧
                b'.vregs.get128 d = shuffleDwords (st.vregs.get128 a) imm)
              (fun _ _ => False) st)
          (hce : (armEmitVUnarySeqIns t vd pa emit).map (·, maskNone) = some (ci, clob)),
          armNeonMach.FallsTo armCondReads h k (emitClean ci)
            (tupDstGprs (V := VReg) (C := ArmCond) (ts := [t]) (.vec vd, ()) ++ armScratch)
            (tupDstVecs (R := Reg) (C := ArmCond) (ts := [t]) (.vec vd, ()) ++ armVecScratch)
            clob s
            (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') (.vec vd, ()) rvs) ∧
              armNeonMach.mem s' = armNeonMach.mem s) post := by
        intro emit hemit hce
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hce
        obtain ⟨c0, hc0, rfl, rfl⟩ := hce
        refine armVecOp128_fallsTo ht hwp.2.2 fun {_} => ?_
        refine armWp_mono (armEmitVUnarySeq_wp ht (f := fun x => shuffleDwords x imm)
          (fun d a st => @hemit _ d a st) hc0 (hdV vd (by simp [tupDstVecs]))
          (fun vr hr => hpaV vr (by simpa [tupArgVecs] using hr)) hha) ?_
        rintro b' ⟨hfr, hval⟩
        refine ⟨hfr, hval.trans ?_⟩
        rw [toBits_ofBits]
        rcases armIs128Vec_cases h128 with rfl | rfl <;> rfl
      dsimp only at hc
      by_cases h39 : imm = 0x39#8
      · subst h39
        have hce : (armEmitVUnarySeqIns t vd pa fun d a =>
            [armNeonI (.EXT_16B d a a 4)]).map (·, maskNone) = some (ci, clob) := hc
        exact finish _ (fun {_} d a st _ _ => armEmitSingleUnary_wp
          (f := fun x => shuffleDwords x 0x39#8) (by
            rw [← ext16b_4_eq_shufd_0x39]; exact armNeon_ext16b_fallsTo d a a 4 (by decide) st))
          hce
      · rw [ite_eq_right (by intro e; exact h39 (beq_iff_eq.mp e))] at hc
        by_cases h4E : imm = 0x4E#8
        · subst h4E
          have hce : (armEmitVUnarySeqIns t vd pa fun d a =>
              [armNeonI (.EXT_16B d a a 8)]).map (·, maskNone) = some (ci, clob) := hc
          exact finish _ (fun {_} d a st _ _ => armEmitSingleUnary_wp
            (f := fun x => shuffleDwords x 0x4E#8) (by
              rw [← ext16b_8_eq_shufd_0x4E]
              exact armNeon_ext16b_fallsTo d a a 8 (by decide) st)) hce
        · rw [ite_eq_right (by intro e; exact h4E (beq_iff_eq.mp e))] at hc
          by_cases h93 : imm = 0x93#8
          · subst h93
            have hce : (armEmitVUnarySeqIns t vd pa fun d a =>
                [armNeonI (.EXT_16B d a a 12)]).map (·, maskNone) = some (ci, clob) := hc
            exact finish _ (fun {_} d a st _ _ => armEmitSingleUnary_wp
              (f := fun x => shuffleDwords x 0x93#8) (by
                rw [← ext16b_12_eq_shufd_0x93]
                exact armNeon_ext16b_fallsTo d a a 12 (by decide) st)) hce
          · rw [ite_eq_right (by intro e; exact h93 (beq_iff_eq.mp e))] at hc
            by_cases hE4 : imm = 0xE4#8
            · subst hE4
              have hce : (armEmitVUnarySeqIns t vd pa fun d a =>
                  [armNeonI (.VBIT2 .orr d a a)]).map (·, maskNone) = some (ci, clob) := hc
              exact finish _ (fun {_} d a st _ _ => armEmitSingleUnary_wp
                (f := fun x => shuffleDwords x 0xE4#8) (by
                  rw [← shufd_0xE4_self]
                  exact armNeon_mov_fallsTo d a st)) hce
            · rw [ite_eq_right (by intro e; exact hE4 (beq_iff_eq.mp e))] at hc; cases hc

private theorem armVop_blendw_spec {h : Host} {k : Nat} {t : Ty} {imm : BitVec 8}
    {pas : Tup (PArg Reg VReg ArmCond) [t, t]} {dsts : Tup (PDst Reg VReg ArmCond) [t]}
    {ci : List Instr} {clob : FlagMask} {va vb : Val t} {P : Tup Val [t] → Prop}
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : armVopIns (.blendw t imm) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas (va, vb, ()))
    (hwp : (OpCode.blendw t imm).wp (va, vb, ()) P) :
    armNeonMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  dsimp only [armVopIns] at hc
  cases h128 : armIs128Vec t with
  | false => simp [h128] at hc
  | true =>
    simp only [h128, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨c0, hc0, rfl, rfl⟩ := hc
      have ht := armIs128Vec_size h128
      dsimp only [OpCode.wp] at hwp
      refine armVecOp128_fallsTo ht hwp.2.2 fun {_} => ?_
      refine armWp_mono (armEmitBlendw_wp ht hc0
        (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inl hr))
        (fun vr hr => hpaV vr (by simpa [tupArgVecs] using Or.inr hr)) hha hhb) ?_
      rintro b' ⟨hfr, hval⟩
      refine ⟨hfr, hval.trans ?_⟩
      rw [toBits_ofBits]
      rcases armIs128Vec_cases h128 with rfl | rfl <;> rfl

theorem armVop_spec {h : Host} {k : Nat} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg VReg ArmCond) sig} {dsts : Tup (PDst Reg VReg ArmCond) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val rs → Prop} {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc_in : armVop code pas dsts vh = some (c, clob))
    (hpaG : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ armVecScratch)
    (_hdG : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ armVecScratch)
    (hhold : TRel (armNeonMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armNeonMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch)
      (tupDstVecs dsts ++ armVecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armNeonMach.PDstHolds s') dsts rvs) ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  dsimp only [armVop] at hc_in
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  cases code with
  | copy t => rcases vs with ⟨va, ⟨⟩⟩; exact armVop_copy_spec hc hhold hwp
  | add t => exact armVop_addSub_spec false hc hpaV hhold hwp
  | sub t => exact armVop_addSub_spec true hc hpaV hhold hwp
  | «and» t =>
    rcases vs with ⟨va, vb, ⟨⟩⟩
    exact armVop_bitwise_spec .and (fun _ _ => rfl) (fun _ _ _ _ => BitVec.getLsbD_and)
      hc hpaV hhold hwp
  | «or» t =>
    rcases vs with ⟨va, vb, ⟨⟩⟩
    exact armVop_bitwise_spec .orr (fun _ _ => rfl) (fun _ _ _ _ => BitVec.getLsbD_or)
      hc hpaV hhold hwp
  | xor t =>
    rcases vs with ⟨va, vb, ⟨⟩⟩
    exact armVop_bitwise_spec .eor (fun _ _ => rfl) (fun _ _ _ _ => BitVec.getLsbD_xor)
      hc hpaV hhold hwp
  | not t => rcases vs with ⟨va, ⟨⟩⟩; exact armVop_not_spec hc hpaV hdV hhold hwp
  | shl t => exact armVop_shl_spec hc hpaV hdV hhold hwp
  | lshr t => exact armVop_lshr_spec hc hpaV hdV hhold hwp
  | rotr t => exact armVop_rotr_spec hc hpaV hdV hhold hwp
  | shufd t imm => rcases vs with ⟨va, ⟨⟩⟩; exact armVop_shufd_spec hc hpaV hdV hhold hwp
  | blendw t imm => rcases vs with ⟨va, vb, ⟨⟩⟩; exact armVop_blendw_spec hc hpaV hhold hwp
  | mkpair _ _ => rcases vs with ⟨va, vb, ⟨⟩⟩; exact armEmitMkpair_spec hc hpaG hpaV hhold hwp
  | unpair _ _ => rcases vs with ⟨v, ⟨⟩⟩; exact armEmitUnpair_spec hc hhold hwp
  | _ => dsimp only [armVopIns] at hc; cases hc

theorem armVop_noLab {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg VReg ArmCond) sig} {dsts : Tup (PDst Reg VReg ArmCond) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    (h : armVop code pas dsts vh = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab h l

/-- Certified `VecTarget` instance for Phase-1 AArch64 NEON (`armVec`). -/
theorem armVecSpec :
    VecTarget armNeonMach armVec armCondReads armFrame.sp armScratch armNeonFramePreds.spOk where
  vecScratch_disj := armVec_disj
  vecArgRegs_nodup := armVecArgRegs_nodup
  vecRetRegs_nodup := armVecRetRegs_nodup
  abiVec_slot := armAbiVec_slot
  vmov_spec := armVmov_spec
  vmovi_spec := armVmovi_spec
  vslotSt_spec := armVslotSt_spec
  vslotLd_spec := armVslotLd_spec
  vop_spec := fun {_ _ _ _ _ _ _ vh _ _ _ _ _ _} hc => armVop_spec (vh := vh) hc
  vload_spec := armVload_spec
  vstore_spec := armVstore_spec

end MainSpec

end LeanQbe.T.Arm64
