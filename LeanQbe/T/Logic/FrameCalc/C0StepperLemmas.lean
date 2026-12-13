module

public import LeanQbe.T.Logic.MemLemmas

/-!
# Runtime Weakest-Precondition & Index-Normalization Lemmas for `FC.C0Stepper`

Pure `<= std3` separation-logic load/store rules (`wp_load_of`, `wp_store_of`, `wp_store_bits_of`,
`wp_store_float_of`, `loadVal_*_of_sep`, `storeOk_of_sep`, `storeMem_*_eq`), `BitVec.toNat` /
shift / mask / stride index-normalization lemmas (`normIdx_*`), and propositional congruence
helpers (`fc_ite_pos`, `fc_ite_neg`, `fc_*_eq`) constructed in proof terms by `C0Stepper`.

Split out of `C0Stepper.lean` so proof modules and tactic engines share a lightweight,
zero-`meta` kernel lemma surface (`< 150 KB` public `.olean`).
-/

set_option autoImplicit false

public section

namespace FC.C0Stepper

open Std Std.ExtHashMap LeanQbe.T

theorem wp_load_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (t : Ty) (a : Arg Val i64)
    (k : Val t → Expr Val Cont rs) (m : Mem 64) (v : Val t)
    (hl : loadVal m t a.val = some v) (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t a k) m :=
  ⟨v, hl, hk⟩

theorem fc_ite_pos {α : Sort _} (c : Prop) (dec : Decidable c) (t e : α) (hc : c) :
    @ite α c dec t e = t := by
  haveI := dec; simp [hc]

theorem fc_ite_neg {α : Sort _} (c : Prop) (dec : Decidable c) (t e : α) (hnc : ¬c) :
    @ite α c dec t e = e := by
  haveI := dec; simp [hnc]

theorem wp_store_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (t : Ty) (v : Arg Val t)
    (a : Arg Val i64) (k : Expr Val Cont rs) (m : Mem 64)
    (hok : storeOk m t a.val) (hk : wp Γ Q X k (storeMem m t a.val v.val)) :
    wp Γ Q X (.store v a k) m :=
  ⟨hok, hk⟩

theorem loadVal_bits_of_sep {n : Nat} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m) (hl : bs.length = (Ty.bits n).bytes)
    (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some (BitVec.ofInt n (Int.ofBytes bs)) := by
  unfold loadVal
  rw [Mem.loadInt_sep bs a _ R m h hl hw]
  rfl

theorem loadVal_toBytes_bv_of_sep {n : Nat} {m : Mem 64} {a : BitVec 64} {x : BitVec n}
    {R : Mem 64 → Prop} (h : (Eq ((Int.toBytes (Ty.bits n).bytes x.toInt).At a) ⋆ R) m)
    (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some x := by
  rw [loadVal_toBytes_bits hw h, BitVec.ofInt_toInt]

theorem loadVal_toBytes_bv_of_sep_eq {n : Nat} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec n} {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m)
    (heq : bs = Int.toBytes (Ty.bits n).bytes x.toInt) (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some x := by
  rw [heq] at h
  exact loadVal_toBytes_bv_of_sep h hw

theorem loadVal_float_of_sep {f : Fmt} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m) (hl : bs.length = (Ty.float f).bytes)
    (hw : (Ty.float f).bytes ≤ 2 ^ 64) :
    loadVal m (.float f) a = some (BitVec.ofInt f.width (Int.ofBytes bs)) := by
  unfold loadVal
  rw [Mem.loadInt_sep bs a _ R m h hl hw]
  cases f <;> rfl

theorem loadVal_toBytes_float_of_sep {f : Fmt} {m : Mem 64} {a : BitVec 64} {x : BitVec f.width}
    {R : Mem 64 → Prop} (h : (Eq ((Int.toBytes (Ty.float f).bytes x.toInt).At a) ⋆ R) m)
    (hw : (Ty.float f).bytes ≤ 2 ^ 64) :
    loadVal m (.float f) a = some x := by
  rw [loadVal_float_of_sep h (Int.toBytes_length _ _) hw]
  exact congrArg some
    (BitVec.ofInt_ofBytes_toBytes f.width (Ty.float f).bytes (by cases f <;> rfl) x)

theorem loadVal_toBytes_float_of_sep_eq {f : Fmt} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec f.width} {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m)
    (heq : bs = Int.toBytes (Ty.float f).bytes x.toInt) (hw : (Ty.float f).bytes ≤ 2 ^ 64) :
    loadVal m (.float f) a = some x := by
  rw [heq] at h
  exact loadVal_toBytes_float_of_sep h hw

theorem storeOk_of_sep {t : Ty} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m) (hl : bs.length = t.bytes)
    (hw : t.bytes ≤ 2 ^ 64) : storeOk m t a :=
  ⟨_, Mem.loadInt_sep bs a t.bytes R m h hl hw⟩

theorem storeMem_bits_eq {m : Mem 64} {n k : Nat} {a : BitVec 64} {v : BitVec n}
    (hn : n = 8 * k) :
    storeMem m (.bits n) a v = Mem.storeInt m a k v.toInt := by
  subst hn
  have hk : (Ty.bits (8 * k)).bytes = k := by simp only [Ty.bytes, Ty.size]; omega
  simp only [storeMem, toBits]
  rw [hk, BitVec.setWidth_eq]

theorem storeMem_float_eq {m : Mem 64} {f : Fmt} {k : Nat} {a : BitVec 64} {v : BitVec f.width}
    (hf : f.width = 8 * k) :
    storeMem m (.float f) a v = Mem.storeInt m a k v.toInt := by
  have hk : (Ty.float f).bytes = k := by
    cases f <;> simp only [Fmt.width, Ty.bytes, Ty.size] at hf ⊢ <;> omega
  simp only [storeMem, toBits]
  rw [hk, ← hf, BitVec.setWidth_eq]

theorem wp_store_bits_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (n k : Nat)
    (v : Arg Val (.bits n)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (hn : n = 8 * k) (hok : storeOk m (.bits n) a.val)
    (hk : wp Γ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  ⟨hok, (storeMem_bits_eq hn) ▸ hk⟩

theorem wp_store_float_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (f : Fmt) (k : Nat)
    (v : Arg Val (.float f)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (hf : f.width = 8 * k) (hok : storeOk m (.float f) a.val)
    (hk : wp Γ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  ⟨hok, (storeMem_float_eq hf) ▸ hk⟩

/-! ### Compact `bytes`-native load/store rules (zero `of_decide_eq_true`, single framing proof) -/

theorem ty_bytes_le_u64_1 : (1 : Nat) ≤ 2 ^ 64 := by decide
theorem ty_bytes_le_u64_2 : (2 : Nat) ≤ 2 ^ 64 := by decide
theorem ty_bytes_le_u64_4 : (4 : Nat) ≤ 2 ^ 64 := by decide
theorem ty_bytes_le_u64_8 : (8 : Nat) ≤ 2 ^ 64 := by decide

theorem loadVal_bits_of_bytes {n : Nat} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (bytes a bs ⋆ R) m) (hl : bs.length = (Ty.bits n).bytes)
    (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some (BitVec.ofInt n (Int.ofBytes bs)) :=
  loadVal_bits_of_sep h hl hw

theorem loadVal_toBytes_bv_of_bytes {n : Nat} {m : Mem 64} {a : BitVec 64} {x : BitVec n}
    {R : Mem 64 → Prop} (h : (bytes a (Int.toBytes (Ty.bits n).bytes x.toInt) ⋆ R) m)
    (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some x :=
  loadVal_toBytes_bv_of_sep h hw

theorem loadVal_toBytes_bv_of_bytes_eq {n : Nat} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec n} {R : Mem 64 → Prop} (h : (bytes a bs ⋆ R) m)
    (heq : bs = Int.toBytes (Ty.bits n).bytes x.toInt) (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some x :=
  loadVal_toBytes_bv_of_sep_eq h heq hw

theorem loadVal_toBytes_nat_bv_of_bytes {n : Nat} {m : Mem 64} {a : BitVec 64} {x : BitVec n}
    {R : Mem 64 → Prop} (h : (bytes a (Int.toBytes (Ty.bits n).bytes (x.toNat : Int)) ⋆ R) m)
    (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some x := by
  rw [loadVal_bits_of_bytes h (Int.toBytes_length _ _) hw]
  have hfit : n ≤ 8 * (Ty.bits n).bytes := by simp only [Ty.bytes, Ty.size]; omega
  have hlt : x.toNat < 2 ^ (8 * (Ty.bits n).bytes) :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hfit)
  have hmod : (x.toNat : Int) % (2 : Int) ^ (8 * (Ty.bits n).bytes) = (x.toNat : Int) := by
    have hltI : (x.toNat : Int) < (2 : Int) ^ (8 * (Ty.bits n).bytes) := by exact_mod_cast hlt
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hltI
  rw [ofBytes_toBytes, Int.take, hmod, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem loadVal_singleton_u8_of_bytes {m : Mem 64} {a : BitVec 64} {b : UInt8}
    {R : Mem 64 → Prop} (h : (bytes a [b] ⋆ R) m) :
    loadVal m i8 a = some b.toBitVec := by
  rw [loadVal_bits_of_bytes (n := 8) h rfl ty_bytes_le_u64_1]
  simp [Int.ofBytes]

theorem loadVal_bytes_getD_u8 {m : Mem 64} {a : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} (h : (bytes a ((bs.drop off).take 1) ⋆ R) m)
    (hl : ((bs.drop off).take 1).length = 1) :
    loadVal m i8 a = some (bs.getD off 0).toBitVec := by
  rw [loadVal_bits_of_bytes (n := 8) h hl ty_bytes_le_u64_1]
  have hoff : off < bs.length := by
    simp only [List.length_take, List.length_drop] at hl; omega
  have hdt : (bs.drop off).take 1 = [bs[off]] := by
    rw [List.drop_eq_getElem_cons hoff, List.take_succ_cons, List.take_zero]
  rw [hdt]
  simp [Int.ofBytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff]

theorem loadVal_bytes_getD_u8_zero {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (bytes a (bs.take 1) ⋆ R) m)
    (hl : (bs.take 1).length = 1) :
    loadVal m i8 a = some (bs.getD 0 0).toBitVec :=
  loadVal_bytes_getD_u8 (off := 0) (by simpa using h) (by simpa using hl)

theorem loadVal_float_of_bytes {f : Fmt} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (bytes a bs ⋆ R) m) (hl : bs.length = (Ty.float f).bytes)
    (hw : (Ty.float f).bytes ≤ 2 ^ 64) :
    loadVal m (.float f) a = some (BitVec.ofInt f.width (Int.ofBytes bs)) :=
  loadVal_float_of_sep h hl hw

theorem loadVal_toBytes_float_of_bytes {f : Fmt} {m : Mem 64} {a : BitVec 64} {x : BitVec f.width}
    {R : Mem 64 → Prop} (h : (bytes a (Int.toBytes (Ty.float f).bytes x.toInt) ⋆ R) m)
    (hw : (Ty.float f).bytes ≤ 2 ^ 64) :
    loadVal m (.float f) a = some x :=
  loadVal_toBytes_float_of_sep h hw

theorem loadVal_toBytes_float_of_bytes_eq {f : Fmt} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec f.width} {R : Mem 64 → Prop} (h : (bytes a bs ⋆ R) m)
    (heq : bs = Int.toBytes (Ty.float f).bytes x.toInt) (hw : (Ty.float f).bytes ≤ 2 ^ 64) :
    loadVal m (.float f) a = some x :=
  loadVal_toBytes_float_of_sep_eq h heq hw

theorem wp_store_bits_sep_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (n k : Nat)
    (v : Arg Val (.bits n)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (hn : n = 8 * k) (hw : k ≤ 2 ^ 64)
    (hmem : (bytes a.val bs ⋆ R) m) (hlen : bs.length = k)
    (hk : (bytes a.val (Int.toBytes k v.val.toInt) ⋆ R) (Mem.storeInt m a.val k v.val.toInt) →
      wp Γ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wp Γ Q X (.store v a cont) m := by
  subst hn
  have hkB : (Ty.bits (8 * k)).bytes = k := by simp only [Ty.bytes, Ty.size]; omega
  have hok : storeOk m (.bits (8 * k)) a.val :=
    storeOk_of_sep hmem (hkB.symm ▸ hlen) (hkB.symm ▸ hw)
  have hst : (bytes a.val (Int.toBytes k v.val.toInt) ⋆ R)
      (Mem.storeInt m a.val k v.val.toInt) :=
    Mem.storeInt_sep a.val k bs R m ⟨hmem, hlen⟩ v.val.toInt
  exact wp_store_bits_of Γ Q X (8 * k) k v a cont m rfl hok (hk hst)

theorem wp_store_float_sep_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (f : Fmt) (k : Nat)
    (v : Arg Val (.float f)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (hf : f.width = 8 * k) (hw : k ≤ 2 ^ 64)
    (hmem : (bytes a.val bs ⋆ R) m) (hlen : bs.length = k)
    (hk : (bytes a.val (Int.toBytes k v.val.toInt) ⋆ R) (Mem.storeInt m a.val k v.val.toInt) →
      wp Γ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wp Γ Q X (.store v a cont) m := by
  have hkB : (Ty.float f).bytes = k := by
    cases f <;> simp only [Fmt.width, Ty.bytes, Ty.size] at hf ⊢ <;> omega
  have hok : storeOk m (.float f) a.val :=
    storeOk_of_sep hmem (hkB.symm ▸ hlen) (hkB.symm ▸ hw)
  have hst : (bytes a.val (Int.toBytes k v.val.toInt) ⋆ R)
      (Mem.storeInt m a.val k v.val.toInt) :=
    Mem.storeInt_sep a.val k bs R m ⟨hmem, hlen⟩ v.val.toInt
  exact wp_store_float_of Γ Q X f k v a cont m hf hok (hk hst)

theorem wp_store_i8_sep {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost)
    (v : Arg Val i8) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (hmem : (bytes a.val bs ⋆ R) m) (hlen : bs.length = 1)
    (hk : (bytes a.val (Int.toBytes 1 v.val.toInt) ⋆ R) (Mem.storeInt m a.val 1 v.val.toInt) →
      wp Γ Q X cont (Mem.storeInt m a.val 1 v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  wp_store_bits_sep_of Γ Q X 8 1 v a cont m bs R rfl ty_bytes_le_u64_1 hmem hlen hk

theorem wp_store_i16_sep {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost)
    (v : Arg Val i16) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (hmem : (bytes a.val bs ⋆ R) m) (hlen : bs.length = 2)
    (hk : (bytes a.val (Int.toBytes 2 v.val.toInt) ⋆ R) (Mem.storeInt m a.val 2 v.val.toInt) →
      wp Γ Q X cont (Mem.storeInt m a.val 2 v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  wp_store_bits_sep_of Γ Q X 16 2 v a cont m bs R rfl ty_bytes_le_u64_2 hmem hlen hk

theorem wp_store_i32_sep {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost)
    (v : Arg Val i32) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (hmem : (bytes a.val bs ⋆ R) m) (hlen : bs.length = 4)
    (hk : (bytes a.val (Int.toBytes 4 v.val.toInt) ⋆ R) (Mem.storeInt m a.val 4 v.val.toInt) →
      wp Γ Q X cont (Mem.storeInt m a.val 4 v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  wp_store_bits_sep_of Γ Q X 32 4 v a cont m bs R rfl ty_bytes_le_u64_4 hmem hlen hk

theorem wp_store_i64_sep {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost)
    (v : Arg Val i64) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (hmem : (bytes a.val bs ⋆ R) m) (hlen : bs.length = 8)
    (hk : (bytes a.val (Int.toBytes 8 v.val.toInt) ⋆ R) (Mem.storeInt m a.val 8 v.val.toInt) →
      wp Γ Q X cont (Mem.storeInt m a.val 8 v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  wp_store_bits_sep_of Γ Q X 64 8 v a cont m bs R rfl ty_bytes_le_u64_8 hmem hlen hk

theorem wp_store_f32_sep {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost)
    (v : Arg Val (.float .s)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (hmem : (bytes a.val bs ⋆ R) m) (hlen : bs.length = 4)
    (hk : (bytes a.val (Int.toBytes 4 v.val.toInt) ⋆ R) (Mem.storeInt m a.val 4 v.val.toInt) →
      wp Γ Q X cont (Mem.storeInt m a.val 4 v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  wp_store_float_sep_of Γ Q X .s 4 v a cont m bs R rfl ty_bytes_le_u64_4 hmem hlen hk

theorem wp_store_f64_sep {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost)
    (v : Arg Val (.float .d)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (hmem : (bytes a.val bs ⋆ R) m) (hlen : bs.length = 8)
    (hk : (bytes a.val (Int.toBytes 8 v.val.toInt) ⋆ R) (Mem.storeInt m a.val 8 v.val.toInt) →
      wp Γ Q X cont (Mem.storeInt m a.val 8 v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  wp_store_float_sep_of Γ Q X .d 8 v a cont m bs R rfl ty_bytes_le_u64_8 hmem hlen hk

theorem normIdx_toNat_shiftLeft_nat {w : Nat} (x : BitVec w) (n : Nat) :
    (x <<< n).toNat = (2 ^ n * x.toNat) % 2 ^ w := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem normIdx_toNat_shiftLeft_bv {w w' : Nat} (x : BitVec w) (y : BitVec w') :
    (x <<< y).toNat = (2 ^ y.toNat * x.toNat) % 2 ^ w := by
  rw [BitVec.shiftLeft_eq', normIdx_toNat_shiftLeft_nat]

theorem normIdx_toNat_ushiftRight_nat {w : Nat} (x : BitVec w) (n : Nat) :
    (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem normIdx_toNat_ushiftRight_bv {w w' : Nat} (x : BitVec w) (y : BitVec w') :
    (x >>> y).toNat = x.toNat / 2 ^ y.toNat := by
  rw [BitVec.ushiftRight_eq', normIdx_toNat_ushiftRight_nat]

theorem normIdx_toNat_OfNat (w a : Nat) :
    (OfNat.ofNat a : BitVec w).toNat = a % 2 ^ w := by
  change (BitVec.ofNat w a).toNat = a % 2 ^ w
  exact BitVec.toNat_ofNat a w

theorem normIdx_toNat_zeroExtend {w v : Nat} (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat % 2 ^ v := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]

theorem normIdx_bv32_setWidth64_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem normIdx_bv32_shr1_nat_toNat (x : BitVec 32) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem normIdx_bv32_shr1_toNat (x : BitVec 32) :
    (x >>> 1#32).toNat = x.toNat / 2 := by
  rw [BitVec.ushiftRight_eq', show (1#32).toNat = 1 from rfl]
  exact normIdx_bv32_shr1_nat_toNat x

theorem normIdx_bv32_and_7fffffff_toNat (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem normIdx_nat_not_le (a b : Nat) : (¬a ≤ b) = (b < a) :=
  propext Nat.not_le

theorem normIdx_nat_not_lt (a b : Nat) : (¬a < b) = (b ≤ a) :=
  propext Nat.not_lt

theorem normIdx_not_not_lt (a b : Nat) : (¬¬a < b) = (a < b) :=
  propext Classical.not_not

theorem normIdx_not_not_le (a b : Nat) : (¬¬a ≤ b) = (a ≤ b) :=
  propext Classical.not_not

theorem normIdx_bv_lt {w : Nat} (x y : BitVec w) : (x < y) = (x.toNat < y.toNat) :=
  propext BitVec.lt_def

theorem normIdx_bv_le {w : Nat} (x y : BitVec w) : (x ≤ y) = (x.toNat ≤ y.toNat) :=
  propext BitVec.le_def

theorem normIdx_wrap_elim {t m : Nat} (h : t < m) : t % m = t :=
  Nat.mod_eq_of_lt h

theorem normIdx_multi_wrap_elim {t r k m : Nat} (heq : t = r + m * k) (hlt : r < m) :
    t % m = r := by
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem normIdx_mul_div_cancel_left {c t : Nat} (hc : 0 < c) : c * t / c = t :=
  Nat.mul_div_cancel_left t hc

theorem normIdx_mul_div_cancel_right {c t : Nat} (hc : 0 < c) : t * c / c = t :=
  Nat.mul_div_cancel t hc

theorem normIdx_mod_add_mod (a m b : Nat) : (a % m + b) % m = (a + b) % m := by
  simp [Nat.add_mod]

theorem normIdx_add_mod_mod (a b m : Nat) : (a + b % m) % m = (a + b) % m := by
  simp [Nat.add_mod]

theorem normIdx_mod_mul_mod (a m b : Nat) : (a % m * b) % m = (a * b) % m := by
  simp [Nat.mul_mod]

theorem normIdx_mul_mod_mod (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  simp [Nat.mul_mod]

theorem normIdx_mod_mod (a m : Nat) : a % m % m = a % m :=
  Nat.mod_mod a m

theorem normIdx_mod_2pow32_mod_32 (a : Nat) : a % 2 ^ 32 % 32 = a % 32 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 27, by decide⟩
theorem normIdx_mod_2pow64_mod_64 (a : Nat) : a % 2 ^ 64 % 64 = a % 64 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 58, by decide⟩
theorem normIdx_mod_2pow32_mod_64 (a : Nat) : a % 2 ^ 32 % 64 = a % 64 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 26, by decide⟩
theorem normIdx_mod_2pow16_mod_16 (a : Nat) : a % 2 ^ 16 % 16 = a % 16 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 12, by decide⟩
theorem normIdx_mod_2pow8_mod_8 (a : Nat) : a % 2 ^ 8 % 8 = a % 8 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 5, by decide⟩
theorem normIdx_mod_256_mod_8 (a : Nat) : a % 256 % 8 = a % 8 :=
  Nat.mod_mod_of_dvd a ⟨32, by decide⟩
theorem normIdx_mod_2pow16_mod_2pow32 (a : Nat) : a % 2 ^ 16 % 2 ^ 32 = a % 2 ^ 16 :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt a (by decide)) (by decide))
theorem normIdx_mod_256_mod_2pow32 (a : Nat) : a % 256 % 2 ^ 32 = a % 256 :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt a (by decide)) (by decide))
theorem normIdx_mod_2pow16_mod_32 (a : Nat) : a % 2 ^ 16 % 32 = a % 32 :=
  Nat.mod_mod_of_dvd a ⟨2 ^ 11, by decide⟩
theorem normIdx_mod_256_mod_32 (a : Nat) : a % 256 % 32 = a % 32 :=
  Nat.mod_mod_of_dvd a ⟨8, by decide⟩
theorem normIdx_ofNat32_toNat_mod_32 (n : Nat) : (BitVec.ofNat 32 n).toNat % 32 = n % 32 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow32_mod_32 n
theorem normIdx_ofNat64_toNat_mod_64 (n : Nat) : (BitVec.ofNat 64 n).toNat % 64 = n % 64 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow64_mod_64 n
theorem normIdx_ofNat32_toNat_mod_64 (n : Nat) : (BitVec.ofNat 32 n).toNat % 64 = n % 64 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow32_mod_64 n
theorem normIdx_ofNat16_toNat_mod_16 (n : Nat) : (BitVec.ofNat 16 n).toNat % 16 = n % 16 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow16_mod_16 n
theorem normIdx_ofNat8_toNat_mod_8 (n : Nat) : (BitVec.ofNat 8 n).toNat % 8 = n % 8 := by
  rw [BitVec.toNat_ofNat]; exact normIdx_mod_2pow8_mod_8 n
theorem normIdx_bv64_mul4_toNat (k : BitVec 64) : (k * 4#64).toNat = (4 * k.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mul_comm]
theorem normIdx_bv64_mul8_toNat (k : BitVec 64) : (k * 8#64).toNat = (8 * k.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, show (8#64).toNat = 8 from rfl, Nat.mul_comm]

theorem fc_forall_eq {α : Sort _} {p q : α → Prop} (h : ∀ x, p x = q x) :
    (∀ x, p x) = (∀ x, q x) :=
  propext ⟨fun hp x => (h x) ▸ hp x, fun hq x => (h x) ▸ hq x⟩

theorem fc_imp_eq {p₁ p₂ q₁ q₂ : Prop} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (p₁ → q₁) = (p₂ → q₂) := by
  rw [hp, hq]

theorem fc_exists_eq {α : Sort _} {p q : α → Prop} (h : ∀ x, p x = q x) :
    (∃ x, p x) = (∃ x, q x) :=
  propext ⟨fun ⟨x, hx⟩ => ⟨x, (h x) ▸ hx⟩, fun ⟨x, hx⟩ => ⟨x, (h x) ▸ hx⟩⟩

theorem fc_ite_eq {α : Sort _} (c : Prop) (dec : Decidable c) {t₁ t₂ e₁ e₂ : α}
    (ht : t₁ = t₂) (he : e₁ = e₂) :
    @ite α c dec t₁ e₁ = @ite α c dec t₂ e₂ := by
  rw [ht, he]

theorem fc_dite_eq {α : Sort _} (c : Prop) (dec : Decidable c)
    {t₁ t₂ : c → α} {e₁ e₂ : ¬c → α}
    (ht : ∀ h, t₁ h = t₂ h) (he : ∀ h, e₁ h = e₂ h) :
    @dite α c dec t₁ e₁ = @dite α c dec t₂ e₂ := by
  have ht' : t₁ = t₂ := funext ht
  have he' : e₁ = e₂ := funext he
  rw [ht', he']

end FC.C0Stepper

end
