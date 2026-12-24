module

public import KrakenSDM.Proofs.Decode
public import KrakenSDM.Proofs.MemFieldsN

open Kraken.X64

/-!
# The spec's decoder on an encoder's bytes

`decodeForm_run`: for bytes laid out as the encoder lays them out (an optional `66` prefix, an
optional REX prefix, the opcode with its escape bytes, and the ModRM byte), `decodeForm` returns
`Enc.decode` and leaves the state unchanged. The prefix loop is stepped one byte at a time
(`Decode_Legacy_Prefixes_run`); unrolling it in one go is too slow.
-/

@[expose] public section

namespace KrakenSDM.Spec

def ctx0 (ds : Segment) : Instruction_Context :=
  { segment := ds, seg_prefix_present := false, lock_prefix_present := false, osz_prefix_present := false,
    asz_prefix_present := false, rex_prefix_present := false, vex_prefix_present := false,
    evex_prefix_present := false, rep_prefix := 0, rex2_prefix_present := false, no_track_prefix := false,
    mode := .IA32e_Mode, is_mode64 := true, rex_w := Isa.bv 1 0, rex_r3 := Isa.bv 1 0, rex_r4 := Isa.bv 1 0,
    rex_x3 := Isa.bv 1 0, rex_x4 := Isa.bv 1 0, rex_b3 := Isa.bv 1 0, rex_b4 := Isa.bv 1 0, vvvv := Isa.bv 4 0,
    evex_v4 := Isa.bv 1 0, vex_LL := Isa.bv 2 0, vex_pp := Isa.bv 2 0, evex_z := Isa.bv 1 0,
    evex_LLRC := Isa.bv 2 0, evex_b := Isa.bv 1 0, evex_aaa := Isa.bv 3 0, evex_u := Isa.bv 1 0,
    evex_dfv := Isa.bv 4 0, evex_nd := Isa.bv 1 0, evex_nf := Isa.bv 1 0, evex_scc := Isa.bv 4 0,
    operand_size := 32, address_size := 32 }

theorem setWidth1_eq {n} (x : BitVec n) : x.setWidth 1 = BitVec.ofBool (x.getLsbD 0) := by
  ext i hi; have : i = 0 := by omega
  subst this; simp

theorem Current_Mode_run (σ : St) (h : Inv σ) : Current_Mode.run σ = .ok (.IA32e_Mode, σ) := by
  have hpe := h.paging.2.1; have hlma := h.longMode.2
  simp at hpe hlma
  simp [Current_Mode, CR0, IA32_EFER, CR0_Type.PE, IA32_EFER_Type.LMA, Sliceable.slice, checked, IsaEq.eq, Isa.bv,
    setWidth1_eq, hpe, hlma]

theorem Initial_run (σ : St) (h : Inv σ) : Initial_Instruction_Context.run σ = .ok (ctx0 σ.ds, σ) := by
  simp [Initial_Instruction_Context, DS, Current_Mode_run σ h, In64 σ h.longMode.2 h.cs64, ctx0]
  done

/-- The legacy prefixes the spec's decoder recognises. -/
def legacyPrefixes : List Nat := [0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3]

theorem matchMask_rex (x : BitVec 8) : Isa.matchMask ⟨8, x⟩ "0100xxxx" = (x.toNat / 16 == 4) := by
  revert x; decide

theorem Decode_Legacy_Prefix_other (σ : St) (ctx : Instruction_Context) (x : BitVec 8)
    (hx : x.toNat ∉ legacyPrefixes) :
    (Decode_Legacy_Prefix ⟨8, x⟩ ctx).run σ = .ok ((false, ctx), σ) := by
  simp only [legacyPrefixes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  have e : ∀ n : Nat, n < 256 → x.toNat ≠ n → IsaEq.eq (⟨8, x⟩ : Bits) (Isa.bv 8 n) = false := by
    intro n hn hne; simp [IsaEq.eq, checked, Isa.bv]; intro h; apply hne; rw [h]; simp; omega
  simp [Decode_Legacy_Prefix, Decode_Segment_Prefix, e _ (by decide) hx.1, e _ (by decide) hx.2.1,
    e _ (by decide) hx.2.2.1, e _ (by decide) hx.2.2.2.1, e _ (by decide) hx.2.2.2.2.1,
    e _ (by decide) hx.2.2.2.2.2.1, e _ (by decide) hx.2.2.2.2.2.2.1, e _ (by decide) hx.2.2.2.2.2.2.2.1,
    e _ (by decide) hx.2.2.2.2.2.2.2.2.1, e _ (by decide) hx.2.2.2.2.2.2.2.2.2.1, e _ (by decide) hx.2.2.2.2.2.2.2.2.2.2]

theorem Decode_Legacy_Prefix_66 (σ : St) (ctx : Instruction_Context) :
    (Decode_Legacy_Prefix (Isa.bv 8 0x66) ctx).run σ = .ok ((true, ctx.set_osz_prefix_present true), σ) := by
  simp [Decode_Legacy_Prefix, Decode_Segment_Prefix, IsaEq.eq, checked, Isa.bv]

theorem Decode_Legacy_Prefix_67 (σ : St) (ctx : Instruction_Context) :
    (Decode_Legacy_Prefix (Isa.bv 8 0x67) ctx).run σ = .ok ((true, ctx.set_asz_prefix_present true), σ) := by
  simp [Decode_Legacy_Prefix, Decode_Segment_Prefix, IsaEq.eq, checked, Isa.bv]

theorem Decode_Legacy_Prefix_F2 (σ : St) (ctx : Instruction_Context) :
    (Decode_Legacy_Prefix (Isa.bv 8 0xF2) ctx).run σ = .ok ((true, ctx.set_rep_prefix 0xF2), σ) := by
  simp [Decode_Legacy_Prefix, Decode_Segment_Prefix, IsaEq.eq, checked, Isa.bv, Isa.Unsigned]

theorem Decode_Legacy_Prefix_F3 (σ : St) (ctx : Instruction_Context) :
    (Decode_Legacy_Prefix (Isa.bv 8 0xF3) ctx).run σ = .ok ((true, ctx.set_rep_prefix 0xF3), σ) := by
  simp [Decode_Legacy_Prefix, Decode_Segment_Prefix, IsaEq.eq, checked, Isa.bv, Isa.Unsigned]

/-- The `rep_prefix` the decoder records after prefix byte `b`, from `r` before it: the last `F2` or
`F3` wins. -/
def repStep (r : Int) (b : UInt8) : Int := if b = 0xF2 ∨ b = 0xF3 then (b.toNat : Int) else r

theorem run_forIn_done {β} (a : Nat) (l : List Nat) (b : β) (f : Nat → β → M (ForInStep β)) (σ : St) (c : β)
    (h : (f a b).run σ = .ok (.done c, σ)) : (forIn (a :: l) b f).run σ = .ok (c, σ) := by
  simp [List.forIn_cons, h, Outcome.bind]

theorem run_forIn_yield {β} (a : Nat) (l : List Nat) (b : β) (f : Nat → β → M (ForInStep β)) (σ : St) (c : β)
    (h : (f a b).run σ = .ok (.yield c, σ)) : (forIn (a :: l) b f).run σ = (forIn l c f).run σ := by
  simp [List.forIn_cons, h, Outcome.bind]

/-- The context after legacy prefixes `66` (if `osz`), `67` (if `asz`) and `F2`/`F3` (`rep`, the last
one's value, or 0), and then REX prefix `r` (if any). -/
def ctxP (ds : Segment) (osz : Bool) (rex : Option UInt8) (rep : Int := 0) (asz : Bool := false) :
    Instruction_Context :=
  let c := { ctx0 ds with osz_prefix_present := osz, rep_prefix := rep, asz_prefix_present := asz }
  match rex with
  | none => c
  | some r => Decode_REX_Prefix ⟨8, r.toBitVec⟩ c

/-- The prefix bytes the encoder emits: its legacy prefixes `pre` (`Fields.pre`), then the REX byte,
if any. -/
def prefixBytes (pre : List UInt8) (rex : Option UInt8) : List UInt8 :=
  pre ++ rex.toList

theorem Decode_Legacy_Prefix_2E (σ : St) (ctx : Instruction_Context) (h : ctx.is_mode64 = true) :
    (Decode_Legacy_Prefix (Isa.bv 8 0x2E) ctx).run σ = .ok ((true, ctx), σ) := by
  simp [Decode_Legacy_Prefix, Decode_Segment_Prefix, IsaEq.eq, checked, Isa.bv, h, Logic.not]

/-- The prefix loop's state: context, last byte, offset, whether the last byte was a prefix, done. -/
abbrev PrefixState := Instruction_Context × Bits × Int × Bool × Bool

/-- The legacy prefixes the encoder emits: `66`, `2E`, `F2`, `F3` and `67`. -/
def encPrefix (b : UInt8) : Prop := b = 0x66 ∨ b = 0x2E ∨ b = 0xF2 ∨ b = 0xF3 ∨ b = 0x67

/-- Legacy prefixes `66`, `2E`, `F2`, `F3` and `67` before any REX prefix: each is one iteration of the
prefix loop `F` (`hF`), so the loop steps over all of them. In 64-bit mode `2E` changes nothing. -/
theorem forIn_legacy (σ : St) (ds : Segment) (ip : Bits) (F : Nat → PrefixState → M (ForInStep PrefixState))
    (hF : ∀ a o r z (b : UInt8) (byte : Bits) (off : Int), encPrefix b →
      (Mem_Fetch (ip + off) 8).run σ = .ok (⟨8, b.toBitVec⟩, σ) →
      (F a (ctxP ds o none r z, byte, off, true, false)).run σ =
        .ok (.yield (ctxP ds (o || b == 0x66) none (repStep r b) (z || b == 0x67), ⟨8, b.toBitVec⟩, off + 1, true,
          false), σ))
    (pre : List UInt8) : ∀ (l : List Nat) (o : Bool) (r : Int) (z : Bool) (byte : Bits) (off : Int),
      (∀ b ∈ pre, encPrefix b) → pre.length ≤ l.length →
      (∀ k (hk : k < pre.length), (Mem_Fetch (ip + (off + (k : Int))) 8).run σ = .ok (⟨8, pre[k].toBitVec⟩, σ)) →
      (forIn l (ctxP ds o none r z, byte, off, true, false) F).run σ =
        (forIn (l.drop pre.length) (ctxP ds (o || pre.contains 0x66) none (pre.foldl repStep r)
          (z || pre.contains 0x67),
          pre.foldl (fun _ b => (⟨8, b.toBitVec⟩ : Bits)) byte, off + (pre.length : Int), true, false) F).run σ := by
  induction pre with
  | nil => intro l o r z byte off _ _ _; simp
  | cons b pre ih =>
    intro l o r z byte off hp hl hf
    cases l with
    | nil => simp at hl
    | cons a l =>
      have h0 : (Mem_Fetch (ip + off) 8).run σ = .ok (⟨8, b.toBitVec⟩, σ) := by
        have := hf 0 (by simp)
        rw [show off + ((0 : Nat) : Int) = off by omega] at this
        exact this
      have h := ih l (o || b == 0x66) (repStep r b) (z || b == 0x67) ⟨8, b.toBitVec⟩ (off + 1)
        (fun c hc => hp c (by simp [hc]))
        (Nat.le_of_succ_le_succ hl) (fun k hk => by
          have := hf (k + 1) (by simp; omega)
          simpa [Int.add_assoc, Int.add_comm 1] using this)
      rw [run_forIn_yield _ _ _ _ _ _ (hF a o r z b byte off (hp b (by simp)) h0), h]
      have hcon : ∀ (x : UInt8) (o : Bool), (o || b == x || pre.contains x) = (o || (b :: pre).contains x) := by
        intro x o
        rw [List.contains_cons, Bool.or_assoc]
        by_cases hb : b = x
        · subst hb; simp
        · have h1 : (b == x) = false := beq_false_of_ne hb
          have h2 : (x == b) = false := beq_false_of_ne (Ne.symm hb)
          rw [h1, h2]
      have hd : (a :: l).drop (b :: pre).length = l.drop pre.length := rfl
      rw [hd, ← hcon 0x66 o, ← hcon 0x67 z, show off + 1 + (pre.length : Int) = off + ((b :: pre).length : Int) by
        simp only [List.length_cons]; push_cast; omega]
      rfl

theorem Decode_Legacy_Prefixes_run (σ : St) (h : Inv σ) (ip : Bits) (pre : List UInt8)
    (hpre : ∀ b ∈ pre, encPrefix b) (hlen : pre.length ≤ 5) (osz : Bool) (hosz : pre.contains 0x66 = osz)
    (rep : Int) (hrep : pre.foldl repStep 0 = rep) (asz : Bool) (hasz : pre.contains 0x67 = asz) (rex : Option UInt8)
    (x : UInt8) (hx : x.toNat ∉ legacyPrefixes) (hr : x.toNat / 16 ≠ 4) (hrex : ∀ r ∈ rex, r.toNat / 16 = 4)
    (hf : ∀ k (hk : k < (prefixBytes pre rex ++ [x]).length),
      (Mem_Fetch (ip + (k : Int)) 8).run σ = .ok (⟨8, (prefixBytes pre rex ++ [x])[k].toBitVec⟩, σ)) :
    (Decode_Legacy_Prefixes ip).run σ =
      .ok ((ctxP σ.ds osz rex rep asz, ⟨8, x.toBitVec⟩, ((prefixBytes pre rex).length : Int)), σ) := by
  simp only [Decode_Legacy_Prefixes, Isa.repeatFuel, run_bind, Initial_run σ h, Outcome.bind]
  have hl := Decode_Legacy_Prefix_other σ
  have h66 := Decode_Legacy_Prefix_66 σ
  have h2E := Decode_Legacy_Prefix_2E σ
  have hF2 := Decode_Legacy_Prefix_F2 σ
  have hF3 := Decode_Legacy_Prefix_F3 σ
  have h67 := Decode_Legacy_Prefix_67 σ
  simp only [Isa.bv] at h66 h2E hF2 hF3 h67
  rw [show ctx0 σ.ds = ctxP σ.ds false none 0 false from rfl]
  rw [forIn_legacy σ σ.ds ip _ ?hF pre (List.range 16) false 0 false (Isa.Zero 8) 0 hpre (by simp; omega)
      (fun k hk => by
      have := hf k (by simp [prefixBytes]; omega)
      simp only [Int.zero_add]; rw [this]; congr 3; simp [prefixBytes, List.getElem_append_left hk]),
    Bool.false_or, Bool.false_or, hosz, hrep, hasz]
  case hF =>
    intro a o r z b byte off hb hfb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · simp [hfb, ctxP, ctx0, matchMask_rex, h66, Logic.not, Logic.and, Clear_REX_Prefix, repStep,
        Instruction_Context.set_osz_prefix_present, Instruction_Context.set_rex_prefix_present,
        Instruction_Context.set_rex_w, Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3,
        Instruction_Context.set_rex_b3]
    · simp [hfb, ctxP, ctx0, matchMask_rex, h2E, Logic.not, Logic.and, Clear_REX_Prefix, repStep,
        Instruction_Context.set_rex_prefix_present, Instruction_Context.set_rex_w, Instruction_Context.set_rex_r3,
        Instruction_Context.set_rex_x3, Instruction_Context.set_rex_b3]
    · simp [hfb, ctxP, ctx0, matchMask_rex, hF2, Logic.not, Logic.and, Clear_REX_Prefix, repStep,
        Instruction_Context.set_rep_prefix, Instruction_Context.set_rex_prefix_present,
        Instruction_Context.set_rex_w, Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3,
        Instruction_Context.set_rex_b3]
    · simp [hfb, ctxP, ctx0, matchMask_rex, hF3, Logic.not, Logic.and, Clear_REX_Prefix, repStep,
        Instruction_Context.set_rep_prefix, Instruction_Context.set_rex_prefix_present,
        Instruction_Context.set_rex_w, Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3,
        Instruction_Context.set_rex_b3]
    · simp [hfb, ctxP, ctx0, matchMask_rex, h67, Logic.not, Logic.and, Clear_REX_Prefix, repStep,
        Instruction_Context.set_asz_prefix_present, Instruction_Context.set_rex_prefix_present,
        Instruction_Context.set_rex_w, Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3,
        Instruction_Context.set_rex_b3]
  have hdrop : ∃ a b l, (List.range 16).drop pre.length = a :: b :: l := by
    rcases (show pre.length = 0 ∨ pre.length = 1 ∨ pre.length = 2 ∨ pre.length = 3 ∨ pre.length = 4 ∨
        pre.length = 5 by omega) with
      h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> exact ⟨_, _, _, rfl⟩
  obtain ⟨a, b, l, hd⟩ := hdrop
  rw [hd]
  have hfx : ∀ j (hj : j < (rex.toList ++ [x]).length),
      (Mem_Fetch (ip + ((0 : Int) + (pre.length : Int) + (j : Int))) 8).run σ =
        .ok (⟨8, (rex.toList ++ [x])[j].toBitVec⟩, σ) := by
    intro j hj
    have := hf (pre.length + j) (by simp [prefixBytes] at hj ⊢; omega)
    rw [show (0 : Int) + (pre.length : Int) + (j : Int) = ((pre.length + j : Nat) : Int) by push_cast; omega, this]
    congr 3
    simp [prefixBytes, List.getElem_append_right]
  cases rex with
  | none =>
    have h0 := hfx 0 (by simp)
    simp at h0
    rw [run_forIn_done _ _ _ _ _ (ctxP σ.ds osz none rep asz, ⟨8, x.toBitVec⟩, (pre.length : Int), false, true)]
    · simp [prefixBytes]
    · simp [h0, ctx0, ctxP, matchMask_rex, hr, hl _ x.toBitVec hx, Logic.not, Logic.and]
  | some r =>
    have h0 := hfx 0 (by simp)
    have h1 := hfx 1 (by simp)
    simp at h0 h1
    rw [run_forIn_yield _ _ _ _ _ (ctxP σ.ds osz (some r) rep asz, ⟨8, r.toBitVec⟩, (pre.length : Int) + 1, true, false)]
    · rw [run_forIn_done _ _ _ _ _ (ctxP σ.ds osz (some r) rep asz, ⟨8, x.toBitVec⟩, (pre.length : Int) + 1, false, true)]
      · simp [prefixBytes]
      · simp [h1, ctx0, ctxP, matchMask_rex, hr, hl _ x.toBitVec hx, Logic.not, Logic.and, Int.add_assoc]
    · simp [h0, ctx0, ctxP, matchMask_rex, (by simpa using hrex r rfl), Logic.not, Logic.and]

theorem bits_add_add (ip : Bits) (a b : Int) : ip + a + b = ip + (a + b) := by
  obtain ⟨w, v⟩ := ip
  show (⟨w, v + BitVec.ofInt w a + BitVec.ofInt w b⟩ : Bits) = ⟨w, v + BitVec.ofInt w (a + b)⟩
  rw [BitVec.ofInt_add, BitVec.add_assoc]

theorem ctxP_mode64 (ds : Segment) (osz : Bool) (rex : Option UInt8) (rep : Int) (asz : Bool := false) :
    (ctxP ds osz rex rep asz).is_mode64 = true := by
  cases rex <;> rfl

theorem ctxP_asz (ds : Segment) (osz : Bool) (rex : Option UInt8) (rep : Int) (asz : Bool := false) :
    (ctxP ds osz rex rep asz).asz_prefix_present = asz := by
  cases rex <;> rfl

/-- The operand size the spec's decoder computes from `66` and REX.W. -/
def oszOf (osz : Bool) (rex : Option UInt8) : Int :=
  if (rex.map (·.toNat / 8 % 2 == 1)).getD false then 64 else if osz then 16 else 32

theorem bit_slice (r : UInt8) (i : Nat) :
    BitVec.setWidth 1 (r.toBitVec >>> i) = BitVec.ofNat 1 (r.toNat / 2 ^ i % 2) := by
  apply BitVec.eq_of_toNat_eq
  have := r.toBitVec.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec]
  omega

theorem rex_w_slice (r : UInt8) :
    ((⟨1, BitVec.setWidth 1 (r.toBitVec >>> 3)⟩ : Bits) = Isa.bv 1 0) ↔ ¬(r.toNat / 8 % 2 = 1) := by
  rw [bit_slice]; simp only [Isa.bv, Bits.mk.injEq, true_and, heq_eq_eq]
  constructor
  · intro hh h1; have := congrArg BitVec.toNat hh; simp at this; omega
  · intro hh; apply BitVec.eq_of_toNat_eq; simp; omega

theorem Operand_Size_run (σ : St) (h : Inv σ) (ds : Segment) (osz : Bool) (rex : Option UInt8) (rep : Int)
    (asz : Bool := false) (a : Int := 64) :
    (Operand_Size ((ctxP ds osz rex rep asz).set_address_size a)).run σ = .ok (oszOf osz rex, σ) := by
  cases rex <;>
    simp [Operand_Size, In64 σ h.longMode.2 h.cs64, ctxP, ctx0, oszOf, Decode_REX_Prefix, Logic.or,
      Instruction_Context.set_address_size, Instruction_Context.set_rex_prefix_present, Instruction_Context.set_rex_w,
      Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3, Instruction_Context.set_rex_b3, rex_w_slice]
  all_goals (try split) <;> simp_all [Isa.bv]

theorem Decode_Prefixes_run (σ : St) (h : Inv σ) (ip : Bits) (pre : List UInt8)
    (hpre : ∀ b ∈ pre, encPrefix b) (hlen : pre.length ≤ 5) (osz : Bool) (hosz : pre.contains 0x66 = osz)
    (rep : Int) (hrep : pre.foldl repStep 0 = rep) (asz : Bool) (hasz : pre.contains 0x67 = asz) (rex : Option UInt8)
    (map : Instruction_Map) (esc : List UInt8) (hesc : escOf map = some esc) (x : UInt8)
    (hx : (esc ++ [x])[0]!.toNat ∉ legacyPrefixes ++ [0x62, 0xC4, 0xC5, 0xD5])
    (hr : (esc ++ [x])[0]!.toNat / 16 ≠ 4) (hrex : ∀ r ∈ rex, r.toNat / 16 = 4)
    (h0F : map = .Map_Legacy_0 → x.toNat ≠ 0x0F) (hm : map = .Map_Legacy_1 → x.toNat ≠ 0x38 ∧ x.toNat ≠ 0x3A)
    (hf : ∀ k (hk : k < (prefixBytes pre rex ++ esc ++ [x]).length),
      (Mem_Fetch (ip + (k : Int)) 8).run σ = .ok (⟨8, (prefixBytes pre rex ++ esc ++ [x])[k].toBitVec⟩, σ)) :
    (Decode_Prefixes ip).run σ =
      .ok ((((ctxP σ.ds osz rex rep asz).set_address_size (if asz then 32 else 64)).set_operand_size
        (oszOf osz rex), map, ip + (((prefixBytes pre rex).length + esc.length : Nat) : Int)), σ) := by
  have hne : ∀ (y : UInt8) (n : Nat), n < 256 → y.toNat ≠ n → IsaEq.eq (⟨8, y.toBitVec⟩ : Bits) (Isa.bv 8 n) = false := by
    intro y n hn hyn; simp [IsaEq.eq, checked, Isa.bv]; intro hh; apply hyn
    have := congrArg BitVec.toNat hh; simp at this; omega
  have hpre := Decode_Legacy_Prefixes_run σ h ip pre hpre hlen osz hosz rep hrep asz hasz rex (esc ++ [x])[0]! (by
      intro hh; exact hx (List.mem_append_left _ hh)) hr hrex (by
    intro k hk
    have hk' : k < (prefixBytes pre rex ++ esc ++ [x]).length := by
      cases map <;> simp [escOf] at hesc <;> subst hesc <;> simp at hk ⊢ <;> omega
    rw [hf k hk']
    congr 3
    cases map <;> simp [escOf] at hesc <;> subst hesc
    · simp
    all_goals
      by_cases hlt : k < (prefixBytes pre rex).length
      · simp [List.getElem_append_left hlt]
      · simp at hk; have : k = (prefixBytes pre rex).length := by omega
        subst this; simp)
  have hy : ∀ n ∈ [0x62, 0xC4, 0xC5, 0xD5],
      IsaEq.eq (⟨8, (esc ++ [x])[0]!.toBitVec⟩ : Bits) (Isa.bv 8 n) = false := by
    intro n hn; exact hne _ _ (by simp at hn; omega) (fun hh => hx (List.mem_append_right _ (hh ▸ hn)))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hy
  simp only [Decode_Prefixes, run_bind, hpre, Outcome.bind, Address_Size, ctxP_mode64, ctxP_asz, ite_true,
    run_pure, Fetch_Extended_Prefix_Bytes, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, Bool.false_eq_true, ite_false,
    Logic.and, Bool.false_and]
  simp only [Operand_Size_run σ h _ _ _ _ _ _, Outcome.bind]
  cases map <;> simp [escOf] at hesc <;> subst hesc
  · have h0 := hne x 0x0F (by decide) (h0F rfl)
    simp [Decode_Legacy_Map, h0]
  · have hf1 := hf ((prefixBytes pre rex).length + 1) (by simp)
    simp [List.getElem_append_right] at hf1
    have h0 : IsaEq.eq (⟨8, (0x0F : UInt8).toBitVec⟩ : Bits) (Isa.bv 8 0x0F) = true := by decide
    obtain ⟨h38, h3A⟩ := hm rfl
    have h56 : (⟨8, x.toBitVec⟩ : Bits) ≠ Isa.bv 8 0x38 := by
      have := hne x 0x38 (by decide) h38; simp [IsaEq.eq, checked] at this; exact this
    have h58 : (⟨8, x.toBitVec⟩ : Bits) ≠ Isa.bv 8 0x3A := by
      have := hne x 0x3A (by decide) h3A; simp [IsaEq.eq, checked] at this; exact this
    simp only [Isa.bv, ne_eq, Bits.mk.injEq, true_and, heq_eq_eq] at h56 h58
    simp [Decode_Legacy_Map, bits_add_add, hf1, h56, h58, Isa.bv]
    done
  all_goals
    have hf1 := hf ((prefixBytes pre rex).length + 1) (by simp)
    simp [List.getElem_append_right] at hf1
    simp [Decode_Legacy_Map, bits_add_add, hf1, Isa.bv]



/-- What `decodeForm` needs of an opcode byte `b` in map `map` (escape bytes `esc`): a byte that is
not a prefix and not an escape. -/
def FormEncoding.byteOk (map : Instruction_Map) (esc : List UInt8) (b : Nat) : Bool :=
  let first := ((esc ++ [UInt8.ofNat b])[0]!).toNat
  b < 256 && !(legacyPrefixes ++ [0x62, 0xC4, 0xC5, 0xD5]).contains first && first / 16 != 4 &&
    (map != .Map_Legacy_0 || b != 0x0F) && (map != .Map_Legacy_1 || (b != 0x38 && b != 0x3A))

/-- What `decodeForm` needs of a form's encoding string: an opcode map in scope, opcode bytes that
are not prefixes (all eight of a `+r` opcode, whose base has its low three bits clear), and only a
`66`, `F2` or `F3` mandatory prefix. A form whose map has no escape bytes must be a VEX form, with a
single opcode byte and no `+r`. Checked for every form by `FormName.valid`. -/
def FormEncoding.valid (enc : FormEncoding) : Bool :=
  match escOf enc.map with
  | none =>
    enc.vex.isSome && enc.opcode < 256 && !enc.plusR &&
    (enc.mandatoryPrefix == none || enc.mandatoryPrefix == some 0x66 || enc.mandatoryPrefix == some 0xF2 ||
      enc.mandatoryPrefix == some 0xF3) &&
    (match enc.modrm with | some (some n) => n < 8 | _ => true)
  | some esc =>
    (List.range (if enc.plusR then 8 else 1)).all (fun k => FormEncoding.byteOk enc.map esc (enc.opcode + k)) &&
    (!enc.plusR || enc.opcode % 8 == 0) &&
    (enc.mandatoryPrefix == none || enc.mandatoryPrefix == some 0x66 || enc.mandatoryPrefix == some 0xF2 ||
      enc.mandatoryPrefix == some 0xF3) &&
    (match enc.modrm with | some (some n) => n < 8 | _ => true)

theorem FormName.valid (f : FormName) : f.encoding.valid = true := by
  cases f <;> rfl

/-- The REX fields are bits. -/
structure Fields.Bits1 (f : Fields) : Prop where
  r : f.rexR ≤ 1
  x : f.rexX ≤ 1
  b : f.rexB ≤ 1

theorem rex_byte (f : Fields) (rex : Option UInt8) (h : f.rex? = some rex) (hb : f.Bits1) :
    (∀ r ∈ rex, r.toNat / 16 = 4) ∧ oszOf f.osz rex = (if f.rexW then 64 else if f.osz then 16 else 32) ∧
    ∀ ds rep asz, ((ctxP ds f.osz rex rep asz).set_address_size (if asz then 32 else 64)).set_operand_size
        (oszOf f.osz rex) =
      { segment := ds, seg_prefix_present := false, lock_prefix_present := false,
        osz_prefix_present := f.osz, asz_prefix_present := asz, rex_prefix_present := rex.isSome,
        vex_prefix_present := false, evex_prefix_present := false, rep_prefix := rep,
        rex2_prefix_present := false, no_track_prefix := false, mode := .IA32e_Mode, is_mode64 := true,
        rex_w := Isa.bv 1 f.rexW.toNat, rex_r3 := Isa.bv 1 f.rexR, rex_r4 := Isa.bv 1 0, rex_x3 := Isa.bv 1 f.rexX,
        rex_x4 := Isa.bv 1 0, rex_b3 := Isa.bv 1 f.rexB, rex_b4 := Isa.bv 1 0, vvvv := Isa.bv 4 0,
        evex_v4 := Isa.bv 1 0, vex_LL := Isa.bv 2 0, vex_pp := Isa.bv 2 0, evex_z := Isa.bv 1 0,
        evex_LLRC := Isa.bv 2 0, evex_b := Isa.bv 1 0, evex_aaa := Isa.bv 3 0, evex_u := Isa.bv 1 0,
        evex_dfv := Isa.bv 4 0, evex_nd := Isa.bv 1 0, evex_nf := Isa.bv 1 0, evex_scc := Isa.bv 4 0,
        operand_size := if f.rexW then 64 else if f.osz then 16 else 32,
        address_size := if asz then 32 else 64 } := by
  obtain ⟨hr, hx, hb⟩ := hb
  simp only [Fields.rex?] at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    split
    · rename_i hu
      have hw : f.rexW.toNat ≤ 1 := Bool.toNat_le _
      have hn : (UInt8.ofNat (0x40 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB)).toNat =
          64 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB := by
        rw [UInt8.toNat_ofNat']; omega
      generalize UInt8.ofNat (0x40 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB) = r at hn ⊢
      have hbit : ∀ (i v : Nat), v = (64 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB) / 2 ^ i % 2 →
          (Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) (i : Int) 1) = Isa.bv 1 v := by
        intro i v hv
        simp only [Sliceable.slice, checked, Isa.bv]
        show (⟨1, BitVec.setWidth 1 (r.toBitVec >>> i)⟩ : Bits) = _
        rw [bit_slice, hn, hv]
      have h3 : Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) 3 1 = Isa.bv 1 f.rexW.toNat :=
        hbit 3 f.rexW.toNat (by cases f.rexW <;> simp <;> omega)
      have h2 : Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) 2 1 = Isa.bv 1 f.rexR := hbit 2 f.rexR (by omega)
      have h1 : Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) 1 1 = Isa.bv 1 f.rexX := hbit 1 f.rexX (by omega)
      have h0 : Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) 0 1 = Isa.bv 1 f.rexB := hbit 0 f.rexB (by omega)
      refine ⟨by simp; omega, ?_, fun ds rep asz => ?_⟩
      · simp only [oszOf, Option.map_some, Option.getD_some, hn]
        cases f.rexW <;> simp <;> omega
      · simp only [ctxP, ctx0, Decode_REX_Prefix, Id.run, Instruction_Context.set_rex_prefix_present,
          Instruction_Context.set_rex_w, Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3,
          Instruction_Context.set_rex_b3, Instruction_Context.set_address_size, Instruction_Context.set_operand_size]
        simp only [pure]
        rw [h3, h2, h1, h0]
        simp [oszOf, hn]
        cases f.rexW <;> simp <;> omega
    · rename_i hu
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hu
      obtain ⟨⟨⟨⟨hw, hR⟩, hX⟩, hB⟩, hn⟩ := hu
      simp at hw
      simp only [hw, hR, hX, hB]
      refine ⟨by simp, by simp [oszOf], fun ds rep asz => ?_⟩
      simp [ctxP, ctx0, oszOf, Instruction_Context.set_address_size, Instruction_Context.set_operand_size]

theorem bits64_add (a : BitVec 64) (n : Nat) : (⟨64, a⟩ : Bits) + (n : Int) = ⟨64, a + BitVec.ofNat 64 n⟩ := by
  show (⟨64, _ + BitVec.ofInt 64 (n : Int)⟩ : Bits) = _
  rw [BitVec.ofInt_natCast]

theorem fetch_byte (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (k : Nat) (hk : k < e.bytes.length) (h15 : k < 15) :
    (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) 8).run σ = .ok (⟨8, e.bytes[k].toBitVec⟩, σ) := by
  have hf := fetch_placed e p σ h hp hrip k 8 (by simp; omega) (by simp; omega)
  have ha : ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) = ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ := by
    show (⟨64, _ + BitVec.ofInt 64 (k : Int)⟩ : Bits) = _
    rw [BitVec.ofInt_natCast]
  rw [ha, hf]
  have hd : (e.bytes.drop k).take ((8 : Int) / 8).toNat = [e.bytes[k]] := by
    simp [List.take_one, List.head?_drop, List.getElem?_eq_getElem hk]
  rw [hd]
  simp

theorem slice8 (x : UInt8) (lo w : Nat) :
    Sliceable.slice (⟨8, x.toBitVec⟩ : Bits) (lo : Int) (w : Int) = ⟨w, BitVec.ofNat w (x.toNat / 2 ^ lo % 2 ^ w)⟩ := by
  simp only [Sliceable.slice, checked, Int.toNat_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The ModRM byte the encoder emits for `mod`, `reg` and `r/m`. -/
def modrmByte (m r rm : Nat) : UInt8 := UInt8.ofNat (64 * m + 8 * r + rm)

theorem modrm_slices (m r rm : Nat) (hm : m < 4) (hr : r < 8) (hrm : rm < 8) :
    Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 6 2 = Isa.bv 2 m ∧
    Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 3 3 = Isa.bv 3 r ∧
    Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 0 3 = Isa.bv 3 rm := by
  have hn : (modrmByte m r rm).toNat = 64 * m + 8 * r + rm := by
    simp only [modrmByte]; rw [UInt8.toNat_ofNat']; omega
  have s6 : Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 6 2 = _ := slice8 (modrmByte m r rm) 6 2
  have s3 : Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 3 3 = _ := slice8 (modrmByte m r rm) 3 3
  have s0 : Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 0 3 = _ := slice8 (modrmByte m r rm) 0 3
  refine ⟨?_, ?_, ?_⟩
  · rw [s6, hn]; simp only [Isa.bv]; congr 2; omega
  · rw [s3, hn]; simp only [Isa.bv]; congr 2; omega
  · rw [s0, hn]; simp only [Isa.bv]; congr 2; omega

/-- The ModRM byte of `f`, if it has one, as `Fields.finish` emits it. -/
def Fields.modrmBytes (f : Fields) : List UInt8 :=
  (f.modrm.map fun (m, r, rm) => UInt8.ofNat (64 * m + 8 * r + rm)).toList

/-- An encoder's fields agree with form `form`'s encoding string and operand size `os`. -/
structure Fits (form : FormName) (f : Fields) (os : Int) : Prop where
  bits : f.Bits1
  modrmB : ∀ m r rm, f.modrm = some (m, r, rm) → m < 4 ∧ r < 8 ∧ rm < 8
  /-- The opcode byte, plus `k` for a `+r` opcode. -/
  opcode : ∃ esc k, escOf form.encoding.map = some esc ∧ f.opcode = esc ++ [UInt8.ofNat (form.encoding.opcode + k)] ∧
    k < 8 ∧ (form.encoding.plusR = false → k = 0)
  osz : form.encoding.mandatoryPrefix = some 0x66 → f.osz = true
  modrm : match form.encoding.modrm with
    | none => f.modrm = none
    | some none => f.modrm.isSome
    | some (some n) => ∃ m rm, f.modrm = some (m, n, rm)
  mem : ∀ m r rm, f.modrm = some (m, r, rm) → (m = 3 ↔ form.encoding.memory = false)
  size : form.encoding.sizeFor (if f.rexW then 64 else if f.osz then 16 else 32) = os
  /-- A second `66` only with the first. -/
  osz2 : f.osz2 = true → f.osz = true
  /-- A mandatory `F2` or `F3` is the fields' `F2`/`F3` prefix. -/
  rep : ∀ p, form.encoding.mandatoryPrefix = some p → p ≠ 0x66 → f.rep = RepPrefix.ofMandatory (some p)

/-- The legacy prefixes of fields that `Fits` admits are `67`, `66`s, `2E`, `F2` and `F3`, at most five,
contain a `66` exactly when `osz` and a `67` exactly when `asz`, and leave the decoder's `rep_prefix`
at `repByte`. -/
theorem Fields.pre_ok (f : Fields) (h2 : f.osz2 = true → f.osz = true) :
    (∀ b ∈ f.pre, encPrefix b) ∧ f.pre.length ≤ 5 ∧ f.pre.contains 0x66 = f.osz ∧
      f.pre.foldl repStep 0 = f.repByte ∧ f.pre.contains 0x67 = f.asz := by
  obtain ⟨osz, _, _, _, _, _, _, _, _, _, _, osz2, seg, asz, rp⟩ := f
  simp only at h2
  cases asz <;> cases osz <;> cases osz2 <;> rcases seg with _ | ⟨⟩ <;> rcases rp with _ | ⟨⟩ | ⟨⟩ <;>
    simp_all [Fields.pre, Fields.repByte, SegPrefix.byte, RepPrefix.byte, encPrefix, repStep] <;> decide

/-! ### `decodeForm` in stages

`decodeForm_run` is proved in three stages: the prefixes and the mandatory-prefix check
(`decodeForm_prefixes`), the opcode byte (`decodeOpcode_run`), and the ModRM byte
(`decodeModrm_run`). `decodeOpcode` and `decodeModrm` are `decodeForm` from the opcode byte and from
the ModRM byte on. -/

/-- `decodeForm` from the ModRM byte on, after the opcode byte, with `ip` the address after it. -/
def decodeModrm (enc : FormEncoding) (context : Instruction_Context) (opcode ip : Bits)
    (operand_size address_size : Int) : M Decode :=
  match enc.modrm with
  | none =>
    return { ip, context, mod := Isa.bv 2 0, reg := Isa.bv 3 0, rm := Isa.bv 3 0, opcode, operand_size,
             address_size, stack_address_size := 64 }
  | some digit => do
    let modrm ← Mem_Fetch ip 8
    let mod := Sliceable.slice modrm 6 2
    let reg := Sliceable.slice modrm 3 3
    unless (mod.v.toNat != 3) = enc.memory do Isa.fail "the ModRM mod field is not the form's operand kind"
    if let some n := digit then
      unless reg.v.toNat == n do Isa.fail "the ModRM reg field is not the form's /digit"
    return { ip := ip + (1 : Int), context, mod, reg,
             rm := Sliceable.slice modrm 0 3, opcode, operand_size, address_size,
             stack_address_size := 64 }

/-- `decodeForm` from the opcode byte on, at `opcode_ip`. -/
def decodeOpcode (enc : FormEncoding) (context : Instruction_Context) (opcode_ip : Bits) : M Decode := do
  let opcode ← Mem_Fetch opcode_ip 8
  unless (if enc.plusR then opcode.v.toNat / 8 == enc.opcode / 8 else opcode.v.toNat == enc.opcode) do
    Isa.fail "the opcode is not the form's"
  decodeModrm enc context opcode (opcode_ip + (1 : Int))
    (enc.operandSize.getD (if enc.default64 && context.operand_size == 32 then 64 else context.operand_size))
    context.address_size

/-- The context the spec's prefix decoder builds from the encoder's prefixes is `Enc.contextA`. -/
theorem ctx_contextA (e : Enc) (rex : Option UInt8) (hrex : e.fields.rex? = some rex) (hb : e.fields.Bits1)
    (ds : Segment) :
    ((ctxP ds e.fields.osz rex e.fields.repByte e.fields.asz).set_address_size
      (if e.fields.asz then 32 else 64)).set_operand_size (oszOf e.fields.osz rex) = e.contextA ds := by
  rw [(rex_byte e.fields rex hrex hb).2.2]
  simp [Enc.contextA, Enc.context, Enc.addressSize, hrex]

/-- The prefix stage: `decodeForm` reads the encoder's prefixes and escape bytes, and its mandatory
prefix is there; what remains is `decodeOpcode` at the opcode byte. -/
theorem decodeForm_prefixes (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ)
    (hrip : σ.rip = p.lower.toBitVec) (rex : Option UInt8) (hrex : e.fields.rex? = some rex)
    (hfits : Fits e.form e.fields e.operandSize) (esc : List UInt8) (hesc : escOf e.form.encoding.map = some esc)
    (b : Nat) (hpre : ((esc ++ [UInt8.ofNat b])[0]!).toNat ∉ legacyPrefixes ++ [0x62, 0xC4, 0xC5, 0xD5])
    (h4 : ((esc ++ [UInt8.ofNat b])[0]!).toNat / 16 ≠ 4)
    (h0F : e.form.encoding.map = .Map_Legacy_0 → (UInt8.ofNat b).toNat ≠ 0x0F)
    (h38 : e.form.encoding.map = .Map_Legacy_1 → (UInt8.ofNat b).toNat ≠ 0x38 ∧ (UInt8.ofNat b).toNat ≠ 0x3A)
    (hmp : e.form.encoding.mandatoryPrefix = none ∨ e.form.encoding.mandatoryPrefix = some 0x66 ∨
      e.form.encoding.mandatoryPrefix = some 0xF2 ∨ e.form.encoding.mandatoryPrefix = some 0xF3)
    (hfb : ∀ k (hk : k < (prefixBytes e.fields.pre rex ++ esc ++ [UInt8.ofNat b]).length),
      (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) 8).run σ =
        .ok (⟨8, (prefixBytes e.fields.pre rex ++ esc ++ [UInt8.ofNat b])[k].toBitVec⟩, σ)) :
    (decodeForm e.form).run σ = (decodeOpcode e.form.encoding (e.contextA σ.ds)
      ((⟨64, p.lower.toBitVec⟩ : Bits) + (((prefixBytes e.fields.pre rex).length + esc.length : Nat) : Int))).run σ := by
  obtain ⟨hrx, -, -⟩ := rex_byte e.fields rex hrex hfits.bits
  have hP := Fields.pre_ok e.fields hfits.osz2
  have hdp := Decode_Prefixes_run σ h ⟨64, p.lower.toBitVec⟩ e.fields.pre hP.1 hP.2.1 e.fields.osz hP.2.2.1
    e.fields.repByte hP.2.2.2.1 e.fields.asz hP.2.2.2.2 rex e.form.encoding.map esc hesc (UInt8.ofNat b) hpre h4 hrx
    h0F h38 hfb
  rw [ctx_contextA e rex hrex hfits.bits] at hdp
  have hrb : ∀ p, e.form.encoding.mandatoryPrefix = some p → p ≠ 0x66 →
      ((e.contextA σ.ds).rep_prefix == (p : Int)) = true := by
    intro p hm hp
    have := hfits.rep p hm hp
    rcases hmp with h' | h' | h' | h' <;> rw [h'] at hm <;> cases hm
    · exact absurd rfl hp
    all_goals simp [Enc.contextA, Enc.context, Fields.repByte, this, RepPrefix.ofMandatory, RepPrefix.byte]
  have hctxv : (e.contextA σ.ds).vex_prefix_present = false ∧ (e.contextA σ.ds).evex_prefix_present = false :=
    ⟨rfl, rfl⟩
  simp only [decodeForm, run_bind, RIP, run_get, run_pure, Outcome.bind, hrip, hdp, beq_self_eq_true, ite_true,
    hctxv.1, hctxv.2, Bool.or_false, Bool.false_eq_true, ite_false]
  rcases hmp with hm | hm | hm | hm
  · rw [hm]; rfl
  · have ho : (e.contextA σ.ds).osz_prefix_present = true := hfits.osz hm
    rw [hm]; simp only [ho, ite_true]; rfl
  · rw [hm]; simp only [hrb _ hm (by decide), ite_true]; rfl
  · rw [hm]; simp only [hrb _ hm (by decide), ite_true]; rfl

/-- The ModRM stage: with the opcode byte read, `decodeModrm` reads the ModRM byte, if the form has
one, and returns `Enc.decodeA`. The opcode byte is at `pc + n`. -/
theorem decodeModrm_run (e : Enc) (pc : BitVec 64) (σ : St) (n : Nat)
    (hfits : Fits e.form e.fields e.operandSize)
    (hip : e.ipOffset = n + 1 + e.fields.modrmBytes.length)
    (hfm : ∀ m r rm, e.fields.modrm = some (m, r, rm) →
      (Mem_Fetch (⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ : Bits) 8).run σ = .ok (⟨8, (modrmByte m r rm).toBitVec⟩, σ)) :
    (decodeModrm e.form.encoding (e.contextA σ.ds) (Isa.bv 8 (e.fields.opcode.getLast?.getD 0).toNat)
      ⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ e.operandSize e.addressSize).run σ = .ok (e.decodeA pc σ.ds, σ) := by
  have hmod := hfits.modrm
  unfold decodeModrm
  cases hmd : e.form.encoding.modrm with
  | none =>
    rw [hmd] at hmod
    have hip' : e.ipOffset = n + 1 := by simp [hip, Fields.modrmBytes, hmod]
    simp [Enc.decodeA, Enc.contextA, Enc.decode, hmod, hip', Isa.bv]
  | some d =>
    rw [hmd] at hmod
    obtain ⟨m, r, rm, hmr⟩ : ∃ m r rm, e.fields.modrm = some (m, r, rm) := by
      cases d with
      | none => obtain ⟨⟨m, r, rm⟩, hh⟩ := Option.isSome_iff_exists.mp hmod; exact ⟨m, r, rm, hh⟩
      | some n => obtain ⟨m, rm, hh⟩ := hmod; exact ⟨m, n, rm, hh⟩
    obtain ⟨hm4, hr8, hrm8⟩ := hfits.modrmB m r rm hmr
    have hip' : e.ipOffset = n + 1 + 1 := by simp [hip, Fields.modrmBytes, hmr]
    obtain ⟨s6, s3, s0⟩ := modrm_slices m r rm hm4 hr8 hrm8
    simp only [run_bind, hfm m r rm hmr, Outcome.bind, s6, s3, s0]
    have hkind : ((modrmByte m r rm).toNat >>> 6 % 4 != 3) = e.form.encoding.memory := by
      have hm' : (modrmByte m r rm).toNat >>> 6 % 4 = m := by
        simp only [modrmByte]; rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
      have hk := hfits.mem m r rm hmr
      rw [hm']; cases hme : e.form.encoding.memory <;> simp_all
    have hipb : (⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ : Bits) + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := by
      rw [hip', show ((1 : Int)) = ((1 : Nat) : Int) from rfl, bits64_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases d with
    | none =>
      simp [hkind, hipb, Enc.decodeA, Enc.contextA, Enc.decode, hmr]
    | some k =>
      obtain ⟨m', rm', hh⟩ := hmod
      rw [hmr] at hh; cases hh
      have hr : (modrmByte m r rm).toNat >>> 3 % 8 = r := by
        simp only [modrmByte]; rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
      simp [hkind, hr, hipb, Enc.decodeA, Enc.contextA, Enc.decode, hmr]

/-- The opcode stage: `decodeOpcode` reads the encoder's opcode byte `b` at `pc + n`, which matches the
form, and goes on to the ModRM stage. -/
theorem decodeOpcode_run (e : Enc) (pc : BitVec 64) (σ : St) (n : Nat)
    (hfits : Fits e.form e.fields e.operandSize) (b : Nat) (h256 : b < 256)
    (hlast : e.fields.opcode.getLast? = some (UInt8.ofNat b))
    (hopc : (if e.form.encoding.plusR then b / 8 == e.form.encoding.opcode / 8
      else b == e.form.encoding.opcode) = true)
    (hfo : (Mem_Fetch (⟨64, pc + BitVec.ofNat 64 n⟩ : Bits) 8).run σ = .ok (⟨8, (UInt8.ofNat b).toBitVec⟩, σ))
    (hip : e.ipOffset = n + 1 + e.fields.modrmBytes.length)
    (hfm : ∀ m r rm, e.fields.modrm = some (m, r, rm) →
      (Mem_Fetch (⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ : Bits) 8).run σ = .ok (⟨8, (modrmByte m r rm).toBitVec⟩, σ)) :
    (decodeOpcode e.form.encoding (e.contextA σ.ds) ⟨64, pc + BitVec.ofNat 64 n⟩).run σ =
      .ok (e.decodeA pc σ.ds, σ) := by
  have hopn : (UInt8.ofNat b).toBitVec.toNat = b := by
    simp only [UInt8.toNat_toBitVec]; rw [UInt8.toNat_ofNat']; omega
  have hob : (⟨8, (UInt8.ofNat b).toBitVec⟩ : Bits) = Isa.bv 8 (e.fields.opcode.getLast?.getD 0).toNat := by
    rw [hlast, Option.getD_some, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
    simp only [Isa.bv, Bits.mk_inj]
    apply BitVec.eq_of_toNat_eq; rw [hopn]; simp; omega
  have hip1 : (⟨64, pc + BitVec.ofNat 64 n⟩ : Bits) + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ := by
    rw [show ((1 : Int)) = ((1 : Nat) : Int) from rfl, bits64_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsize : e.form.encoding.operandSize.getD (if e.form.encoding.default64 &&
      (e.contextA σ.ds).operand_size == 32 then 64 else (e.contextA σ.ds).operand_size) = e.operandSize :=
    hfits.size
  unfold decodeOpcode
  simp only [run_bind, hfo, Outcome.bind, hopn, hopc, ite_true]
  rw [hip1, hsize, hob]
  exact decodeModrm_run e pc σ n hfits hip hfm

/-- `decodeForm` on the encoder's bytes: the prefix, opcode and ModRM stages in turn. -/
theorem decodeForm_run (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (rex : Option UInt8) (hrex : e.fields.rex? = some rex) (rest : List UInt8)
    (hbytes : e.bytes = prefixBytes e.fields.pre rex ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest)
    (hip : e.ipOffset = (prefixBytes e.fields.pre rex ++ e.fields.opcode ++ e.fields.modrmBytes).length)
    (hfits : Fits e.form e.fields e.operandSize) :
    (decodeForm e.form).run σ = .ok (e.decodeA p.lower.toBitVec σ.ds, σ) := by
  obtain ⟨esc, k, hesc, hop, hk8, hk0⟩ := hfits.opcode
  have hv := FormName.valid e.form
  simp only [FormEncoding.valid, hesc, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
  obtain ⟨⟨⟨hall, hlow⟩, hmp⟩, -⟩ := hv
  have hbk := hall k (by cases hpr : e.form.encoding.plusR <;> simp_all)
  simp only [FormEncoding.byteOk, Bool.and_eq_true, decide_eq_true_eq] at hbk
  obtain ⟨⟨⟨⟨h256, hpre⟩, h4⟩, h0F⟩, h38⟩ := hbk
  have hopc : ((if e.form.encoding.plusR then (e.form.encoding.opcode + k) / 8 == e.form.encoding.opcode / 8
      else e.form.encoding.opcode + k == e.form.encoding.opcode) = true) := by
    cases hpr : e.form.encoding.plusR
    · simp [hk0 hpr]
    · simp only [hpr, Bool.not_true, Bool.false_or, beq_iff_eq] at hlow; simp; omega
  generalize e.form.encoding.opcode + k = b at h256 hpre h4 h0F h38 hop hopc
  have hmp' : e.form.encoding.mandatoryPrefix = none ∨ e.form.encoding.mandatoryPrefix = some 0x66 ∨
      e.form.encoding.mandatoryPrefix = some 0xF2 ∨ e.form.encoding.mandatoryPrefix = some 0xF3 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hmp
    rcases hmp with ((hm | hm) | hm) | hm <;> simp [hm]
  have hesc2 : esc.length ≤ 2 := by
    cases hm : e.form.encoding.map <;> rw [hm] at hesc <;> simp [escOf] at hesc <;> subst hesc <;> simp
  have hpl : (prefixBytes e.fields.pre rex).length ≤ 6 := by
    have := (Fields.pre_ok e.fields hfits.osz2).2.1; cases rex <;> simp [prefixBytes] <;> omega
  have hml : e.fields.modrmBytes.length ≤ 1 := by
    cases hm : e.fields.modrm <;> simp [Fields.modrmBytes, hm]
  -- Every byte up to the ModRM byte is fetched from the code.
  have hfk : ∀ k (hk : k < (prefixBytes e.fields.pre rex ++ esc ++ [UInt8.ofNat b] ++ e.fields.modrmBytes).length),
      (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) 8).run σ =
        .ok (⟨8, (prefixBytes e.fields.pre rex ++ esc ++ [UInt8.ofNat b] ++ e.fields.modrmBytes)[k].toBitVec⟩, σ) := by
    intro k hk
    have hk' : k < e.bytes.length := by
      rw [hbytes, hop]; simp only [List.length_append, List.length_singleton] at hk ⊢; omega
    rw [fetch_byte e p σ h hp hrip k hk' (by simp only [List.length_append, List.length_singleton] at hk; omega)]
    congr 3
    simp only [hbytes, hop, ← List.append_assoc]
    rw [List.getElem_append_left (by simp at hk ⊢; omega)]
  have hfb : ∀ k (hk : k < (prefixBytes e.fields.pre rex ++ esc ++ [UInt8.ofNat b]).length),
      (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) 8).run σ =
        .ok (⟨8, (prefixBytes e.fields.pre rex ++ esc ++ [UInt8.ofNat b])[k].toBitVec⟩, σ) := by
    intro k hk
    rw [hfk k (by simp at hk ⊢; omega), List.getElem_append_left hk]
  obtain ⟨n, hn⟩ : ∃ n, n = (prefixBytes e.fields.pre rex).length + esc.length := ⟨_, rfl⟩
  have hfo : (Mem_Fetch (⟨64, p.lower.toBitVec + BitVec.ofNat 64 n⟩ : Bits) 8).run σ =
      .ok (⟨8, (UInt8.ofNat b).toBitVec⟩, σ) := by
    rw [← bits64_add, hfb n (by simp [hn])]; simp [hn, List.getElem_append_right]
  have hfm : ∀ m r rm, e.fields.modrm = some (m, r, rm) →
      (Mem_Fetch (⟨64, p.lower.toBitVec + BitVec.ofNat 64 (n + 1)⟩ : Bits) 8).run σ =
        .ok (⟨8, (modrmByte m r rm).toBitVec⟩, σ) := by
    intro m r rm hmr
    have hmb : e.fields.modrmBytes = [modrmByte m r rm] := by simp [Fields.modrmBytes, hmr, modrmByte]
    rw [← bits64_add, hfk (n + 1) (by simp [hn, hmb]; omega)]
    simp only [hn, hmb, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem_append_right (by omega)]
    simp [Nat.add_assoc]
  rw [decodeForm_prefixes e p σ h hrip rex hrex hfits esc hesc b (by simpa using hpre) (by simpa using h4)
    (fun hm => by simp [hm] at h0F; rw [UInt8.toNat_ofNat']; omega)
    (fun hm => by simp [hm] at h38; rw [UInt8.toNat_ofNat']; omega) hmp' hfb, ← hn, bits64_add]
  exact decodeOpcode_run e p.lower.toBitVec σ n hfits b h256 (by simp [hop]) hopc hfo
    (by simp [hip, hop, hn]; omega) hfm

-- The encoder's encodings fit their forms

/-- Bounds on a place's register number or `/digit`. -/
def Place.ok : Place → Prop
  | .reg n _ _ | .rmReg n _ _ | .opReg n _ _ => n < 16
  | .digit n => n < 8
  | .rmBytes mod rm _ => mod < 3 ∧ rm < 8
  | _ => True

/-- What is known about a ModRM byte: absent (`none`), present (`some none`), or present with
`reg = n` (`some (some n)`). The same shape as `FormEncoding.modrm`. -/
def ModrmAbs : Option (Option Nat) → Option (Nat × Nat × Nat) → Prop
  | none, m => m = none
  | some none, m => m.isSome
  | some (some n), m => ∃ mo rm, m = some (mo, n, rm)

/-- What `Place.apply` does to the ModRM byte, in `ModrmAbs` terms. -/
def Place.shape (s : Option (Option Nat)) : Place → Option (Option Nat)
  | .reg .. => some none
  | .digit n => some (some n)
  | .rmReg .. | .rmMem _ | .rmBytes .. | .rmMemN .. => some (s.getD none)
  | .opReg .. | .imm _ => s

/-- What `Place.apply` does to the opcode bytes. -/
def Place.opcode (op : List UInt8) : Place → List UInt8
  | .opReg n _ _ => setLow op n
  | _ => op

def Place.isOpReg : Place → Bool | .opReg .. => true | _ => false

/-- The REX fields are bits and the ModRM fields fit. -/
structure Fields.Good (f : Fields) : Prop where
  bits : f.Bits1
  modrmB : ∀ m r rm, f.modrm = some (m, r, rm) → m < 4 ∧ r < 8 ∧ rm < 8

theorem Reg64.num_lt (r : Reg64) : r.num < 16 := by cases r <;> decide

theorem dispFields_lt (nb : Nat) (wide : Bool) (d : Int) : (dispFields nb wide d).1 < 3 := by
  simp only [dispFields]; split
  · decide
  · split <;> simp

theorem memFields_bounds (val : Val) (wide : Bool) (m : AddrExpr) (mod rm b x : Nat) (tail : List UInt8)
    (h : memFields val wide m = some (mod, rm, b, x, tail)) : mod < 3 ∧ rm < 8 ∧ b ≤ 1 ∧ x ≤ 1 := by
  by_cases hb0 : m.base = none
  · obtain ⟨rfl, rfl, rfl, hx, -⟩ := memFields_noBase_spec val wide m hb0 mod rm b x tail h
    omega
  obtain ⟨base, idx, disp⟩ := m
  simp only [memFields] at h
  generalize hv : val disp = d at h
  by_cases hf : fitsSigned 32 d.toInt = true <;> simp [hf, guard, failure] at h
  rcases base with _ | bb | _
  · exact absurd rfl hb0
  · have hd := dispFields_lt bb.num wide d.toInt
    have hb := Reg64.num_lt bb
    rcases idx with _ | ⟨i, sc⟩
    · by_cases h4 : bb.num % 8 = 4 <;> simp [h4] at h <;> obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h <;> omega
    · have hi := Reg64.num_lt i
      have hi' : (i != Reg64.rsp) = true := by
        cases hh : (i != Reg64.rsp)
        · simp [hh] at h
        · rfl
      simp only [hi', ite_true] at h
      simp at h
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h; omega
  · rcases idx with _ | _ <;> simp at h
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h; omega

/-- What `Place.apply` says about `ModRM.r/m`: a memory operand (`some true`), a register
(`some false`), or not yet placed (`none`). -/
def Place.kind (k : Option Bool) : Place → Option Bool
  | .rmReg .. => some false
  | .rmMem _ | .rmBytes .. | .rmMemN .. => some true
  | _ => k

/-- `k` describes the `mod` field of `m`: memory exactly when `mod` is not 3. -/
def KindAbs (k : Option Bool) (m : Option (Nat × Nat × Nat)) : Prop :=
  ∀ b, k = some b → ∃ mo r rm, m = some (mo, r, rm) ∧ (mo = 3 ↔ b = false)

theorem ModrmAbs.getD (s : Option (Option Nat)) (m : Option (Nat × Nat × Nat)) (hs : ModrmAbs s m) (mo rm : Nat) :
    ModrmAbs (some (s.getD none)) (some (mo, (m.getD (0, 0, 0)).2.1, rm)) := by
  rcases s with _ | _ | n
  · simp [ModrmAbs]
  · simp [ModrmAbs]
  · obtain ⟨mo', rm', rfl⟩ := hs; exact ⟨mo, rm, rfl⟩

theorem Place.apply_good (val : Val) (wide : Bool) (p : Place) (f f' : Fields) (hp : p.ok) (hf : f.Good)
    (h : p.apply val wide f = some f') :
    f'.Good ∧ f'.opcode = p.opcode f.opcode ∧ f'.osz = f.osz ∧ f'.rexW = f.rexW ∧
      (∀ s, ModrmAbs s f.modrm → ModrmAbs (p.shape s) f'.modrm) ∧
      ∀ k, KindAbs k f.modrm → KindAbs (p.kind k) f'.modrm := by
  have hg := hf.modrmB (f.modrm.getD (0, 0, 0)).1 (f.modrm.getD (0, 0, 0)).2.1 (f.modrm.getD (0, 0, 0)).2.2
  have hg' : f.modrm.isSome → _ := fun hs => hg (by cases hm : f.modrm <;> simp_all)
  obtain ⟨⟨hr, hx, hb⟩, hmB⟩ := hf
  cases p with
  | reg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.ok] at hp
    refine ⟨⟨⟨by simp; omega, hx, hb⟩, ?_⟩, rfl, rfl, rfl, fun s _ => by simp [Place.shape, ModrmAbs], ?_⟩
    · intro m r rm hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k hk b hb'
      obtain ⟨mo, r, rm, hm, hiff⟩ := hk b hb'
      exact ⟨mo, n % 8, rm, by simp [hm], hiff⟩
  | rmReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.ok] at hp
    refine ⟨⟨⟨hr, hx, by simp; omega⟩, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
    · intro m r rm hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k _ b hb'
      simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
      exact ⟨3, _, _, rfl, by simp⟩
  | rmMem a =>
    simp only [Place.apply] at h
    cases hmf : memFields val wide a with
    | none => simp [hmf] at h
    | some v =>
      obtain ⟨mod, rm, b, x, tail⟩ := v
      obtain ⟨h1, h2, h3, h4⟩ := memFields_bounds val wide a mod rm b x tail hmf
      simp only [hmf] at h
      have h : _ = f' := Option.some.inj h; subst h
      refine ⟨⟨⟨hr, h4, h3⟩, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
      · intro m r rm' hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
        cases hmo : f.modrm <;> simp_all <;> omega
      · intro k _ b hb'
        simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
        exact ⟨mod, _, _, rfl, by simp; omega⟩
  | rmMemN a n =>
    simp only [Place.apply] at h
    cases hmf : memFieldsN val wide n a with
    | none => simp [hmf] at h
    | some v =>
      obtain ⟨mod, rm, b, x, tail⟩ := v
      obtain ⟨mod', t', hmf', hmod, -⟩ := memFieldsN_some val wide n a mod rm b x tail hmf
      obtain ⟨-, h2, h3, h4⟩ := memFields_bounds val wide a mod' rm b x t' hmf'
      simp only [hmf] at h
      have h : _ = f' := Option.some.inj h; subst h
      refine ⟨⟨⟨hr, h4, h3⟩, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
      · intro m r rm' hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
        cases hmo : f.modrm <;> simp_all <;> omega
      · intro k _ b hb'
        simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
        exact ⟨mod, _, _, rfl, by simp; omega⟩
  | opReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.ok] at hp
    exact ⟨⟨⟨hr, hx, by simp; omega⟩, hmB⟩, rfl, rfl, rfl, fun s hs => hs, fun k hk => hk⟩
  | digit n =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.ok] at hp
    refine ⟨⟨⟨hr, hx, hb⟩, ?_⟩, rfl, rfl, rfl, fun s _ => ⟨_, _, rfl⟩, ?_⟩
    · intro m r rm hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k hk b hb'
      obtain ⟨mo, r, rm, hm, hiff⟩ := hk b hb'
      exact ⟨mo, n, rm, by simp [hm], hiff⟩
  | imm bs =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    exact ⟨⟨⟨hr, hx, hb⟩, hmB⟩, rfl, rfl, rfl, fun s hs => hs, fun k hk => hk⟩
  | rmBytes mod rm tail =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.ok] at hp
    refine ⟨⟨⟨hr, hx, hb⟩, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
    · intro m r rm' hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k _ b hb'
      simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
      exact ⟨mod, _, _, rfl, by simp; omega⟩


theorem foldlM_good (val : Val) (wide : Bool) :
    ∀ (ps : List Place) (f f' : Fields) (s : Option (Option Nat)) (k : Option Bool), (∀ p ∈ ps, p.ok) →
      f.Good → ModrmAbs s f.modrm → KindAbs k f.modrm → ps.foldlM (Place.apply val wide) f = some f' →
      f'.Good ∧ f'.opcode = ps.foldl Place.opcode f.opcode ∧ f'.osz = f.osz ∧ f'.rexW = f.rexW ∧
        ModrmAbs (ps.foldl Place.shape s) f'.modrm ∧ KindAbs (ps.foldl Place.kind k) f'.modrm
  | [], f, f', s, k, _, hf, hs, hk, h => by
    simp only [List.foldlM_nil] at h; cases h; exact ⟨hf, rfl, rfl, rfl, hs, hk⟩
  | p :: ps, f, f', s, k, hok, hf, hs, hk, h => by
    simp only [List.foldlM_cons] at h
    cases hp : p.apply val wide f with
    | none => simp [hp] at h
    | some g =>
      simp only [hp] at h
      obtain ⟨hg, ho, hz, hw, hm, hkd⟩ := Place.apply_good val wide p f g (hok p (by simp)) hf hp
      obtain ⟨hg', ho', hz', hw', hm', hk'⟩ :=
        foldlM_good val wide ps g f' (p.shape s) (p.kind k) (fun q hq => hok q (by simp [hq])) hg (hm s hs)
          (hkd k hk) h
      refine ⟨hg', ?_, hz'.trans hz, hw'.trans hw, hm', hk'⟩
      rw [ho', ho]; rfl

theorem setLow_plus (esc : List UInt8) (b k n : Nat) (hb : b % 8 = 0) (hk : k < 8) (h256 : b + 7 < 256) :
    setLow (esc ++ [UInt8.ofNat (b + k)]) n = esc ++ [UInt8.ofNat (b + n % 8)] := by
  simp only [setLow, List.dropLast_concat, List.getLast?_concat, Option.getD_some, UInt8.toNat_ofNat']
  congr 3
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The opcode bytes after the places of a `+r` row: each `+r` place sets the low three bits of the
opcode byte. -/
theorem opcode_fold (esc : List UInt8) (b : Nat) (hb : b % 8 = 0) (h256 : b + 7 < 256) :
    ∀ (ps : List Place) (k : Nat), k < 8 → ∃ k', k' < 8 ∧
      ps.foldl Place.opcode (esc ++ [UInt8.ofNat (b + k)]) = esc ++ [UInt8.ofNat (b + k')]
  | [], k, hk => ⟨k, hk, rfl⟩
  | p :: ps, k, hk => by
    cases p with
    | opReg n _ _ =>
      simp only [List.foldl_cons, Place.opcode]
      rw [setLow_plus esc b k n hb hk h256]
      exact opcode_fold esc b hb h256 ps (n % 8) (Nat.mod_lt _ (by decide))
    | _ => exact opcode_fold esc b hb h256 ps k hk

/-- Without a `+r` place, the places leave the opcode bytes alone. -/
theorem opcode_fold_none (op : List UInt8) :
    ∀ (ps : List Place), ps.any Place.isOpReg = false → ps.foldl Place.opcode op = op
  | [], _ => rfl
  | p :: ps, h => by
    cases p <;> simp only [List.any_cons, Place.isOpReg, Bool.true_or, Bool.false_or, reduceCtorEq] at h <;>
      exact opcode_fold_none op ps h

/-- Form encoding `enc`'s ModRM requirement holds of any ModRM byte of shape `sh`. -/
def Covers : Option (Option Nat) → Option (Option Nat) → Prop
  | none, none => True
  | some none, some _ => True
  | some (some n), some (some k) => n = k
  | _, _ => False

theorem ModrmAbs.of_covers (enc sh : Option (Option Nat)) (m : Option (Nat × Nat × Nat)) (hc : Covers enc sh)
    (h : ModrmAbs sh m) : ModrmAbs enc m := by
  rcases enc with _ | _ | n <;> rcases sh with _ | _ | k <;> simp_all [Covers, ModrmAbs]
  all_goals first | (obtain ⟨_, _, rfl⟩ := h; rfl) | (obtain ⟨_, _, rfl⟩ := h; exact ⟨_, _, rfl⟩) | skip

/-- What `Fields.finish` gives: its fields, form and operand size, and its bytes laid out as the prefixes
(`Fields.prefix`), the opcode bytes, the ModRM byte and the rest. -/
theorem finish_layout (f : Fields) (form : FormName) (os : Int) (e : Enc) (h : f.finish form os = some e) :
    ∃ rex, f.rex? = some rex ∧ e.form = form ∧ e.fields = f ∧ e.operandSize = os ∧
      e.bytes = f.prefix rex ++ f.opcode ++ f.modrmBytes ++ (f.tail ++ f.imm) ∧
      e.ipOffset = (f.prefix rex ++ f.opcode ++ f.modrmBytes).length := by
  simp only [Fields.finish] at h
  cases hr : f.rex? with
  | none => simp [hr] at h
  | some rex =>
    simp only [hr] at h
    cases h
    exact ⟨rex, rfl, rfl, rfl, rfl, by cases hv : f.vex <;> simp [Fields.modrmBytes, Fields.prefix, hv],
      by cases hv : f.vex <;> simp [Fields.modrmBytes, Fields.prefix, hv]⟩

theorem finish_shape (f : Fields) (form : FormName) (os : Int) (e : Enc) (h : f.finish form os = some e)
    (hv : f.vex = none) (he : f.evex = none) :
    ∃ rex, f.rex? = some rex ∧ e.form = form ∧ e.fields = f ∧ e.operandSize = os ∧
      e.bytes = prefixBytes f.pre rex ++ f.opcode ++ f.modrmBytes ++ (f.tail ++ f.imm) ∧
      e.ipOffset = (prefixBytes f.pre rex ++ f.opcode ++ f.modrmBytes).length := by
  have hp : ∀ rex, f.prefix rex = prefixBytes f.pre rex := fun rex => by simp [Fields.prefix, hv, he, prefixBytes]
  obtain ⟨rex, h1, h2, h3, h4, h5, h6⟩ := finish_layout f form os e h
  exact ⟨rex, h1, h2, h3, h4, hp rex ▸ h5, hp rex ▸ h6⟩

/-- What a row needs for its encodings to fit its form. -/
structure Row.Ok (r : Row) : Prop where
  places : ∀ p ∈ r.places, p.ok
  base : r.base.Good
  baseModrm : r.base.modrm = none
  opcode : ∃ esc, escOf r.form.encoding.map = some esc ∧ r.base.opcode = esc ++ [UInt8.ofNat r.form.encoding.opcode]
  /-- A `+r` place only in a `+r` form. -/
  plusR : r.places.any Place.isOpReg = true → r.form.encoding.plusR = true
  osz : r.form.encoding.mandatoryPrefix = some 0x66 → r.base.osz = true
  modrm : Covers r.form.encoding.modrm (r.places.foldl Place.shape none)
  kind : r.form.encoding.modrm.isSome → r.places.foldl Place.kind none = some r.form.encoding.memory
  size : r.form.encoding.sizeFor (if r.base.rexW then 64 else if r.base.osz then 16 else 32) = r.operandSize
  /-- A second `66` only with the first. -/
  osz2 : r.base.osz2 = true → r.base.osz = true
  /-- No `67`. -/
  asz : r.base.asz = false
  /-- The row's `F2`/`F3` prefix is its form's mandatory one, if any. -/
  rep : r.base.rep = RepPrefix.ofMandatory r.form.encoding.mandatoryPrefix
  /-- No VEX prefix: a legacy row. -/
  vex : r.base.vex = none
  /-- No EVEX prefix. -/
  evex : r.base.evex = none

/-- Operands leave the legacy prefixes alone. -/
theorem foldlM_pre (val : Val) (wide : Bool) :
    ∀ (ps : List Place) (f f' : Fields), ps.foldlM (Place.apply val wide) f = some f' →
      f'.osz2 = f.osz2 ∧ f'.asz = f.asz ∧ f'.rep = f.rep ∧ f'.vex = f.vex
  | [], f, f', h => by simp only [List.foldlM_nil] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | p :: ps, f, f', h => by
    simp only [List.foldlM_cons] at h
    cases hp : p.apply val wide f with
    | none => simp [hp] at h
    | some g =>
      simp only [hp] at h
      obtain ⟨h1, h2, h3, h4⟩ := foldlM_pre val wide ps g f' h
      have hg : g.osz2 = f.osz2 ∧ g.asz = f.asz ∧ g.rep = f.rep ∧ g.vex = f.vex := by
        cases p with
        | rmMem m =>
          simp only [Place.apply, Option.bind_eq_bind] at hp
          cases hm : memFields val wide m <;> simp [hm, Option.bind] at hp
          subst hp; exact ⟨rfl, rfl, rfl, rfl⟩
        | rmMemN m n =>
          simp only [Place.apply, Option.bind_eq_bind] at hp
          cases hm : memFieldsN val wide n m <;> simp [hm, Option.bind] at hp
          subst hp; exact ⟨rfl, rfl, rfl, rfl⟩
        | _ => simp only [Place.apply, Option.some.injEq] at hp; subst hp; exact ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨h1.trans hg.1, h2.trans hg.2.1, h3.trans hg.2.2.1, h4.trans hg.2.2.2⟩

/-- Operands leave the EVEX prefix fields alone. -/
theorem foldlM_evex (val : Val) (wide : Bool) :
    ∀ (ps : List Place) (f f' : Fields), ps.foldlM (Place.apply val wide) f = some f' → f'.evex = f.evex
  | [], f, f', h => by simp only [List.foldlM_nil] at h; cases h; rfl
  | p :: ps, f, f', h => by
    simp only [List.foldlM_cons] at h
    cases hp : p.apply val wide f with
    | none => simp [hp] at h
    | some g =>
      simp only [hp] at h
      have hg : g.evex = f.evex := by
        cases p with
        | rmMem m =>
          simp only [Place.apply, Option.bind_eq_bind] at hp
          cases hm : memFields val wide m <;> simp [hm, Option.bind] at hp
          subst hp; rfl
        | rmMemN m n =>
          simp only [Place.apply, Option.bind_eq_bind] at hp
          cases hm : memFieldsN val wide n m <;> simp [hm, Option.bind] at hp
          subst hp; rfl
        | _ => simp only [Place.apply, Option.some.injEq] at hp; subst hp; rfl
      exact (foldlM_evex val wide ps g f' h).trans hg

/-- Row `r` without its `67`, if any, is `Ok`: `r` encodes as its form needs, at either address size. -/
def Row.OkA (r : Row) : Prop := (r.withAsz false).Ok

theorem Row.Ok.okA {r : Row} (h : r.Ok) : r.OkA := by
  obtain ⟨base, places, form, os⟩ := r
  obtain ⟨osz, rexW, rexR, rexX, rexB, needRex, noRex, opcode, modrm, tail, imm, osz2, seg, asz, rp⟩ := base
  have ha : asz = false := h.asz
  subst ha
  exact h

/-- An `Ok` row with a `67` added is `OkA`. -/
theorem Row.Ok.okA_withAsz {r : Row} (h : r.Ok) (asz : Bool) : (r.withAsz asz).OkA := by
  obtain ⟨base, places, form, os⟩ := r
  obtain ⟨osz, rexW, rexR, rexX, rexB, needRex, noRex, opcode, modrm, tail, imm, osz2, seg, a, rp⟩ := base
  have ha : a = false := h.asz
  subst ha
  exact h

theorem Row.fits (val : Val) (wide : Bool) (r : Row) (e : Enc) (h : r.encode val wide = some e) (hr : r.OkA) :
    ∃ rex rest, e.fields.rex? = some rex ∧
      e.bytes = prefixBytes e.fields.pre rex ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest ∧
      e.ipOffset = (prefixBytes e.fields.pre rex ++ e.fields.opcode ++ e.fields.modrmBytes).length ∧
      Fits e.form e.fields e.operandSize ∧ e.fields.asz = r.base.asz := by
  have hbase : r.base.Good := by obtain ⟨⟨b1, b2, b3⟩, b4⟩ := hr.base; exact ⟨⟨b1, b2, b3⟩, b4⟩
  simp only [Row.encode] at h
  cases hf : r.places.foldlM (Place.apply val wide) r.base with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    obtain ⟨hp2, hpa, hpr, hpv⟩ := foldlM_pre val wide r.places r.base f hf
    obtain ⟨rex, hrex, hform, hfld, hos, hb, hip⟩ :=
      finish_shape f r.form r.operandSize e h (hpv.trans hr.vex)
        ((foldlM_evex val wide r.places r.base f hf).trans hr.evex)
    obtain ⟨hg, ho, hz, hw, hm, hk⟩ :=
      foldlM_good val wide r.places r.base f none none hr.places hbase
        (by have := hr.baseModrm; simp only [Row.withAsz] at this; simp [ModrmAbs, this])
        (by simp [KindAbs]) hf
    have h' : ModrmAbs r.form.encoding.modrm f.modrm := ModrmAbs.of_covers _ _ _ hr.modrm hm
    rw [hform, hfld, hos]
    refine ⟨rex, f.tail ++ f.imm, hrex, hb, hip, ⟨hg.bits, hg.modrmB, ?_, ?_, ?_, ?_, ?_,
      fun h2 => hz ▸ hr.osz2 (hp2 ▸ h2), fun p hm _ => hpr.trans (hm ▸ hr.rep)⟩, hpa⟩
    · obtain ⟨esc, hesc, hop⟩ : ∃ esc, escOf r.form.encoding.map = some esc ∧
          r.base.opcode = esc ++ [UInt8.ofNat r.form.encoding.opcode] := hr.opcode
      rw [ho, hop]
      cases hpr : r.form.encoding.plusR
      · have h0 : r.places.any Place.isOpReg = false := by
          cases hh : r.places.any Place.isOpReg
          · rfl
          · exact absurd (hr.plusR hh) (by simp [Row.withAsz, hpr])
        exact ⟨esc, 0, hesc, by rw [opcode_fold_none _ _ h0]; simp, by decide, fun _ => rfl⟩
      · have hv := FormName.valid r.form
        simp only [FormEncoding.valid, hesc, hpr, Bool.and_eq_true, List.all_eq_true, List.mem_range, ite_true,
          Bool.not_true, Bool.false_or, beq_iff_eq] at hv
        obtain ⟨⟨⟨hall, hlow⟩, -⟩, -⟩ := hv
        have h7 := hall 7 (by decide)
        simp only [FormEncoding.byteOk, Bool.and_eq_true, decide_eq_true_eq] at h7
        obtain ⟨k', hk', hf⟩ := opcode_fold esc r.form.encoding.opcode hlow h7.1.1.1.1 r.places 0 (by decide)
        exact ⟨esc, k', hesc, by simpa using hf, hk', by simp⟩
    · rw [hz]; exact hr.osz
    · revert h'; cases r.form.encoding.modrm with
      | none => exact id
      | some x => cases x <;> exact id
    · intro m rg rm hmr
      have hsome : r.form.encoding.modrm.isSome := by
        revert h'; cases r.form.encoding.modrm with
        | none => intro h'; simp [ModrmAbs, hmr] at h'
        | some x => intro _; rfl
      obtain ⟨mo, r', rm', hm', hiff⟩ := hk _ (hr.kind hsome)
      rw [hmr] at hm'; cases hm'; exact hiff
    · rw [hw, hz]; exact hr.size


@[simp] theorem FormName.kind_digits (f : FormName) (ps : List Place) (k : Option Bool) :
    (f.digits ++ ps).foldl Place.kind k = ps.foldl Place.kind k := by
  simp only [FormName.digits]; split <;> rfl

@[simp] theorem FormName.isOpReg_digits (f : FormName) (ps : List Place) :
    (f.digits ++ ps).any Place.isOpReg = ps.any Place.isOpReg := by
  simp only [FormName.digits]; split <;> rfl

/-- Row `r` with `F2`/`F3` prefix `rep`, or none. -/
def Row.setRep (r : Row) (rep : Option RepPrefix) : Row := { r with base := { r.base with rep } }

/-- A form's row is `Ok` given what only its places determine (their bounds, a `+r` place only in a
`+r` form, and a ModRM byte of the form's shape and kind), and its form's mandatory `F2` or `F3` as
its prefix `rp`. The rest comes from the encoding string. -/
theorem formRow_setRep_ok (form : FormName) (osz rexW : Bool) (ps : List Place) (rp : Option RepPrefix)
    (hps : ∀ p ∈ ps, p.ok)
    (hpr : ps.any Place.isOpReg = true → form.encoding.plusR = true)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory)
    (hrep : rp = RepPrefix.ofMandatory form.encoding.mandatoryPrefix)
    (hleg : (escOf form.encoding.map).isSome) :
    ((formRow form osz rexW ps).setRep rp).Ok := by
  have hv := FormName.valid form
  simp only [FormEncoding.valid] at hv
  obtain ⟨esc, hesc⟩ : ∃ esc, escOf form.encoding.map = some esc := Option.isSome_iff_exists.mp hleg
  simp only [hesc, Bool.and_eq_true] at hv
  refine ⟨?_, ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ h => nomatch h⟩, rfl,
    ⟨esc, hesc, by simp [formRow, Row.setRep, FormName.opcodeBytes, hesc]⟩, ?_, ?_, hm, ?_, rfl, (fun h => nomatch h), rfl,
    hrep, rfl, rfl⟩
  · intro p hp
    simp only [formRow, Row.setRep, List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [FormName.digits] at hp
      split at hp
      · rename_i n hn
        simp only [List.mem_singleton] at hp; subst hp
        simp only [hn, decide_eq_true_eq] at hv
        exact hv.2
      · exact absurd hp List.not_mem_nil
    · exact hps p hp
  · simp only [formRow, Row.setRep, FormName.isOpReg_digits]; exact hpr
  · intro h; simp only [formRow, Row.setRep] at h ⊢; simp [h]
  · simp only [formRow, Row.setRep, FormName.kind_digits]; exact hk

/-- `formRow_setRep_ok` for a form without a mandatory `F2` or `F3`. -/
theorem formRow_ok (form : FormName) (osz rexW : Bool) (ps : List Place) (hps : ∀ p ∈ ps, p.ok)
    (hpr : ps.any Place.isOpReg = true → form.encoding.plusR = true)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory)
    (hrep : none = RepPrefix.ofMandatory form.encoding.mandatoryPrefix)
    (hleg : (escOf form.encoding.map).isSome) :
    (formRow form osz rexW ps).Ok :=
  formRow_setRep_ok form osz rexW ps none hps hpr hm hk hrep hleg

/-- `formRow_setRep_ok` for a form with the mandatory `F2` or `F3` prefix `rp`. -/
theorem formRow_withRep_ok (form : FormName) (osz rexW : Bool) (ps : List Place) (rp : RepPrefix)
    (hps : ∀ p ∈ ps, p.ok)
    (hpr : ps.any Place.isOpReg = true → form.encoding.plusR = true)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory)
    (hrep : some rp = RepPrefix.ofMandatory form.encoding.mandatoryPrefix)
    (hleg : (escOf form.encoding.map).isSome) :
    ((formRow form osz rexW ps).withRep rp).Ok :=
  formRow_setRep_ok form osz rexW ps (some rp) hps hpr hm hk hrep hleg

theorem Place.ok_ofReg {w} (r : Reg w) : (Place.ofReg r).ok := by
  cases r with
  | low r w => cases w <;> exact Reg64.num_lt r
  | _ => show _ < 16; decide

theorem Place.ok_ofRm {w} (o : RegOrMem w) : (Place.ofRm o).ok := by
  cases o with
  | reg r => cases r with
    | low r w => cases w <;> exact Reg64.num_lt r
    | _ => show _ < 16; decide
  | mem m => trivial

@[simp] theorem Place.shape_ofRm {w} (o : RegOrMem w) (s) : (Place.ofRm o).shape s = some (s.getD none) := by
  cases o <;> rfl
@[simp] theorem Place.shape_ofReg {w} (r : Reg w) (s) : (Place.ofReg r).shape s = some none := rfl
@[simp] theorem Place.kind_ofRm {w} (o : RegOrMem w) (k) : (Place.ofRm o).kind k = some (isMem o) := by
  cases o <;> rfl
@[simp] theorem Place.kind_ofReg {w} (r : Reg w) (k) : (Place.ofReg r).kind k = k := rfl
@[simp] theorem Place.isOpReg_ofRm {w} (o : RegOrMem w) : (Place.ofRm o).isOpReg = false := by cases o <;> rfl
@[simp] theorem Place.isOpReg_ofReg {w} (r : Reg w) : (Place.ofReg r).isOpReg = false := rfl
@[simp] theorem Place.isOpReg_ofOpReg {w} (r : Reg w) : (Place.ofOpReg r).isOpReg = true := rfl
@[simp] theorem Place.shape_ofOpReg {w} (r : Reg w) (s) : (Place.ofOpReg r).shape s = s := rfl
@[simp] theorem Place.kind_ofOpReg {w} (r : Reg w) (k) : (Place.ofOpReg r).kind k = k := rfl

theorem Place.ok_ofOpReg {w} (r : Reg w) : (Place.ofOpReg r).ok := by
  cases r with
  | low r w => cases w <;> exact Reg64.num_lt r
  | _ => show _ < 16; decide

/-- Close `ps.any Place.isOpReg = true → form.encoding.plusR = true` for a concrete form. -/
macro "plusROk" : tactic => `(tactic| (
  intro h
  first
    | rfl
    | (simp only [List.any_cons, List.any_nil, Place.isOpReg_ofRm, Place.isOpReg_ofReg, Bool.or_false,
        Bool.false_or] at h
       simp [Place.isOpReg] at h)))


/-- Close a `Row.Ok` goal for a row with a concrete form and concrete places but the operands. -/
macro "rowOk" : tactic => `(tactic| (
  first | apply formRow_ok | apply formRow_withRep_ok
  · try simp only [List.forall_mem_cons, List.forall_mem_nil, Place.ok_ofReg, Place.ok_ofRm, Place.ok_ofOpReg]
    try simp_all [Place.ok]
  · plusROk
  · try simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Place.shape_ofReg, Place.shape_ofRm,
      Place.shape_ofOpReg]
    try simp only [Place.shape, Option.getD_some, Option.getD_none]
    first | exact True.intro | rfl
  · intro h
    first
      | exact absurd h (by simp only [Bool.not_eq_true]; rfl)
      | (try simp only [List.foldl_cons, List.foldl_nil, Place.kind_ofReg, Place.kind_ofRm, Place.kind_ofOpReg]
         try simp only [Place.kind, isMem]
         rfl)
  · rfl
  · rfl))

/-- `∀ r ∈ aluRows op val w dst src, r.Ok`, for a concrete `AluOp` `op` (unfolded by `simp`). -/
macro "aluRowsOk " op:ident : tactic => `(tactic| (
  intro val w dst src
  cases w <;> rcases dst with d | m <;> rcases src with (s | s) | c <;>
    simp only [aluRows, $op:ident, isMem, ite_true, ite_false, Bool.false_eq_true, List.forall_mem_cons]
  all_goals try split
  all_goals try (rename_i short full _; cases short)
  all_goals try split
  all_goals try simp only [List.forall_mem_cons, Option.toList, List.map_cons, List.map_nil, and_true,
    List.nil_append, List.cons_append, implies_true, List.not_mem_nil, false_imp_iff]
  all_goals repeat' apply And.intro
  all_goals first
    | rowOk
    | (rename_i hc; exact absurd hc (by decide))
    | (intro x hx; split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        first | (subst hx; rowOk) | exact absurd hx id)))

theorem alu_rows_ok_add : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .add val w dst src, r.Ok := by aluRowsOk AluOp.add

theorem alu_rows_ok_sub : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .sub val w dst src, r.Ok := by aluRowsOk AluOp.sub

theorem alu_rows_ok_adc : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .adc val w dst src, r.Ok := by aluRowsOk AluOp.adc

theorem alu_rows_ok_sbb : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .sbb val w dst src, r.Ok := by aluRowsOk AluOp.sbb

theorem alu_rows_ok_and : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .and val w dst src, r.Ok := by aluRowsOk AluOp.and

theorem alu_rows_ok_or : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .or val w dst src, r.Ok := by aluRowsOk AluOp.or

theorem alu_rows_ok_xor : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .xor val w dst src, r.Ok := by aluRowsOk AluOp.xor

theorem alu_rows_ok_cmp : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .cmp val w dst src, r.Ok := by aluRowsOk AluOp.cmp

theorem alu_rows_ok (op : AluOp) (hop : op ∈ [.add, .sub, .adc, .sbb, .and, .or, .xor, .cmp]) (val : Val)
    (w : Width) (dst : Dst w) (src : Operand w) : ∀ r ∈ aluRows op val w dst src, r.Ok := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact alu_rows_ok_add val w dst src
  · exact alu_rows_ok_sub val w dst src
  · exact alu_rows_ok_adc val w dst src
  · exact alu_rows_ok_sbb val w dst src
  · exact alu_rows_ok_and val w dst src
  · exact alu_rows_ok_or val w dst src
  · exact alu_rows_ok_xor val w dst src
  · exact alu_rows_ok_cmp val w dst src

theorem mul_rows_ok (w : Width) (src : RegOrMem w) : ∀ r ∈ mulRows w src, r.Ok := by
  intro r hr
  simp only [mulRows, List.mem_singleton] at hr; subst hr
  cases w <;> rcases src with s | m <;> rowOk

theorem adx_rows_ok (adox : Bool) (w : Width) (d : Reg w) (src : RegOrMem w) : ∀ r ∈ adxRows adox w d src, r.Ok := by
  intro r hr
  simp only [adxRows] at hr
  split at hr
  · simp only [List.mem_singleton] at hr; subst hr
    cases adox <;> cases w <;> rcases src with s | m <;> simp only [Bool.false_eq_true, ite_false, ite_true, isMem] <;>
      first
        | (rw [show adxForm false (Width.W32 == .W64) false = .ADCX_GPR32d_GPR32d from rfl]; rowOk)
        | (rw [show adxForm false (Width.W32 == .W64) true = .ADCX_GPR32d_MEMd from rfl]; rowOk)
        | (rw [show adxForm false (Width.W64 == .W64) false = .ADCX_GPR64q_GPR64q from rfl]; rowOk)
        | (rw [show adxForm false (Width.W64 == .W64) true = .ADCX_GPR64q_MEMq from rfl]; rowOk)
        | (rw [show adxForm true (Width.W32 == .W64) false = .ADOX_GPR32d_GPR32d from rfl]; unfold row; rowOk)
        | (rw [show adxForm true (Width.W32 == .W64) true = .ADOX_GPR32d_MEMd from rfl]; unfold row; rowOk)
        | (rw [show adxForm true (Width.W64 == .W64) false = .ADOX_GPR64q_GPR64q from rfl]; unfold row; rowOk)
        | (rw [show adxForm true (Width.W64 == .W64) true = .ADOX_GPR64q_MEMq from rfl]; unfold row; rowOk)
        | (simp (config := {decide := true}) at *)
  · exact absurd hr List.not_mem_nil

theorem imul1_rows_ok (w : Width) (src : RegOrMem w) : ∀ r ∈ imul1Rows w src, r.Ok := by
  intro r hr
  simp only [imul1Rows, List.mem_singleton] at hr; subst hr
  cases w <;> rcases src with s | m <;> rowOk

theorem div_rows_ok (w : Width) (src : RegOrMem w) : ∀ r ∈ divRows w src, r.Ok := by
  intro r hr
  simp only [divRows, List.mem_singleton] at hr; subst hr
  cases w <;> rcases src with s | m <;> rowOk

theorem idiv_rows_ok (w : Width) (src : RegOrMem w) : ∀ r ∈ idivRows w src, r.Ok := by
  intro r hr
  simp only [idivRows, List.mem_singleton] at hr; subst hr
  cases w <;> rcases src with s | m <;> rowOk

theorem imul_imm_rows_ok (val : Val) (w : Width) (hw : w ≠ .W8) (d : Reg w) (s : RegOrMem w) (c : ConstExpr) :
    ∀ r ∈ imulImmRows val w d s c, r.Ok := by
  intro r hr
  simp only [imulImmRows] at hr
  split at hr
  · exact absurd hr List.not_mem_nil
  simp only [List.mem_append, List.mem_map, Option.mem_toList, List.mem_cons, List.not_mem_nil, or_false] at hr
  cases w <;> (try exact absurd rfl hw) <;> rcases s with s | m <;> rcases hr with ⟨_, _, rfl⟩ | rfl <;> rowOk

theorem imul_rows_ok (val : Val) (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) :
    ∀ r ∈ imulRows val w dst src1 src2, r.Ok := by
  intro r hr
  simp only [imulRows] at hr
  split at hr
  · exact absurd hr List.not_mem_nil
  rename_i hw
  have hw : w ≠ .W8 := fun h => hw (by subst h; rfl)
  split at hr
  · rename_i s
    simp only [List.mem_singleton] at hr; subst hr
    cases w <;> (try exact absurd rfl hw) <;> rcases s with s | m <;> rowOk
  · exact imul_imm_rows_ok val w hw _ _ _ r hr
  · exact imul_imm_rows_ok val w hw _ _ _ r hr
  · exact absurd hr List.not_mem_nil

theorem un_rows_ok (op : UnOp) (hop : op ∈ [.inc, .dec, .neg, .not]) (w : Width) (dst : RegOrMem w) :
    ∀ r ∈ unRows op w dst, r.Ok := by
  intro r hr
  simp only [unRows, List.mem_singleton] at hr; subst hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl <;> cases w <;> rcases dst with s | m <;>
    simp only [UnOp.inc, UnOp.dec, UnOp.neg, UnOp.not] <;> rowOk

theorem test_rows_ok (val : Val) (w : Width) (a : RegOrMem w) (b : Operand w) : ∀ r ∈ testRows val w a b, r.Ok := by
  intro r hr
  cases w <;> rcases a with d | m <;> rcases b with (s | s) | c <;>
    simp only [testRows, isMem, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals (try split at hr) <;>
    (try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hr)
  all_goals first
    | (subst hr; rowOk)
    | (rcases hr with hr | hr
       · subst hr; rowOk
       · split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> subst hr <;> rowOk)

theorem shld_rows_ok (val : Val) (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) :
    ∀ r ∈ shldRows val w dst src count, r.Ok := by
  intro r hr
  cases w <;> rcases dst with d | m <;> rcases count with _ | c <;>
    simp only [shldRows, isMem, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.not_mem_nil] at hr
  all_goals (try split at hr) <;> (try split at hr) <;> simp at hr
  all_goals first | (subst hr; rowOk) | (obtain ⟨-, rfl⟩ := hr; rowOk)

theorem shrd_rows_ok (val : Val) (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) :
    ∀ r ∈ shrdRows val w dst src count, r.Ok := by
  intro r hr
  cases w <;> rcases dst with d | m <;> rcases count with _ | c <;>
    simp only [shrdRows, isMem, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.not_mem_nil] at hr
  all_goals (try split at hr) <;> (try split at hr) <;> simp at hr
  all_goals first | (subst hr; rowOk) | (obtain ⟨-, rfl⟩ := hr; rowOk)

/-- A `/digit` form's row with `ModRM.r/m` of the form's kind, and possibly an immediate, is `Ok`. -/
theorem formRow_rm_ok (form : FormName) (osz rexW : Bool) {w} (o : RegOrMem w) (ib : List Place)
    (hib : ib = [] ∨ ∃ bs, ib = [.imm bs]) (hm : ∃ n, form.encoding.modrm = some (some n))
    (hk : form.encoding.memory = isMem o) (hrep : form.encoding.mandatoryPrefix = none)
    (hleg : (escOf form.encoding.map).isSome) :
    (formRow form osz rexW (.ofRm o :: ib)).Ok := by
  obtain ⟨n, hm⟩ := hm
  have ho := Place.ok_ofRm o
  have hd : form.digits = [.digit n] := by simp only [FormName.digits, hm]
  rcases hib with rfl | ⟨bs, rfl⟩ <;> refine formRow_ok _ _ _ _ ?_ ?_ ?_ ?_ (by rw [hrep]; rfl) hleg <;>
    rcases o with r | m <;>
    simp_all [Place.ofRm, Place.shape, Place.kind, Place.isOpReg, Covers, isMem, Place.ok]

/-- The forms of a shift or rotate: `/digit` forms, of the kind of their `ModRM.r/m`. -/
theorem shiftForm_ok (op : ShiftOp) (hop : op ∈ [.shl, .shr, .sar, .rol, .ror, .rcl, .rcr]) (u : UnOp)
    (hu : u = op.cl ∨ u = op.imm ∨ u = op.one) (b m : Bool) :
    let f : FormName := match b, m with
      | true, false => u.r8 | true, true => u.m8 | false, false => u.rv | false, true => u.mv
    (∃ n, f.encoding.modrm = some (some n)) ∧ f.encoding.memory = m ∧ f.encoding.mandatoryPrefix = none ∧
      (escOf f.encoding.map).isSome := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
    cases b <;> cases m <;> exact ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩

theorem shift_rows_ok (op : ShiftOp) (hop : op ∈ [.shl, .shr, .sar, .rol, .ror, .rcl, .rcr]) (val : Val)
    (w : Width) (dst : Dst w) (count : ShiftCountExpr) : ∀ r ∈ shiftRows op val w dst count, r.Ok := by
  intro r hr
  have key := fun u hu => shiftForm_ok op hop u hu (w == .W8) (isMem dst)
  rcases count with _ | c
  · simp only [shiftRows, List.mem_singleton] at hr; subst hr
    obtain ⟨hm, hk, hrep, hleg⟩ := key _ (.inl rfl)
    exact formRow_rm_ok _ _ _ dst [] (.inl rfl) hm hk hrep hleg
  · simp only [shiftRows] at hr
    split at hr
    · simp only [List.mem_cons, List.mem_ite_nil_right, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | ⟨-, rfl⟩
      · obtain ⟨hm, hk, hrep, hleg⟩ := key _ (.inr (.inl rfl))
        exact formRow_rm_ok _ _ _ dst _ (.inr ⟨_, rfl⟩) hm hk hrep hleg
      · obtain ⟨hm, hk, hrep, hleg⟩ := key _ (.inr (.inr rfl))
        exact formRow_rm_ok _ _ _ dst [] (.inl rfl) hm hk hrep hleg
    · simp at hr

theorem jcc_rows_ok (cc : CondCode) (rel : Int64) : ∀ r ∈ jccRows cc rel, r.Ok := by
  intro r hr
  simp only [jccRows, List.mem_append] at hr
  rcases hr with hr | hr <;> split at hr <;> simp at hr <;> subst hr <;> cases cc <;> rowOk

theorem jrcxz_rows_ok (rel : Int64) : ∀ r ∈ jrcxzRows .JRCXZ_RELBRb rel, r.Ok := by
  intro r hr
  simp only [jrcxzRows] at hr
  split at hr <;> simp at hr; subst hr; rowOk

theorem jecxz_rows_ok (rel : Int64) : ∀ r ∈ jrcxzRows .JECXZ_RELBRb_1 rel, r.Ok := by
  intro r hr
  simp only [jrcxzRows] at hr
  split at hr <;> simp at hr; subst hr; rowOk

/-- The rows of `jecxz`: those of `JECXZ_RELBRb_1` with a `67`. -/
theorem jrcxz_rows_ok32 (rel : Int64) : ∀ r ∈ (jrcxzRows .JECXZ_RELBRb_1 rel).map (·.withAsz true), r.OkA := by
  intro r hr
  obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp hr
  exact Row.Ok.okA_withAsz (jecxz_rows_ok rel r₀ h₀) true

theorem loop_rows_ok (c : Option ZfCond) (rel : Int64) : ∀ r ∈ jrcxzRows (loopForm c) rel, r.Ok := by
  intro r hr
  simp only [jrcxzRows] at hr
  split at hr <;> simp at hr; subst hr; rcases c with _ | _ | _ <;> rowOk

/-- The rows of `loopl`: those of `loop` with a `67`. -/
theorem loop_rows_ok32 (c : Option ZfCond) (rel : Int64) :
    ∀ r ∈ (jrcxzRows (loopForm c) rel).map (·.withAsz true), r.OkA := by
  intro r hr
  obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp hr
  exact Row.Ok.okA_withAsz (loop_rows_ok c rel r₀ h₀) true

theorem paddd_rows_ok (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : ∀ r ∈ padddRows aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | m <;> simp only [padddRows] at hr
  all_goals try exact absurd hr (List.not_mem_nil)
  split at hr
  · rename_i hd
    rcases src with ⟨s⟩ | m
    · rcases s with ⟨s⟩
      by_cases hs : s.num < 16 <;> simp [hs] at hr
      subst hr; rowOk
    · simp [Option.toList] at hr; subst hr; rowOk
  · exact absurd hr List.not_mem_nil


theorem movdqa_rows_ok (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ r ∈ SseMov.movdqa.rows aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [SseMov.rows, SseMov.movdqa] at hr
  all_goals first
    | exact absurd hr List.not_mem_nil
    | (split at hr
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         first
           | (rcases hr with rfl | rfl <;> rowOk)
           | (subst hr; rowOk)
       · exact absurd hr List.not_mem_nil)

theorem movups_rows_ok (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ r ∈ SseMov.movups.rows aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [SseMov.rows, SseMov.movups] at hr
  all_goals first
    | exact absurd hr List.not_mem_nil
    | (split at hr
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         first
           | (rcases hr with rfl | rfl <;> rowOk)
           | (subst hr; rowOk)
       · exact absurd hr List.not_mem_nil)

theorem movdqu_rows_ok (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ r ∈ movdquRows aw dst src, r.Ok := by
  intro r hr
  simp only [movdquRows, List.mem_map] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [SseMov.rows, SseMov.movdqu] at hr
  all_goals first
    | exact absurd hr List.not_mem_nil
    | (split at hr
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         first
           | (rcases hr with rfl | rfl <;> rowOk)
           | (subst hr; rowOk)
       · exact absurd hr List.not_mem_nil)

theorem movaps_rows_ok (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ r ∈ SseMov.movaps.rows aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [SseMov.rows, SseMov.movaps] at hr
  all_goals first
    | exact absurd hr List.not_mem_nil
    | (split at hr
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         first
           | (rcases hr with rfl | rfl <;> rowOk)
           | (subst hr; rowOk)
       · exact absurd hr List.not_mem_nil)
theorem ps_rows_ok (rr rm : FormName)
    (h : (rr, rm) = (.ADDPS_XMMps_XMMps, .ADDPS_XMMps_MEMps) ∨ (rr, rm) = (.SUBPS_XMMps_XMMps, .SUBPS_XMMps_MEMps))
    (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : ∀ r ∈ psRows rr rm aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | m <;> simp only [psRows] at hr
  all_goals try exact absurd hr (List.not_mem_nil)
  split at hr
  · rename_i hd
    rcases src with ⟨s⟩ | m
    · rcases s with ⟨s⟩
      by_cases hs : s.num < 16 <;> simp [hs] at hr
      subst hr; rcases h with h | h <;> cases h <;> rowOk
    · simp [Option.toList] at hr; subst hr; rcases h with h | h <;> cases h <;> rowOk
  · exact absurd hr List.not_mem_nil

/-- The SSE2 rows of `paddb`, `paddw`, `paddq`, `pand`, `pandn`, `por` and `pxor` (`psRows`, with
the mandatory `66`). -/
theorem sse2_rows_ok (rr rm : FormName)
    (h : (rr, rm) = (.PADDB_XMMdq_XMMdq, .PADDB_XMMdq_MEMdq) ∨ (rr, rm) = (.PADDW_XMMdq_XMMdq, .PADDW_XMMdq_MEMdq) ∨
      (rr, rm) = (.PADDQ_XMMdq_XMMdq, .PADDQ_XMMdq_MEMdq) ∨ (rr, rm) = (.PAND_XMMdq_XMMdq, .PAND_XMMdq_MEMdq) ∨
      (rr, rm) = (.PANDN_XMMdq_XMMdq, .PANDN_XMMdq_MEMdq) ∨ (rr, rm) = (.POR_XMMdq_XMMdq, .POR_XMMdq_MEMdq) ∨
      (rr, rm) = (.PXOR_XMMdq_XMMdq, .PXOR_XMMdq_MEMdq))
    (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : ∀ r ∈ psRows rr rm aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | m <;> simp only [psRows] at hr
  all_goals try exact absurd hr (List.not_mem_nil)
  split at hr
  · rcases src with ⟨s⟩ | m
    · rcases s with ⟨s⟩
      by_cases hs : s.num < 16 <;> simp [hs] at hr
      subst hr; rcases h with h | h | h | h | h | h | h <;> cases h <;> rowOk
    · simp [Option.toList] at hr; subst hr; rcases h with h | h | h | h | h | h | h <;> cases h <;> rowOk
  · exact absurd hr List.not_mem_nil

theorem pshufb_rows_ok (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ r ∈ psRows .PSHUFB_XMMdq_XMMdq .PSHUFB_XMMdq_MEMdq aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | m <;> simp only [psRows] at hr
  all_goals try exact absurd hr (List.not_mem_nil)
  split at hr
  · rcases src with ⟨s⟩ | m
    · rcases s with ⟨s⟩
      by_cases hs : s.num < 16 <;> simp [hs] at hr
      subst hr; rowOk
    · simp [Option.toList] at hr; subst hr; rowOk
  · exact absurd hr List.not_mem_nil

/-- The SSE2/SSE4.1 rows of `pcmpeq n` (`pcmpeqRows`, with the mandatory `66`). -/
theorem pcmpeq_rows_ok (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ r ∈ pcmpeqRows n aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | m <;> cases n <;>
    simp only [pcmpeqRows, psRows] at hr
  all_goals try exact absurd hr (List.not_mem_nil)
  all_goals
    split at hr
    · rcases src with ⟨s⟩ | m
      · rcases s with ⟨s⟩
        by_cases hs : s.num < 16 <;> simp [hs] at hr
        subst hr; rowOk
      · simp [Option.toList] at hr; subst hr; rowOk
    · exact absurd hr List.not_mem_nil

/-- The SSE2 rows of `movd`/`movq` into an xmm register (`movToAvxRows`). -/
theorem movToAvx_rows_ok (aw : AvxWidth) (n : Width) (d : AvxReg aw) (src : RegOrMem n) :
    ∀ r ∈ movToAvxRows aw n d src, r.Ok := by
  intro r hr
  rcases d with d | d | d <;> cases n <;> rcases src with (⟨r', _⟩ | _) | m <;>
    simp only [movToAvxRows] at hr
  all_goals first
    | exact absurd hr List.not_mem_nil
    | (split at hr
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         subst hr; (try have := Reg64.num_lt r'); rowOk
       · exact absurd hr List.not_mem_nil)

/-- The SSE2 rows of `movd`/`movq` out of an xmm register (`movFromAvxRows`). -/
theorem movFromAvx_rows_ok (aw : AvxWidth) (n : Width) (dst : Dst n) (s : AvxReg aw) :
    ∀ r ∈ movFromAvxRows aw n dst s, r.Ok := by
  intro r hr
  rcases s with s | s | s <;> cases n <;> rcases dst with (⟨r', _⟩ | _) | m <;>
    simp only [movFromAvxRows] at hr
  all_goals first
    | exact absurd hr List.not_mem_nil
    | (split at hr
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         subst hr; (try have := Reg64.num_lt r'); rowOk
       · exact absurd hr List.not_mem_nil)

theorem punpck_rows_ok (high : Bool) (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ r ∈ punpckRows high n aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | m <;> simp only [punpckRows, psRows] at hr
  all_goals try exact absurd hr (List.not_mem_nil)
  split at hr
  · rcases src with ⟨s⟩ | m
    · rcases s with ⟨s⟩
      by_cases hs : s.num < 16 <;> simp [hs] at hr
      subst hr; cases high <;> cases n <;> rowOk
    · simp [Option.toList] at hr; subst hr; cases high <;> cases n <;> rowOk
  · exact absurd hr List.not_mem_nil

theorem sha_rows_ok (rr rm : FormName)
    (h : (rr, rm) = (.SHA256MSG1_XMMi32_XMMi32_SHA, .SHA256MSG1_XMMi32_MEMi32_SHA) ∨
      (rr, rm) = (.SHA256MSG2_XMMi32_XMMi32_SHA, .SHA256MSG2_XMMi32_MEMi32_SHA) ∨
      (rr, rm) = (.SHA256RNDS2_XMMi32_XMMi32_SHA, .SHA256RNDS2_XMMi32_MEMi32_SHA))
    (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : ∀ r ∈ psRows rr rm aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | m <;> simp only [psRows] at hr
  all_goals try exact absurd hr (List.not_mem_nil)
  split at hr
  · rcases src with ⟨s⟩ | m
    · rcases s with ⟨s⟩
      by_cases hs : s.num < 16 <;> simp [hs] at hr
      subst hr; rcases h with h | h | h <;> cases h <;> rowOk
    · simp [Option.toList] at hr; subst hr; rcases h with h | h | h <;> cases h <;> rowOk
  · exact absurd hr List.not_mem_nil

theorem moffs_rows_ok (val : Val) {w : Width} (reg : Reg w) (m : AddrExpr) (load : Bool) :
    ∀ r ∈ moffsRows val reg m load, r.Ok := by
  intro r hr
  simp only [moffsRows] at hr
  split at hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    cases w <;> cases load <;> simp only [moffsForm, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl] <;> rowOk
  · exact absurd hr List.not_mem_nil

theorem mov_rows_ok (val : Val) (w : Width) (dst : Dst w) (src : Operand w) : ∀ r ∈ movRows val w dst src, r.Ok := by
  intro r hr
  cases w <;> rcases dst with d | m <;> rcases src with (s | s) | c <;>
    simp only [movRows, isMem, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl, show (Width.W64 == Width.W64) = true from rfl,
      show (Width.W8 == Width.W64) = false from rfl, show (Width.W16 == Width.W64) = false from rfl,
      show (Width.W32 == Width.W64) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals first
    | (rcases hr with rfl | rfl <;> rowOk)
    | (rcases hr with rfl | hr
       · rowOk
       · exact moffs_rows_ok _ _ _ _ _ hr)
    | (subst hr; rowOk)
    | exact absurd hr id
    | skip
  all_goals
    simp only [List.mem_append] at hr
    rcases hr with hr | hr
    · split at hr
      · exact absurd hr List.not_mem_nil
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; rowOk
    · first
        | exact absurd hr List.not_mem_nil
        | (simp only [List.mem_map, Option.mem_toList] at hr; obtain ⟨_, _, rfl⟩ := hr; rowOk)

theorem movx_rows_ok (sx : Bool) (w w' : Width) (dst : Dst w) (src : RegOrMem w') :
    ∀ r ∈ movxRows sx w w' dst src, r.Ok := by
  intro r hr
  rcases dst with d | m
  · cases sx <;> cases w <;> cases w' <;> rcases src with s | s <;>
      simp only [movxRows, isMem, Option.toList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hr <;> subst hr <;> rowOk
  · simp [movxRows] at hr

theorem lea_rows_ok (w : Width) (dst : Reg w) (m : AddrExpr) : ∀ r ∈ leaRows w dst m, r.Ok := by
  intro r hr
  cases w <;> simp [leaRows] at hr <;> obtain ⟨h, rfl⟩ := hr <;> first | exact absurd h (by decide) | rowOk

theorem bswap_rows_ok (w : Width) (dst : Reg w) : ∀ r ∈ bswapRows w dst, r.Ok := by
  intro r hr
  cases w <;> simp only [bswapRows, show (Width.W8 == Width.W32 || Width.W8 == Width.W64) = false from rfl,
    show (Width.W16 == Width.W32 || Width.W16 == Width.W64) = false from rfl,
    show (Width.W32 == Width.W32 || Width.W32 == Width.W64) = true from rfl,
    show (Width.W64 == Width.W32 || Width.W64 == Width.W64) = true from rfl, ite_true, ite_false,
    Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals first | exact absurd hr id | (subst hr; rowOk)

/-- A `/r` form's row with a register in `ModRM.reg` and `ModRM.r/m` of the form's kind is `Ok`. -/
theorem formRow_reg_rm_ok (form : FormName) (osz rexW : Bool) {w w'} (d : Reg w) (s : RegOrMem w')
    (hm : form.encoding.modrm = some none) (hk : form.encoding.memory = isMem s)
    (hrep : form.encoding.mandatoryPrefix = none) (hleg : (escOf form.encoding.map).isSome) :
    (formRow form osz rexW [.ofReg d, .ofRm s]).Ok := by
  refine formRow_ok _ _ _ _ ?_ ?_ ?_ ?_ ?_ hleg
  · simp only [List.forall_mem_cons]; exact ⟨Place.ok_ofReg d, Place.ok_ofRm s, nofun⟩
  · simp
  · simp [FormName.digits, hm, Covers]
  · intro _; simp [hk]
  · simp [hrep, RepPrefix.ofMandatory]

/-- Every `cmovcc` form's encoding, with the condition in the opcode byte. -/
theorem cmovForm_encoding (cc : CondCode) (mem : Bool) :
    (cc.cmovForm mem).encoding =
      { mandatoryPrefix := none, map := .Map_Legacy_1, opcode := 0x40 + cc.nibble, plusR := false,
        modrm := some none, memory := mem, operandSize := none, default64 := false } := by
  cases cc <;> cases mem <;> rfl

theorem cmov_rows_ok (cc : CondCode) (w : Width) (dst : Reg w) (src : RegOrMem w) : ∀ r ∈ cmovRows cc w dst src, r.Ok := by
  intro r hr
  cases w <;> simp only [cmovRows, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.not_mem_nil, List.mem_singleton] at hr
  all_goals subst hr
  all_goals
    exact formRow_reg_rm_ok _ _ _ dst src (by rw [cmovForm_encoding]) (by rw [cmovForm_encoding])
      (by rw [cmovForm_encoding]) (by rw [cmovForm_encoding]; rfl)

theorem movbe_rows_ok (w : Width) (dst src : RegOrMem w) : ∀ r ∈ movbeRows w dst src, r.Ok := by
  intro r hr
  unfold movbeRows at hr
  split at hr
  · exact absurd hr List.not_mem_nil
  split at hr <;> simp only [List.mem_singleton, List.not_mem_nil] at hr
  all_goals subst hr; exact formRow_reg_rm_ok _ _ _ _ _ rfl rfl rfl rfl

theorem set_rows_ok (cc : CondCode) (w : Width) (dst : Dst w) : ∀ r ∈ setRows cc w dst, r.Ok := by
  intro r hr
  cases w <;> simp only [setRows, show (Width.W8 != Width.W8) = false from rfl,
      show (Width.W16 != Width.W8) = true from rfl, show (Width.W32 != Width.W8) = true from rfl,
      show (Width.W64 != Width.W8) = true from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.not_mem_nil, List.mem_singleton] at hr
  all_goals subst hr
  all_goals rcases dst with s | s <;> cases cc <;> rowOk


theorem push_rows_ok (val : Val) (w : Width) (src : Operand w) : ∀ r ∈ pushRows val w src, r.Ok := by
  intro r hr
  cases w <;> rcases src with (s | m) | c <;>
    simp (config := {decide := true}) only [pushRows, List.mem_cons, List.not_mem_nil, or_false,
      ite_true, ite_false] at hr
  all_goals first
    | exact absurd hr id
    | (rcases hr with rfl | rfl <;> rowOk)
    | (subst hr; rowOk)
    | skip
  all_goals
    split at hr
    · exact absurd hr List.not_mem_nil
    simp only [List.mem_append, List.mem_map, Option.mem_toList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨_, _, rfl⟩ | rfl <;> rowOk

theorem pop_rows_ok (w : Width) (dst : Dst w) : ∀ r ∈ popRows w dst, r.Ok := by
  intro r hr
  cases w <;> rcases dst with d | m <;>
    simp (config := {decide := true}) only [popRows, List.mem_cons, List.not_mem_nil, or_false,
      ite_true, ite_false] at hr
  all_goals first
    | exact absurd hr id
    | (rcases hr with rfl | rfl <;> rowOk)
    | (subst hr; rowOk)

theorem branch_rows_ok (val : Val) (call : Bool) (t : RelRegOrMem) : ∀ r ∈ branchRows val call t, r.Ok := by
  intro r hr
  rcases t with c | d | m
  · simp only [branchRows] at hr
    simp only [List.mem_append] at hr
    rcases hr with hr | hr <;> split at hr <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> subst hr <;> cases call <;> rowOk
  all_goals
    simp only [branchRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
    cases call <;> rowOk

theorem cnt_rows_ok (op : CntOp) (hop : op = .tzcnt ∨ op = .lzcnt ∨ op = .popcnt ∨ op = .bsr ∨ op = .bsf) (w : Width)
    (d : Reg w) (src : RegOrMem w) : ∀ r ∈ cntRows op w d src, r.Ok := by
  intro r hr
  rcases hop with rfl | rfl | rfl | rfl | rfl <;> cases w <;> rcases src with s | m <;>
    simp (config := {decide := true}) only [cntRows, CntOp.tzcnt, CntOp.lzcnt, CntOp.popcnt, CntOp.bsr, CntOp.bsf, isMem,
      ite_true, ite_false, Bool.false_eq_true, List.mem_singleton, List.not_mem_nil] at hr
  all_goals first | exact absurd hr id | (subst hr; first | rowOk | (unfold row; rowOk))

theorem bt_rows_ok (op : BtOp) (val : Val) (w : Width) (dst : Dst w) (src : Operand w) :
    ∀ r ∈ btRows op val w dst src, r.Ok := by
  intro r hr
  cases op <;> cases w <;> rcases dst with d | m <;> rcases src with (s | s) | c <;>
    simp (config := {decide := true}) only [btRows, isMem, ite_true, ite_false, Bool.false_eq_true,
      BtOp.rr, BtOp.mr, BtOp.ri, BtOp.mi, List.mem_singleton, List.not_mem_nil] at hr
  all_goals first | exact absurd hr id | (subst hr; rowOk) | skip
  all_goals
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; rowOk
    · exact absurd hr List.not_mem_nil

theorem xchg_rows_ok (w : Width) (dst : Dst w) (src : Reg w) : ∀ r ∈ xchgRows w dst src, r.Ok := by
  intro r hr
  rcases dst with d | m
  · cases w <;>
      simp (config := {decide := true}) only [xchgRows, ite_true, ite_false, Bool.false_eq_true,
        List.mem_singleton] at hr
    · subst hr; rowOk
    all_goals
      split at hr
      · simp only [List.mem_singleton] at hr; subst hr; rowOk
      · split at hr
        · simp only [List.mem_singleton] at hr; subst hr; rowOk
        · split at hr <;> simp only [List.mem_singleton] at hr <;> subst hr <;> rowOk
  · simp [xchgRows] at hr

theorem sseImm_rows_ok (rr mem : FormName) (val : Val) (aw : AvxWidth) (dst : AvxDst aw)
    (src : AvxRegOrMem aw) (c : ConstExpr)
    (hrr : rr = .PALIGNR_XMMdq_XMMdq_IMMb ∧ mem = .PALIGNR_XMMdq_MEMdq_IMMb ∨
      rr = .PBLENDW_XMMdq_XMMdq_IMMb ∧ mem = .PBLENDW_XMMdq_MEMdq_IMMb ∨
      rr = .PSHUFD_XMMdq_XMMdq_IMMb ∧ mem = .PSHUFD_XMMdq_MEMdq_IMMb ∨
      rr = .PCLMULQDQ_XMMdq_XMMdq_IMMb ∧ mem = .PCLMULQDQ_XMMdq_MEMdq_IMMb) :
    ∀ r ∈ sseImmRows rr mem val aw dst src c, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> simp only [sseImmRows] at hr
  all_goals try exact absurd hr List.not_mem_nil
  split at hr
  · rcases src with (s | s | s) | ms
    · by_cases hs : s.num < 16 <;> simp [hs, Option.toList] at hr
      subst hr; rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rowOk
    · simp [Option.toList] at hr; subst hr; rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rowOk
  · exact absurd hr List.not_mem_nil

theorem psShift_rows_ok (l : Bool) (val : Val) (n : Width) (aw : AvxWidth) (dst : AvxDst aw)
    (c : AvxShiftCount) : ∀ r ∈ psShiftRows l val n aw dst c, r.Ok := by
  intro r hr
  cases l <;> cases n <;> simp only [psShiftRows, pshiftForms] at hr
  all_goals try exact absurd hr List.not_mem_nil
  all_goals
    rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> simp only [sseShiftRows] at hr
    all_goals try exact absurd hr List.not_mem_nil
    rcases c with ((s | s | s) | m) | v
    · by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;> simp [hd, hs] at hr
      subst hr; rowOk
    · by_cases hd : d.num < 16 <;> simp [hd] at hr
      subst hr; rowOk
    · cases hp : imm8Place val v with
      | none => simp [hp] at hr
      | some ip =>
        obtain ⟨bs, rfl⟩ : ∃ bs, ip = .imm bs := by
          simp only [imm8Place] at hp; split at hp <;> (try split at hp) <;> simp at hp; exact ⟨_, hp.symm⟩
        by_cases hd : d.num < 16 <;> simp [hp, hd] at hr
        subst hr; rowOk

/-- A legacy-encoded instruction with 64-bit addresses: every one but the `67`-prefixed string
instructions and the VEX and EVEX ones (`Instr.legacy`). -/
def _root_.Kraken.X64.Instr.addr64 : Instr → Bool
  | .regular .W64 _ op => !op.vex
  | .avx .W64 _ op => !op.vex
  | _ => false

/-- Proves `i.addr64 = true` or `i.legacy = true`: by `rfl` when `i`'s operation is a constructor, else
by the `op_legacy` lemmas about the function or structure field that gives it. The default for the
`hi` arguments of the glue lemmas. -/
syntax "addr64_tac" : tactic

macro_rules
  | `(tactic| addr64_tac) =>
    `(tactic| first | assumption | rfl |
      (simp only [Instr.addr64, Instr.legacy, op_legacy, Bool.not_false]; done))

theorem Instr.legacy_of_addr64 {i : Instr} (h : i.addr64 = true) : i.legacy = true := by
  rcases i with ⟨aw, w, op⟩ | ⟨aw, w, op⟩ <;> cases aw <;> simp_all [Instr.addr64, Instr.legacy]

/-- The rows of `movs` and `stos` at a 64-bit address size. -/
theorem string_rows_ok (movs rep : Bool) (w : Width) : ∀ r ∈ stringRows movs rep w, r.Ok := by
  intro r hr; simp only [stringRows, List.mem_singleton] at hr; subst hr
  cases movs <;> cases rep <;> cases w <;> simp only [stringForm, ite_true, ite_false, Bool.false_eq_true] <;> rowOk

theorem ret_rows_ok : (row64 .W64 .RET_NEAR []).Ok := by rowOk
theorem cld_rows_ok : (row0 .CLD []).Ok := by rowOk
theorem std_rows_ok : (row0 .STD []).Ok := by rowOk

theorem cbw_rows_ok (cwd : Bool) (w : Width) : ∀ r ∈ cbwRows cwd w, r.Ok := by
  intro r hr
  cases cwd <;> cases w <;> simp only [cbwRows, cbwForm, show (Width.W8 == Width.W8) = true from rfl,
    show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
    show (Width.W64 == Width.W8) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
    List.mem_singleton, List.not_mem_nil] at hr
  all_goals first | exact absurd hr id | (subst hr; rowOk)

/-- `rows_ok64` for a legacy-encoded `.regular` operation. -/
theorem rows_ok64_regular (w : Width) (op : Operation w) (val : Val) (hi : op.vex = false) :
    ∀ r ∈ rows (.regular .W64 w op) val, r.Ok := by
  cases op
  case add => exact alu_rows_ok_add _ _ _ _
  case sub => exact alu_rows_ok_sub _ _ _ _
  case adc => exact alu_rows_ok_adc _ _ _ _
  case sbb => exact alu_rows_ok_sbb _ _ _ _
  case and => exact alu_rows_ok_and _ _ _ _
  case or => exact alu_rows_ok_or _ _ _ _
  case xor => exact alu_rows_ok_xor _ _ _ _
  case cmp => exact alu_rows_ok_cmp _ _ _ _
  case inc => exact un_rows_ok .inc (by simp) _ _
  case dec => exact un_rows_ok .dec (by simp) _ _
  case neg => exact un_rows_ok .neg (by simp) _ _
  case not => exact un_rows_ok .not (by simp) _ _
  case mul => exact mul_rows_ok _ _
  case imul1 => exact imul1_rows_ok _ _
  case div => exact div_rows_ok _ _
  case idiv => exact idiv_rows_ok _ _
  case adcx => exact adx_rows_ok false _ _ _
  case adox => exact adx_rows_ok true _ _ _
  case imul => exact imul_rows_ok _ _ _ _ _
  case test => exact test_rows_ok _ _ _ _
  case shld => exact shld_rows_ok _ _ _ _ _
  case shrd => exact shrd_rows_ok _ _ _ _ _
  case shl => exact shift_rows_ok .shl (by simp) _ _ _ _
  case shr => exact shift_rows_ok .shr (by simp) _ _ _ _
  case sar => exact shift_rows_ok .sar (by simp) _ _ _ _
  case rol => exact shift_rows_ok .rol (by simp) _ _ _ _
  case ror => exact shift_rows_ok .ror (by simp) _ _ _ _
  case rcl => exact shift_rows_ok .rcl (by simp) _ _ _ _
  case rcr => exact shift_rows_ok .rcr (by simp) _ _ _ _
  case jcc => exact jcc_rows_ok _ _
  case jrcxz => exact jrcxz_rows_ok _
  case mov => exact mov_rows_ok _ _ _ _
  case movbe => exact movbe_rows_ok _ _ _
  case movsx => exact movx_rows_ok true _ _ _ _
  case movzx => exact movx_rows_ok false _ _ _ _
  case lea => exact lea_rows_ok _ _ _
  case cmovcc => exact cmov_rows_ok _ _ _ _
  case setcc => exact set_rows_ok _ _ _
  case bswap => exact bswap_rows_ok _ _
  case push => exact push_rows_ok _ _ _
  case pop => exact pop_rows_ok _ _
  case jmp => exact branch_rows_ok _ false _
  case call => exact branch_rows_ok _ true _
  case nop => intro r hr; rw [List.mem_singleton.mp hr]; rowOk
  case ret => intro r hr; rw [List.mem_singleton.mp hr]; exact ret_rows_ok
  case cld => intro r hr; rw [List.mem_singleton.mp hr]; exact cld_rows_ok
  case std => intro r hr; rw [List.mem_singleton.mp hr]; exact std_rows_ok
  case cbw => exact cbw_rows_ok false w
  case cwd => exact cbw_rows_ok true w
  case movs rep => exact string_rows_ok true rep w
  case stos rep => exact string_rows_ok false rep w
  case mulx | rorx | shlx | shrx | sarx => cases hi
  case andn | bextr | blsi | blsmsk | blsr | bzhi | pdep | pext => cases hi
  case loop => exact loop_rows_ok _ _
  case bt => exact bt_rows_ok .bt _ _ _ _
  case bts => exact bt_rows_ok .bts _ _ _ _
  case btr => exact bt_rows_ok .btr _ _ _ _
  case tzcnt => exact cnt_rows_ok .tzcnt (.inl rfl) _ _ _
  case lzcnt => exact cnt_rows_ok .lzcnt (.inr (.inl rfl)) _ _ _
  case popcnt => exact cnt_rows_ok .popcnt (.inr (.inr (.inl rfl))) _ _ _
  case bsr => exact cnt_rows_ok .bsr (.inr (.inr (.inr (.inl rfl)))) _ _ _
  case bsf => exact cnt_rows_ok .bsf (.inr (.inr (.inr (.inr rfl)))) _ _ _
  case btc => exact bt_rows_ok .btc _ _ _ _
  case xchg => exact xchg_rows_ok _ _ _
  -- Not yet encoded (kraken#309): no rows.
  all_goals intro r hr; cases hr

/-- `rows_ok64` for a legacy-encoded `.avx` operation. -/
theorem rows_ok64_avx (aw : AvxWidth) (op : AvxOperation aw) (val : Val) (hi : op.vex = false) :
    ∀ r ∈ rows (.avx .W64 aw op) val, r.Ok := by
  cases op
  case padd n dst src =>
    cases n
    case W8 => exact sse2_rows_ok _ _ (.inl rfl) _ _ _
    case W16 => exact sse2_rows_ok _ _ (.inr (.inl rfl)) _ _ _
    case W32 => exact paddd_rows_ok _ _ _
    case W64 => exact sse2_rows_ok _ _ (.inr (.inr (.inl rfl))) _ _ _
  case pand => exact sse2_rows_ok _ _ (.inr (.inr (.inr (.inl rfl)))) _ _ _
  case pandn => exact sse2_rows_ok _ _ (.inr (.inr (.inr (.inr (.inl rfl))))) _ _ _
  case por => exact sse2_rows_ok _ _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) _ _ _
  case pxor => exact sse2_rows_ok _ _ (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) _ _ _
  case movdqa => exact movdqa_rows_ok _ _ _
  case movups => exact movups_rows_ok _ _ _
  case movaps => exact movaps_rows_ok _ _ _
  case movdqu => exact movdqu_rows_ok _ _ _
  case palignr => exact sseImm_rows_ok _ _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩)
  case pblendw => exact sseImm_rows_ok _ _ _ _ _ _ _ (.inr (.inl ⟨rfl, rfl⟩))
  case pshufd => exact sseImm_rows_ok _ _ _ _ _ _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  case pclmulqdq => exact sseImm_rows_ok _ _ _ _ _ _ _ (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  case pshufb => exact pshufb_rows_ok _ _ _
  case sha256msg1 => cases aw <;> first | exact sha_rows_ok _ _ (.inl rfl) _ _ _ | (intro r hr; cases hr)
  case sha256msg2 => cases aw <;> first | exact sha_rows_ok _ _ (.inr (.inl rfl)) _ _ _ | (intro r hr; cases hr)
  case sha256rnds2 => cases aw <;> first | exact sha_rows_ok _ _ (.inr (.inr rfl)) _ _ _ | (intro r hr; cases hr)
  case addps => exact ps_rows_ok _ _ (.inl rfl) _ _ _
  case subps => exact ps_rows_ok _ _ (.inr rfl) _ _ _
  case psll => exact psShift_rows_ok true _ _ _ _ _
  case psrl => exact psShift_rows_ok false _ _ _ _ _
  case punpckl n _ _ => exact punpck_rows_ok false n _ _ _
  case punpckh n _ _ => exact punpck_rows_ok true n _ _ _
  case pcmpeq n _ _ => exact pcmpeq_rows_ok n _ _ _
  case movToAvx n d src => exact movToAvx_rows_ok _ n d src
  case movFromAvx n dst s => exact movFromAvx_rows_ok _ n dst s
  all_goals cases hi

theorem rows_ok64 (i : Instr) (val : Val) (hi : i.addr64 = true) : ∀ r ∈ rows i val, r.Ok := by
  rcases i with ⟨aw, w, op⟩ | ⟨aw, w, op⟩ <;> cases aw
  case regular.W64 => exact rows_ok64_regular w op val (by simpa [Instr.addr64] using hi)
  case avx.W64 => exact rows_ok64_avx w op val (by simpa [Instr.addr64] using hi)
  all_goals cases hi

/-- The rows of `movs` and `stos` at a 32-bit address size: those at 64 bits with a `67`. -/
theorem string_rows_ok32 (movs rep : Bool) (w : Width) :
    ∀ r ∈ (stringRows movs rep w).map (·.withAsz true), r.OkA := by
  intro r hr
  obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp hr
  exact Row.Ok.okA_withAsz (string_rows_ok movs rep w r₀ h₀) true

/-- `rows32`: the rows at 64 bits, each with a `67`, are `OkA` if those are `Ok`. -/
theorem rows32_ok (m : Option AddrExpr) (rs : List Row) (h : ∀ r ∈ rs, r.Ok) : ∀ r ∈ rows32 m rs, r.OkA := by
  intro r hr
  unfold rows32 at hr
  split at hr
  · obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp hr
    exact Row.Ok.okA_withAsz (h r₀ h₀) true
  · cases hr

/-- The rows of an instruction with 32-bit addresses: `movs` and `stos` with a `67`, and the others
the rows at 64 bits with a `67` (`rows32`). -/
theorem rows_ok32 (i : Instr) (val : Val) (hi : i.addr64 = false) (hl : i.legacy = true) :
    ∀ r ∈ rows i val, r.OkA := by
  rcases i with ⟨aw, w, op⟩ | ⟨aw, w, op⟩ <;> cases aw
  case avx.W64 => simp only [Instr.legacy, Instr.addr64] at hl hi; rw [hi] at hl; cases hl
  case regular.W64 => simp only [Instr.legacy, Instr.addr64] at hl hi; rw [hi] at hl; cases hl
  case regular.W32 =>
    cases op
    case movs rep => exact string_rows_ok32 true rep w
    case stos rep => exact string_rows_ok32 false rep w
    case jrcxz => exact jrcxz_rows_ok32 _
    case loop => exact loop_rows_ok32 _ _
    case inc d => exact rows32_ok _ _ (rows_ok64_regular w (.inc d) val rfl)
    case dec d => exact rows32_ok _ _ (rows_ok64_regular w (.dec d) val rfl)
    case neg d => exact rows32_ok _ _ (rows_ok64_regular w (.neg d) val rfl)
    case not d => exact rows32_ok _ _ (rows_ok64_regular w (.not d) val rfl)
    case mov dst src => exact rows32_ok _ _ (rows_ok64_regular w (.mov dst src) val rfl)
    case movbe dst src => exact rows32_ok _ _ (rows_ok64_regular w (.movbe dst src) val rfl)
    case movsx w' dst src => exact rows32_ok _ _ (rows_ok64_regular w (.movsx (w' := w') dst src) val rfl)
    case movzx w' dst src => exact rows32_ok _ _ (rows_ok64_regular w (.movzx (w' := w') dst src) val rfl)
    case lea dst m => exact rows32_ok _ _ (rows_ok64_regular w (.lea dst m) val rfl)
    case cmovcc cc dst src => exact rows32_ok _ _ (rows_ok64_regular w (.cmovcc cc dst src) val rfl)
    case setcc cc dst => exact rows32_ok _ _ (rows_ok64_regular w (.setcc cc dst) val rfl)
    case mul src => exact rows32_ok _ _ (rows_ok64_regular w (.mul src) val rfl)
    case imul1 src => exact rows32_ok _ _ (rows_ok64_regular w (.imul1 src) val rfl)
    case div src => exact rows32_ok _ _ (rows_ok64_regular w (.div src) val rfl)
    case idiv src => exact rows32_ok _ _ (rows_ok64_regular w (.idiv src) val rfl)
    case adcx d src => exact rows32_ok _ _ (rows_ok64_regular w (.adcx d src) val rfl)
    case adox d src => exact rows32_ok _ _ (rows_ok64_regular w (.adox d src) val rfl)
    case push s => exact rows32_ok _ _ (rows_ok64_regular w (.push s) val rfl)
    case pop d => exact rows32_ok _ _ (rows_ok64_regular w (.pop d) val rfl)
    case jmp t => exact rows32_ok _ _ (rows_ok64_regular w (.jmp t) val rfl)
    case call t => exact rows32_ok _ _ (rows_ok64_regular w (.call t) val rfl)
    case add d s => exact rows32_ok _ _ (rows_ok64_regular w (.add d s) val rfl)
    case sub d s => exact rows32_ok _ _ (rows_ok64_regular w (.sub d s) val rfl)
    case adc d s => exact rows32_ok _ _ (rows_ok64_regular w (.adc d s) val rfl)
    case sbb d s => exact rows32_ok _ _ (rows_ok64_regular w (.sbb d s) val rfl)
    case and d s => exact rows32_ok _ _ (rows_ok64_regular w (.and d s) val rfl)
    case or d s => exact rows32_ok _ _ (rows_ok64_regular w (.or d s) val rfl)
    case xor d s => exact rows32_ok _ _ (rows_ok64_regular w (.xor d s) val rfl)
    case cmp d s => exact rows32_ok _ _ (rows_ok64_regular w (.cmp d s) val rfl)
    case test d s => exact rows32_ok _ _ (rows_ok64_regular w (.test d s) val rfl)
    case imul dst src1 src2 => exact rows32_ok _ _ (rows_ok64_regular w (.imul dst src1 src2) val rfl)
    case shl dst c => exact rows32_ok _ _ (rows_ok64_regular w (.shl dst c) val rfl)
    case shr dst c => exact rows32_ok _ _ (rows_ok64_regular w (.shr dst c) val rfl)
    case sar dst c => exact rows32_ok _ _ (rows_ok64_regular w (.sar dst c) val rfl)
    case rol dst c => exact rows32_ok _ _ (rows_ok64_regular w (.rol dst c) val rfl)
    case ror dst c => exact rows32_ok _ _ (rows_ok64_regular w (.ror dst c) val rfl)
    case rcl dst c => exact rows32_ok _ _ (rows_ok64_regular w (.rcl dst c) val rfl)
    case rcr dst c => exact rows32_ok _ _ (rows_ok64_regular w (.rcr dst c) val rfl)
    case shld dst src c => exact rows32_ok _ _ (rows_ok64_regular w (.shld dst src c) val rfl)
    case shrd dst src c => exact rows32_ok _ _ (rows_ok64_regular w (.shrd dst src c) val rfl)
    case tzcnt d src => exact rows32_ok _ _ (rows_ok64_regular w (.tzcnt d src) val rfl)
    case lzcnt d src => exact rows32_ok _ _ (rows_ok64_regular w (.lzcnt d src) val rfl)
    case popcnt d src => exact rows32_ok _ _ (rows_ok64_regular w (.popcnt d src) val rfl)
    case bsr d src => exact rows32_ok _ _ (rows_ok64_regular w (.bsr d src) val rfl)
    case bsf d src => exact rows32_ok _ _ (rows_ok64_regular w (.bsf d src) val rfl)
    case bt dst src => exact rows32_ok _ _ (rows_ok64_regular w (.bt dst src) val rfl)
    case bts dst src => exact rows32_ok _ _ (rows_ok64_regular w (.bts dst src) val rfl)
    case btr dst src => exact rows32_ok _ _ (rows_ok64_regular w (.btr dst src) val rfl)
    case btc dst src => exact rows32_ok _ _ (rows_ok64_regular w (.btc dst src) val rfl)
    case mulx | rorx | shlx | shrx | sarx => simp [Instr.legacy, Operation.vex] at hl
    case andn | bextr | blsi | blsmsk | blsr | bzhi | pdep | pext => simp [Instr.legacy, Operation.vex] at hl
    all_goals intro r hr; cases hr
  case avx.W32 =>
    cases op
    case padd n dst src => exact rows32_ok _ _ (rows_ok64_avx w (.padd n dst src) val rfl)
    case pand dst src => exact rows32_ok _ _ (rows_ok64_avx w (.pand dst src) val rfl)
    case pandn dst src => exact rows32_ok _ _ (rows_ok64_avx w (.pandn dst src) val rfl)
    case por dst src => exact rows32_ok _ _ (rows_ok64_avx w (.por dst src) val rfl)
    case pxor dst src => exact rows32_ok _ _ (rows_ok64_avx w (.pxor dst src) val rfl)
    case vpand | vpandn | vpor | vpxor => simp [Instr.legacy, AvxOperation.vex] at hl
    case movdqa dst src => exact rows32_ok _ _ (rows_ok64_avx w (.movdqa dst src) val rfl)
    case movups dst src => exact rows32_ok _ _ (rows_ok64_avx w (.movups dst src) val rfl)
    case movaps dst src => exact rows32_ok _ _ (rows_ok64_avx w (.movaps dst src) val rfl)
    case movdqu dst src => exact rows32_ok _ _ (rows_ok64_avx w (.movdqu dst src) val rfl)
    case vmovdqu | vmovups | vmovdqu32 | vmovdqa32 | vpsrl | vpsll => simp [Instr.legacy, AvxOperation.vex] at hl
    case psll n dst c => exact rows32_ok _ _ (rows_ok64_avx w (.psll n dst c) val rfl)
    case psrl n dst c => exact rows32_ok _ _ (rows_ok64_avx w (.psrl n dst c) val rfl)
    case vmovaps | vmovdqa => simp [Instr.legacy, AvxOperation.vex] at hl
    case addps dst src => exact rows32_ok _ _ (rows_ok64_avx w (.addps dst src) val rfl)
    case subps dst src => exact rows32_ok _ _ (rows_ok64_avx w (.subps dst src) val rfl)
    case sha256msg1 dst src =>
      cases w <;> first | exact rows32_ok _ _ (rows_ok64_avx .W128 (.sha256msg1 dst src) val rfl) | (intro r hr; cases hr)
    case sha256msg2 dst src =>
      cases w <;> first | exact rows32_ok _ _ (rows_ok64_avx .W128 (.sha256msg2 dst src) val rfl) | (intro r hr; cases hr)
    case sha256rnds2 dst src =>
      cases w <;> first | exact rows32_ok _ _ (rows_ok64_avx .W128 (.sha256rnds2 dst src) val rfl) | (intro r hr; cases hr)
    case pshufb dst src => exact rows32_ok _ _ (rows_ok64_avx w (.pshufb dst src) val rfl)
    case palignr dst src c => exact rows32_ok _ _ (rows_ok64_avx w (.palignr dst src c) val rfl)
    case pblendw dst src c => exact rows32_ok _ _ (rows_ok64_avx w (.pblendw dst src c) val rfl)
    case pshufd dst src c => exact rows32_ok _ _ (rows_ok64_avx w (.pshufd dst src c) val rfl)
    case pclmulqdq dst src c => exact rows32_ok _ _ (rows_ok64_avx w (.pclmulqdq dst src c) val rfl)
    case vpadd | vpternlog | vpror => simp [Instr.legacy, AvxOperation.vex] at hl
    case vpshufb | vshufps | vpermi2 | vperm | vinserti64x4 | vpclmulqdq => simp [Instr.legacy, AvxOperation.vex] at hl
    case vmovIn | vmovOut => simp [Instr.legacy, AvxOperation.vex] at hl
    case vpunpckl | vpunpckh | vperm2i128 => simp [Instr.legacy, AvxOperation.vex] at hl
    case punpckl n dst src => exact rows32_ok _ _ (rows_ok64_avx w (.punpckl n dst src) val rfl)
    case punpckh n dst src => exact rows32_ok _ _ (rows_ok64_avx w (.punpckh n dst src) val rfl)
    case pcmpeq n dst src => exact rows32_ok _ _ (rows_ok64_avx w (.pcmpeq n dst src) val rfl)
    case movToAvx n d src => exact rows32_ok _ _ (rows_ok64_avx w (.movToAvx n d src) val rfl)
    case movFromAvx n dst s => exact rows32_ok _ _ (rows_ok64_avx w (.movFromAvx n dst s) val rfl)
    case vpcmpeq => simp [Instr.legacy, AvxOperation.vex] at hl
    all_goals intro r hr; cases hr
  all_goals intro r hr; cases hr

/-- Every row encodes as its form needs (without its `67`, if any), and only an instruction with
32-bit addresses has a `67`. -/
theorem rows_ok (i : Instr) (val : Val) (hl : i.legacy = true) :
    ∀ r ∈ rows i val, r.OkA ∧ (i.addr64 = true → r.base.asz = false) := by
  intro r hr
  cases hi : i.addr64
  · exact ⟨rows_ok32 i val hi hl r hr, fun h => absurd h (by simp)⟩
  · have h := rows_ok64 i val hi r hr
    exact ⟨h.okA, fun _ => h.asz⟩

/-- Every encoding the encoder produces is laid out as `decodeForm_run` needs and fits its form. -/
theorem encode_fits (i : Instr) (choice : Nat) (val : Val) (e : Enc) (he : encode i choice val = some e)
    (hl : i.legacy = true) :
    ∃ rex rest, e.fields.rex? = some rex ∧
      e.bytes = prefixBytes e.fields.pre rex ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest ∧
      e.ipOffset = (prefixBytes e.fields.pre rex ++ e.fields.opcode ++ e.fields.modrmBytes).length ∧
      Fits e.form e.fields e.operandSize ∧ (i.addr64 = true → e.fields.asz = false) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨hok, ha⟩ := rows_ok i val hl r hr
  obtain ⟨rex, rest, h1, h2, h3, h4, h5⟩ := Row.fits val wide r e hm hok
  exact ⟨rex, rest, h1, h2, h3, h4, fun hi => h5.trans (ha hi)⟩

/-- An encoding of an instruction with 64-bit addresses has no `67`. -/
theorem encode_asz {i : Instr} {choice : Nat} {val : Val} {e : Enc} (he : encode i choice val = some e)
    (hi : i.addr64 = true) : e.fields.asz = false :=
  (encode_fits i choice val e he (Instr.legacy_of_addr64 hi)).choose_spec.choose_spec.2.2.2.2 hi

/-- For an instruction with 64-bit addresses, the spec's step is the form run on the encoder's
fields (`hi`: by `rfl` for any `.regular .W64` or `.avx .W64` instruction). -/
theorem Sdm.run_eq [Labels] (i : Instr) (choice : Nat) (val : Val) (e : Enc) (he : encode i choice val = some e)
    (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ) (hrip : σ.rip = p.lower.toBitVec)
    (hi : i.addr64 = true := by addr64_tac) :
    Sdm.run e σ = Sdm.runAt e p.lower.toBitVec σ := by
  obtain ⟨rex, rest, hrex, hbytes, hip, hfits, -⟩ := encode_fits i choice val e he (Instr.legacy_of_addr64 hi)
  have hd := decodeForm_run e p (resetStep σ) (Inv_resetStep σ h) ⟨hp.1, hp.2, hp.3⟩ hrip rex hrex rest hbytes hip
    hfits
  rw [Enc.decodeA_of_asz _ _ _ (encode_asz he hi)] at hd
  simp only [Sdm.run, Sdm.runAt, step, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hd]
  rfl

/-- The spec's step with the decoder's outputs given by `e`'s fields, with or without a `67`
(`Enc.decodeA`): `Sdm.runAt` for an instruction of any address size. -/
def Sdm.runAtA (e : Enc) (pc : BitVec 64) (σ : St) : Outcome (Unit × St) :=
  (step (e.form.run (e.decodeA pc σ.ds))).run σ

/-- For any legacy-encoded instruction, of either address size, the spec's step is the form run on
the encoder's fields (`Sdm.run_eq` without the 64-bit address size). -/
theorem Sdm.run_eqA [Labels] (i : Instr) (choice : Nat) (val : Val) (e : Enc) (he : encode i choice val = some e)
    (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ) (hrip : σ.rip = p.lower.toBitVec)
    (hl : i.legacy = true := by addr64_tac) :
    Sdm.run e σ = Sdm.runAtA e p.lower.toBitVec σ := by
  obtain ⟨rex, rest, hrex, hbytes, hip, hfits, -⟩ := encode_fits i choice val e he hl
  have hd := decodeForm_run e p (resetStep σ) (Inv_resetStep σ h) ⟨hp.1, hp.2, hp.3⟩ hrip rex hrex rest hbytes hip
    hfits
  simp only [Sdm.run, Sdm.runAtA, step, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hd]
  rfl

end KrakenSDM.Spec
