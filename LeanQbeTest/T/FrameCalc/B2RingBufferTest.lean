module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.Bytes
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: Bedrock2 `ring_buffer` (C0 port), memory safety + frame

Port: `Bedrock2/RingBuffer.lean`. The ring buffer is one `array (t := i32)` (header + data),
using the shared `C0Bridges` rules and array procedure. Remaining manual steps: the region →
array conversion (`region_to_ring`), the modulo index bound (`hi`) in `ring_buf_enq_safe`,
and the call in `ring_buf_init_safe`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCB2RingBufferTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! b2ring "
typedef struct {
  u32 capacity;
  u32 dequeue_pos;
  u32 n_elems;
  u32 data[];
} RawRingBuf;

void raw_ring_buf_init(u64 addr, u32 cap) {
  RawRingBuf *b = (RawRingBuf *)addr;
  b->capacity = cap;
}

void ring_buf_init(u64 addr, u32 cap) {
  raw_ring_buf_init(addr, cap);
  RawRingBuf *b = (RawRingBuf *)addr;
  b->dequeue_pos = 0u;
  b->n_elems = 0u;
}

void ring_buf_enq(u64 b_addr, u32 v) {
  RawRingBuf *b = (RawRingBuf *)b_addr;
  u32 i = (b->dequeue_pos + b->n_elems) % b->capacity;
  b->data[i] = v;
  b->n_elems = b->n_elems + 1u;
}
"

/-! ### `bytes` → `array (t := i32)` with existential contents -/

-- GAP: decoding an array of unknown contents from a region is deferred.
fc_budget 1900 in
theorem bytes_eq_array_i32 (a : BitVec 64) : ∀ (k : Nat) (bs : List UInt8),
    bs.length = 4 * k → 4 * k ≤ 2 ^ 64 →
    ∃ xs : List (BitVec 32), xs.length = k ∧ bytes a bs = array (t := i32) a xs
  | 0, bs, h, _ => by
    refine ⟨[], rfl, ?_⟩
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp (by omega)
    exact (eq_nil_At a).symm
  | k + 1, bs, h, hk => by
    obtain ⟨xs, hxs, heq⟩ := bytes_eq_array_i32 (a + 4) k (bs.drop 4)
      (by simp only [List.length_drop]; omega) (by omega)
    refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.take 4)) :: xs, by simp [hxs], ?_⟩
    rw [bytes_prefix a bs 4 (by omega) (by omega), array_i32_cons,
      cell_i32_eq_bytes,
      toBytes_ofInt_ofBytes 32 4 rfl (by simp only [List.length_take]; omega),
      show BitVec.ofNat 64 4 = (4 : BitVec 64) from rfl, heq]

-- GAP: decoding an array of unknown contents from a region is deferred.
fc_budget 2200 in
theorem region_to_ring (a : BitVec 64) (k : Nat) (hk : 4 * (3 + k) ≤ 2 ^ 64)
    (R : Mem 64 → Prop) (m : Mem 64) (h : (region a (12 + 4 * k) ⋆ R) m) :
    ∃ (x0 x1 x2 : BitVec 32) (data : List (BitVec 32)), data.length = k ∧
      (array (t := i32) a (x0 :: x1 :: x2 :: data) ⋆ R) m := by
  obtain ⟨bs, hl, h⟩ := sep_ex_l (region_open a _) h
  obtain ⟨xs, hxs, heq⟩ := bytes_eq_array_i32 a (3 + k) bs (by omega) hk
  rw [heq] at h
  match xs, hxs with
  | x0 :: x1 :: x2 :: data, hxs =>
    exact ⟨x0, x1, x2, data, by simp at hxs; omega, h⟩
  | [], h | [_], h | [_, _], h => simp at h; omega

fc_budget 14000 in
theorem ring_buf_enq_safe (Γ : Env) (X : XPost) (b : BitVec 64) (v : BitVec 32) (cap : Nat)
    (c deq n : BitVec 32) (data : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hc : c.toNat = cap) (hcap : 0 < cap) (hd : data.length = cap)
    (hm : (array (t := i32) b (c :: deq :: n :: data) ⋆ R) m) :
    Func.wp Γ ring_buf_enq_body (b, v, ()) m
      (fun _ m' => ∃ (deq' n' : BitVec 32) (data' : List (BitVec 32)), data'.length = cap ∧
         (array (t := i32) b (c :: deq' :: n' :: data') ⋆ R) m') X := by
  sym =>
  ftactic =>
    -- GAP: Grind's solver lacks `BitVec.toNat_umod` / `Nat.mod_lt` for the array bounds guard.
    have hi : ((deq + n) % c).toNat < cap := by
      rw [BitVec.toNat_umod, hc]; exact Nat.mod_lt _ hcap
  fsteps
  framecalc

#eval Lean.collectAxioms ``ring_buf_enq_safe

fc_budget 1100 in
/-- `raw_ring_buf_init`: the raw region becomes the ring-buffer array with `capacity = cap`.
The region is converted by hand (`region_to_ring`); framecalc then frames the store. -/
theorem raw_ring_buf_init_safe (Γ : Env) (X : XPost) (addr : BitVec 64) (cap : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region addr (12 + 4 * cap.toNat) ⋆ R) m) :
    Func.wp Γ raw_ring_buf_init_body (addr, cap, ()) m
      (fun _ m' => ∃ (deq n : BitVec 32) (data : List (BitVec 32)), data.length = cap.toNat ∧
         (array (t := i32) addr (cap :: deq :: n :: data) ⋆ R) m') X := by
  -- GAP: decoding an array of unknown contents from a region is deferred.
  obtain ⟨x0, x1, x2, data, hd, hm'⟩ :=
    region_to_ring addr cap.toNat (by have := cap.isLt; omega) R m hm
  clear hm
  sym =>
  fsteps
  framecalc

#eval Lean.collectAxioms ``raw_ring_buf_init_safe

/-- The callee contract of `raw_ring_buf_init` (framed, `R` chosen by the caller). -/
def rawInitSpec : Spec [i64, i32] [] := fun xs m Q _ =>
  ∃ R : Mem 64 → Prop, (region xs.1 (12 + 4 * xs.2.1.toNat) ⋆ R) m ∧
    ∀ m' (deq n : BitVec 32) (data : List (BitVec 32)), data.length = xs.2.1.toNat →
      (array (t := i32) xs.1 (xs.2.1 :: deq :: n :: data) ⋆ R) m' → Q () m'

fc_budget 200 in
theorem raw_ring_buf_init_spec (Γ : Env) :
    ∀ xs m Q X, rawInitSpec xs m Q X → Func.wp Γ raw_ring_buf_init_body xs m Q X := by
  rintro ⟨addr, cap, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  refine wp_mono (fun _ m' h => ?_) (fun _ _ _ _ h => h) _ m
    (raw_ring_buf_init_safe Γ X addr cap R m hm)
  obtain ⟨deq, n, data, hd, h⟩ := h
  exact hQ m' deq n data hd h

#eval Lean.collectAxioms ``raw_ring_buf_init_spec

fc_budget 4000 in
/-- `ring_buf_init`: calls `raw_ring_buf_init`, then writes `dequeue_pos` and `n_elems`. -/
theorem ring_buf_init_safe (Γ : Env) (X : XPost) (addr : BitVec 64) (cap : BitVec 32)
    (hΓ : ∀ xs m Q X, rawInitSpec xs m Q X → Γ "raw_ring_buf_init" [i64, i32] [] xs m Q X)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region addr (12 + 4 * cap.toNat) ⋆ R) m) :
    Func.wp Γ ring_buf_init_body (addr, cap, ()) m
      (fun _ m' => ∃ (deq n : BitVec 32) (data : List (BitVec 32)), data.length = cap.toNat ∧
         (array (t := i32) addr (cap :: deq :: n :: data) ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_call_of_spec _ _ (hΓ _ _ _ _ ?_)
    dsimp only [rawInitSpec, vals, Arg.val]
    apply Exists.intro
    apply And.intro
  framecalc
  ftactic => intro m' deq n data hd hm'
  fsteps
  framecalc

#eval Lean.collectAxioms ``ring_buf_init_safe

end FCB2RingBufferTest
