module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SharedSubs

/-!
# 4-Core X25519 (`x25519_4bio`): Fused & Plain Field Add / Sub / Madd-a24 Subroutines

Proves exact `CoreIoExec` specifications matching `pfAdd8`, `pfSub8`, and `maddA24_8` for all 8
add/sub/madd routines across the 4 BIO cores:
1. Core 0 `fe_add_x16` (`0x0008 -> 0x0550 = fe_sqr`)
2. Core 1 `fe_sub_x17_a_push_x19` (`0x0008 -> 0x06ac = fe_sqr`)
3. Core 1 `fe_sub` (`0x00fc -> ret`)
4. Core 1 `fe_madd_a24` (`0x01b0 -> ret`)
5. Core 2 `fe_add_x18` (`0x0008 -> 0x079c = fe_sqr`)
6. Core 2 `fe_sub_x18_b` (`0x00d0 -> ret`)
7. Core 3 `fe_add_x19` (`0x0008 -> ret`)
8. Core 3 `fe_sub_x19_a` (`0x00d4 -> 0x0984 = c3_fe_sqr_stream_t`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

@[expose] public section

/-- Monotonicity of `IoStepMatches` in the postcondition `M`. -/
theorem ioStepMatches_mono {cid : CoreId} {op : BioIoOp} {c : BioCoreState} {sh : BioSharedState}
    {M M' : BioCoreState → Imem → Prop} (h : IoStepMatches cid op c sh M)
    (himp : ∀ c' im', M c' im' → M' c' im') : IoStepMatches cid op c sh M' := by
  cases op <;> dsimp only [IoStepMatches] at h ⊢
  · intro env; obtain ⟨c', im', hs, hag, hm⟩ := h env; exact ⟨c', im', hs, hag, himp c' im' hm⟩
  · intro env; obtain ⟨c', hs, hm⟩ := h env; exact ⟨c', hs, himp c' _ hm⟩
  · refine ⟨h.1, fun hw env => ?_⟩
    obtain ⟨c', hs, hm⟩ := h.2 hw env; exact ⟨c', hs, himp c' _ hm⟩
  · refine ⟨h.1, fun hw env => ?_⟩
    obtain ⟨c', v, hs, hm⟩ := h.2 hw env; exact ⟨c', v, hs, himp c' _ hm⟩
  · refine ⟨h.1, fun rest hent env => ?_⟩
    obtain ⟨c', hs, hm⟩ := h.2 rest hent env; exact ⟨c', hs, himp c' _ hm⟩
  · intro env; obtain ⟨c', hs, hm⟩ := h env; exact ⟨c', hs, himp c' _ hm⟩
  · intro env; obtain ⟨c', hs, hm⟩ := h env; exact ⟨c', hs, himp c' _ hm⟩
  · refine ⟨h.1, fun hne env => ?_⟩
    obtain ⟨c', hs, hm⟩ := h.2 hne env; exact ⟨c', hs, himp c' _ hm⟩
  · intro env; exact ⟨(h env).1, himp _ _ (h env).2⟩

/-- Eliminate an existential witness on the precondition of `CoreIoExec` (used after `evWait`). -/
theorem coreIoExec_exists_left {α : Type} {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {P : α → BioCoreState → Imem → Prop} {Q : BioCoreState → Imem → Prop}
    (h : ∀ a, CoreIoExec cid tr (P a) Q) :
    CoreIoExec cid tr (fun c im => ∃ a, P a c im) Q := by
  induction tr generalizing P with
  | nil =>
    exact .nil fun c im ⟨a, hpa⟩ => by
      cases h a with | nil hPQ => exact hPQ c im hpa
  | cons hd rest ih =>
    have hstep : ∀ a, ∃ M, (∀ c im sh, P a c im → sh.imems.get cid = im →
        c.pc = hd.1 ∧ c.trapped = false ∧ NoQuantumAccess cid c sh ∧
        NoGpioAccess cid c sh ∧ IoStepMatches cid hd.2 c sh M) ∧
        CoreIoExec cid rest M Q := fun a => by
      cases h a with | step hs hrest => exact ⟨_, hs, hrest⟩
    let M : α → BioCoreState → Imem → Prop := fun a => Classical.choose (hstep a)
    have hMs : ∀ a, ∀ c im sh, P a c im → sh.imems.get cid = im →
        c.pc = hd.1 ∧ c.trapped = false ∧ NoQuantumAccess cid c sh ∧
        NoGpioAccess cid c sh ∧ IoStepMatches cid hd.2 c sh (M a) :=
      fun a => (Classical.choose_spec (hstep a)).1
    have hMr : ∀ a, CoreIoExec cid rest (M a) Q :=
      fun a => (Classical.choose_spec (hstep a)).2
    exact .step (fun c im sh ⟨a, hpa⟩ him => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hMs a c im sh hpa him
      exact ⟨h1, h2, h3, h4, ioStepMatches_mono h5 fun c' im' hm => ⟨a, hm⟩⟩) (ih hMr)

/-! ## 1. Pure IO Trace Builders & Uniform-PC Lemmas -/

/-- Helper trace for one even limb (`pfAddStepA`) of `fe_add_x16`/`fe_add_x18`/`fe_add_x19`. -/
def pfAddStepATr (pc : Nat) (pushFid popFid : Fin 4) (pv gv : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .pure),
   (BitVec.ofNat 32 (pc + 2), .fifoPush pushFid pv),
   (BitVec.ofNat 32 (pc + 4), .fifoPop popFid gv),
   (BitVec.ofNat 32 (pc + 6), .pure), (BitVec.ofNat 32 (pc + 8), .pure),
   (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 14), .pure),
   (BitVec.ofNat 32 (pc + 16), .pure), (BitVec.ofNat 32 (pc + 20), .pure)]

/-- Helper trace for one odd limb (`pfAddStepB`) of `fe_add_x16`/`fe_add_x18`/`fe_add_x19`. -/
def pfAddStepBTr (pc : Nat) (pushFid popFid : Fin 4) (pv gv : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .pure),
   (BitVec.ofNat 32 (pc + 2), .fifoPush pushFid pv),
   (BitVec.ofNat 32 (pc + 4), .pure), (BitVec.ofNat 32 (pc + 6), .pure),
   (BitVec.ofNat 32 (pc + 10), .fifoPop popFid gv),
   (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 14), .pure),
   (BitVec.ofNat 32 (pc + 18), .pure), (BitVec.ofNat 32 (pc + 20), .pure)]

/-- Helper trace for one limb of C1 `fe_sub_x17_a_push_x19` / C3 `fe_sub_x19_a`. -/
def pfSubStreamStepTr (pc : Nat) (pushFid popFid : Fin 4) (pv gv : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .pure),
   (BitVec.ofNat 32 (pc + 2), .fifoPush pushFid pv),
   (BitVec.ofNat 32 (pc + 4), .fifoPop popFid gv),
   (BitVec.ofNat 32 (pc + 6), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
   (BitVec.ofNat 32 (pc + 14), .pure), (BitVec.ofNat 32 (pc + 18), .pure),
   (BitVec.ofNat 32 (pc + 20), .pure), (BitVec.ofNat 32 (pc + 22), .pure)]

/-- Helper trace for one limb of C2 `fe_sub_x18_b`. -/
def c2SubStepTr (pc : Nat) (pv gv : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .pure),
   (BitVec.ofNat 32 (pc + 2), .fifoPush 3 pv),
   (BitVec.ofNat 32 (pc + 4), .pure), (BitVec.ofNat 32 (pc + 8), .pure),
   (BitVec.ofNat 32 (pc + 10), .fifoPop 2 gv),
   (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
   (BitVec.ofNat 32 (pc + 18), .pure), (BitVec.ofNat 32 (pc + 20), .pure)]

theorem pfAddStepATr_pcs (pc : Nat) (pf gf : Fin 4) (pv gv : BitVec 32) :
    (pfAddStepATr pc pf gf pv gv).map Prod.fst =
      (pfAddStepATr pc pf gf 0#32 0#32).map Prod.fst := rfl

theorem pfAddStepBTr_pcs (pc : Nat) (pf gf : Fin 4) (pv gv : BitVec 32) :
    (pfAddStepBTr pc pf gf pv gv).map Prod.fst =
      (pfAddStepBTr pc pf gf 0#32 0#32).map Prod.fst := rfl

theorem pfSubStreamStepTr_pcs (pc : Nat) (pf gf : Fin 4) (pv gv : BitVec 32) :
    (pfSubStreamStepTr pc pf gf pv gv).map Prod.fst =
      (pfSubStreamStepTr pc pf gf 0#32 0#32).map Prod.fst := rfl

theorem c2SubStepTr_pcs (pc : Nat) (pv gv : BitVec 32) :
    (c2SubStepTr pc pv gv).map Prod.fst = (c2SubStepTr pc 0#32 0#32).map Prod.fst := rfl

/-- Exact IO trace of Core 0 `fe_add_x16` (`0x0008..0x00e0`, jumping into `0x0550 = fe_sqr`). -/
def c0FeAddX16HeadTr (x2 z2 a : List (BitVec 32)) (evMask : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  match x2, z2, a with
  | [x0, x1, x2', x3, x4, x5, x6, x7], [z0, z1, z2', z3, z4, z5, z6, z7],
    [a0, a1, a2, a3, a4, a5, a6, a7] =>
    [(0x0008#32, .pure), (0x000a#32, .fifoPop 0 z7), (0x000c#32, .fifoPush 1 x7)] ++
    purePcs ([0x000e, 0x0010, 0x0014, 0x0018, 0x001a, 0x001c, 0x0020, 0x0024, 0x0028].map
      (BitVec.ofNat 32)) ++
    pfAddStepATr 0x002c 1 0 x0 z0 ++ pfAddStepBTr 0x0042 1 0 x1 z1 ++
    pfAddStepATr 0x0058 1 0 x2' z2' ++ pfAddStepBTr 0x006e 1 0 x3 z3 ++
    pfAddStepATr 0x0084 1 0 x4 z4 ++ pfAddStepBTr 0x009a 1 0 x5 z5 ++
    [(0x00b0#32, .pure), (0x00b2#32, .fifoPush 1 x6), (0x00b4#32, .fifoPop 0 z6),
     (0x00b6#32, .pure), (0x00b8#32, .evWait evMask),
     (0x00ba#32, .fifoPush 2 a0), (0x00bc#32, .fifoPush 2 a1),
     (0x00be#32, .fifoPush 2 a2), (0x00c0#32, .fifoPush 2 a3),
     (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
     (0x00cc#32, .pure), (0x00d0#32, .pure), (0x00d4#32, .pure),
     (0x00d8#32, .fifoPush 2 a4), (0x00da#32, .fifoPush 2 a5),
     (0x00dc#32, .fifoPush 2 a6), (0x00de#32, .fifoPush 2 a7), (0x00e0#32, .pure)]
  | _, _, _ => []

theorem c0FeAddX16HeadTr_pcs (x2 z2 a : List (BitVec 32)) (evMask : BitVec 32)
    (hx : x2.length = 8) (hz : z2.length = 8) (ha : a.length = 8) :
    (c0FeAddX16HeadTr x2 z2 a evMask).map Prod.fst =
      (c0FeAddX16HeadTr (List.replicate 8 0#32) (List.replicate 8 0#32)
        (List.replicate 8 0#32) 0#32).map Prod.fst := by
  match x2, hx, z2, hz, a, ha with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    have h1 : ∀ z7 x7 : BitVec 32,
        ([(0x0008#32, BioIoOp.pure), (0x000a#32, .fifoPop 0 z7),
          (0x000c#32, .fifoPush 1 x7)]).map Prod.fst =
        ([(0x0008#32, BioIoOp.pure), (0x000a#32, .fifoPop 0 0#32),
          (0x000c#32, .fifoPush 1 0#32)]).map Prod.fst := fun _ _ => rfl
    have h2 : ∀ x6 z6 em a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32,
        ([(0x00b0#32, BioIoOp.pure), (0x00b2#32, .fifoPush 1 x6), (0x00b4#32, .fifoPop 0 z6),
          (0x00b6#32, .pure), (0x00b8#32, .evWait em),
          (0x00ba#32, .fifoPush 2 a0), (0x00bc#32, .fifoPush 2 a1),
          (0x00be#32, .fifoPush 2 a2), (0x00c0#32, .fifoPush 2 a3),
          (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
          (0x00cc#32, .pure), (0x00d0#32, .pure), (0x00d4#32, .pure),
          (0x00d8#32, .fifoPush 2 a4), (0x00da#32, .fifoPush 2 a5),
          (0x00dc#32, .fifoPush 2 a6), (0x00de#32, .fifoPush 2 a7), (0x00e0#32, .pure)]).map
          Prod.fst =
        ([(0x00b0#32, BioIoOp.pure), (0x00b2#32, .fifoPush 1 0#32), (0x00b4#32, .fifoPop 0 0#32),
          (0x00b6#32, .pure), (0x00b8#32, .evWait 0#32),
          (0x00ba#32, .fifoPush 2 0#32), (0x00bc#32, .fifoPush 2 0#32),
          (0x00be#32, .fifoPush 2 0#32), (0x00c0#32, .fifoPush 2 0#32),
          (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
          (0x00cc#32, .pure), (0x00d0#32, .pure), (0x00d4#32, .pure),
          (0x00d8#32, .fifoPush 2 0#32), (0x00da#32, .fifoPush 2 0#32),
          (0x00dc#32, .fifoPush 2 0#32), (0x00de#32, .fifoPush 2 0#32), (0x00e0#32, .pure)]).map
          Prod.fst := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
    dsimp only [c0FeAddX16HeadTr, List.replicate]
    simp only [List.map_append]
    rw [h1, h2, pfAddStepATr_pcs 0x002c, pfAddStepBTr_pcs 0x0042, pfAddStepATr_pcs 0x0058,
      pfAddStepBTr_pcs 0x006e, pfAddStepATr_pcs 0x0084, pfAddStepBTr_pcs 0x009a]

/-- Exact IO trace of Core 1 `fe_sub_x17_a_push_x19` (`0x0008..0x00fa`, jumping to `0x06ac`). -/
def c1FeSubX17HeadTr (x2 z2 b : List (BitVec 32)) (evMask : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  match x2, z2, b with
  | [x0, x1, x2', x3, x4, x5, x6, x7], [z0, z1, z2', z3, z4, z5, z6, z7],
    [b0, b1, b2, b3, b4, b5, b6, b7] =>
    [(0x0008#32, .pure), (0x000a#32, .fifoPush 0 z7), (0x000c#32, .fifoPop 1 x7)] ++
    purePcs ([0x0010, 0x0014, 0x0016, 0x0018, 0x001c, 0x001e, 0x0020, 0x0024, 0x0028, 0x002c].map
      (BitVec.ofNat 32)) ++
    pfSubStreamStepTr 0x002e 0 1 z0 x0 ++ pfSubStreamStepTr 0x0046 0 1 z1 x1 ++
    pfSubStreamStepTr 0x005e 0 1 z2' x2' ++ pfSubStreamStepTr 0x0076 0 1 z3 x3 ++
    pfSubStreamStepTr 0x008e 0 1 z4 x4 ++ pfSubStreamStepTr 0x00a6 0 1 z5 x5 ++
    [(0x00be#32, .pure), (0x00c0#32, .fifoPush 0 z6), (0x00c2#32, .fifoPop 1 x6),
     (0x00c4#32, .pure), (0x00c8#32, .evWait evMask),
     (0x00ca#32, .fifoPush 3 b0), (0x00cc#32, .fifoPush 3 b1),
     (0x00ce#32, .fifoPush 3 b2), (0x00d0#32, .fifoPush 3 b3),
     (0x00d2#32, .pure), (0x00d4#32, .pure), (0x00d6#32, .pure),
     (0x00d8#32, .pure), (0x00dc#32, .pure), (0x00e0#32, .pure), (0x00e4#32, .pure),
     (0x00e6#32, .pure), (0x00e8#32, .pure), (0x00ea#32, .pure), (0x00ec#32, .pure),
     (0x00ee#32, .pure), (0x00f0#32, .pure),
     (0x00f2#32, .fifoPush 3 b4), (0x00f4#32, .fifoPush 3 b5),
     (0x00f6#32, .fifoPush 3 b6), (0x00f8#32, .fifoPush 3 b7), (0x00fa#32, .pure)]
  | _, _, _ => []

theorem c1FeSubX17HeadTr_pcs (x2 z2 b : List (BitVec 32)) (evMask : BitVec 32)
    (hx : x2.length = 8) (hz : z2.length = 8) (hb : b.length = 8) :
    (c1FeSubX17HeadTr x2 z2 b evMask).map Prod.fst =
      (c1FeSubX17HeadTr (List.replicate 8 0#32) (List.replicate 8 0#32)
        (List.replicate 8 0#32) 0#32).map Prod.fst := by
  match x2, hx, z2, hz, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    have h1 : ∀ z7 x7 : BitVec 32,
        ([(0x0008#32, BioIoOp.pure), (0x000a#32, .fifoPush 0 z7),
          (0x000c#32, .fifoPop 1 x7)]).map Prod.fst =
        ([(0x0008#32, BioIoOp.pure), (0x000a#32, .fifoPush 0 0#32),
          (0x000c#32, .fifoPop 1 0#32)]).map Prod.fst := fun _ _ => rfl
    have h2 : ∀ z6 x6 em b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32,
        ([(0x00be#32, BioIoOp.pure), (0x00c0#32, .fifoPush 0 z6), (0x00c2#32, .fifoPop 1 x6),
          (0x00c4#32, .pure), (0x00c8#32, .evWait em),
          (0x00ca#32, .fifoPush 3 b0), (0x00cc#32, .fifoPush 3 b1),
          (0x00ce#32, .fifoPush 3 b2), (0x00d0#32, .fifoPush 3 b3),
          (0x00d2#32, .pure), (0x00d4#32, .pure), (0x00d6#32, .pure),
          (0x00d8#32, .pure), (0x00dc#32, .pure), (0x00e0#32, .pure), (0x00e4#32, .pure),
          (0x00e6#32, .pure), (0x00e8#32, .pure), (0x00ea#32, .pure), (0x00ec#32, .pure),
          (0x00ee#32, .pure), (0x00f0#32, .pure),
          (0x00f2#32, .fifoPush 3 b4), (0x00f4#32, .fifoPush 3 b5),
          (0x00f6#32, .fifoPush 3 b6), (0x00f8#32, .fifoPush 3 b7), (0x00fa#32, .pure)]).map
          Prod.fst =
        ([(0x00be#32, BioIoOp.pure), (0x00c0#32, .fifoPush 0 0#32), (0x00c2#32, .fifoPop 1 0#32),
          (0x00c4#32, .pure), (0x00c8#32, .evWait 0#32),
          (0x00ca#32, .fifoPush 3 0#32), (0x00cc#32, .fifoPush 3 0#32),
          (0x00ce#32, .fifoPush 3 0#32), (0x00d0#32, .fifoPush 3 0#32),
          (0x00d2#32, .pure), (0x00d4#32, .pure), (0x00d6#32, .pure),
          (0x00d8#32, .pure), (0x00dc#32, .pure), (0x00e0#32, .pure), (0x00e4#32, .pure),
          (0x00e6#32, .pure), (0x00e8#32, .pure), (0x00ea#32, .pure), (0x00ec#32, .pure),
          (0x00ee#32, .pure), (0x00f0#32, .pure),
          (0x00f2#32, .fifoPush 3 0#32), (0x00f4#32, .fifoPush 3 0#32),
          (0x00f6#32, .fifoPush 3 0#32), (0x00f8#32, .fifoPush 3 0#32), (0x00fa#32, .pure)]).map
          Prod.fst := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
    dsimp only [c1FeSubX17HeadTr, List.replicate]
    simp only [List.map_append]
    rw [h1, h2, pfSubStreamStepTr_pcs 0x002e, pfSubStreamStepTr_pcs 0x0046,
      pfSubStreamStepTr_pcs 0x005e, pfSubStreamStepTr_pcs 0x0076,
      pfSubStreamStepTr_pcs 0x008e, pfSubStreamStepTr_pcs 0x00a6]

/-- Pure IO trace of Core 1 `fe_sub` (`0x00fc..0x01ae ret`). -/
def c1FeSubTr : List (BitVec 32 × BioIoOp) :=
  let limb (pc : Nat) :=
    purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map (fun d => BitVec.ofNat 32 (pc + d)))
  purePcs ([0x00fc, 0x00fe, 0x0100, 0x0104, 0x0106, 0x0108, 0x010c, 0x010e, 0x0110, 0x0114,
    0x0118, 0x011c].map (BitVec.ofNat 32)) ++
  limb 0x011e ++ limb 0x0132 ++ limb 0x0146 ++ limb 0x015a ++
  limb 0x016e ++ limb 0x0182 ++ limb 0x0196 ++
  purePcs [0x01aa#32, 0x01ac#32, 0x01ae#32]

/-- Pure IO trace of Core 1 `fe_madd_a24` (`0x01b0..0x0216 ret`). -/
def c1FeMaddA24Tr : List (BitVec 32 × BioIoOp) :=
  let iter := purePcs ([0x01e4, 0x01e6, 0x01e8, 0x01ec, 0x01f0, 0x01f4, 0x01f8, 0x01fa,
    0x01fc, 0x0200, 0x0202, 0x0204, 0x0206, 0x0208, 0x020a, 0x020c].map (BitVec.ofNat 32))
  purePcs ([0x01b0, 0x01b2, 0x01b4, 0x01b8, 0x01bc, 0x01c0, 0x01c2, 0x01c4, 0x01c8,
    0x01ca, 0x01cc, 0x01d0, 0x01d4, 0x01d6, 0x01d8, 0x01dc, 0x01e0, 0x01e2].map
    (BitVec.ofNat 32)) ++
  iter ++ iter ++ iter ++ iter ++ iter ++ iter ++ iter ++
  purePcs [0x0210#32, 0x0214#32, 0x0216#32]

/-- Exact IO trace of Core 2 `fe_add_x18` (`0x0008..0x00cc`, jumping to `0x079c = fe_sqr`). -/
def c2FeAddX18HeadTr (da cb : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match da, cb with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    [(0x0008#32, .fifoPush 3 a7), (0x000a#32, .fifoPop 2 b7)] ++
    purePcs ([0x000c, 0x0010, 0x0014, 0x0018, 0x001a, 0x001c, 0x0020, 0x0024, 0x0028].map
      (BitVec.ofNat 32)) ++
    pfAddStepATr 0x002c 3 2 a0 b0 ++ pfAddStepBTr 0x0042 3 2 a1 b1 ++
    pfAddStepATr 0x0058 3 2 a2 b2 ++ pfAddStepBTr 0x006e 3 2 a3 b3 ++
    pfAddStepATr 0x0084 3 2 a4 b4 ++ pfAddStepBTr 0x009a 3 2 a5 b5 ++
    [(0x00b0#32, .pure), (0x00b2#32, .fifoPush 3 a6), (0x00b4#32, .fifoPop 2 b6),
     (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
     (0x00c0#32, .pure), (0x00c4#32, .pure), (0x00c6#32, .pure), (0x00c8#32, .pure),
     (0x00cc#32, .pure)]
  | _, _ => []

theorem c2FeAddX18HeadTr_pcs (da cb : List (BitVec 32))
    (ha : da.length = 8) (hb : cb.length = 8) :
    (c2FeAddX18HeadTr da cb).map Prod.fst =
      (c2FeAddX18HeadTr (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst := by
  match da, ha, cb, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    have h1 : ∀ a7 b7 : BitVec 32,
        ([(0x0008#32, BioIoOp.fifoPush 3 a7), (0x000a#32, .fifoPop 2 b7)]).map Prod.fst =
        ([(0x0008#32, BioIoOp.fifoPush 3 0#32), (0x000a#32, .fifoPop 2 0#32)]).map Prod.fst :=
      fun _ _ => rfl
    have h2 : ∀ a6 b6 : BitVec 32,
        ([(0x00b0#32, BioIoOp.pure), (0x00b2#32, .fifoPush 3 a6), (0x00b4#32, .fifoPop 2 b6),
          (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
          (0x00c0#32, .pure), (0x00c4#32, .pure), (0x00c6#32, .pure), (0x00c8#32, .pure),
          (0x00cc#32, .pure)]).map Prod.fst =
        ([(0x00b0#32, BioIoOp.pure), (0x00b2#32, .fifoPush 3 0#32), (0x00b4#32, .fifoPop 2 0#32),
          (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
          (0x00c0#32, .pure), (0x00c4#32, .pure), (0x00c6#32, .pure), (0x00c8#32, .pure),
          (0x00cc#32, .pure)]).map Prod.fst := fun _ _ => rfl
    dsimp only [c2FeAddX18HeadTr, List.replicate]
    simp only [List.map_append]
    rw [h1, h2, pfAddStepATr_pcs 0x002c, pfAddStepBTr_pcs 0x0042, pfAddStepATr_pcs 0x0058,
      pfAddStepBTr_pcs 0x006e, pfAddStepATr_pcs 0x0084, pfAddStepBTr_pcs 0x009a]

/-- Exact IO trace of Core 2 `fe_sub_x18_b` (`0x00d0..0x01a4 ret`). -/
def c2FeSubX18BTr (a b : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match a, b with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    [(0x00d0#32, .pure), (0x00d2#32, .fifoPop 2 b7), (0x00d4#32, .fifoPush 3 a7)] ++
    purePcs ([0x00d8, 0x00dc, 0x00de, 0x00e0, 0x00e4, 0x00e6, 0x00e8, 0x00ec, 0x00f0, 0x00f4].map
      (BitVec.ofNat 32)) ++
    c2SubStepTr 0x00f8 a0 b0 ++ c2SubStepTr 0x0110 a1 b1 ++
    c2SubStepTr 0x0128 a2 b2 ++ c2SubStepTr 0x0140 a3 b3 ++
    c2SubStepTr 0x0158 a4 b4 ++ c2SubStepTr 0x0170 a5 b5 ++
    c2SubStepTr 0x0188 a6 b6 ++
    purePcs [0x01a0#32, 0x01a2#32, 0x01a4#32]
  | _, _ => []

theorem c2FeSubX18BTr_pcs (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length = 8) :
    (c2FeSubX18BTr a b).map Prod.fst =
      (c2FeSubX18BTr (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    have h1 : ∀ b7 a7 : BitVec 32,
        ([(0x00d0#32, BioIoOp.pure), (0x00d2#32, .fifoPop 2 b7),
          (0x00d4#32, .fifoPush 3 a7)]).map Prod.fst =
        ([(0x00d0#32, BioIoOp.pure), (0x00d2#32, .fifoPop 2 0#32),
          (0x00d4#32, .fifoPush 3 0#32)]).map Prod.fst := fun _ _ => rfl
    dsimp only [c2FeSubX18BTr, List.replicate]
    simp only [List.map_append]
    rw [h1, c2SubStepTr_pcs 0x00f8, c2SubStepTr_pcs 0x0110, c2SubStepTr_pcs 0x0128,
      c2SubStepTr_pcs 0x0140, c2SubStepTr_pcs 0x0158, c2SubStepTr_pcs 0x0170,
      c2SubStepTr_pcs 0x0188]

/-- Exact IO trace of Core 3 `fe_add_x19` (`0x0008..0x00d0 ret`, emitting `ev_x3_done`). -/
def c3FeAddX19Tr (b a : List (BitVec 32)) (evBits : BitVec 24) : List (BitVec 32 × BioIoOp) :=
  match b, a with
  | [b0, b1, b2, b3, b4, b5, b6, b7], [a0, a1, a2, a3, a4, a5, a6, a7] =>
    [(0x0008#32, .pure), (0x000a#32, .fifoPush 2 b7), (0x000c#32, .fifoPop 3 a7)] ++
    purePcs ([0x000e, 0x0010, 0x0014, 0x0018, 0x001a, 0x001c, 0x0020, 0x0024, 0x0028].map
      (BitVec.ofNat 32)) ++
    pfAddStepATr 0x002c 2 3 b0 a0 ++ pfAddStepBTr 0x0042 2 3 b1 a1 ++
    pfAddStepATr 0x0058 2 3 b2 a2 ++ pfAddStepBTr 0x006e 2 3 b3 a3 ++
    pfAddStepATr 0x0084 2 3 b4 a4 ++ pfAddStepBTr 0x009a 2 3 b5 a5 ++
    [(0x00b0#32, .pure), (0x00b2#32, .fifoPush 2 b6), (0x00b4#32, .fifoPop 3 a6),
     (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
     (0x00c0#32, .evSet evBits),
     (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
     (0x00cc#32, .pure), (0x00ce#32, .pure), (0x00d0#32, .pure)]
  | _, _ => []

theorem c3FeAddX19Tr_pcs (b a : List (BitVec 32)) (evBits : BitVec 24)
    (hb : b.length = 8) (ha : a.length = 8) :
    (c3FeAddX19Tr b a evBits).map Prod.fst =
      (c3FeAddX19Tr (List.replicate 8 0#32) (List.replicate 8 0#32) 0#24).map Prod.fst := by
  match b, hb, a, ha with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    have h1 : ∀ b7 a7 : BitVec 32,
        ([(0x0008#32, BioIoOp.pure), (0x000a#32, .fifoPush 2 b7),
          (0x000c#32, .fifoPop 3 a7)]).map Prod.fst =
        ([(0x0008#32, BioIoOp.pure), (0x000a#32, .fifoPush 2 0#32),
          (0x000c#32, .fifoPop 3 0#32)]).map Prod.fst := fun _ _ => rfl
    have h2 : ∀ b6 a6 : BitVec 32, ∀ ev : BitVec 24,
        ([(0x00b0#32, BioIoOp.pure), (0x00b2#32, .fifoPush 2 b6), (0x00b4#32, .fifoPop 3 a6),
          (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
          (0x00c0#32, .evSet ev),
          (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
          (0x00cc#32, .pure), (0x00ce#32, .pure), (0x00d0#32, .pure)]).map Prod.fst =
        ([(0x00b0#32, BioIoOp.pure), (0x00b2#32, .fifoPush 2 0#32), (0x00b4#32, .fifoPop 3 0#32),
          (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
          (0x00c0#32, .evSet 0#24),
          (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
          (0x00cc#32, .pure), (0x00ce#32, .pure), (0x00d0#32, .pure)]).map Prod.fst :=
      fun _ _ _ => rfl
    dsimp only [c3FeAddX19Tr, List.replicate]
    simp only [List.map_append]
    rw [h1, h2, pfAddStepATr_pcs 0x002c, pfAddStepBTr_pcs 0x0042, pfAddStepATr_pcs 0x0058,
      pfAddStepBTr_pcs 0x006e, pfAddStepATr_pcs 0x0084, pfAddStepBTr_pcs 0x009a]

/-- Exact IO trace of Core 3 `fe_sub_x19_a` (`0x00d4..0x01a4`, jumping to `0x0984`). -/
def c3FeSubX19AHeadTr (da cb : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match da, cb with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    [(0x00d4#32, .fifoPop 3 a7), (0x00d6#32, .fifoPush 2 b7)] ++
    purePcs ([0x00d8, 0x00dc, 0x00de, 0x00e0, 0x00e4, 0x00e8, 0x00ea, 0x00ec, 0x00f0, 0x00f4].map
      (BitVec.ofNat 32)) ++
    pfSubStreamStepTr 0x00f6 2 3 b0 a0 ++ pfSubStreamStepTr 0x010e 2 3 b1 a1 ++
    pfSubStreamStepTr 0x0126 2 3 b2 a2 ++ pfSubStreamStepTr 0x013e 2 3 b3 a3 ++
    pfSubStreamStepTr 0x0156 2 3 b4 a4 ++ pfSubStreamStepTr 0x016e 2 3 b5 a5 ++
    [(0x0186#32, .pure), (0x0188#32, .fifoPush 2 b6), (0x018a#32, .fifoPop 3 a6),
     (0x018c#32, .pure), (0x0190#32, .pure), (0x0194#32, .pure), (0x0198#32, .pure),
     (0x019a#32, .pure), (0x019c#32, .pure), (0x01a0#32, .pure), (0x01a4#32, .pure)]
  | _, _ => []

theorem c3FeSubX19AHeadTr_pcs (da cb : List (BitVec 32))
    (ha : da.length = 8) (hb : cb.length = 8) :
    (c3FeSubX19AHeadTr da cb).map Prod.fst =
      (c3FeSubX19AHeadTr (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst := by
  match da, ha, cb, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    have h1 : ∀ a7 b7 : BitVec 32,
        ([(0x00d4#32, BioIoOp.fifoPop 3 a7), (0x00d6#32, .fifoPush 2 b7)]).map Prod.fst =
        ([(0x00d4#32, BioIoOp.fifoPop 3 0#32), (0x00d6#32, .fifoPush 2 0#32)]).map Prod.fst :=
      fun _ _ => rfl
    have h2 : ∀ b6 a6 : BitVec 32,
        ([(0x0186#32, BioIoOp.pure), (0x0188#32, .fifoPush 2 b6), (0x018a#32, .fifoPop 3 a6),
          (0x018c#32, .pure), (0x0190#32, .pure), (0x0194#32, .pure), (0x0198#32, .pure),
          (0x019a#32, .pure), (0x019c#32, .pure), (0x01a0#32, .pure), (0x01a4#32, .pure)]).map
          Prod.fst =
        ([(0x0186#32, BioIoOp.pure), (0x0188#32, .fifoPush 2 0#32), (0x018a#32, .fifoPop 3 0#32),
          (0x018c#32, .pure), (0x0190#32, .pure), (0x0194#32, .pure), (0x0198#32, .pure),
          (0x019a#32, .pure), (0x019c#32, .pure), (0x01a0#32, .pure), (0x01a4#32, .pure)]).map
          Prod.fst := fun _ _ => rfl
    dsimp only [c3FeSubX19AHeadTr, List.replicate]
    simp only [List.map_append]
    rw [h1, h2, pfSubStreamStepTr_pcs 0x00f6, pfSubStreamStepTr_pcs 0x010e,
      pfSubStreamStepTr_pcs 0x0126, pfSubStreamStepTr_pcs 0x013e,
      pfSubStreamStepTr_pcs 0x0156, pfSubStreamStepTr_pcs 0x016e]

end

/-! ## 2. Shared Arithmetic, Memory & Address Helpers -/

private theorem bv32_add_ofNat_as (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

private theorem isLocalWordAddr_ofs_as (base : BitVec 32) (ofs : Nat)
    (hhi : base.toNat + ofs + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

private theorem isCoreStackAddr_ofs_as (cid : CoreId) (base : BitVec 32) (ofs : Nat)
    (hlo : coreStackBase cid ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem bv32_idx_ofs_as (base : BitVec 32) (k : Nat)
    (hhi : base.toNat + 4 * k + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) :
    ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
  have htoNat : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (4 * k) % 2 ^ 32 = 4 * k := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.extractLsb'_toNat, htoNat, Nat.shiftRight_eq_div_pow]
  have : (base.toNat + 4 * k) / 4 < 1024 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

private theorem readWord_writeWord_ne_as (im : Imem) (i j : BitVec 10) (v : BitVec 32)
    (hne : j ≠ i) : (im.writeWord i v).readWord j = im.readWord j := by
  rw [readWord_writeWord_ite, beq_false_of_ne hne]; rfl

private theorem readWord_writeWord_eq_as (im : Imem) (i : BitVec 10) (v : BitVec 32) :
    (im.writeWord i v).readWord i = v := by
  rw [readWord_writeWord_ite, beq_self_eq_true]; rfl

private theorem readWords8_eq (im : Imem) (base : BitVec 32) :
    readWords im base 8 =
      [im.readWord (base.extractLsb' 2 10),
       im.readWord ((base + 4#32).extractLsb' 2 10),
       im.readWord ((base + 8#32).extractLsb' 2 10),
       im.readWord ((base + 12#32).extractLsb' 2 10),
       im.readWord ((base + 16#32).extractLsb' 2 10),
       im.readWord ((base + 20#32).extractLsb' 2 10),
       im.readWord ((base + 24#32).extractLsb' 2 10),
       im.readWord ((base + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, BitVec.add_assoc]; rfl

private theorem readWord_write8 (im0 : Imem) (base : BitVec 32)
    (hhi : base.toNat + 32 ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32)
    (im1 im2 im3 im4 im5 im6 im7 im8 : Imem)
    (h1 : im1 = im0.writeWord (base.extractLsb' 2 10) v0)
    (h2 : im2 = im1.writeWord ((base + 4#32).extractLsb' 2 10) v1)
    (h3 : im3 = im2.writeWord ((base + 8#32).extractLsb' 2 10) v2)
    (h4 : im4 = im3.writeWord ((base + 12#32).extractLsb' 2 10) v3)
    (h5 : im5 = im4.writeWord ((base + 16#32).extractLsb' 2 10) v4)
    (h6 : im6 = im5.writeWord ((base + 20#32).extractLsb' 2 10) v5)
    (h7 : im7 = im6.writeWord ((base + 24#32).extractLsb' 2 10) v6)
    (h8 : im8 = im7.writeWord ((base + 28#32).extractLsb' 2 10) v7) :
    readWords im8 base 8 = [v0, v1, v2, v3, v4, v5, v6, v7] := by
  subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
  have hidx : ∀ k, k < 8 →
      ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs_as base k (by omega) hal
  have h0eq : base = base + BitVec.ofNat 32 (4 * 0) := by
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  have hne : ∀ j k, j < 8 → k < 8 → j ≠ k →
      (base + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 ≠
        (base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := by
    intro j k hj hk hne heq
    have := hidx j hj; have := hidx k hk; have := congrArg BitVec.toNat heq; omega
  have hne0 : ∀ k, k < 8 → 0 ≠ k →
      base.extractLsb' 2 10 ≠ (base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := by
    intro k hk h0k; have h := hne 0 k (by decide) hk h0k; rwa [← h0eq] at h
  have h4 : (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) := rfl
  have h8 : (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) := rfl
  have h12 : (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) := rfl
  have h16 : (16#32 : BitVec 32) = BitVec.ofNat 32 (4 * 4) := rfl
  have h20 : (20#32 : BitVec 32) = BitVec.ofNat 32 (4 * 5) := rfl
  have h24 : (24#32 : BitVec 32) = BitVec.ofNat 32 (4 * 6) := rfl
  have h28 : (28#32 : BitVec 32) = BitVec.ofNat 32 (4 * 7) := rfl
  rw [readWords8_eq, h4, h8, h12, h16, h20, h24, h28]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (rw [readWord_writeWord_ne_as _ _ _ _ (hne0 _ (by decide) (by decide))])
    exact readWord_writeWord_eq_as _ _ _
  · repeat (rw [readWord_writeWord_ne_as _ _ _ _ (hne 1 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as _ _ _
  · repeat (rw [readWord_writeWord_ne_as _ _ _ _ (hne 2 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as _ _ _
  · repeat (rw [readWord_writeWord_ne_as _ _ _ _ (hne 3 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as _ _ _
  · repeat (rw [readWord_writeWord_ne_as _ _ _ _ (hne 4 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as _ _ _
  · repeat (rw [readWord_writeWord_ne_as _ _ _ _ (hne 5 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as _ _ _
  · repeat (rw [readWord_writeWord_ne_as _ _ _ _ (hne 6 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as _ _ _
  · exact readWord_writeWord_eq_as _ _ _

private theorem agreeOutside_write8 (im0 : Imem) (base : BitVec 32)
    (hhi : base.toNat + 32 ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32)
    (im1 im2 im3 im4 im5 im6 im7 im8 : Imem)
    (h1 : im1 = im0.writeWord (base.extractLsb' 2 10) v0)
    (h2 : im2 = im1.writeWord ((base + 4#32).extractLsb' 2 10) v1)
    (h3 : im3 = im2.writeWord ((base + 8#32).extractLsb' 2 10) v2)
    (h4 : im4 = im3.writeWord ((base + 12#32).extractLsb' 2 10) v3)
    (h5 : im5 = im4.writeWord ((base + 16#32).extractLsb' 2 10) v4)
    (h6 : im6 = im5.writeWord ((base + 20#32).extractLsb' 2 10) v5)
    (h7 : im7 = im6.writeWord ((base + 24#32).extractLsb' 2 10) v6)
    (h8 : im8 = im7.writeWord ((base + 28#32).extractLsb' 2 10) v7) :
    imemAgreeOutside im0 im8 (base.toNat / 4) (base.toNat / 4 + 8) := by
  have hidx : ∀ k, k < 8 →
      ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs_as base k (by omega) hal
  have h0i : (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
    have := hidx 0 (by decide)
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at this; omega
  have ha1 : imemAgreeOutside im0 im1 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h1]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha2 : imemAgreeOutside im1 im2 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h2]; have h1i := hidx 1 (by decide)
    rw [show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl] at h1i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha3 : imemAgreeOutside im2 im3 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h3]; have h2i := hidx 2 (by decide)
    rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl] at h2i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha4 : imemAgreeOutside im3 im4 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h4]; have h3i := hidx 3 (by decide)
    rw [show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl] at h3i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha5 : imemAgreeOutside im4 im5 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h5]; have h4i := hidx 4 (by decide)
    rw [show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl] at h4i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha6 : imemAgreeOutside im5 im6 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h6]; have h5i := hidx 5 (by decide)
    rw [show BitVec.ofNat 32 (4 * 5) = 20#32 from rfl] at h5i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha7 : imemAgreeOutside im6 im7 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h7]; have h6i := hidx 6 (by decide)
    rw [show BitVec.ofNat 32 (4 * 6) = 24#32 from rfl] at h6i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha8 : imemAgreeOutside im7 im8 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h8]; have h7i := hidx 7 (by decide)
    rw [show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl] at h7i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  exact ((((((ha1.trans ha2).trans ha3).trans ha4).trans ha5).trans ha6).trans ha7).trans ha8

private theorem agreeFrom_write_k (im0 im1 : Imem) (base : BitVec 32) (k : Nat) (v : BitVec 32)
    (hhi : base.toNat + 32 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hk : k < 8)
    (hw : im1 = im0.writeWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v) :
    ∀ ptr : BitVec 32,
      (ptr = base ∨ ptr.toNat / 4 + 8 ≤ base.toNat / 4 ∨ base.toNat / 4 + 8 ≤ ptr.toNat / 4) →
      ptr.toNat + 32 ≤ 0x1000 → ptr.toNat % 4 = 0 →
      ∀ j, k < j → j < 8 →
        im1.readWord ((ptr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
          im0.readWord ((ptr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) := by
  intro ptr hrel hphi hpal j hkj hj8
  rw [hw]
  have h1 := bv32_idx_ofs_as base k (by omega) hal
  have h2 := bv32_idx_ofs_as ptr j (by omega) hpal
  apply readWord_writeWord_ne_as
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rcases hrel with rfl | hlo | hhi' <;> omega

/-! ## 3. Shared Parametric `pfAdd` / `pfSub` Step Helpers -/

private noncomputable def pfAddAOps (pc : Nat) (base dst tmp : Kraken.RISCV.Reg) (ofs : Int64)
    (pushFid popFid : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 base ofs, 2), (pc + 2, .fifoPush pushFid .x13, 2),
   (pc + 4, .fifoPop .x14 popFid, 2), (pc + 6, .bin .add .x13 .x13 .x14, 2),
   (pc + 8, .bin .sltu tmp .x13 .x14, 4), (pc + 12, .bin .add .x13 .x13 .x5, 2),
   (pc + 14, .bin .add dst .x0 .x13, 2), (pc + 16, .bin .sltu .x5 .x13 .x5, 4),
   (pc + 20, .bin .add .x5 .x5 tmp, 2)]

private noncomputable def pfAddBOps (pc : Nat) (base dst tmp : Kraken.RISCV.Reg) (ofs : Int64)
    (pushFid popFid : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 base ofs, 2), (pc + 2, .fifoPush pushFid .x13, 2),
   (pc + 4, .bin .add .x13 .x13 .x5, 2), (pc + 6, .bin .sltu tmp .x13 .x5, 4),
   (pc + 10, .fifoPop .x14 popFid, 2), (pc + 12, .bin .add .x13 .x13 .x14, 2),
   (pc + 14, .bin .sltu .x5 .x13 .x14, 4), (pc + 18, .bin .add dst .x0 .x13, 2),
   (pc + 20, .bin .add .x5 .x5 tmp, 2)]

private noncomputable def pfAddAMemOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x2 ofs, 2), (pc + 2, .fifoPush 2 .x13, 2),
   (pc + 4, .fifoPop .x14 3, 2), (pc + 6, .bin .add .x13 .x13 .x14, 2),
   (pc + 8, .bin .sltu .x9 .x13 .x14, 4), (pc + 12, .bin .add .x13 .x13 .x5, 2),
   (pc + 14, .sw .x13 .x10 ofs, 2), (pc + 16, .bin .sltu .x5 .x13 .x5, 4),
   (pc + 20, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def pfAddBMemOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x2 ofs, 2), (pc + 2, .fifoPush 2 .x13, 2),
   (pc + 4, .bin .add .x13 .x13 .x5, 2), (pc + 6, .bin .sltu .x9 .x13 .x5, 4),
   (pc + 10, .fifoPop .x14 3, 2), (pc + 12, .bin .add .x13 .x13 .x14, 2),
   (pc + 14, .bin .sltu .x5 .x13 .x14, 4), (pc + 18, .sw .x13 .x10 ofs, 2),
   (pc + 20, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def pfSubStreamRegOps (pc : Nat) (base dst bor tmp : Kraken.RISCV.Reg)
    (ofs : Int64) (pushFid popFid : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x14 base ofs, 2), (pc + 2, .fifoPush pushFid .x14, 2),
   (pc + 4, .fifoPop .x13 popFid, 2), (pc + 6, .bin .sltu tmp .x13 bor, 4),
   (pc + 10, .bin .sub .x13 .x13 bor, 4), (pc + 14, .bin .sltu bor .x13 .x14, 4),
   (pc + 18, .bin .sub .x13 .x13 .x14, 2), (pc + 20, .bin .add dst .x0 .x13, 2),
   (pc + 22, .bin .add bor bor tmp, 2)]

/-! ### 3.1 Core 0 `fe_add_x16` (`0x0008 -> 0x0550 = fe_sqr`) -/

private noncomputable def c0AddHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0008, .lw .x13 .x2 28, 2), (0x000a, .fifoPop .x14 0, 2),
   (0x000c, .fifoPush 1 .x13, 2), (0x000e, .bin .add .x13 .x13 .x14, 2),
   (0x0010, .bin .sltu .x5 .x13 .x14, 4), (0x0014, .imm .srli .x14 .x13 31, 4),
   (0x0018, .imm .slli .x5 .x5 1, 2), (0x001a, .imm .slli .x13 .x13 1, 2),
   (0x001c, .bin .or .x5 .x5 .x14, 4), (0x0020, .imm .srli .x15 .x13 1, 4),
   (0x0024, .imm .addi .x7 .x0 19, 4), (0x0028, .bin .mul .x5 .x5 .x7, 4)]

private noncomputable def c0AddL6PreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00b0, .lw .x13 .x2 24, 2), (0x00b2, .fifoPush 1 .x13, 2),
   (0x00b4, .fifoPop .x14 0, 2), (0x00b6, .bin .add .x27 .x0 .x6, 2)]

private noncomputable def c0AddTailAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00ba, .fifoPush 2 .x11, 2), (0x00bc, .fifoPush 2 .x12, 2),
   (0x00be, .fifoPush 2 .x8, 2), (0x00c0, .fifoPush 2 .x9, 2),
   (0x00c2, .bin .add .x13 .x13 .x14, 2), (0x00c4, .bin .sltu .x7 .x13 .x14, 4),
   (0x00c8, .bin .add .x13 .x13 .x5, 2), (0x00ca, .bin .add .x26 .x0 .x13, 2)]

private noncomputable def c0AddTailBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00cc, .bin .sltu .x5 .x13 .x5, 4), (0x00d0, .bin .add .x5 .x5 .x7, 4),
   (0x00d4, .bin .add .x27 .x15 .x5, 4), (0x00d8, .fifoPush 2 .x3, 2),
   (0x00da, .fifoPush 2 .x4, 2), (0x00dc, .fifoPush 2 .x26, 2),
   (0x00de, .fifoPush 2 .x27, 2)]

private theorem c0Add_dec :
    decodeSLBlock4 0 0x0008 12 = some c0AddHeadOps ∧
    decodeSLBlock4 0 0x002c 9 = some (pfAddAOps 0x002c .x2 .x11 .x7 0 1 0) ∧
    decodeSLBlock4 0 0x0042 9 = some (pfAddBOps 0x0042 .x2 .x12 .x7 4 1 0) ∧
    decodeSLBlock4 0 0x0058 9 = some (pfAddAOps 0x0058 .x2 .x8 .x7 8 1 0) ∧
    decodeSLBlock4 0 0x006e 9 = some (pfAddBOps 0x006e .x2 .x9 .x7 12 1 0) ∧
    decodeSLBlock4 0 0x0084 9 = some (pfAddAOps 0x0084 .x2 .x3 .x7 16 1 0) ∧
    decodeSLBlock4 0 0x009a 9 = some (pfAddBOps 0x009a .x2 .x4 .x7 20 1 0) ∧
    decodeSLBlock4 0 0x00b0 4 = some c0AddL6PreOps ∧
    checkEvWait4At 0 0x00b8 .x7 2 = true ∧
    decodeSLBlock4 0 0x00ba 8 = some c0AddTailAOps ∧
    decodeSLBlock4 0 0x00cc 7 = some c0AddTailBOps ∧
    checkJal4At 0 0x00e0 .x0 1136 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pfAddRegStep_exec (cid : CoreId) (pc : Nat) (isB : Bool)
    (base dst tmp : Kraken.RISCV.Reg) (ofs : Int64) (ofsBv : BitVec 32)
    (pushFid popFid : FifoId) (c0 : BioCoreState) (im0 : Imem) (gv : BitVec 32)
    (hbase : base = .x2 ∨ base = .x10)
    (hdst : dst = .x11 ∨ dst = .x12 ∨ dst = .x8 ∨ dst = .x9 ∨ dst = .x3 ∨ dst = .x4)
    (htmp : tmp = .x7 ∨ tmp = .x6)
    (hofs : ofs.toBitVec.setWidth 32 = ofsBv)
    (hd : decodeSLBlock4 cid pc 9 = some (if isB then pfAddBOps pc base dst tmp ofs pushFid popFid
      else pfAddAOps pc base dst tmp ofs pushFid popFid))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hSrc : isLocalWordAddr (getSReg c0 base + ofsBv)) :
    let pv := im0.readWord ((getSReg c0 base + ofsBv).extractLsb' 2 10)
    let st := if isB then pfAddStepB pv gv c0.regs.X5 else pfAddStepA pv gv c0.regs.X5
    ∃ c1 : BioCoreState,
      CoreIoExec cid (if isB then pfAddStepBTr pc pushFid popFid pv gv
        else pfAddStepATr pc pushFid popFid pv gv)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 22) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X15 = c0.regs.X15 ∧ c1.regs.X5 = st.2 ∧ getSReg c1 dst = st.1 ∧
      (tmp ≠ .x6 → c1.regs.X6 = c0.regs.X6) ∧
      (dst ≠ .x11 → c1.regs.X11 = c0.regs.X11) ∧ (dst ≠ .x12 → c1.regs.X12 = c0.regs.X12) ∧
      (dst ≠ .x8 → c1.regs.X8 = c0.regs.X8) ∧ (dst ≠ .x9 → c1.regs.X9 = c0.regs.X9) ∧
      (dst ≠ .x3 → c1.regs.X3 = c0.regs.X3) ∧ (dst ≠ .x4 → c1.regs.X4 = c0.regs.X4) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hSrc ⊢; subst tr; subst pw; subst pc'
  cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
  all_goals
    rcases hbase with rfl | rfl <;> rcases htmp with rfl | rfl <;>
    rcases hdst with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      let c0' : BioCoreState :=
        ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have hx := coreIoExec_of_slBlock4 cid 9 pc _ c0' im0 [gv] hd hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, pfAddAOps, pfAddBOps, Mini4Pre, execMini4, evalBinOp4,
          getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
        rw [hofs]
        first
        | exact ⟨hSrc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
            trivial, trivial⟩
        | exact ⟨hSrc, trivial, trivial, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial,
            trivial, trivial⟩)
      dsimp only [evalSLBlock4, pfAddAOps, pfAddBOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hx
      rcases hx with ⟨hex, _, _, _, _⟩
      simp only [hofs, BitVec.zero_add, bv32_add_ofNat_as] at hex
      dsimp only [pfAddStepA, pfAddStepB, pfAddStepATr, pfAddStepBTr, getSReg, BioRegs.get]
      exact ⟨_, by simpa only [Nat.add_assoc] using hex, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by intro h; first | exact rfl | exact absurd rfl h,
        by intro h; first | exact rfl | exact absurd rfl h,
        by intro h; first | exact rfl | exact absurd rfl h,
        by intro h; first | exact rfl | exact absurd rfl h,
        by intro h; first | exact rfl | exact absurd rfl h,
        by intro h; first | exact rfl | exact absurd rfl h,
        by intro h; first | exact rfl | exact absurd rfl h⟩

private theorem c0AddHead_exec (c0 : BioCoreState) (im0 : Imem) (z7 : BitVec 32)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0008#32) (h28 : isLocalWordAddr (c0.regs.X2 + 28#32)) :
    let x7 := im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10)
    let s7 := x7 + z7
    let c7 : BitVec 32 := if s7.ult z7 then 1#32 else 0#32
    let top := (c7 <<< 1) ||| s7.ushiftRight 31
    let hi7 := (s7 <<< 1).ushiftRight 1
    ∃ c1 : BioCoreState,
      CoreIoExec 0 ([(0x0008#32, .pure), (0x000a#32, .fifoPop 0 z7), (0x000c#32, .fifoPush 1 x7)] ++
        purePcs ([0x000e, 0x0010, 0x0014, 0x0018, 0x001a, 0x001c, 0x0020, 0x0024, 0x0028].map
          (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x002c#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X5 = top * 19#32 ∧ c1.regs.X15 = hi7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h28 ⊢; subst tr; subst pw; subst pc'
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0008#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 0 12 0x0008 c0AddHeadOps c0' im0 [z7] c0Add_dec.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0AddHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [h28']
      exact ⟨h28, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0AddHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hx
  rcases hx with ⟨hex, _, _, _, _⟩
  simp only [h28', h19', BitVec.zero_add] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0AddTail_exec (c0 : BioCoreState) (im0 : Imem) (z6 : BitVec 32)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00b0#32) (h24 : isLocalWordAddr (c0.regs.X2 + 24#32))
    (hmask : c0.regs.X6 ≠ 0#32) :
    let x6 := im0.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10)
    let st := pfAddStepA x6 z6 c0.regs.X5
    let a7 := c0.regs.X15 + st.2
    ∃ c1 : BioCoreState,
      CoreIoExec 0 [(0x00b0#32, .pure), (0x00b2#32, .fifoPush 1 x6), (0x00b4#32, .fifoPop 0 z6),
        (0x00b6#32, .pure), (0x00b8#32, .evWait c0.regs.X6),
        (0x00ba#32, .fifoPush 2 c0.regs.X11), (0x00bc#32, .fifoPush 2 c0.regs.X12),
        (0x00be#32, .fifoPush 2 c0.regs.X8), (0x00c0#32, .fifoPush 2 c0.regs.X9),
        (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
        (0x00cc#32, .pure), (0x00d0#32, .pure), (0x00d4#32, .pure),
        (0x00d8#32, .fifoPush 2 c0.regs.X3), (0x00da#32, .fifoPush 2 c0.regs.X4),
        (0x00dc#32, .fifoPush 2 st.1), (0x00de#32, .fifoPush 2 a7), (0x00e0#32, .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0550#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] =
        [c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9,
         c0.regs.X3, c0.regs.X4, st.1, a7] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h24 hmask ⊢; subst tr; subst pw; subst pc'
  have h24' : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x00b0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h1 := coreIoExec_of_slBlock4 0 4 0x00b0 c0AddL6PreOps c0' im0 [z6]
    c0Add_dec.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0AddL6PreOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [h24']; exact ⟨h24, trivial, List.cons_ne_nil _ _, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0AddL6PreOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [h24', BitVec.zero_add] at hex1
  let c1' : BioCoreState :=
    ⟨0x00b8#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
      im0.readWord ((x2 + 24#32).extractLsb' 2 10), z6, x15⟩, gm, x6, false, none⟩
  have hexW := coreIoExec_evWait4 0 0x00b8 .x7 2 0x00ba#32 c1' im0
    c0Add_dec.2.2.2.2.2.2.2.2.1 rfl hmask hld1 rfl rfl rfl
  let c3' : BioCoreState :=
    ⟨0x00cc#32, ⟨x1, x2, x3, x4, x5, x6,
      if (im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6).ult z6 then 1#32 else 0#32,
      x8, x9, x10, x11, x12, im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6 + x5, z6, x15⟩,
     im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6 + x5, x6, false, none⟩
  have hA_all : ∀ aggVal : BitVec 32,
      CoreIoExec 0 [(0x00ba#32, .fifoPush 2 x11), (0x00bc#32, .fifoPush 2 x12),
        (0x00be#32, .fifoPush 2 x8), (0x00c0#32, .fifoPush 2 x9),
        (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure)]
        (fun c im => c = { setSReg c1' .x7 aggVal with pc := 0x00ba#32 } ∧ im = im0)
        (fun c im => c = c3' ∧ im = im0) := fun aggVal => by
    let c2' : BioCoreState :=
      ⟨0x00ba#32, ⟨x1, x2, x3, x4, x5, x6, aggVal, x8, x9, x10, x11, x12,
        im0.readWord ((x2 + 24#32).extractLsb' 2 10), z6, x15⟩, gm, x6, false, none⟩
    have hA := coreIoExec_of_slBlock4 0 8 0x00ba c0AddTailAOps c2' im0 []
      c0Add_dec.2.2.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c0AddTailAOps, Mini4Pre, execMini4]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0AddTailAOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c2'] at hA
    rcases hA with ⟨hexA, _, _, _, _⟩
    simp only [BitVec.zero_add] at hexA
    exact hexA
  have hexA : CoreIoExec 0 [(0x00ba#32, .fifoPush 2 x11), (0x00bc#32, .fifoPush 2 x12),
      (0x00be#32, .fifoPush 2 x8), (0x00c0#32, .fifoPush 2 x9),
      (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure)]
      (fun c im => (∃ aggVal, c = { setSReg c1' .x7 aggVal with pc := 0x00ba#32 }) ∧ im = im0)
      (fun c im => c = c3' ∧ im = im0) :=
    (coreIoExec_exists_left hA_all).conseq (fun c im ⟨⟨a, hc⟩, him⟩ => ⟨a, hc, him⟩) (fun _ _ h =>
      h)
  have hB := coreIoExec_of_slBlock4 0 7 0x00cc c0AddTailBOps c3' im0 []
    c0Add_dec.2.2.2.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0AddTailBOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0AddTailBOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c3'] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  let c4' : BioCoreState :=
    ⟨0x00e0#32, ⟨x1, x2, x3, x4,
      (if (im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6 + x5).ult x5 then 1#32 else 0#32) +
        (if (im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6).ult z6 then 1#32 else 0#32),
      x6, if (im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6).ult z6 then 1#32 else 0#32,
      x8, x9, x10, x11, x12, im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6 + x5, z6, x15⟩,
     im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6 + x5,
     x15 + ((if (im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6 + x5).ult x5
        then 1#32 else 0#32) +
       (if (im0.readWord ((x2 + 24#32).extractLsb' 2 10) + z6).ult z6 then 1#32 else 0#32)),
     false, none⟩
  have hexJ := coreIoExec_jal4_tgt 0 0x00e0 .x0 1136 2 (0x00e0#32 + 2#32) 0x0550#32 c4' im0
    c0Add_dec.2.2.2.2.2.2.2.2.2.2.2 rfl (by decide) hldB rfl rfl rfl
  have hcomp := (((hex1.trans hexW).trans hexA).trans hexB).trans hexJ
  simp only [List.cons_append, List.nil_append] at hcomp
  dsimp only [pfAddStepA]
  exact ⟨_, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 0 `fe_add_x16` (`0x0008 -> 0x0550 = fe_sqr`, Zero-Kraken-TCB).** -/
theorem fe_add_x16_head_exec (c0 : BioCoreState) (im0 : Imem) (z2 : List (BitVec 32))
    (hz : z2.length = 8)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0008#32)
    (hspHi : c0.regs.X2.toNat + 32 ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hmask : c0.regs.X6 ≠ 0#32) :
    let x2 := readWords im0 c0.regs.X2 8
    let a := pfAdd8 x2 z2
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (c0FeAddX16HeadTr x2 z2 a c0.regs.X6)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0550#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] = a := by
  match z2, hz with
  | [z0, z1, z2', z3, z4, z5, z6, z7], _ =>
    let sp := c0.regs.X2
    have hspHi' : sp.toNat + 32 ≤ 0x1000 := hspHi
    have hspAl' : sp.toNat % 4 = 0 := hspAl
    have hL : ∀ k : Nat, k < 8 → isLocalWordAddr (sp + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => isLocalWordAddr_ofs_as sp (4 * k) (by omega) hspAl' (by omega)
    rcases c0AddHead_exec c0 im0 z7 hload hnt hnp hpc (hL 7 (by decide)) with
      ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x6, hc1_x10, hc1_x5, hc1_x15⟩
    rcases pfAddRegStep_exec 0 0x002c false .x2 .x11 .x7 0 0#32 1 0 c1 im0 z0 (Or.inl rfl)
      (Or.inl rfl) (Or.inl rfl) rfl c0Add_dec.2.1 hload hnt1 hnp1 hc1_pc
      (by dsimp only [getSReg, BioRegs.get]; rw [hc1_x2]; exact hL 0 (by decide)) with
      ⟨c2, hex1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x10, hc2_x15, hc2_x5, hc2_r, hc2_x6,
       _, _, _, _, _, _⟩
    rcases pfAddRegStep_exec 0 0x0042 true .x2 .x12 .x7 4 4#32 1 0 c2 im0 z1 (Or.inl rfl)
      (Or.inr (Or.inl rfl)) (Or.inl rfl) rfl c0Add_dec.2.2.1 hload hnt2 hnp2 hc2_pc
      (by dsimp only [getSReg, BioRegs.get]; rw [hc2_x2, hc1_x2]; exact hL 1 (by decide)) with
      ⟨c3, hex2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x10, hc3_x15, hc3_x5, hc3_r, hc3_x6,
       hc3_x11, _, _, _, _, _⟩
    rcases pfAddRegStep_exec 0 0x0058 false .x2 .x8 .x7 8 8#32 1 0 c3 im0 z2' (Or.inl rfl)
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) rfl c0Add_dec.2.2.2.1 hload hnt3 hnp3 hc3_pc
      (by dsimp only [getSReg, BioRegs.get]; rw [hc3_x2, hc2_x2,
        hc1_x2]; exact hL 2 (by decide)) with
      ⟨c4, hex3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x10, hc4_x15, hc4_x5, hc4_r, hc4_x6,
       hc4_x11, hc4_x12, _, _, _, _⟩
    rcases pfAddRegStep_exec 0 0x006e true .x2 .x9 .x7 12 12#32 1 0 c4 im0 z3 (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inl rfl) rfl c0Add_dec.2.2.2.2.1 hload hnt4 hnp4
      hc4_pc (by
        dsimp only [getSReg, BioRegs.get]
        rw [hc4_x2, hc3_x2, hc2_x2, hc1_x2]
        exact hL 3 (by decide)) with
      ⟨c5, hex4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x10, hc5_x15, hc5_x5, hc5_r, hc5_x6,
       hc5_x11, hc5_x12, hc5_x8, _, _, _⟩
    rcases pfAddRegStep_exec 0 0x0084 false .x2 .x3 .x7 16 16#32 1 0 c5 im0 z4 (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Or.inl rfl) rfl c0Add_dec.2.2.2.2.2.1 hload
      hnt5 hnp5 hc5_pc (by
        dsimp only [getSReg, BioRegs.get]
        rw [hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2]
        exact hL 4 (by decide)) with
      ⟨c6, hex5, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x10, hc6_x15, hc6_x5, hc6_r, hc6_x6,
       hc6_x11, hc6_x12, hc6_x8, hc6_x9, _, _⟩
    rcases pfAddRegStep_exec 0 0x009a true .x2 .x4 .x7 20 20#32 1 0 c6 im0 z5 (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Or.inl rfl) rfl c0Add_dec.2.2.2.2.2.2.1
      hload hnt6 hnp6 hc6_pc (by
        dsimp only [getSReg, BioRegs.get]
        rw [hc6_x2, hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2]
        exact hL 5 (by decide)) with
      ⟨c7, hex6, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x10, hc7_x15, hc7_x5, hc7_r, hc7_x6,
       hc7_x11, hc7_x12, hc7_x8, hc7_x9, hc7_x3, _⟩
    have hx6_7 : c7.regs.X6 = c0.regs.X6 := by
      rw [hc7_x6 (by decide), hc6_x6 (by decide), hc5_x6 (by decide), hc4_x6 (by decide),
        hc3_x6 (by decide), hc2_x6 (by decide), hc1_x6]
    have hc7sp : c7.regs.X2 = sp := by rw [hc7_x2, hc6_x2, hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2]
    rcases c0AddTail_exec c7 im0 z6 hload hnt7 hnp7 hc7_pc (by rw [hc7sp]; exact hL 6 (by decide))
      (by rw [hx6_7]; exact hmask) with
      ⟨c8, hex7, hnt8, hnp8, hc8_pc, hc8_x1, hc8_x2, hc8_x10, hc8_res⟩
    dsimp only [getSReg, BioRegs.get] at hex1 hex2 hex3 hex4 hex5 hex6
    dsimp only [getSReg, BioRegs.get] at hc2_r hc3_r hc4_r hc5_r hc6_r hc7_r
    dsimp only [getSReg, BioRegs.get] at hc2_x5 hc3_x5 hc4_x5 hc5_x5 hc6_x5 hc7_x5
    simp only [Bool.false_eq_true,
      ↓reduceIte] at hex1 hex3 hex5 hc2_r hc4_r hc6_r hc2_x5 hc4_x5 hc6_x5
    simp only [↓reduceIte] at hex2 hex4 hex6 hc3_r hc5_r hc7_r hc3_x5 hc5_x5 hc7_x5
    have hsp2 : c2.regs.X2 = sp := by rw [hc2_x2, hc1_x2]
    have hsp3 : c3.regs.X2 = sp := by rw [hc3_x2, hsp2]
    have hsp4 : c4.regs.X2 = sp := by rw [hc4_x2, hsp3]
    have hsp5 : c5.regs.X2 = sp := by rw [hc5_x2, hsp4]
    have hsp6 : c6.regs.X2 = sp := by rw [hc6_x2, hsp5]
    have hx15_7 : c7.regs.X15 = c1.regs.X15 := by
      rw [hc7_x15, hc6_x15, hc5_x15, hc4_x15, hc3_x15, hc2_x15]
    have ha0 : c7.regs.X11 = c2.regs.X11 := by
      rw [hc7_x11 (by decide), hc6_x11 (by decide), hc5_x11 (by decide), hc4_x11 (by decide),
        hc3_x11 (by decide)]
    have ha1 : c7.regs.X12 = c3.regs.X12 := by
      rw [hc7_x12 (by decide), hc6_x12 (by decide), hc5_x12 (by decide), hc4_x12 (by decide)]
    have ha2 : c7.regs.X8 = c4.regs.X8 := by
      rw [hc7_x8 (by decide), hc6_x8 (by decide), hc5_x8 (by decide)]
    have ha3 : c7.regs.X9 = c5.regs.X9 := by rw [hc7_x9 (by decide), hc6_x9 (by decide)]
    have ha4 : c7.regs.X3 = c6.regs.X3 := hc7_x3 (by decide)
    rw [hc1_x2, BitVec.add_zero] at hex1 hc2_r hc2_x5
    rw [hsp2] at hex2 hc3_r hc3_x5
    rw [hsp3] at hex3 hc4_r hc4_x5
    rw [hsp4] at hex4 hc5_r hc5_x5
    rw [hsp5] at hex5 hc6_r hc6_x5
    rw [hsp6] at hex6 hc7_r hc7_x5
    rw [hx6_7] at hex7
    rw [hc7sp, hx15_7, ha0, ha1, ha2, ha3, ha4] at hex7 hc8_res
    rw [hc1_x5] at hc2_r hc2_x5
    rw [hc2_x5] at hc3_r hc3_x5
    rw [hc3_x5] at hc4_r hc4_x5
    rw [hc4_x5] at hc5_r hc5_x5
    rw [hc5_x5] at hc6_r hc6_x5
    rw [hc6_x5] at hc7_r hc7_x5
    rw [hc2_r, hc3_r, hc4_r, hc5_r, hc6_r, hc7_r, hc7_x5, hc1_x15] at hex7 hc8_res
    have hcomp := ((((((hex0.trans hex1).trans hex2).trans hex3).trans hex4).trans hex5).trans
      hex6).trans hex7
    dsimp only
    rw [readWords8_eq]
    dsimp only [pfAdd8]
    have htr : ∀ x0 x1 x2' x3 x4 x5 x6 x7 a0 a1 a2 a3 a4 a5 a6 a7,
        ((((((((([(0x0008#32, BioIoOp.pure), (0x000a#32, .fifoPop 0 z7),
            (0x000c#32, .fifoPush 1 x7)] ++
          purePcs ([0x000e, 0x0010, 0x0014, 0x0018, 0x001a, 0x001c, 0x0020, 0x0024, 0x0028].map
            (BitVec.ofNat 32))) ++
          pfAddStepATr 0x002c 1 0 x0 z0) ++ pfAddStepBTr 0x0042 1 0 x1 z1) ++
          pfAddStepATr 0x0058 1 0 x2' z2') ++ pfAddStepBTr 0x006e 1 0 x3 z3) ++
          pfAddStepATr 0x0084 1 0 x4 z4) ++ pfAddStepBTr 0x009a 1 0 x5 z5) ++
          [(0x00b0#32, .pure), (0x00b2#32, .fifoPush 1 x6), (0x00b4#32, .fifoPop 0 z6),
           (0x00b6#32, .pure), (0x00b8#32, .evWait c0.regs.X6),
           (0x00ba#32, .fifoPush 2 a0), (0x00bc#32, .fifoPush 2 a1),
           (0x00be#32, .fifoPush 2 a2), (0x00c0#32, .fifoPush 2 a3),
           (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
           (0x00cc#32, .pure), (0x00d0#32, .pure), (0x00d4#32, .pure),
           (0x00d8#32, .fifoPush 2 a4), (0x00da#32, .fifoPush 2 a5),
           (0x00dc#32, .fifoPush 2 a6), (0x00de#32, .fifoPush 2 a7), (0x00e0#32, .pure)])) =
        c0FeAddX16HeadTr [x0, x1, x2', x3, x4, x5, x6, x7] [z0, z1, z2', z3, z4, z5, z6, z7]
          [a0, a1, a2, a3, a4, a5, a6, a7] c0.regs.X6 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      simp only [c0FeAddX16HeadTr, List.append_assoc]
    rw [htr] at hcomp
    exact ⟨c8, hcomp, hnt8, hnp8, hc8_pc,
      by rw [hc8_x1, hc7_x1, hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1],
      by rw [hc8_x2, hc7sp],
      by rw [hc8_x10, hc7_x10, hc6_x10, hc5_x10, hc4_x10, hc3_x10, hc2_x10, hc1_x10],
      hc8_res⟩

end

/-! ### 3.2 Core 1 `fe_sub_x17_a_push_x19` (`0x0008 -> 0x06ac = fe_sqr`) -/

private noncomputable def c1SubX17HeadAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0008, .lw .x14 .x12 28, 2), (0x000a, .fifoPush 0 .x14, 2),
   (0x000c, .fifoPop .x13 1, 4), (0x0010, .bin .sltu .x8 .x13 .x14, 4),
   (0x0014, .bin .sub .x13 .x13 .x14, 2), (0x0016, .imm .slli .x8 .x8 1, 2),
   (0x0018, .imm .srli .x9 .x13 31, 4)]

private noncomputable def c1SubX17HeadBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x001c, .bin .sub .x8 .x8 .x9, 2), (0x001e, .imm .addi .x8 .x8 1, 2),
   (0x0020, .imm .addi .x9 .x0 19, 4), (0x0024, .bin .mul .x8 .x8 .x9, 4),
   (0x0028, .imm .lui .x15 .x0 524288, 4), (0x002c, .bin .or .x15 .x15 .x13, 2)]

private noncomputable def c1SubX17PreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00be, .lw .x14 .x12 24, 2), (0x00c0, .fifoPush 0 .x14, 2),
   (0x00c2, .fifoPop .x13 1, 2), (0x00c4, .imm .addi .x27 .x6 0, 4)]

private noncomputable def c1SubX17TailAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00ca, .fifoPush 3 .x11, 2), (0x00cc, .fifoPush 3 .x5, 2),
   (0x00ce, .fifoPush 3 .x7, 2), (0x00d0, .fifoPush 3 .x26, 2),
   (0x00d2, .bin .add .x12 .x0 .x5, 2), (0x00d4, .bin .add .x5 .x0 .x7, 2),
   (0x00d6, .bin .add .x6 .x0 .x26, 2)]

private noncomputable def c1SubX17TailBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00d8, .bin .sltu .x9 .x13 .x8, 4), (0x00dc, .bin .sub .x13 .x13 .x8, 4),
   (0x00e0, .bin .sltu .x8 .x13 .x14, 4), (0x00e4, .bin .sub .x13 .x13 .x14, 2),
   (0x00e6, .bin .add .x26 .x0 .x13, 2), (0x00e8, .bin .add .x8 .x8 .x9, 2),
   (0x00ea, .bin .sub .x15 .x15 .x8, 2)]

private noncomputable def c1SubX17TailCOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00ec, .bin .add .x27 .x0 .x15, 2), (0x00ee, .bin .add .x8 .x0 .x5, 2),
   (0x00f0, .bin .add .x9 .x0 .x6, 2), (0x00f2, .fifoPush 3 .x3, 2),
   (0x00f4, .fifoPush 3 .x4, 2), (0x00f6, .fifoPush 3 .x26, 2),
   (0x00f8, .fifoPush 3 .x27, 2)]

private theorem c1SubX17_dec :
    decodeSLBlock4 1 0x0008 7 = some c1SubX17HeadAOps ∧
    decodeSLBlock4 1 0x001c 6 = some c1SubX17HeadBOps ∧
    decodeSLBlock4 1 0x002e 9 = some (pfSubStreamRegOps 0x002e .x12 .x11 .x8 .x9 0 0 1) ∧
    decodeSLBlock4 1 0x0046 9 = some (pfSubStreamRegOps 0x0046 .x12 .x5 .x8 .x9 4 0 1) ∧
    decodeSLBlock4 1 0x005e 9 = some (pfSubStreamRegOps 0x005e .x12 .x7 .x8 .x9 8 0 1) ∧
    decodeSLBlock4 1 0x0076 9 = some (pfSubStreamRegOps 0x0076 .x12 .x26 .x8 .x9 12 0 1) ∧
    decodeSLBlock4 1 0x008e 9 = some (pfSubStreamRegOps 0x008e .x12 .x3 .x8 .x9 16 0 1) ∧
    decodeSLBlock4 1 0x00a6 9 = some (pfSubStreamRegOps 0x00a6 .x12 .x4 .x8 .x9 20 0 1) ∧
    decodeSLBlock4 1 0x00be 4 = some c1SubX17PreOps ∧
    checkEvWait4At 1 0x00c8 .x12 2 = true ∧
    decodeSLBlock4 1 0x00ca 7 = some c1SubX17TailAOps ∧
    decodeSLBlock4 1 0x00d8 7 = some c1SubX17TailBOps ∧
    decodeSLBlock4 1 0x00ec 7 = some c1SubX17TailCOps ∧
    checkJal4At 1 0x00fa .x0 1458 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pfSubStreamStep_c1_exec (pc : Nat) (dst : Kraken.RISCV.Reg)
    (ofs : Int64) (ofsBv : BitVec 32) (c0 : BioCoreState) (im0 : Imem) (gv : BitVec 32)
    (hdst : dst = .x11 ∨ dst = .x5 ∨ dst = .x7 ∨ dst = .x26 ∨ dst = .x3 ∨ dst = .x4)
    (hofs : ofs.toBitVec.setWidth 32 = ofsBv)
    (hd : decodeSLBlock4 1 pc 9 = some (pfSubStreamRegOps pc .x12 dst .x8 .x9 ofs 0 1))
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hSrc : isLocalWordAddr (c0.regs.X12 + ofsBv)) :
    let pv := im0.readWord ((c0.regs.X12 + ofsBv).extractLsb' 2 10)
    let st := pfSubStep gv pv c0.regs.X8
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (pfSubStreamStepTr pc 0 1 pv gv)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 24) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X12 = c0.regs.X12 ∧ c1.regs.X15 = c0.regs.X15 ∧
      c1.regs.X8 = st.2 ∧ getSReg c1 dst = st.1 ∧
      (dst ≠ .x11 → c1.regs.X11 = c0.regs.X11) ∧ (dst ≠ .x5 → c1.regs.X5 = c0.regs.X5) ∧
      (dst ≠ .x7 → c1.regs.X7 = c0.regs.X7) ∧ (dst ≠ .x26 → c1.gpioMask = c0.gpioMask) ∧
      (dst ≠ .x3 → c1.regs.X3 = c0.regs.X3) ∧ (dst ≠ .x4 → c1.regs.X4 = c0.regs.X4) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hSrc ⊢; subst tr; subst pw; subst pc'
  rcases hdst with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hx := coreIoExec_of_slBlock4 1 9 pc _ c0' im0 [gv] hd hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, pfSubStreamRegOps, Mini4Pre, execMini4, evalBinOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
      rw [hofs]
      exact ⟨hSrc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial⟩)
    dsimp only [evalSLBlock4, pfSubStreamRegOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hx
    rcases hx with ⟨hex, _, _, _, _⟩
    simp only [hofs, BitVec.zero_add, bv32_add_ofNat_as] at hex
    dsimp only [pfSubStep, pfSubStreamStepTr, getSReg, BioRegs.get]
    exact ⟨_, by simpa only [Nat.add_assoc] using hex, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h⟩

private theorem c1SubX17Head_exec (c0 : BioCoreState) (im0 : Imem) (x7 : BitVec 32)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0008#32) (h28 : isLocalWordAddr (c0.regs.X12 + 28#32)) :
    let z7 := im0.readWord ((c0.regs.X12 + 28#32).extractLsb' 2 10)
    let br : BitVec 32 := if x7.ult z7 then 1#32 else 0#32
    let d7 := x7 - z7
    let bor0 := ((br <<< 1) - d7.ushiftRight 31 + 1#32) * 19#32
    let hi7 := 0x80000000#32 ||| d7
    ∃ c1 : BioCoreState,
      CoreIoExec 1 ([(0x0008#32, .pure), (0x000a#32, .fifoPush 0 z7), (0x000c#32, .fifoPop 1 x7)] ++
        purePcs ([0x0010, 0x0014, 0x0016, 0x0018, 0x001c, 0x001e, 0x0020, 0x0024, 0x0028,
          0x002c].map
          (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x002e#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X8 = bor0 ∧ c1.regs.X15 = hi7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7', x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h28 ⊢; subst tr; subst pw; subst pc'
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h1' : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h524' : (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0008#32, ⟨x1, x2, x3, x4, x5, x6, x7', x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock4 1 7 0x0008 c1SubX17HeadAOps c0' im0 [x7]
    c1SubX17_dec.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1SubX17HeadAOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [h28']
      exact ⟨h28, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SubX17HeadAOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [h28'] at hexA
  let z7 := im0.readWord ((x12 + 28#32).extractLsb' 2 10)
  let cA : BioCoreState :=
    ⟨0x001c#32, ⟨x1, x2, x3, x4, x5, x6, x7',
      (if x7.ult z7 then (1#32 : BitVec 32) else 0#32) <<< 1, (x7 - z7).ushiftRight 31,
      x10, x11, x12, x7 - z7, z7, x15⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 1 6 0x001c c1SubX17HeadBOps cA im0 []
    c1SubX17_dec.2.1 hldA rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1SubX17HeadBOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SubX17HeadBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, _, _, _, _⟩
  simp only [h1', h19', h524', BitVec.zero_add] at hexB
  have hcomp := hexA.trans hexB
  simp only [List.cons_append, List.nil_append] at hcomp
  exact ⟨_, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1SubX17Tail_exec (c0 : BioCoreState) (im0 : Imem) (x6 : BitVec 32)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00be#32) (h24 : isLocalWordAddr (c0.regs.X12 + 24#32))
    (hmask : c0.regs.X6 ≠ 0#32) :
    let z6 := im0.readWord ((c0.regs.X12 + 24#32).extractLsb' 2 10)
    let st := pfSubStep x6 z6 c0.regs.X8
    let b7 := c0.regs.X15 - st.2
    ∃ c1 : BioCoreState,
      CoreIoExec 1 [(0x00be#32, .pure), (0x00c0#32, .fifoPush 0 z6), (0x00c2#32, .fifoPop 1 x6),
        (0x00c4#32, .pure), (0x00c8#32, .evWait c0.regs.X6),
        (0x00ca#32, .fifoPush 3 c0.regs.X11), (0x00cc#32, .fifoPush 3 c0.regs.X5),
        (0x00ce#32, .fifoPush 3 c0.regs.X7), (0x00d0#32, .fifoPush 3 c0.gpioMask),
        (0x00d2#32, .pure), (0x00d4#32, .pure), (0x00d6#32, .pure),
        (0x00d8#32, .pure), (0x00dc#32, .pure), (0x00e0#32, .pure), (0x00e4#32, .pure),
        (0x00e6#32, .pure), (0x00e8#32, .pure), (0x00ea#32, .pure), (0x00ec#32, .pure),
        (0x00ee#32, .pure), (0x00f0#32, .pure),
        (0x00f2#32, .fifoPush 3 c0.regs.X3), (0x00f4#32, .fifoPush 3 c0.regs.X4),
        (0x00f6#32, .fifoPush 3 st.1), (0x00f8#32, .fifoPush 3 b7), (0x00fa#32, .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x06ac#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] =
        [c0.regs.X11, c0.regs.X5, c0.regs.X7, c0.gpioMask,
         c0.regs.X3, c0.regs.X4, st.1, b7] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6', x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h24 hmask ⊢; subst tr; subst pw; subst pc'
  have h24' : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x00be#32, ⟨x1, x2, x3, x4, x5, x6', x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h1 := coreIoExec_of_slBlock4 1 4 0x00be c1SubX17PreOps c0' im0 [x6]
    c1SubX17_dec.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1SubX17PreOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [h24']; exact ⟨h24, trivial, List.cons_ne_nil _ _, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SubX17PreOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [h24', h0', BitVec.add_zero] at hex1
  let z6 := im0.readWord ((x12 + 24#32).extractLsb' 2 10)
  let c1' : BioCoreState :=
    ⟨0x00c8#32, ⟨x1, x2, x3, x4, x5, x6', x7, x8, x9, x10, x11, x12, x6, z6, x15⟩,
     gm, x6', false, none⟩
  have hexW := coreIoExec_evWait4 1 0x00c8 .x12 2 0x00ca#32 c1' im0
    c1SubX17_dec.2.2.2.2.2.2.2.2.2.1 rfl hmask hld1 rfl rfl rfl
  let c3' : BioCoreState :=
    ⟨0x00d8#32, ⟨x1, x2, x3, x4, x7, gm, x7, x8, x9, x10, x11, x5, x6, z6, x15⟩,
     gm, x6', false, none⟩
  have hA_all : ∀ aggVal : BitVec 32,
      CoreIoExec 1 [(0x00ca#32, .fifoPush 3 x11), (0x00cc#32, .fifoPush 3 x5),
        (0x00ce#32, .fifoPush 3 x7), (0x00d0#32, .fifoPush 3 gm),
        (0x00d2#32, .pure), (0x00d4#32, .pure), (0x00d6#32, .pure)]
        (fun c im => c = { setSReg c1' .x12 aggVal with pc := 0x00ca#32 } ∧ im = im0)
        (fun c im => c = c3' ∧ im = im0) := fun aggVal => by
    let c2' : BioCoreState :=
      ⟨0x00ca#32, ⟨x1, x2, x3, x4, x5, x6', x7, x8, x9, x10, x11, aggVal, x6, z6, x15⟩,
       gm, x6', false, none⟩
    have hA := coreIoExec_of_slBlock4 1 7 0x00ca c1SubX17TailAOps c2' im0 []
      c1SubX17_dec.2.2.2.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c1SubX17TailAOps, Mini4Pre, execMini4]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1SubX17TailAOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c2'] at hA
    rcases hA with ⟨hexA, _, _, _, _⟩
    simp only [BitVec.zero_add] at hexA
    exact hexA
  have hexA : CoreIoExec 1 [(0x00ca#32, .fifoPush 3 x11), (0x00cc#32, .fifoPush 3 x5),
      (0x00ce#32, .fifoPush 3 x7), (0x00d0#32, .fifoPush 3 gm),
      (0x00d2#32, .pure), (0x00d4#32, .pure), (0x00d6#32, .pure)]
      (fun c im => (∃ aggVal, c = { setSReg c1' .x12 aggVal with pc := 0x00ca#32 }) ∧ im = im0)
      (fun c im => c = c3' ∧ im = im0) :=
    (coreIoExec_exists_left hA_all).conseq (fun c im ⟨⟨a, hc⟩, him⟩ => ⟨a, hc, him⟩) (fun _ _ h =>
      h)
  have hB := coreIoExec_of_slBlock4 1 7 0x00d8 c1SubX17TailBOps c3' im0 []
    c1SubX17_dec.2.2.2.2.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1SubX17TailBOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SubX17TailBOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c3'] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  simp only [BitVec.zero_add] at hexB
  let b1 : BitVec 32 := if x6.ult x8 then 1#32 else 0#32
  let d1 := x6 - x8
  let b2 : BitVec 32 := if d1.ult z6 then 1#32 else 0#32
  let c4' : BioCoreState :=
    ⟨0x00ec#32, ⟨x1, x2, x3, x4, x7, gm, x7, b2 + b1, b1, x10, x11, x5, d1 - z6, z6,
      x15 - (b2 + b1)⟩, d1 - z6, x6', false, none⟩
  have hC := coreIoExec_of_slBlock4 1 7 0x00ec c1SubX17TailCOps c4' im0 []
    c1SubX17_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hldB rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1SubX17TailCOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SubX17TailCOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c4'] at hC
  rcases hC with ⟨hexC, hldC, _, _, _⟩
  simp only [BitVec.zero_add] at hexC
  let c5' : BioCoreState :=
    ⟨0x00fa#32, ⟨x1, x2, x3, x4, x7, gm, x7, x7, gm, x10, x11, x5, d1 - z6, z6,
      x15 - (b2 + b1)⟩, d1 - z6, x15 - (b2 + b1), false, none⟩
  have hexJ := coreIoExec_jal4_tgt 1 0x00fa .x0 1458 2 (0x00fa#32 + 2#32) 0x06ac#32 c5' im0
    c1SubX17_dec.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl (by decide) hldC rfl rfl rfl
  have hcomp := ((((hex1.trans hexW).trans hexA).trans hexB).trans hexC).trans hexJ
  simp only [List.cons_append, List.nil_append] at hcomp
  dsimp only [pfSubStep]
  exact ⟨_, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 1 `fe_sub_x17_a_push_x19` (`0x0008 -> 0x06ac = fe_sqr`, Zero-Kraken-TCB).** -/
theorem fe_sub_x17_head_exec (c0 : BioCoreState) (im0 : Imem) (x2 : List (BitVec 32))
    (hx : x2.length = 8)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0008#32)
    (hzHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hzAl : c0.regs.X12.toNat % 4 = 0)
    (hmask : c0.regs.X6 ≠ 0#32) :
    let z2 := readWords im0 c0.regs.X12 8
    let b := pfSub8 x2 z2
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (c1FeSubX17HeadTr x2 z2 b c0.regs.X6)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x06ac#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] = b := by
  match x2, hx with
  | [x0, x1, x2', x3, x4, x5, x6, x7], _ =>
    let zp := c0.regs.X12
    have hzHi' : zp.toNat + 32 ≤ 0x1000 := hzHi
    have hzAl' : zp.toNat % 4 = 0 := hzAl
    have hL : ∀ k : Nat, k < 8 → isLocalWordAddr (zp + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => isLocalWordAddr_ofs_as zp (4 * k) (by omega) hzAl' (by omega)
    rcases c1SubX17Head_exec c0 im0 x7 hload hnt hnp hpc (hL 7 (by decide)) with
      ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x6, hc1_x10, hc1_x12, hc1_x8, hc1_x15⟩
    rcases pfSubStreamStep_c1_exec 0x002e .x11 0 0#32 c1 im0 x0 (Or.inl rfl) rfl
      c1SubX17_dec.2.2.1 hload hnt1 hnp1 hc1_pc (by rw [hc1_x12]; exact hL 0 (by decide)) with
      ⟨c2, hex1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x6, hc2_x10, hc2_x12, hc2_x15, hc2_x8,
       hc2_r, _, _, _, _, _, _⟩
    rcases pfSubStreamStep_c1_exec 0x0046 .x5 4 4#32 c2 im0 x1 (Or.inr (Or.inl rfl)) rfl
      c1SubX17_dec.2.2.2.1 hload hnt2 hnp2 hc2_pc
      (by rw [hc2_x12, hc1_x12]; exact hL 1 (by decide)) with
      ⟨c3, hex2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x6, hc3_x10, hc3_x12, hc3_x15, hc3_x8,
       hc3_r, hc3_x11, _, _, _, _, _⟩
    rcases pfSubStreamStep_c1_exec 0x005e .x7 8 8#32 c3 im0 x2' (Or.inr (Or.inr (Or.inl rfl))) rfl
      c1SubX17_dec.2.2.2.2.1 hload hnt3 hnp3 hc3_pc
      (by rw [hc3_x12, hc2_x12, hc1_x12]; exact hL 2 (by decide)) with
      ⟨c4, hex3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x6, hc4_x10, hc4_x12, hc4_x15, hc4_x8,
       hc4_r, hc4_x11, hc4_x5, _, _, _, _⟩
    rcases pfSubStreamStep_c1_exec 0x0076 .x26 12 12#32 c4 im0 x3
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl c1SubX17_dec.2.2.2.2.2.1 hload hnt4 hnp4 hc4_pc
      (by rw [hc4_x12, hc3_x12, hc2_x12, hc1_x12]; exact hL 3 (by decide)) with
      ⟨c5, hex4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x6, hc5_x10, hc5_x12, hc5_x15, hc5_x8,
       hc5_r, hc5_x11, hc5_x5, hc5_x7, _, _, _⟩
    rcases pfSubStreamStep_c1_exec 0x008e .x3 16 16#32 c5 im0 x4
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl c1SubX17_dec.2.2.2.2.2.2.1 hload hnt5
      hnp5 hc5_pc (by rw [hc5_x12, hc4_x12, hc3_x12, hc2_x12, hc1_x12]; exact hL 4 (by decide)) with
      ⟨c6, hex5, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x6, hc6_x10, hc6_x12, hc6_x15, hc6_x8,
       hc6_r, hc6_x11, hc6_x5, hc6_x7, hc6_gm, _, _⟩
    rcases pfSubStreamStep_c1_exec 0x00a6 .x4 20 20#32 c6 im0 x5
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) rfl c1SubX17_dec.2.2.2.2.2.2.2.1 hload hnt6
      hnp6 hc6_pc
      (by rw [hc6_x12, hc5_x12, hc4_x12, hc3_x12, hc2_x12, hc1_x12]; exact hL 5 (by decide)) with
      ⟨c7, hex6, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x6, hc7_x10, hc7_x12, hc7_x15, hc7_x8,
       hc7_r, hc7_x11, hc7_x5, hc7_x7, hc7_gm, hc7_x3, _⟩
    have hx6_7 : c7.regs.X6 = c0.regs.X6 := by
      rw [hc7_x6, hc6_x6, hc5_x6, hc4_x6, hc3_x6, hc2_x6, hc1_x6]
    have hc7z : c7.regs.X12 = zp := by
      rw [hc7_x12, hc6_x12, hc5_x12, hc4_x12, hc3_x12, hc2_x12, hc1_x12]
    rcases c1SubX17Tail_exec c7 im0 x6 hload hnt7 hnp7 hc7_pc (by rw [hc7z]; exact hL 6 (by decide))
      (by rw [hx6_7]; exact hmask) with
      ⟨c8, hex7, hnt8, hnp8, hc8_pc, hc8_x1, hc8_x2, hc8_x10, hc8_res⟩
    dsimp only [getSReg, BioRegs.get] at hc2_r hc3_r hc4_r hc5_r hc6_r hc7_r
    have hz2 : c2.regs.X12 = zp := by rw [hc2_x12, hc1_x12]
    have hz3 : c3.regs.X12 = zp := by rw [hc3_x12, hz2]
    have hz4 : c4.regs.X12 = zp := by rw [hc4_x12, hz3]
    have hz5 : c5.regs.X12 = zp := by rw [hc5_x12, hz4]
    have hz6 : c6.regs.X12 = zp := by rw [hc6_x12, hz5]
    have hx15_7 : c7.regs.X15 = c1.regs.X15 := by
      rw [hc7_x15, hc6_x15, hc5_x15, hc4_x15, hc3_x15, hc2_x15]
    have hb0 : c7.regs.X11 = c2.regs.X11 := by
      rw [hc7_x11 (by decide), hc6_x11 (by decide), hc5_x11 (by decide), hc4_x11 (by decide),
        hc3_x11 (by decide)]
    have hb1 : c7.regs.X5 = c3.regs.X5 := by
      rw [hc7_x5 (by decide), hc6_x5 (by decide), hc5_x5 (by decide), hc4_x5 (by decide)]
    have hb2 : c7.regs.X7 = c4.regs.X7 := by
      rw [hc7_x7 (by decide), hc6_x7 (by decide), hc5_x7 (by decide)]
    have hb3 : c7.gpioMask = c5.gpioMask := by rw [hc7_gm (by decide), hc6_gm (by decide)]
    have hb4 : c7.regs.X3 = c6.regs.X3 := hc7_x3 (by decide)
    rw [hc1_x12, BitVec.add_zero] at hex1 hc2_r hc2_x8
    rw [hz2] at hex2 hc3_r hc3_x8
    rw [hz3] at hex3 hc4_r hc4_x8
    rw [hz4] at hex4 hc5_r hc5_x8
    rw [hz5] at hex5 hc6_r hc6_x8
    rw [hz6] at hex6 hc7_r hc7_x8
    rw [hx6_7] at hex7
    rw [hc7z, hx15_7, hb0, hb1, hb2, hb3, hb4] at hex7 hc8_res
    rw [hc1_x8] at hc2_r hc2_x8
    rw [hc2_x8] at hc3_r hc3_x8
    rw [hc3_x8] at hc4_r hc4_x8
    rw [hc4_x8] at hc5_r hc5_x8
    rw [hc5_x8] at hc6_r hc6_x8
    rw [hc6_x8] at hc7_r hc7_x8
    rw [hc2_r, hc3_r, hc4_r, hc5_r, hc6_r, hc7_r, hc7_x8, hc1_x15] at hex7 hc8_res
    have hcomp := ((((((hex0.trans hex1).trans hex2).trans hex3).trans hex4).trans hex5).trans
      hex6).trans hex7
    dsimp only
    rw [readWords8_eq]
    dsimp only [pfSub8]
    have htr : ∀ z0 z1 z2' z3 z4 z5 z6 z7 b0 b1 b2 b3 b4 b5 b6 b7,
        ((((((((([(0x0008#32, BioIoOp.pure), (0x000a#32, .fifoPush 0 z7),
            (0x000c#32, .fifoPop 1 x7)] ++
          purePcs ([0x0010, 0x0014, 0x0016, 0x0018, 0x001c, 0x001e, 0x0020, 0x0024, 0x0028,
            0x002c].map (BitVec.ofNat 32))) ++
          pfSubStreamStepTr 0x002e 0 1 z0 x0) ++ pfSubStreamStepTr 0x0046 0 1 z1 x1) ++
          pfSubStreamStepTr 0x005e 0 1 z2' x2') ++ pfSubStreamStepTr 0x0076 0 1 z3 x3) ++
          pfSubStreamStepTr 0x008e 0 1 z4 x4) ++ pfSubStreamStepTr 0x00a6 0 1 z5 x5) ++
          [(0x00be#32, .pure), (0x00c0#32, .fifoPush 0 z6), (0x00c2#32, .fifoPop 1 x6),
           (0x00c4#32, .pure), (0x00c8#32, .evWait c0.regs.X6),
           (0x00ca#32, .fifoPush 3 b0), (0x00cc#32, .fifoPush 3 b1),
           (0x00ce#32, .fifoPush 3 b2), (0x00d0#32, .fifoPush 3 b3),
           (0x00d2#32, .pure), (0x00d4#32, .pure), (0x00d6#32, .pure),
           (0x00d8#32, .pure), (0x00dc#32, .pure), (0x00e0#32, .pure), (0x00e4#32, .pure),
           (0x00e6#32, .pure), (0x00e8#32, .pure), (0x00ea#32, .pure), (0x00ec#32, .pure),
           (0x00ee#32, .pure), (0x00f0#32, .pure),
           (0x00f2#32, .fifoPush 3 b4), (0x00f4#32, .fifoPush 3 b5),
           (0x00f6#32, .fifoPush 3 b6), (0x00f8#32, .fifoPush 3 b7), (0x00fa#32, .pure)])) =
        c1FeSubX17HeadTr [x0, x1, x2', x3, x4, x5, x6, x7] [z0, z1, z2', z3, z4, z5, z6, z7]
          [b0, b1, b2, b3, b4, b5, b6, b7] c0.regs.X6 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      simp only [c1FeSubX17HeadTr, List.append_assoc]
    rw [htr] at hcomp
    exact ⟨c8, hcomp, hnt8, hnp8, hc8_pc,
      by rw [hc8_x1, hc7_x1, hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1],
      by rw [hc8_x2, hc7_x2, hc6_x2, hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2],
      by rw [hc8_x10, hc7_x10, hc6_x10, hc5_x10, hc4_x10, hc3_x10, hc2_x10, hc1_x10],
      hc8_res⟩

end

/-! ### 3.3 Core 1 `fe_sub` (`0x00fc -> ret`) & `fe_madd_a24` (`0x01b0 -> ret`) -/

private noncomputable def c1SubHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00fc, .lw .x13 .x11 28, 2), (0x00fe, .lw .x14 .x12 28, 2),
   (0x0100, .bin .sltu .x8 .x13 .x14, 4), (0x0104, .bin .sub .x13 .x13 .x14, 2),
   (0x0106, .imm .slli .x8 .x8 1, 2), (0x0108, .imm .srli .x9 .x13 31, 4),
   (0x010c, .bin .sub .x8 .x8 .x9, 2), (0x010e, .imm .addi .x9 .x0 19, 2),
   (0x0110, .imm .addi .x8 .x8 1, 4), (0x0114, .bin .mul .x8 .x8 .x9, 4),
   (0x0118, .imm .lui .x15 .x0 524288, 4), (0x011c, .bin .or .x15 .x15 .x13, 2)]

private noncomputable def c1SubLimbOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x11 ofs, 2), (pc + 2, .bin .sltu .x9 .x13 .x8, 4),
   (pc + 6, .bin .sub .x13 .x13 .x8, 2), (pc + 8, .lw .x14 .x12 ofs, 2),
   (pc + 10, .bin .sltu .x8 .x13 .x14, 4), (pc + 14, .bin .sub .x13 .x13 .x14, 2),
   (pc + 16, .sw .x13 .x10 ofs, 2), (pc + 18, .bin .add .x8 .x8 .x9, 2)]

private noncomputable def c1SubTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x01aa, .bin .sub .x15 .x15 .x8, 2), (0x01ac, .sw .x15 .x10 28, 2)]

private theorem c1Sub_dec :
    decodeSLBlock4 1 0x00fc 12 = some c1SubHeadOps ∧
    decodeSLBlock4 1 0x011e 8 = some (c1SubLimbOps 0x011e 0) ∧
    decodeSLBlock4 1 0x0132 8 = some (c1SubLimbOps 0x0132 4) ∧
    decodeSLBlock4 1 0x0146 8 = some (c1SubLimbOps 0x0146 8) ∧
    decodeSLBlock4 1 0x015a 8 = some (c1SubLimbOps 0x015a 12) ∧
    decodeSLBlock4 1 0x016e 8 = some (c1SubLimbOps 0x016e 16) ∧
    decodeSLBlock4 1 0x0182 8 = some (c1SubLimbOps 0x0182 20) ∧
    decodeSLBlock4 1 0x0196 8 = some (c1SubLimbOps 0x0196 24) ∧
    decodeSLBlock4 1 0x01aa 2 = some c1SubTailOps ∧
    checkJalr4At 1 0x01ae .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1SubHead_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00fc#32) (ha7 : isLocalWordAddr (c0.regs.X11 + 28#32))
    (hb7 : isLocalWordAddr (c0.regs.X12 + 28#32)) :
    let a7 := im0.readWord ((c0.regs.X11 + 28#32).extractLsb' 2 10)
    let b7 := im0.readWord ((c0.regs.X12 + 28#32).extractLsb' 2 10)
    let br : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let bor0 := ((br <<< 1) - d7.ushiftRight 31 + 1#32) * 19#32
    let hi7 := 0x80000000#32 ||| d7
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (purePcs ([0x00fc, 0x00fe, 0x0100, 0x0104, 0x0106, 0x0108, 0x010c, 0x010e,
        0x0110, 0x0114, 0x0118, 0x011c].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x011e#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X8 = bor0 ∧ c1.regs.X15 = hi7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ha7 hb7 ⊢; subst tr; subst pw; subst pc'
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h1' : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h524' : (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x00fc#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 1 12 0x00fc c1SubHeadOps c0' im0 [] c1Sub_dec.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1SubHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [h28']
      exact ⟨ha7, hb7, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SubHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hx
  rcases hx with ⟨hex, _, _, _, _⟩
  simp only [h28', h1', h19', h524', BitVec.zero_add] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1SubLimb_exec (pc : Nat) (ofs : Int64) (ofsBv : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem) (hofs : ofs.toBitVec.setWidth 32 = ofsBv)
    (hd : decodeSLBlock4 1 pc 8 = some (c1SubLimbOps pc ofs))
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (hA : isLocalWordAddr (c0.regs.X11 + ofsBv)) (hB : isLocalWordAddr (c0.regs.X12 + ofsBv))
    (hD : isCoreStackAddr 1 (c0.regs.X10 + ofsBv)) :
    let av := im0.readWord ((c0.regs.X11 + ofsBv).extractLsb' 2 10)
    let bv := im0.readWord ((c0.regs.X12 + ofsBv).extractLsb' 2 10)
    let st := pfSubStep av bv c0.regs.X8
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + ofsBv).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 20) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X15 = c0.regs.X15 ∧ c1.regs.X8 = st.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hA hB hD ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 1 8 pc (c1SubLimbOps pc ofs) c0' im0 [] hd hload rfl rfl rfl (by
    dsimp only [SLBlock4Pre, c1SubLimbOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
    rw [hofs]; exact ⟨hA, trivial, trivial, hB, trivial, trivial, hD, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SubLimbOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hx
  rcases hx with ⟨hex, hld, _, _, _⟩
  simp only [hofs, bv32_add_ofNat_as] at hex hld
  dsimp only [pfSubStep]
  exact ⟨_, _, by simpa only [purePcs, List.map, Nat.add_zero] using hex,
    rfl, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1SubTail_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01aa#32) (hD : isCoreStackAddr 1 (c0.regs.X10 + 28#32)) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (purePcs [0x01aa#32, 0x01ac#32, 0x01ae#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) (c0.regs.X15 - c0.regs.X8) ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hD ⊢; subst tr; subst pw; subst pc'
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x01aa#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h1 := coreIoExec_of_slBlock4 1 2 0x01aa c1SubTailOps c0' im0 []
    c1Sub_dec.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1SubTailOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [h28']; exact ⟨trivial, hD, trivial⟩)
  dsimp only [evalSLBlock4, c1SubTailOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [h28'] at hex1 hld1
  let c1' : BioCoreState :=
    ⟨0x01ae#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15 - x8⟩,
     gm, em, false, none⟩
  let im1 := im0.writeWord ((x10 + 28#32).extractLsb' 2 10) (x15 - x8)
  have hexR := coreIoExec_jalr4 1 0x01ae .x1 c1' im1 c1Sub_dec.2.2.2.2.2.2.2.2.2 hld1 rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, c1'] at hexR
  have hcomp := hex1.trans hexR
  simp only [List.cons_append, List.nil_append] at hcomp
  exact ⟨_, im1, hcomp, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 1 `fe_sub` (`0x00fc -> ret`, supports in-place `dst = a`/`dst = b` or disjoint,
    Zero-Kraken-TCB).** -/
theorem fe_sub_c1_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00fc#32)
    (hdLo : coreStackBase 1 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (haHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (haAl : c0.regs.X11.toNat % 4 = 0)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (haRel : c0.regs.X11 = c0.regs.X10 ∨ c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X10.toNat / 4 ∨
      c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4)
    (hbRel : c0.regs.X12 = c0.regs.X10 ∨ c0.regs.X12.toNat / 4 + 8 ≤ c0.regs.X10.toNat / 4 ∨
      c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X12.toNat / 4) :
    let a := readWords im0 c0.regs.X11 8
    let b := readWords im0 c0.regs.X12 8
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 c1FeSubTr
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      readWords im1 c0.regs.X10 8 = pfSub8 a b ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 := by
  let dp := c0.regs.X10; let ap := c0.regs.X11; let bp := c0.regs.X12
  have hdLo' : coreStackBase 1 ≤ dp.toNat := hdLo
  have hdHi' : dp.toNat + 32 ≤ 0x1000 := hdHi; have hdAl' : dp.toNat % 4 = 0 := hdAl
  have haHi' : ap.toNat + 32 ≤ 0x1000 := haHi; have haAl' : ap.toNat % 4 = 0 := haAl
  have hbHi' : bp.toNat + 32 ≤ 0x1000 := hbHi; have hbAl' : bp.toNat % 4 = 0 := hbAl
  have hD : ∀ k, k < 8 → isCoreStackAddr 1 (dp + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isCoreStackAddr_ofs_as 1 dp (4 * k) hdLo' (by omega) hdAl' (by omega)
  have hA : ∀ k, k < 8 → isLocalWordAddr (ap + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_ofs_as ap (4 * k) (by omega) haAl' (by omega)
  have hB : ∀ k, k < 8 → isLocalWordAddr (bp + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_ofs_as bp (4 * k) (by omega) hbAl' (by omega)
  rcases c1SubHead_exec c0 im0 hload hnt hnp hpc (hA 7 (by decide)) (hB 7 (by decide)) with
    ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x10, hc1_x11, hc1_x12, hc1_x8, hc1_x15⟩
  rcases c1SubLimb_exec 0x011e 0 0#32 c1 im0 rfl c1Sub_dec.2.1 hload hnt1 hnp1 hc1_pc
    (by rw [hc1_x11]; exact hA 0 (by decide)) (by rw [hc1_x12]; exact hB 0 (by decide))
    (by rw [hc1_x10]; exact hD 0 (by decide)) with
    ⟨c2, im1, hex1, him1, hld1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x10, hc2_x11, hc2_x12,
     hc2_x15, hc2_x8⟩
  have hd1 : c2.regs.X10 = dp := by rw [hc2_x10, hc1_x10]
  have ha1 : c2.regs.X11 = ap := by rw [hc2_x11, hc1_x11]
  have hb1 : c2.regs.X12 = bp := by rw [hc2_x12, hc1_x12]
  rw [hc1_x10] at him1
  rw [hc1_x11, hc1_x12] at him1 hc2_x8
  simp only [BitVec.add_zero] at him1 hc2_x8
  have him1k : im1 = im0.writeWord ((dp + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10)
      (pfSubStep (im0.readWord (ap.extractLsb' 2 10)) (im0.readWord (bp.extractLsb' 2 10))
        c1.regs.X8).1 := by
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]; exact him1
  have hr1 := agreeFrom_write_k im0 im1 dp 0 _ hdHi' hdAl' (by decide) him1k
  rcases c1SubLimb_exec 0x0132 4 4#32 c2 im1 rfl c1Sub_dec.2.2.1 hld1 hnt2 hnp2 hc2_pc
    (by rw [ha1]; exact hA 1 (by decide)) (by rw [hb1]; exact hB 1 (by decide))
    (by rw [hd1]; exact hD 1 (by decide)) with
    ⟨c3, im2, hex2, him2, hld2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x10, hc3_x11, hc3_x12,
     hc3_x15, hc3_x8⟩
  have hd2 : c3.regs.X10 = dp := by rw [hc3_x10, hd1]
  have ha2 : c3.regs.X11 = ap := by rw [hc3_x11, ha1]
  have hb2 : c3.regs.X12 = bp := by rw [hc3_x12, hb1]
  rw [hd1] at him2
  rw [ha1, hb1, hr1 ap haRel haHi' haAl' 1 (by decide) (by decide),
    hr1 bp hbRel hbHi' hbAl' 1 (by decide) (by decide)] at him2 hc3_x8
  have hr2 := agreeFrom_write_k im1 im2 dp 1 _ hdHi' hdAl' (by decide) him2
  rcases c1SubLimb_exec 0x0146 8 8#32 c3 im2 rfl c1Sub_dec.2.2.2.1 hld2 hnt3 hnp3 hc3_pc
    (by rw [ha2]; exact hA 2 (by decide)) (by rw [hb2]; exact hB 2 (by decide))
    (by rw [hd2]; exact hD 2 (by decide)) with
    ⟨c4, im3, hex3, him3, hld3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x10, hc4_x11, hc4_x12,
     hc4_x15, hc4_x8⟩
  have hd3 : c4.regs.X10 = dp := by rw [hc4_x10, hd2]
  have ha3 : c4.regs.X11 = ap := by rw [hc4_x11, ha2]
  have hb3 : c4.regs.X12 = bp := by rw [hc4_x12, hb2]
  rw [hd2] at him3
  rw [ha2, hb2, hr2 ap haRel haHi' haAl' 2 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 2 (by decide) (by decide),
    hr2 bp hbRel hbHi' hbAl' 2 (by decide) (by decide),
    hr1 bp hbRel hbHi' hbAl' 2 (by decide) (by decide)] at him3 hc4_x8
  have hr3 := agreeFrom_write_k im2 im3 dp 2 _ hdHi' hdAl' (by decide) him3
  rcases c1SubLimb_exec 0x015a 12 12#32 c4 im3 rfl c1Sub_dec.2.2.2.2.1 hld3 hnt4 hnp4 hc4_pc
    (by rw [ha3]; exact hA 3 (by decide)) (by rw [hb3]; exact hB 3 (by decide))
    (by rw [hd3]; exact hD 3 (by decide)) with
    ⟨c5, im4, hex4, him4, hld4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x10, hc5_x11, hc5_x12,
     hc5_x15, hc5_x8⟩
  have hd4 : c5.regs.X10 = dp := by rw [hc5_x10, hd3]
  have ha4 : c5.regs.X11 = ap := by rw [hc5_x11, ha3]
  have hb4 : c5.regs.X12 = bp := by rw [hc5_x12, hb3]
  rw [hd3] at him4
  rw [ha3, hb3, hr3 ap haRel haHi' haAl' 3 (by decide) (by decide),
    hr2 ap haRel haHi' haAl' 3 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 3 (by decide) (by decide),
    hr3 bp hbRel hbHi' hbAl' 3 (by decide) (by decide),
    hr2 bp hbRel hbHi' hbAl' 3 (by decide) (by decide),
    hr1 bp hbRel hbHi' hbAl' 3 (by decide) (by decide)] at him4 hc5_x8
  have hr4 := agreeFrom_write_k im3 im4 dp 3 _ hdHi' hdAl' (by decide) him4
  rcases c1SubLimb_exec 0x016e 16 16#32 c5 im4 rfl c1Sub_dec.2.2.2.2.2.1 hld4 hnt5 hnp5 hc5_pc
    (by rw [ha4]; exact hA 4 (by decide)) (by rw [hb4]; exact hB 4 (by decide))
    (by rw [hd4]; exact hD 4 (by decide)) with
    ⟨c6, im5, hex5, him5, hld5, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x10, hc6_x11, hc6_x12,
     hc6_x15, hc6_x8⟩
  have hd5 : c6.regs.X10 = dp := by rw [hc6_x10, hd4]
  have ha5 : c6.regs.X11 = ap := by rw [hc6_x11, ha4]
  have hb5 : c6.regs.X12 = bp := by rw [hc6_x12, hb4]
  rw [hd4] at him5
  rw [ha4, hb4, hr4 ap haRel haHi' haAl' 4 (by decide) (by decide),
    hr3 ap haRel haHi' haAl' 4 (by decide) (by decide),
    hr2 ap haRel haHi' haAl' 4 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 4 (by decide) (by decide),
    hr4 bp hbRel hbHi' hbAl' 4 (by decide) (by decide),
    hr3 bp hbRel hbHi' hbAl' 4 (by decide) (by decide),
    hr2 bp hbRel hbHi' hbAl' 4 (by decide) (by decide),
    hr1 bp hbRel hbHi' hbAl' 4 (by decide) (by decide)] at him5 hc6_x8
  have hr5 := agreeFrom_write_k im4 im5 dp 4 _ hdHi' hdAl' (by decide) him5
  rcases c1SubLimb_exec 0x0182 20 20#32 c6 im5 rfl c1Sub_dec.2.2.2.2.2.2.1 hld5 hnt6 hnp6 hc6_pc
    (by rw [ha5]; exact hA 5 (by decide)) (by rw [hb5]; exact hB 5 (by decide))
    (by rw [hd5]; exact hD 5 (by decide)) with
    ⟨c7, im6, hex6, him6, hld6, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x10, hc7_x11, hc7_x12,
     hc7_x15, hc7_x8⟩
  have hd6 : c7.regs.X10 = dp := by rw [hc7_x10, hd5]
  have ha6 : c7.regs.X11 = ap := by rw [hc7_x11, ha5]
  have hb6 : c7.regs.X12 = bp := by rw [hc7_x12, hb5]
  rw [hd5] at him6
  rw [ha5, hb5, hr5 ap haRel haHi' haAl' 5 (by decide) (by decide),
    hr4 ap haRel haHi' haAl' 5 (by decide) (by decide),
    hr3 ap haRel haHi' haAl' 5 (by decide) (by decide),
    hr2 ap haRel haHi' haAl' 5 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 5 (by decide) (by decide),
    hr5 bp hbRel hbHi' hbAl' 5 (by decide) (by decide),
    hr4 bp hbRel hbHi' hbAl' 5 (by decide) (by decide),
    hr3 bp hbRel hbHi' hbAl' 5 (by decide) (by decide),
    hr2 bp hbRel hbHi' hbAl' 5 (by decide) (by decide),
    hr1 bp hbRel hbHi' hbAl' 5 (by decide) (by decide)] at him6 hc7_x8
  have hr6 := agreeFrom_write_k im5 im6 dp 5 _ hdHi' hdAl' (by decide) him6
  rcases c1SubLimb_exec 0x0196 24 24#32 c7 im6 rfl c1Sub_dec.2.2.2.2.2.2.2.1 hld6 hnt7 hnp7 hc7_pc
    (by rw [ha6]; exact hA 6 (by decide)) (by rw [hb6]; exact hB 6 (by decide))
    (by rw [hd6]; exact hD 6 (by decide)) with
    ⟨c8, im7, hex7, him7, hld7, hnt8, hnp8, hc8_pc, hc8_x1, hc8_x2, hc8_x10, _, _, hc8_x15, hc8_x8⟩
  have hd7 : c8.regs.X10 = dp := by rw [hc8_x10, hd6]
  rw [hd6] at him7
  rw [ha6, hb6, hr6 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr5 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr4 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr3 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr2 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr6 bp hbRel hbHi' hbAl' 6 (by decide) (by decide),
    hr5 bp hbRel hbHi' hbAl' 6 (by decide) (by decide),
    hr4 bp hbRel hbHi' hbAl' 6 (by decide) (by decide),
    hr3 bp hbRel hbHi' hbAl' 6 (by decide) (by decide),
    hr2 bp hbRel hbHi' hbAl' 6 (by decide) (by decide),
    hr1 bp hbRel hbHi' hbAl' 6 (by decide) (by decide)] at him7 hc8_x8
  rcases c1SubTail_exec c8 im7 hld7 hnt8 hnp8 hc8_pc (by rw [hd7]; exact hD 7 (by decide)) with
    ⟨c9, im8, hex8, him8, hld8, hnt9, hnp9, hc9_pc, hc9_x1, hc9_x2, hc9_x10⟩
  have hx15_8 : c8.regs.X15 = c1.regs.X15 := by
    rw [hc8_x15, hc7_x15, hc6_x15, hc5_x15, hc4_x15, hc3_x15, hc2_x15]
  rw [hd7, hx15_8] at him8
  have hcomp := (((((((hex0.trans hex1).trans hex2).trans hex3).trans hex4).trans hex5).trans
    hex6).trans hex7).trans hex8
  have htr : ((((((((purePcs ([0x00fc, 0x00fe, 0x0100, 0x0104, 0x0106, 0x0108, 0x010c, 0x010e,
      0x0110, 0x0114, 0x0118, 0x011c].map (BitVec.ofNat 32)) ++
      purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map (fun d => BitVec.ofNat 32 (0x011e + d)))) ++
      purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map (fun d => BitVec.ofNat 32 (0x0132 + d)))) ++
      purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map (fun d => BitVec.ofNat 32 (0x0146 + d)))) ++
      purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map (fun d => BitVec.ofNat 32 (0x015a + d)))) ++
      purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map (fun d => BitVec.ofNat 32 (0x016e + d)))) ++
      purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map (fun d => BitVec.ofNat 32 (0x0182 + d)))) ++
      purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map (fun d => BitVec.ofNat 32 (0x0196 + d)))) ++
      purePcs [0x01aa#32, 0x01ac#32, 0x01ae#32]) = c1FeSubTr := by
    simp only [c1FeSubTr, List.append_assoc]
  rw [htr] at hcomp
  have hag := agreeOutside_write8 im0 dp hdHi' hdAl' _ _ _ _ _ _ _ _
    im1 im2 im3 im4 im5 im6 im7 im8 him1 him2 him3 him4 him5 him6 him7 him8
  have hrd : readWords im8 dp 8 = pfSub8 (readWords im0 ap 8) (readWords im0 bp 8) := by
    rw [readWord_write8 im0 dp hdHi' hdAl' _ _ _ _ _ _ _ _
      im1 im2 im3 im4 im5 im6 im7 im8 him1 him2 him3 him4 him5 him6 him7 him8,
      readWords8_eq, readWords8_eq]
    dsimp only [pfSub8]
    rw [hc8_x8, hc7_x8, hc6_x8, hc5_x8, hc4_x8, hc3_x8, hc2_x8, hc1_x8, hc1_x15]
  have hx1_8 : c8.regs.X1 = c0.regs.X1 := by
    rw [hc8_x1, hc7_x1, hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1]
  have hx2_8 : c8.regs.X2 = c0.regs.X2 := by
    rw [hc8_x2, hc7_x2, hc6_x2, hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2]
  exact ⟨c9, im8, hcomp, hld8, hag, hrd, hnt9, hnp9,
    by rw [hc9_pc, hx1_8], by rw [hc9_x1, hx1_8], by rw [hc9_x2, hx2_8], by rw [hc9_x10, hd7]⟩

end

/-! ### 3.4 Core 1 `fe_madd_a24` (`0x01b0 -> ret`) -/

private noncomputable def c1MaddHeadAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x01b0, .imm .lui .x8 .x0 30, 2), (0x01b2, .lw .x13 .x11 28, 2),
   (0x01b4, .imm .addi .x8 .x8 (-1215), 4), (0x01b8, .bin .mul .x15 .x13 .x8, 4),
   (0x01bc, .bin .mulhu .x5 .x13 .x8, 4), (0x01c0, .lw .x14 .x12 28, 2),
   (0x01c2, .bin .add .x14 .x14 .x15, 2), (0x01c4, .bin .sltu .x9 .x14 .x15, 4),
   (0x01c8, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def c1MaddHeadBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x01ca, .imm .slli .x5 .x5 1, 2), (0x01cc, .imm .srli .x13 .x14 31, 4),
   (0x01d0, .bin .or .x5 .x5 .x13, 4), (0x01d4, .imm .slli .x14 .x14 1, 2),
   (0x01d6, .imm .addi .x9 .x0 19, 2), (0x01d8, .bin .mul .x5 .x5 .x9, 4),
   (0x01dc, .imm .srli .x3 .x14 1, 4), (0x01e0, .imm .addi .x6 .x0 7, 2),
   (0x01e2, .nop, 2)]

private noncomputable def c1MaddIterAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x01e4, .lw .x13 .x11 0, 2), (0x01e6, .lw .x14 .x12 0, 2),
   (0x01e8, .bin .mul .x15 .x13 .x8, 4), (0x01ec, .bin .mulhu .x9 .x13 .x8, 4),
   (0x01f0, .bin .add .x14 .x14 .x15, 4), (0x01f4, .bin .sltu .x15 .x14 .x15, 4),
   (0x01f8, .bin .add .x14 .x14 .x5, 2), (0x01fa, .sw .x14 .x10 0, 2)]

private noncomputable def c1MaddIterBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x01fc, .bin .sltu .x5 .x14 .x5, 4), (0x0200, .bin .add .x9 .x9 .x15, 2),
   (0x0202, .bin .add .x5 .x5 .x9, 2), (0x0204, .imm .addi .x11 .x11 4, 2),
   (0x0206, .imm .addi .x12 .x12 4, 2), (0x0208, .imm .addi .x10 .x10 4, 2),
   (0x020a, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c1MaddTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0210, .bin .add .x14 .x3 .x5, 4), (0x0214, .sw .x14 .x10 0, 2)]

private theorem c1Madd_dec :
    decodeSLBlock4 1 0x01b0 9 = some c1MaddHeadAOps ∧
    decodeSLBlock4 1 0x01ca 9 = some c1MaddHeadBOps ∧
    decodeSLBlock4 1 0x01e4 8 = some c1MaddIterAOps ∧
    decodeSLBlock4 1 0x01fc 7 = some c1MaddIterBOps ∧
    checkBranch4At 1 0x020c 1 .x6 .x0 (-40) 4 = true ∧
    decodeSLBlock4 1 0x0210 2 = some c1MaddTailOps ∧
    checkJalr4At 1 0x0216 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1MaddHead_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01b0#32) (he7 : isLocalWordAddr (c0.regs.X11 + 28#32))
    (ha7 : isLocalWordAddr (c0.regs.X12 + 28#32)) :
    let e7 := im0.readWord ((c0.regs.X11 + 28#32).extractLsb' 2 10)
    let a7 := im0.readWord ((c0.regs.X12 + 28#32).extractLsb' 2 10)
    let pLo := e7 * 121665#32
    let pHi := bv32Mulhu e7 121665#32
    let s7 := a7 + pLo
    let c7 : BitVec 32 := if s7.ult pLo then 1#32 else 0#32
    let top := ((pHi + c7) <<< 1) ||| s7.ushiftRight 31
    let gp := (s7 <<< 1).ushiftRight 1
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (purePcs ([0x01b0, 0x01b2, 0x01b4, 0x01b8, 0x01bc, 0x01c0, 0x01c2, 0x01c4,
        0x01c8, 0x01ca, 0x01cc, 0x01d0, 0x01d4, 0x01d6, 0x01d8, 0x01dc, 0x01e0, 0x01e2].map
        (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x01e4#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X8 = 121665#32 ∧ c1.regs.X6 = 7#32 ∧ c1.regs.X5 = top * 19#32 ∧ c1.regs.X3 = gp := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc he7 ha7 ⊢; subst tr; subst pw; subst pc'
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h7' : (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
  have ha24 : ((30 : Int64).toBitVec.setWidth 32 <<< 12) + (-1215 : Int64).toBitVec.setWidth 32 =
      121665#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x01b0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock4 1 9 0x01b0 c1MaddHeadAOps c0' im0 [] c1Madd_dec.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1MaddHeadAOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [h28']
      exact ⟨trivial, he7, trivial, trivial, trivial, ha7, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1MaddHeadAOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [h28', ha24] at hexA
  let e7 := im0.readWord ((x11 + 28#32).extractLsb' 2 10)
  let a7 := im0.readWord ((x12 + 28#32).extractLsb' 2 10)
  let cA : BioCoreState :=
    ⟨0x01ca#32, ⟨x1, x2, x3, x4,
      bv32Mulhu e7 121665#32 + if (a7 + e7 * 121665#32).ult (e7 * 121665#32) then 1#32 else 0#32,
      x6, x7, 121665#32, if (a7 + e7 * 121665#32).ult (e7 * 121665#32) then 1#32 else 0#32,
      x10, x11, x12, e7, a7 + e7 * 121665#32, e7 * 121665#32⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 1 9 0x01ca c1MaddHeadBOps cA im0 [] c1Madd_dec.2.1
    hldA rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1MaddHeadBOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial⟩)
  dsimp only [evalSLBlock4, c1MaddHeadBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, _, _, _, _⟩
  simp only [h19', h7', BitVec.zero_add] at hexB
  have hcomp := hexA.trans hexB
  simp only [List.cons_append, List.nil_append] at hcomp
  exact ⟨_, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1MaddIter_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01e4#32) (hx8 : c0.regs.X8 = 121665#32)
    (hE : isLocalWordAddr c0.regs.X11) (hA : isLocalWordAddr c0.regs.X12)
    (hD : isCoreStackAddr 1 c0.regs.X10) :
    let ei := im0.readWord (c0.regs.X11.extractLsb' 2 10)
    let ai := im0.readWord (c0.regs.X12.extractLsb' 2 10)
    let st := maddA24Step ei ai c0.regs.X5
    let cnt' := c0.regs.X6 + 0xffffffff#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (purePcs ([0x01e4, 0x01e6, 0x01e8, 0x01ec, 0x01f0, 0x01f4, 0x01f8, 0x01fa,
        0x01fc, 0x0200, 0x0202, 0x0204, 0x0206, 0x0208, 0x020a, 0x020c].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord (c0.regs.X10.extractLsb' 2 10) st.1 ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if cnt' != 0#32 then 0x01e4#32 else 0x0210#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X8 = 121665#32 ∧ c1.regs.X6 = cnt' ∧ c1.regs.X5 = st.2 ∧
      c1.regs.X10 = c0.regs.X10 + 4#32 ∧ c1.regs.X11 = c0.regs.X11 + 4#32 ∧
      c1.regs.X12 = c0.regs.X12 + 4#32 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hE hA hD ⊢; subst tr; subst pw; subst pc'
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x01e4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA' := coreIoExec_of_slBlock4 1 8 0x01e4 c1MaddIterAOps c0' im0 [] c1Madd_dec.2.2.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1MaddIterAOps, Mini4Pre, execMini4, evalBinOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
      simp only [h0', BitVec.add_zero]
      exact ⟨hE, hA, trivial, trivial, trivial, trivial, trivial, hD, trivial⟩)
  dsimp only [evalSLBlock4, c1MaddIterAOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hA'
  rcases hA' with ⟨hexA, hldA, _, _, _⟩
  simp only [h0', BitVec.add_zero] at hexA hldA
  let ei := im0.readWord (x11.extractLsb' 2 10)
  let ai := im0.readWord (x12.extractLsb' 2 10)
  let pLo := ei * x8
  let pHi := bv32Mulhu ei x8
  let s1 := ai + pLo
  let c1b : BitVec 32 := if s1.ult pLo then 1#32 else 0#32
  let im1 := im0.writeWord (x10.extractLsb' 2 10) (s1 + x5)
  let cA : BioCoreState :=
    ⟨0x01fc#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, pHi, x10, x11, x12, ei, s1 + x5, c1b⟩,
     gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 1 7 0x01fc c1MaddIterBOps cA im1 [] c1Madd_dec.2.2.2.1
    hldA rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1MaddIterBOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1MaddIterBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  simp only [h4', hm1] at hexB
  let cB : BioCoreState :=
    ⟨0x020c#32, ⟨x1, x2, x3, x4, (if (s1 + x5).ult x5 then 1#32 else 0#32) + (pHi + c1b),
      x6 + 0xffffffff#32, x7, x8, pHi + c1b, x10 + 4#32, x11 + 4#32, x12 + 4#32,
      ei, s1 + x5, c1b⟩, gm, em, false, none⟩
  have hexBr := coreIoExec_branch4_tgt 1 0x020c 1 .x6 .x0 (-40) 4 0x01e4#32 0x0210#32 cB im1
    c1Madd_dec.2.2.2.2.1 (by decide) rfl hldB rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, cB] at hexBr
  have hcomp := (hexA.trans hexB).trans hexBr
  simp only [List.cons_append, List.nil_append] at hcomp
  dsimp only [maddA24Step]
  refine ⟨{ cB with pc := (if (x6 + 0xffffffff#32 != 0#32) then 0x01e4#32 else 0x0210#32) }, im1,
    hcomp, by dsimp only [im1, s1, pLo, ei, ai]; simp only [hx8], hldB, rfl, rfl, ?_, rfl, rfl, rfl,
    hx8, rfl, by dsimp only [cB, s1, pLo, pHi, c1b, ei, ai]; simp only [hx8], rfl, rfl, rfl⟩
  dsimp only

private theorem c1MaddTail_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0210#32) (hD : isCoreStackAddr 1 c0.regs.X10) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (purePcs [0x0210#32, 0x0214#32, 0x0216#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord (c0.regs.X10.extractLsb' 2 10) (c0.regs.X3 + c0.regs.X5) ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hD ⊢; subst tr; subst pw; subst pc'
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0210#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h1 := coreIoExec_of_slBlock4 1 2 0x0210 c1MaddTailOps c0' im0 []
    c1Madd_dec.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1MaddTailOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [h0', BitVec.add_zero]; exact ⟨trivial, hD, trivial⟩)
  dsimp only [evalSLBlock4, c1MaddTailOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [h0', BitVec.add_zero] at hex1 hld1
  let c1' : BioCoreState :=
    ⟨0x0216#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x3 + x5, x15⟩,
     gm, em, false, none⟩
  let im1 := im0.writeWord (x10.extractLsb' 2 10) (x3 + x5)
  have hexR := coreIoExec_jalr4 1 0x0216 .x1 c1' im1 c1Madd_dec.2.2.2.2.2.2 hld1 rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, c1'] at hexR
  have hcomp := hex1.trans hexR
  simp only [List.cons_append, List.nil_append] at hcomp
  exact ⟨_, im1, hcomp, rfl, hld1, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 1 `fe_madd_a24` (`0x01b0 -> ret`, `aa + 121665 * e`, Zero-Kraken-TCB).** -/
theorem fe_madd_a24_c1_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01b0#32)
    (hdLo : coreStackBase 1 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (heHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (heAl : c0.regs.X11.toNat % 4 = 0)
    (haHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (haAl : c0.regs.X12.toNat % 4 = 0)
    (heRel : c0.regs.X11 = c0.regs.X10 ∨ c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X10.toNat / 4 ∨
      c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4)
    (haRel : c0.regs.X12 = c0.regs.X10 ∨ c0.regs.X12.toNat / 4 + 8 ≤ c0.regs.X10.toNat / 4 ∨
      c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X12.toNat / 4) :
    let e := readWords im0 c0.regs.X11 8
    let aa := readWords im0 c0.regs.X12 8
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 c1FeMaddA24Tr
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      readWords im1 c0.regs.X10 8 = maddA24_8 e aa ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 := by
  let dp := c0.regs.X10; let ep := c0.regs.X11; let ap := c0.regs.X12
  have hdLo' : coreStackBase 1 ≤ dp.toNat := hdLo
  have hdHi' : dp.toNat + 32 ≤ 0x1000 := hdHi; have hdAl' : dp.toNat % 4 = 0 := hdAl
  have heHi' : ep.toNat + 32 ≤ 0x1000 := heHi; have heAl' : ep.toNat % 4 = 0 := heAl
  have haHi' : ap.toNat + 32 ≤ 0x1000 := haHi; have haAl' : ap.toNat % 4 = 0 := haAl
  have hD : ∀ k, k < 8 → isCoreStackAddr 1 (dp + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isCoreStackAddr_ofs_as 1 dp (4 * k) hdLo' (by omega) hdAl' (by omega)
  have hE : ∀ k, k < 8 → isLocalWordAddr (ep + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_ofs_as ep (4 * k) (by omega) heAl' (by omega)
  have hA : ∀ k, k < 8 → isLocalWordAddr (ap + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_ofs_as ap (4 * k) (by omega) haAl' (by omega)
  have hadd4 : ∀ (b : BitVec 32) (n : Nat), b + BitVec.ofNat 32 n + 4#32 = b + BitVec.ofNat 32 (n +
    4) :=
    fun b n => by rw [BitVec.add_assoc, bv32_add_ofNat_as]
  rcases c1MaddHead_exec c0 im0 hload hnt hnp hpc (hE 7 (by decide)) (hA 7 (by decide)) with
    ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x10, hc1_x11, hc1_x12, hc1_x8, hc1_x6,
     hc1_x5, hc1_x3⟩
  -- 7 loop iterations (`k = 0..6`)
  rcases c1MaddIter_exec c1 im0 hload hnt1 hnp1 hc1_pc hc1_x8
    (by rw [hc1_x11]; exact ⟨by omega, heAl'⟩) (by rw [hc1_x12]; exact ⟨by omega, haAl'⟩)
    (by rw [hc1_x10]; exact ⟨hdLo', by omega, hdAl'⟩) with
    ⟨c2, im1, hex1, him1, hld1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x3, hc2_x8, hc2_x6, hc2_x5,
     hc2_x10, hc2_x11, hc2_x12⟩
  rw [hc1_x6] at hc2_pc hc2_x6
  rw [show (7#32 + 0xffffffff#32 : BitVec 32) = 6#32 from by decide] at hc2_pc hc2_x6
  rw [show (if (6#32 != 0#32) then (0x01e4#32 : BitVec 32) else 0x0210#32) =
    0x01e4#32 from rfl] at hc2_pc
  rw [hc1_x10] at him1 hc2_x10
  rw [hc1_x11] at him1 hc2_x5 hc2_x11
  rw [hc1_x12] at him1 hc2_x5 hc2_x12
  have him1k : im1 = im0.writeWord ((dp + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10)
      (maddA24Step (im0.readWord (ep.extractLsb' 2 10)) (im0.readWord (ap.extractLsb' 2 10))
        c1.regs.X5).1 := by
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]; exact him1
  have hr1 := agreeFrom_write_k im0 im1 dp 0 _ hdHi' hdAl' (by decide) him1k
  rcases c1MaddIter_exec c2 im1 hld1 hnt2 hnp2 hc2_pc hc2_x8
    (by rw [hc2_x11]; exact hE 1 (by decide)) (by rw [hc2_x12]; exact hA 1 (by decide))
    (by rw [hc2_x10]; exact hD 1 (by decide)) with
    ⟨c3, im2, hex2, him2, hld2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x3, hc3_x8, hc3_x6, hc3_x5,
     hc3_x10, hc3_x11, hc3_x12⟩
  rw [hc2_x6] at hc3_pc hc3_x6
  rw [show (6#32 + 0xffffffff#32 : BitVec 32) = 5#32 from by decide] at hc3_pc hc3_x6
  rw [show (if (5#32 != 0#32) then (0x01e4#32 : BitVec 32) else 0x0210#32) =
    0x01e4#32 from rfl] at hc3_pc
  rw [hc2_x10, hadd4] at hc3_x10; rw [hc2_x11, hadd4] at hc3_x11; rw [hc2_x12, hadd4] at hc3_x12
  rw [hc2_x10] at him2
  rw [hc2_x11, hc2_x12, hr1 ep heRel heHi' heAl' 1 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 1 (by decide) (by decide)] at him2 hc3_x5
  have hr2 := agreeFrom_write_k im1 im2 dp 1 _ hdHi' hdAl' (by decide) him2
  rcases c1MaddIter_exec c3 im2 hld2 hnt3 hnp3 hc3_pc hc3_x8
    (by rw [hc3_x11]; exact hE 2 (by decide)) (by rw [hc3_x12]; exact hA 2 (by decide))
    (by rw [hc3_x10]; exact hD 2 (by decide)) with
    ⟨c4, im3, hex3, him3, hld3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x3, hc4_x8, hc4_x6, hc4_x5,
     hc4_x10, hc4_x11, hc4_x12⟩
  rw [hc3_x6] at hc4_pc hc4_x6
  rw [show (5#32 + 0xffffffff#32 : BitVec 32) = 4#32 from by decide] at hc4_pc hc4_x6
  rw [show (if (4#32 != 0#32) then (0x01e4#32 : BitVec 32) else 0x0210#32) =
    0x01e4#32 from rfl] at hc4_pc
  rw [hc3_x10, hadd4] at hc4_x10; rw [hc3_x11, hadd4] at hc4_x11; rw [hc3_x12, hadd4] at hc4_x12
  rw [hc3_x10] at him3
  rw [hc3_x11, hc3_x12, hr2 ep heRel heHi' heAl' 2 (by decide) (by decide),
    hr1 ep heRel heHi' heAl' 2 (by decide) (by decide),
    hr2 ap haRel haHi' haAl' 2 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 2 (by decide) (by decide)] at him3 hc4_x5
  have hr3 := agreeFrom_write_k im2 im3 dp 2 _ hdHi' hdAl' (by decide) him3
  rcases c1MaddIter_exec c4 im3 hld3 hnt4 hnp4 hc4_pc hc4_x8
    (by rw [hc4_x11]; exact hE 3 (by decide)) (by rw [hc4_x12]; exact hA 3 (by decide))
    (by rw [hc4_x10]; exact hD 3 (by decide)) with
    ⟨c5, im4, hex4, him4, hld4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x3, hc5_x8, hc5_x6, hc5_x5,
     hc5_x10, hc5_x11, hc5_x12⟩
  rw [hc4_x6] at hc5_pc hc5_x6
  rw [show (4#32 + 0xffffffff#32 : BitVec 32) = 3#32 from by decide] at hc5_pc hc5_x6
  rw [show (if (3#32 != 0#32) then (0x01e4#32 : BitVec 32) else 0x0210#32) =
    0x01e4#32 from rfl] at hc5_pc
  rw [hc4_x10, hadd4] at hc5_x10; rw [hc4_x11, hadd4] at hc5_x11; rw [hc4_x12, hadd4] at hc5_x12
  rw [hc4_x10] at him4
  rw [hc4_x11, hc4_x12, hr3 ep heRel heHi' heAl' 3 (by decide) (by decide),
    hr2 ep heRel heHi' heAl' 3 (by decide) (by decide),
    hr1 ep heRel heHi' heAl' 3 (by decide) (by decide),
    hr3 ap haRel haHi' haAl' 3 (by decide) (by decide),
    hr2 ap haRel haHi' haAl' 3 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 3 (by decide) (by decide)] at him4 hc5_x5
  have hr4 := agreeFrom_write_k im3 im4 dp 3 _ hdHi' hdAl' (by decide) him4
  rcases c1MaddIter_exec c5 im4 hld4 hnt5 hnp5 hc5_pc hc5_x8
    (by rw [hc5_x11]; exact hE 4 (by decide)) (by rw [hc5_x12]; exact hA 4 (by decide))
    (by rw [hc5_x10]; exact hD 4 (by decide)) with
    ⟨c6, im5, hex5, him5, hld5, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x3, hc6_x8, hc6_x6, hc6_x5,
     hc6_x10, hc6_x11, hc6_x12⟩
  rw [hc5_x6] at hc6_pc hc6_x6
  rw [show (3#32 + 0xffffffff#32 : BitVec 32) = 2#32 from by decide] at hc6_pc hc6_x6
  rw [show (if (2#32 != 0#32) then (0x01e4#32 : BitVec 32) else 0x0210#32) =
    0x01e4#32 from rfl] at hc6_pc
  rw [hc5_x10, hadd4] at hc6_x10; rw [hc5_x11, hadd4] at hc6_x11; rw [hc5_x12, hadd4] at hc6_x12
  rw [hc5_x10] at him5
  rw [hc5_x11, hc5_x12, hr4 ep heRel heHi' heAl' 4 (by decide) (by decide),
    hr3 ep heRel heHi' heAl' 4 (by decide) (by decide),
    hr2 ep heRel heHi' heAl' 4 (by decide) (by decide),
    hr1 ep heRel heHi' heAl' 4 (by decide) (by decide),
    hr4 ap haRel haHi' haAl' 4 (by decide) (by decide),
    hr3 ap haRel haHi' haAl' 4 (by decide) (by decide),
    hr2 ap haRel haHi' haAl' 4 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 4 (by decide) (by decide)] at him5 hc6_x5
  have hr5 := agreeFrom_write_k im4 im5 dp 4 _ hdHi' hdAl' (by decide) him5
  rcases c1MaddIter_exec c6 im5 hld5 hnt6 hnp6 hc6_pc hc6_x8
    (by rw [hc6_x11]; exact hE 5 (by decide)) (by rw [hc6_x12]; exact hA 5 (by decide))
    (by rw [hc6_x10]; exact hD 5 (by decide)) with
    ⟨c7, im6, hex6, him6, hld6, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x3, hc7_x8, hc7_x6, hc7_x5,
     hc7_x10, hc7_x11, hc7_x12⟩
  rw [hc6_x6] at hc7_pc hc7_x6
  rw [show (2#32 + 0xffffffff#32 : BitVec 32) = 1#32 from by decide] at hc7_pc hc7_x6
  rw [show (if (1#32 != 0#32) then (0x01e4#32 : BitVec 32) else 0x0210#32) =
    0x01e4#32 from rfl] at hc7_pc
  rw [hc6_x10, hadd4] at hc7_x10; rw [hc6_x11, hadd4] at hc7_x11; rw [hc6_x12, hadd4] at hc7_x12
  rw [hc6_x10] at him6
  rw [hc6_x11, hc6_x12, hr5 ep heRel heHi' heAl' 5 (by decide) (by decide),
    hr4 ep heRel heHi' heAl' 5 (by decide) (by decide),
    hr3 ep heRel heHi' heAl' 5 (by decide) (by decide),
    hr2 ep heRel heHi' heAl' 5 (by decide) (by decide),
    hr1 ep heRel heHi' heAl' 5 (by decide) (by decide),
    hr5 ap haRel haHi' haAl' 5 (by decide) (by decide),
    hr4 ap haRel haHi' haAl' 5 (by decide) (by decide),
    hr3 ap haRel haHi' haAl' 5 (by decide) (by decide),
    hr2 ap haRel haHi' haAl' 5 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 5 (by decide) (by decide)] at him6 hc7_x5
  have hr6 := agreeFrom_write_k im5 im6 dp 5 _ hdHi' hdAl' (by decide) him6
  rcases c1MaddIter_exec c7 im6 hld6 hnt7 hnp7 hc7_pc hc7_x8
    (by rw [hc7_x11]; exact hE 6 (by decide)) (by rw [hc7_x12]; exact hA 6 (by decide))
    (by rw [hc7_x10]; exact hD 6 (by decide)) with
    ⟨c8, im7, hex7, him7, hld7, hnt8, hnp8, hc8_pc, hc8_x1, hc8_x2, hc8_x3, _, _, hc8_x5,
     hc8_x10, _, _⟩
  rw [hc7_x6] at hc8_pc
  rw [show (1#32 + 0xffffffff#32 : BitVec 32) = 0#32 from by decide] at hc8_pc
  rw [show (if (0#32 != 0#32) then (0x01e4#32 : BitVec 32) else 0x0210#32) =
    0x0210#32 from rfl] at hc8_pc
  rw [hc7_x10, hadd4] at hc8_x10
  rw [hc7_x10] at him7
  rw [hc7_x11, hc7_x12, hr6 ep heRel heHi' heAl' 6 (by decide) (by decide),
    hr5 ep heRel heHi' heAl' 6 (by decide) (by decide),
    hr4 ep heRel heHi' heAl' 6 (by decide) (by decide),
    hr3 ep heRel heHi' heAl' 6 (by decide) (by decide),
    hr2 ep heRel heHi' heAl' 6 (by decide) (by decide),
    hr1 ep heRel heHi' heAl' 6 (by decide) (by decide),
    hr6 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr5 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr4 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr3 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr2 ap haRel haHi' haAl' 6 (by decide) (by decide),
    hr1 ap haRel haHi' haAl' 6 (by decide) (by decide)] at him7 hc8_x5
  rcases c1MaddTail_exec c8 im7 hld7 hnt8 hnp8 hc8_pc (by rw [hc8_x10]; exact hD 7 (by decide)) with
    ⟨c9, im8, hex8, him8, hld8, hnt9, hnp9, hc9_pc, hc9_x1, hc9_x2⟩
  have hx3_8 : c8.regs.X3 = c1.regs.X3 := by
    rw [hc8_x3, hc7_x3, hc6_x3, hc5_x3, hc4_x3, hc3_x3, hc2_x3]
  rw [hc8_x10, hx3_8] at him8
  have hcomp := (((((((hex0.trans hex1).trans hex2).trans hex3).trans hex4).trans hex5).trans
    hex6).trans hex7).trans hex8
  have htr : ((((((((purePcs ([0x01b0, 0x01b2, 0x01b4, 0x01b8, 0x01bc, 0x01c0, 0x01c2, 0x01c4,
      0x01c8, 0x01ca, 0x01cc, 0x01d0, 0x01d4, 0x01d6, 0x01d8, 0x01dc, 0x01e0, 0x01e2].map
      (BitVec.ofNat 32)) ++
      purePcs ([0x01e4, 0x01e6, 0x01e8, 0x01ec, 0x01f0, 0x01f4, 0x01f8, 0x01fa,
        0x01fc, 0x0200, 0x0202, 0x0204, 0x0206, 0x0208, 0x020a, 0x020c].map (BitVec.ofNat 32))) ++
      purePcs ([0x01e4, 0x01e6, 0x01e8, 0x01ec, 0x01f0, 0x01f4, 0x01f8, 0x01fa,
        0x01fc, 0x0200, 0x0202, 0x0204, 0x0206, 0x0208, 0x020a, 0x020c].map (BitVec.ofNat 32))) ++
      purePcs ([0x01e4, 0x01e6, 0x01e8, 0x01ec, 0x01f0, 0x01f4, 0x01f8, 0x01fa,
        0x01fc, 0x0200, 0x0202, 0x0204, 0x0206, 0x0208, 0x020a, 0x020c].map (BitVec.ofNat 32))) ++
      purePcs ([0x01e4, 0x01e6, 0x01e8, 0x01ec, 0x01f0, 0x01f4, 0x01f8, 0x01fa,
        0x01fc, 0x0200, 0x0202, 0x0204, 0x0206, 0x0208, 0x020a, 0x020c].map (BitVec.ofNat 32))) ++
      purePcs ([0x01e4, 0x01e6, 0x01e8, 0x01ec, 0x01f0, 0x01f4, 0x01f8, 0x01fa,
        0x01fc, 0x0200, 0x0202, 0x0204, 0x0206, 0x0208, 0x020a, 0x020c].map (BitVec.ofNat 32))) ++
      purePcs ([0x01e4, 0x01e6, 0x01e8, 0x01ec, 0x01f0, 0x01f4, 0x01f8, 0x01fa,
        0x01fc, 0x0200, 0x0202, 0x0204, 0x0206, 0x0208, 0x020a, 0x020c].map (BitVec.ofNat 32))) ++
      purePcs ([0x01e4, 0x01e6, 0x01e8, 0x01ec, 0x01f0, 0x01f4, 0x01f8, 0x01fa,
        0x01fc, 0x0200, 0x0202, 0x0204, 0x0206, 0x0208, 0x020a, 0x020c].map (BitVec.ofNat 32))) ++
      purePcs [0x0210#32, 0x0214#32, 0x0216#32]) = c1FeMaddA24Tr := by
    simp only [c1FeMaddA24Tr, List.append_assoc]
  rw [htr] at hcomp
  have hag := agreeOutside_write8 im0 dp hdHi' hdAl' _ _ _ _ _ _ _ _
    im1 im2 im3 im4 im5 im6 im7 im8 him1 him2 him3 him4 him5 him6 him7 him8
  have hrd : readWords im8 dp 8 = maddA24_8 (readWords im0 ep 8) (readWords im0 ap 8) := by
    rw [readWord_write8 im0 dp hdHi' hdAl' _ _ _ _ _ _ _ _
      im1 im2 im3 im4 im5 im6 im7 im8 him1 him2 him3 him4 him5 him6 him7 him8,
      readWords8_eq, readWords8_eq]
    dsimp only [maddA24_8]
    rw [hc8_x5, hc7_x5, hc6_x5, hc5_x5, hc4_x5, hc3_x5, hc2_x5, hc1_x5, hc1_x3]
  have hx1_8 : c8.regs.X1 = c0.regs.X1 := by
    rw [hc8_x1, hc7_x1, hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1]
  have hx2_8 : c8.regs.X2 = c0.regs.X2 := by
    rw [hc8_x2, hc7_x2, hc6_x2, hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2]
  exact ⟨c9, im8, hcomp, hld8, hag, hrd, hnt9, hnp9,
    by rw [hc9_pc, hx1_8], by rw [hc9_x1, hx1_8], by rw [hc9_x2, hx2_8]⟩

end

/-! ### 3.5 Core 2 `fe_add_x18` (`0x0008 -> 0x079c = fe_sqr`) -/

private noncomputable def c2AddHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0008, .fifoPush 3 .x12, 2), (0x000a, .fifoPop .x14 2, 2),
   (0x000c, .bin .add .x13 .x12 .x14, 4), (0x0010, .bin .sltu .x5 .x13 .x14, 4),
   (0x0014, .imm .srli .x14 .x13 31, 4), (0x0018, .imm .slli .x5 .x5 1, 2),
   (0x001a, .imm .slli .x13 .x13 1, 2), (0x001c, .bin .or .x5 .x5 .x14, 4),
   (0x0020, .imm .srli .x15 .x13 1, 4), (0x0024, .imm .addi .x6 .x0 19, 4),
   (0x0028, .bin .mul .x5 .x5 .x6, 4)]

private noncomputable def c2AddTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00b0, .lw .x13 .x10 24, 2), (0x00b2, .fifoPush 3 .x13, 2),
   (0x00b4, .fifoPop .x14 2, 2), (0x00b6, .bin .add .x13 .x13 .x14, 2),
   (0x00b8, .bin .sltu .x6 .x13 .x14, 4), (0x00bc, .bin .add .x13 .x13 .x5, 2),
   (0x00be, .bin .add .x26 .x0 .x13, 2), (0x00c0, .bin .sltu .x5 .x13 .x5, 4),
   (0x00c4, .bin .add .x5 .x5 .x6, 2), (0x00c6, .bin .add .x10 .x0 .x2, 2),
   (0x00c8, .bin .add .x27 .x15 .x5, 4)]

private theorem c2Add_dec :
    decodeSLBlock4 2 0x0008 11 = some c2AddHeadOps ∧
    decodeSLBlock4 2 0x002c 9 = some (pfAddAOps 0x002c .x10 .x11 .x6 0 3 2) ∧
    decodeSLBlock4 2 0x0042 9 = some (pfAddBOps 0x0042 .x10 .x12 .x6 4 3 2) ∧
    decodeSLBlock4 2 0x0058 9 = some (pfAddAOps 0x0058 .x10 .x8 .x6 8 3 2) ∧
    decodeSLBlock4 2 0x006e 9 = some (pfAddBOps 0x006e .x10 .x9 .x6 12 3 2) ∧
    decodeSLBlock4 2 0x0084 9 = some (pfAddAOps 0x0084 .x10 .x3 .x6 16 3 2) ∧
    decodeSLBlock4 2 0x009a 9 = some (pfAddBOps 0x009a .x10 .x4 .x6 20 3 2) ∧
    decodeSLBlock4 2 0x00b0 11 = some c2AddTailOps ∧
    checkJal4At 2 0x00cc .x0 1744 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c2AddHead_exec (c0 : BioCoreState) (im0 : Imem) (b7 : BitVec 32)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0008#32) :
    let a7 := c0.regs.X12
    let s7 := a7 + b7
    let c7 : BitVec 32 := if s7.ult b7 then 1#32 else 0#32
    let top := (c7 <<< 1) ||| s7.ushiftRight 31
    let hi7 := (s7 <<< 1).ushiftRight 1
    ∃ c1 : BioCoreState,
      CoreIoExec 2 ([(0x0008#32, .fifoPush 3 a7), (0x000a#32, .fifoPop 2 b7)] ++
        purePcs ([0x000c, 0x0010, 0x0014, 0x0018, 0x001a, 0x001c, 0x0020, 0x0024, 0x0028].map
          (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x002c#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X5 = top * 19#32 ∧ c1.regs.X15 = hi7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0008#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 2 11 0x0008 c2AddHeadOps c0' im0 [b7] c2Add_dec.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2AddHeadOps, Mini4Pre, execMini4, List.headD, List.tail]
      exact ⟨trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2AddHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hx
  rcases hx with ⟨hex, _, _, _, _⟩
  simp only [h19', BitVec.zero_add] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c2AddTail_exec (c0 : BioCoreState) (im0 : Imem) (b6 : BitVec 32)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00b0#32) (h24 : isLocalWordAddr (c0.regs.X10 + 24#32)) :
    let a6 := im0.readWord ((c0.regs.X10 + 24#32).extractLsb' 2 10)
    let st := pfAddStepA a6 b6 c0.regs.X5
    let r7 := c0.regs.X15 + st.2
    ∃ c1 : BioCoreState,
      CoreIoExec 2 [(0x00b0#32, .pure), (0x00b2#32, .fifoPush 3 a6), (0x00b4#32, .fifoPop 2 b6),
        (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
        (0x00c0#32, .pure), (0x00c4#32, .pure), (0x00c6#32, .pure), (0x00c8#32, .pure),
        (0x00cc#32, .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x079c#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X2 ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] =
        [c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9,
         c0.regs.X3, c0.regs.X4, st.1, r7] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h24 ⊢; subst tr; subst pw; subst pc'
  have h24' : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x00b0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h1 := coreIoExec_of_slBlock4 2 11 0x00b0 c2AddTailOps c0' im0 [b6]
    c2Add_dec.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2AddTailOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [h24']
      exact ⟨h24, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2AddTailOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [h24', BitVec.zero_add] at hex1
  let a6 := im0.readWord ((x10 + 24#32).extractLsb' 2 10)
  let c1' : BioCoreState :=
    ⟨0x00cc#32, ⟨x1, x2, x3, x4,
      (if (a6 + b6 + x5).ult x5 then 1#32 else 0#32) + (if (a6 + b6).ult b6 then 1#32 else 0#32),
      if (a6 + b6).ult b6 then 1#32 else 0#32, x7, x8, x9, x2, x11, x12, a6 + b6 + x5, b6, x15⟩,
     a6 + b6 + x5, x15 + ((if (a6 + b6 + x5).ult x5 then 1#32 else 0#32) +
       (if (a6 + b6).ult b6 then 1#32 else 0#32)), false, none⟩
  have hexJ := coreIoExec_jal4_tgt 2 0x00cc .x0 1744 2 (0x00cc#32 + 2#32) 0x079c#32 c1' im0
    c2Add_dec.2.2.2.2.2.2.2.2 rfl (by decide) hld1 rfl rfl rfl
  have hcomp := hex1.trans hexJ
  simp only [List.cons_append, List.nil_append] at hcomp
  dsimp only [pfAddStepA]
  exact ⟨_, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 2 `fe_add_x18` (`0x0008 -> 0x079c = fe_sqr`, reads `a2 = DA[7]` live, Zero-Kraken-TCB).**
    -/
theorem fe_add_x18_head_exec (c0 : BioCoreState) (im0 : Imem) (cb : List (BitVec 32))
    (hcb : cb.length = 8)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0008#32)
    (haHi : c0.regs.X10.toNat + 32 ≤ 0x1000) (haAl : c0.regs.X10.toNat % 4 = 0)
    (ha7 : c0.regs.X12 = im0.readWord ((c0.regs.X10 + 28#32).extractLsb' 2 10)) :
    let da := readWords im0 c0.regs.X10 8
    ∃ c1 : BioCoreState,
      CoreIoExec 2 (c2FeAddX18HeadTr da cb)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x079c#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X2 ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] = pfAdd8 da cb := by
  match cb, hcb with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    let ap := c0.regs.X10
    have haHi' : ap.toNat + 32 ≤ 0x1000 := haHi; have haAl' : ap.toNat % 4 = 0 := haAl
    have hL : ∀ k, k < 8 → isLocalWordAddr (ap + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => isLocalWordAddr_ofs_as ap (4 * k) (by omega) haAl' (by omega)
    rcases c2AddHead_exec c0 im0 b7 hload hnt hnp hpc with
      ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x10, hc1_x5, hc1_x15⟩
    rcases pfAddRegStep_exec 2 0x002c false .x10 .x11 .x6 0 0#32 3 2 c1 im0 b0 (Or.inr rfl)
      (Or.inl rfl) (Or.inr rfl) rfl c2Add_dec.2.1 hload hnt1 hnp1 hc1_pc
      (by dsimp only [getSReg, BioRegs.get]; rw [hc1_x10]; exact hL 0 (by decide)) with
      ⟨c2, hex1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x10, hc2_x15, hc2_x5, hc2_r, _,
       _, _, _, _, _, _⟩
    rcases pfAddRegStep_exec 2 0x0042 true .x10 .x12 .x6 4 4#32 3 2 c2 im0 b1 (Or.inr rfl)
      (Or.inr (Or.inl rfl)) (Or.inr rfl) rfl c2Add_dec.2.2.1 hload hnt2 hnp2 hc2_pc
      (by dsimp only [getSReg, BioRegs.get]; rw [hc2_x10, hc1_x10]; exact hL 1 (by decide)) with
      ⟨c3, hex2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x10, hc3_x15, hc3_x5, hc3_r, _,
       hc3_x11, _, _, _, _, _⟩
    rcases pfAddRegStep_exec 2 0x0058 false .x10 .x8 .x6 8 8#32 3 2 c3 im0 b2 (Or.inr rfl)
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr rfl) rfl c2Add_dec.2.2.2.1 hload hnt3 hnp3 hc3_pc
      (by dsimp only [getSReg, BioRegs.get]; rw [hc3_x10, hc2_x10,
        hc1_x10]; exact hL 2 (by decide)) with
      ⟨c4, hex3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x10, hc4_x15, hc4_x5, hc4_r, _,
       hc4_x11, hc4_x12, _, _, _, _⟩
    rcases pfAddRegStep_exec 2 0x006e true .x10 .x9 .x6 12 12#32 3 2 c4 im0 b3 (Or.inr rfl)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr rfl) rfl c2Add_dec.2.2.2.2.1 hload hnt4 hnp4
      hc4_pc (by dsimp only [getSReg, BioRegs.get]; rw [hc4_x10, hc3_x10, hc2_x10,
        hc1_x10]; exact hL 3 (by decide)) with
      ⟨c5, hex4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x10, hc5_x15, hc5_x5, hc5_r, _,
       hc5_x11, hc5_x12, hc5_x8, _, _, _⟩
    rcases pfAddRegStep_exec 2 0x0084 false .x10 .x3 .x6 16 16#32 3 2 c5 im0 b4 (Or.inr rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Or.inr rfl) rfl c2Add_dec.2.2.2.2.2.1 hload
      hnt5 hnp5 hc5_pc (by dsimp only [getSReg, BioRegs.get]; rw [hc5_x10, hc4_x10, hc3_x10,
        hc2_x10, hc1_x10]; exact hL 4 (by decide)) with
      ⟨c6, hex5, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x10, hc6_x15, hc6_x5, hc6_r, _,
       hc6_x11, hc6_x12, hc6_x8, hc6_x9, _, _⟩
    rcases pfAddRegStep_exec 2 0x009a true .x10 .x4 .x6 20 20#32 3 2 c6 im0 b5 (Or.inr rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Or.inr rfl) rfl c2Add_dec.2.2.2.2.2.2.1
        hload
      hnt6 hnp6 hc6_pc (by dsimp only [getSReg, BioRegs.get]; rw [hc6_x10, hc5_x10, hc4_x10,
        hc3_x10, hc2_x10, hc1_x10]; exact hL 5 (by decide)) with
      ⟨c7, hex6, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x10, hc7_x15, hc7_x5, hc7_r, _,
       hc7_x11, hc7_x12, hc7_x8, hc7_x9, hc7_x3, _⟩
    have hc7a : c7.regs.X10 = ap := by
      rw [hc7_x10, hc6_x10, hc5_x10, hc4_x10, hc3_x10, hc2_x10, hc1_x10]
    rcases c2AddTail_exec c7 im0 b6 hload hnt7 hnp7 hc7_pc (by rw [hc7a]; exact hL 6 (by decide))
      with
      ⟨c8, hex7, hnt8, hnp8, hc8_pc, hc8_x1, hc8_x2, hc8_x10, hc8_res⟩
    dsimp only [getSReg, BioRegs.get] at hex1 hex2 hex3 hex4 hex5 hex6
    dsimp only [getSReg, BioRegs.get] at hc2_r hc3_r hc4_r hc5_r hc6_r hc7_r
    dsimp only [getSReg, BioRegs.get] at hc2_x5 hc3_x5 hc4_x5 hc5_x5 hc6_x5 hc7_x5
    simp only [Bool.false_eq_true,
      ↓reduceIte] at hex1 hex3 hex5 hc2_r hc4_r hc6_r hc2_x5 hc4_x5 hc6_x5
    simp only [↓reduceIte] at hex2 hex4 hex6 hc3_r hc5_r hc7_r hc3_x5 hc5_x5 hc7_x5
    have ha2 : c2.regs.X10 = ap := by rw [hc2_x10, hc1_x10]
    have ha3 : c3.regs.X10 = ap := by rw [hc3_x10, ha2]
    have ha4 : c4.regs.X10 = ap := by rw [hc4_x10, ha3]
    have ha5 : c5.regs.X10 = ap := by rw [hc5_x10, ha4]
    have ha6 : c6.regs.X10 = ap := by rw [hc6_x10, ha5]
    have hx15_7 : c7.regs.X15 = c1.regs.X15 := by
      rw [hc7_x15, hc6_x15, hc5_x15, hc4_x15, hc3_x15, hc2_x15]
    have hr0 : c7.regs.X11 = c2.regs.X11 := by
      rw [hc7_x11 (by decide), hc6_x11 (by decide), hc5_x11 (by decide), hc4_x11 (by decide),
        hc3_x11 (by decide)]
    have hr1 : c7.regs.X12 = c3.regs.X12 := by
      rw [hc7_x12 (by decide), hc6_x12 (by decide), hc5_x12 (by decide), hc4_x12 (by decide)]
    have hr2 : c7.regs.X8 = c4.regs.X8 := by
      rw [hc7_x8 (by decide), hc6_x8 (by decide), hc5_x8 (by decide)]
    have hr3 : c7.regs.X9 = c5.regs.X9 := by rw [hc7_x9 (by decide), hc6_x9 (by decide)]
    have hr4 : c7.regs.X3 = c6.regs.X3 := hc7_x3 (by decide)
    rw [ha7] at hex0 hc1_x5 hc1_x15
    rw [hc1_x10, BitVec.add_zero] at hex1 hc2_r hc2_x5
    rw [ha2] at hex2 hc3_r hc3_x5
    rw [ha3] at hex3 hc4_r hc4_x5
    rw [ha4] at hex4 hc5_r hc5_x5
    rw [ha5] at hex5 hc6_r hc6_x5
    rw [ha6] at hex6 hc7_r hc7_x5
    rw [hc7a] at hex7 hc8_res
    rw [hx15_7, hr0, hr1, hr2, hr3, hr4] at hc8_res
    rw [hc1_x5] at hc2_r hc2_x5
    rw [hc2_x5] at hc3_r hc3_x5
    rw [hc3_x5] at hc4_r hc4_x5
    rw [hc4_x5] at hc5_r hc5_x5
    rw [hc5_x5] at hc6_r hc6_x5
    rw [hc6_x5] at hc7_r hc7_x5
    rw [hc2_r, hc3_r, hc4_r, hc5_r, hc6_r, hc7_r, hc7_x5, hc1_x15] at hc8_res
    have hcomp := ((((((hex0.trans hex1).trans hex2).trans hex3).trans hex4).trans hex5).trans
      hex6).trans hex7
    dsimp only
    rw [readWords8_eq]
    dsimp only [pfAdd8]
    have htr : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
        ((((((((([(0x0008#32, BioIoOp.fifoPush 3 a7), (0x000a#32, .fifoPop 2 b7)] ++
          purePcs ([0x000c, 0x0010, 0x0014, 0x0018, 0x001a, 0x001c, 0x0020, 0x0024, 0x0028].map
            (BitVec.ofNat 32))) ++
          pfAddStepATr 0x002c 3 2 a0 b0) ++ pfAddStepBTr 0x0042 3 2 a1 b1) ++
          pfAddStepATr 0x0058 3 2 a2 b2) ++ pfAddStepBTr 0x006e 3 2 a3 b3) ++
          pfAddStepATr 0x0084 3 2 a4 b4) ++ pfAddStepBTr 0x009a 3 2 a5 b5) ++
          [(0x00b0#32, .pure), (0x00b2#32, .fifoPush 3 a6), (0x00b4#32, .fifoPop 2 b6),
           (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
           (0x00c0#32, .pure), (0x00c4#32, .pure), (0x00c6#32, .pure), (0x00c8#32, .pure),
           (0x00cc#32, .pure)])) =
        c2FeAddX18HeadTr [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] :=
      fun _ _ _ _ _ _ _ _ => by simp only [c2FeAddX18HeadTr, List.append_assoc]
    rw [htr] at hcomp
    have hx2_7 : c7.regs.X2 = c0.regs.X2 := by
      rw [hc7_x2, hc6_x2, hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2]
    exact ⟨c8, hcomp, hnt8, hnp8, hc8_pc,
      by rw [hc8_x1, hc7_x1, hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1],
      by rw [hc8_x2, hx2_7], by rw [hc8_x10, hx2_7], hc8_res⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
