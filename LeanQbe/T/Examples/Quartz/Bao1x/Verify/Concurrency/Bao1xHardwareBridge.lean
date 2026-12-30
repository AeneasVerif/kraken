/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.BioEchoWorker

/-! Connected bridge, `FabricContract`, and M2 checksum gate. -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

open Kraken LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## Connected Refinement -/

structure Profile (I : Type) where
  legal : (Nat → I) → Prop
  fair : (Nat → I) → Prop

inductive Outcome (V : Type) where
  | running | fault | returned (v : V)
  deriving DecidableEq

structure ConnMachine (C V I S : Type) where
  init : C → S → Prop
  step : S → I → S → Prop
  observe : S → Outcome V
  handoff : S → V → Prop

section
variable {C V I : Type}

section
variable {S T : Type} (post : C → V → Prop) (p : Profile I)
  (m : ConnMachine C V I S) (a : ConnMachine C V I T)
  (rel : S → T → Prop) (srv : (Nat → T) → Prop) (c : C) (u : Nat → I)

inductive ConnReach : Nat → S → Prop where
  | start {s} : p.legal u → m.init c s → ConnReach 0 s
  | next {n s t} : ConnReach n s → m.step s (u n) t → ConnReach (n + 1) t

def ConnGood : Outcome V → Prop
  | .running => True
  | .fault => False
  | .returned v => post c v

def ConnAtCut (s : S) : Prop :=
  ConnGood post c (m.observe s) ∧ ∀ v, m.observe s = .returned v → m.handoff s v

def CallRefines : Prop :=
  ∀ c u n s, ConnReach p m c u n s → ConnAtCut post m c s

def ConnRun (s : Nat → S) : Prop :=
  p.legal u ∧ m.init c (s 0) ∧ ∀ k, m.step (s k) (u k) (s (k + 1))

def FairReturn : Prop :=
  ∀ c u s, ConnRun p m c u s → p.fair u →
    LeadsTo (fun _ => True) (fun n => ∃ v, m.observe (s n) = .returned v)

def ServedReturn : Prop :=
  ∀ c u t, ConnRun p a c u t → p.fair u → srv t →
    LeadsTo (fun _ => True) (fun n => ∃ v, a.observe (t n) = .returned v)

structure Forward : Prop where
  initial : ∀ c s, m.init c s → ∃ t, a.init c t ∧ rel s t
  advance : ∀ {c u n s t s'}, ConnReach p m c u n s → rel s t → m.step s (u n) s' →
    ∃ t', a.step t (u n) t' ∧ (a.observe t' = .fault ∨ rel s' t')
  visible : ∀ s t, rel s t → m.observe s = a.observe t
  resume : ∀ s t v, rel s t → m.observe s = .returned v → a.handoff t v → m.handoff s v

def ForwardLive : Prop :=
  ∀ c u s, ConnRun p m c u s → p.fair u →
    ∃ t, ConnRun p a c u t ∧ (∀ k, rel (s k) (t k)) ∧ srv t

section
variable {post p m a rel srv} (f : Forward p m a rel)
include f

theorem transfer_call (ok : CallRefines post p a) : CallRefines post p m := fun c u _ _ hr =>
  let rec go {n s} : ConnReach p m c u n s → ∃ t, ConnReach p a c u n t ∧ rel s t
    | .start hu h =>
      let ⟨_, ht, r⟩ := f.initial _ _ h
      ⟨_, .start hu ht, r⟩
    | .next h step =>
      let ⟨_, ht, r⟩ := go h
      let ⟨_, ha, h'⟩ := f.advance h r step
      let hn := .next ht ha
      h'.elim (fun b => (b ▸ (ok _ _ _ _ hn).1).elim) (⟨_, hn, ·⟩)
  let ⟨_, ht, r⟩ := go hr
  let ⟨g, ho⟩ := ok _ _ _ _ ht
  let hv := f.visible _ _ r
  ⟨hv ▸ g, fun v h => f.resume _ _ v r h (ho v (hv.symm.trans h))⟩

theorem transfer_fair_return (fl : ForwardLive p m a rel srv) (fin : ServedReturn p a srv) :
    FairReturn p m := fun _ _ _ r fa =>
  let ⟨_, tr, hr, hs⟩ := fl _ _ _ r fa
  (fin _ _ _ tr fa hs).mono (fun _ => id) fun n ⟨v, hv⟩ =>
    ⟨v, (f.visible _ _ (hr n)).trans hv⟩
end

end

theorem connected_call_and_return {G Q N post p g q n r1 r2 srv}
    (c1 : @Forward C V I G Q p g q r1) (l1 : ForwardLive p g q r1 (fun _ => True))
    (c2 : @Forward _ _ _ _ N p q n r2) (l2 : ForwardLive p q n r2 srv)
    (sN : CallRefines post p n) (fN : ServedReturn p n srv) :
    CallRefines post p g ∧ FairReturn p g :=
  ⟨transfer_call c1 (transfer_call c2 sN),
   transfer_fair_return c1 l1 fun _ _ _ tr fa _ =>
     transfer_fair_return c2 l2 fN _ _ _ tr fa⟩

end

/-! ## Two-Endpoint Replacement -/

def EndpointEq {Q G I O : Type} (qr : Q → I → Q × O) (gl : G → I → G × O)
    (P : I → Prop) (R : G → Q → Prop) : Prop :=
  ∀ g q i, R g q → P i → R (gl g i).1 (qr q i).1 ∧ (gl g i).2 = (qr q i).2

structure TwoEndpointWiring (VI VO BI BO F E : Type) where
  vexInOf : F → E → VI
  bioInOf : F → E → BI
  stepFab : F → E → VO → BO → F → Prop

def coupledStep {V B : Type} {VI VO BI BO F E}
    (w : TwoEndpointWiring VI VO BI BO F E)
    (sV : V → VI → V × VO) (sB : B → BI → B × BO)
    (s : V × B × F) (e : E) (s' : V × B × F) : Prop :=
  let (v', vo) := sV s.1 (w.vexInOf s.2.2 e)
  let (b', bo) := sB s.2.1 (w.bioInOf s.2.2 e)
  s'.1 = v' ∧ s'.2.1 = b' ∧ w.stepFab s.2.2 e vo bo s'.2.2

theorem wireTransfer_of_two_endpoints {QV GV QB GB VI VO BI BO F E}
    (w : TwoEndpointWiring VI VO BI BO F E) (qrV glV qrB glB pV pB rV rB)
    (eV : @EndpointEq QV GV _ _ qrV glV pV rV)
    (eB : @EndpointEq QB GB _ _ qrB glB pB rB)
    {gv gv' qv gb gb' qb f f' e}
    (hV : rV gv qv) (hB : rB gb qb)
    (hpV : pV (w.vexInOf f e)) (hpB : pB (w.bioInOf f e)) :
    coupledStep w glV glB (gv, gb, f) e (gv', gb', f') →
    ∃ a b, coupledStep w qrV qrB (qv, qb, f) e (a, b, f') ∧ rV gv' a ∧ rB gb' b := by
  rintro ⟨rfl, rfl, h⟩
  let ⟨r1, o1⟩ := eV _ _ _ hV hpV
  let ⟨r2, o2⟩ := eB _ _ _ hB hpB
  exact ⟨_, _, ⟨rfl, rfl, o1 ▸ o2 ▸ h⟩, r1, r2⟩

/-! ## `FabricContract` -/

inductive FabricReq where
  | wr (addr data : W) (strb : BitVec 4)
  | rd (addr : W)
  deriving DecidableEq

structure FabricState where
  pendingWr : List (Nat × W × W)
  nextId : Nat
  tainted : Bool
  deriving DecidableEq

namespace FabricContract
variable (fs : FabricState) (a : W)

def hasConflict : Bool :=
  fs.pendingWr.any fun (_, x, _) => x == a

def postWrite (d : W) (s : BitVec 4) : FabricState :=
  { pendingWr := fs.pendingWr ++ [(fs.nextId, a, d)]
    nextId := fs.nextId + 1
    tainted := fs.tainted || ((a &&& 3#32 != 0#32) || (s != 0xF#4) || hasConflict fs a) }

end FabricContract

section
open FabricContract

theorem fabricContract_single_inflight_clean (fs a d)
    (hc : fs.tainted = false) (ha : a &&& 3#32 = 0#32) (hn : hasConflict fs a = false) :
    (postWrite fs a d 0xF#4).tainted = false := by
  simp [postWrite, *]

theorem fabricContract_overlap_taints (fs a x y) :
    (postWrite (postWrite fs a x 0xF#4) a y 0xF#4).tainted = true := by
  simp [postWrite, hasConflict]

end

/-! ## M2 Checksum Gate -/

structure VexCallerView where
  pc : W
  sp : W
  a0 : W
  mem : W → W

def checksum8 (mem : W → W) (o : W) : W :=
  (List.range 8).foldl (fun a i => a + mem (o + .ofNat 32 (4 * i))) 0#32

def listChecksum (xs : List W) : W :=
  xs.foldl (· + ·) 0#32

def BioSpentCut (c : BioCoreState) (s : BioSharedState) (f : FabricState) : Prop :=
  c.pc = 0x30#32 ∧ c.trapped = false ∧ c.pendingWb = none ∧
  s.imems.get 0 = echoImem ∧ f.pendingWr = [] ∧ f.tainted = false

theorem bioSpentCut_preserved (n c s f) (h : BioSpentCut c s f) :
    let (c', s', ok) := runCore0 n c s
    ok = true ∧ c' = c ∧ s' = s ∧ BioSpentCut c' s' f :=
  echo_parked_frame_iter _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 ▸ ⟨rfl, rfl, rfl, h⟩

theorem rogue_pushing_worker_fails_bioSpent (c s f) (hc : c.pc = 0x1c#32) :
    ¬ BioSpentCut c s f :=
  fun ⟨h, _⟩ => by simp [hc] at h

theorem m2_checksum_after_echo_call (v : VexCallerView) (o xs) (hl : xs.length = 8)
    (hp : ∀ i (hi : i < 8), v.mem (o + .ofNat 32 (4 * i)) = xs[i]'(hl ▸ hi))
    (c s f) (h : BioSpentCut c s f) (t) :
    checksum8 v.mem o = listChecksum xs ∧
    let (c', s', ok) := runCore0 t c s
    ok = true ∧ BioSpentCut c' s' f :=
  let ⟨hok, _, _, h'⟩ := bioSpentCut_preserved _ _ _ _ h
  ⟨(List.foldl_map ..).symm.trans <| congrArg listChecksum <|
    List.ext_getElem (by simp [hl]) fun i _ _ => by simpa using hp i (by simp_all),
   hok, h'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
