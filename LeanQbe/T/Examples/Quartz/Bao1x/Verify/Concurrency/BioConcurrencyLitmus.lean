/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.SharedEnv
public import Kraken.RISCV.MmioSem
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge

/-! # Bao1x Concurrency Litmus Suite & Port-Ownership Core -/

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

open Kraken Kraken.RISCV Bio.Verify.BioIsa

@[expose] public section

abbrev W := BitVec 32

def encAddi (d s : Nat) (i : Int) : W :=
  let f (n : Nat) : W := .ofNat _ (n % 32)
  (.ofInt _ i : W) <<< 20 ||| f s <<< 15 ||| f d <<< 7 ||| 0x13

def encBne (s t : Nat) (i : Int) : W :=
  let o : W := .ofInt _ i
  (encAddi 0 s (t % 32) ^^^ 0x1070) |||
  (o &&& 0x1000) <<< 19 ||| (o &&& 0x7E0) <<< 20 ||| (o &&& 0x1E) <<< 7 ||| (o &&& 0x800) >>> 4

def encJal (d : Nat) (i : Int) : W :=
  let o : W := .ofInt _ i
  (o &&& 0x100000) <<< 11 ||| (o &&& 0x7FE) <<< 20 ||| (o &&& 0x800) <<< 9 |||
  (o &&& 0xFF000) ||| (encAddi d 0 0 ^^^ 0x7C)

def loadWordsImem (b : Nat) : List W → Imem
  | [] => {}
  | w :: ws => (loadWordsImem (b + 1) ws).writeWord (.ofNat _ b) w

def Compatible {Req Port : Type} (uses : Req → Port → Prop) (rs : List Req) : Prop :=
  ∀ r ∈ rs, ∀ t ∈ rs, ∀ p, uses r p → uses t p → r = t

structure OwnedSystem {Actor S Req Port : Type}
    (init : S → Prop) (step : S → List Req → S → Prop)
    (who : Req → Actor) (uses : Req → Port → Prop)
    (owner : S → Port → Option Actor)
    (shared : S → Prop) (localInv : Actor → S → Prop) : Prop where
  start  : ∀ s, init s → shared s ∧ ∀ a, localInv a s
  issuer : ∀ s rs s', step s rs s' → shared s →
    ∀ r ∈ rs, localInv (who r) s → ∀ p, uses r p → owner s p = some (who r)
  single : ∀ s rs s', step s rs s' →
    ∀ r ∈ rs, ∀ v ∈ rs, who r = who v → ∀ p, uses r p → uses v p → r = v
  fabric : ∀ s rs s', (shared s ∧ ∀ a, localInv a s) → step s rs s' →
    Compatible uses rs → shared s'
  worker : ∀ a s rs s', (shared s ∧ ∀ b, localInv b s) → step s rs s' →
    Compatible uses rs → localInv a s'

theorem safely_of_owned_ports {A S R P init step who uses owner shared localInv}
    (h : @OwnedSystem A S R P init step who uses owner shared localInv) {s0} (hi : init s0) :
    Safely (fun s Q => ∀ rs s', step s rs s' → Q s')
      (fun s => shared s ∧ ∀ a, localInv a s) s0 :=
  let I s := shared s ∧ ∀ a, localInv a s
  ⟨I, h.start _ hi, fun _ hy => .inr ⟨I, fun _ _ hs =>
    have ho := h.issuer _ _ _ hs hy.1
    have hc _ hr _ hv _ rp vp := h.single _ _ _ hs _ hr _ hv (by grind) _ rp vp
    ⟨h.fabric _ _ _ hy hs hc, fun a => h.worker a _ _ _ hy hs hc⟩, fun _ => id⟩⟩

def mpCore0Words : List W := [encAddi 10 0 42, encAddi 16 10 0]
def mpCore1Words : List W := [encAddi 11 16 0, encAddi 11 11 1]

theorem mp_images_wellFormed :
    checkBioWords mpCore0Words = true ∧ checkBioWords mpCore1Words = true :=
  ⟨rfl, rfl⟩

theorem litmus1_mp_consumer_blocks_empty :
    let s : BioSharedState :=
      { imems := ⟨loadWordsImem 0 mpCore0Words, loadWordsImem 0 mpCore1Words, {}, {}⟩ }
    let r := stepCore 1 {} s {}
    r.1 = {} ∧ r.2.1 = s ∧ r.2.2 = .blocked (.fifoEmpty 0) :=
  ⟨rfl, rfl, rfl⟩

theorem litmus1_mp_real_stepCore :
    let s0 : BioSharedState :=
      { imems := ⟨loadWordsImem 0 mpCore0Words, loadWordsImem 0 mpCore1Words, {}, {}⟩ }
    let (c0, s1, t0) := stepCore 0 {} s0 {}
    let (_, s2, t1) := stepCore 0 c0 s1 {}
    let (c1, s3, t2) := stepCore 1 {} s2 {}
    let (c2, s4, t3) := stepCore 1 c1 s3 {}
    t0 = .stepped ∧ t1 = .stepped ∧ t2 = .stepped ∧ t3 = .stepped ∧
    c2.regs.X11 = 43 ∧ s4.fifos.e0.entries = [] := by
  repeat constructor

def fusedFifoWords : List W := [encAddi 17 16 7]

theorem fusedFifo_wellFormed : checkBioWords fusedFifoWords = true := rfl

theorem litmus2_pendingWb_no_double_pop :
    let (c1, s1, t1) := stepCore 0 {}
      { fifos := ⟨⟨[100, 200], 0⟩, ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9], 0⟩, {}, {}⟩
        imems := ⟨loadWordsImem 0 fusedFifoWords, {}, {}, {}⟩ } {}
    let (c2, s2, t2) := stepCore 0 c1 s1 {}
    let (_, f) := s2.fifos.e1.pop
    let (c3, s3, t3) := stepCore 0 c2 { s2 with fifos := s2.fifos.set 1 f } {}
    t1 = .blockedWriteback (.fifoFull 1) ∧ c1.pc = 0 ∧ c1.pendingWb = some ⟨.x17, 107, 4⟩ ∧
    s1.fifos.e0.entries = [200] ∧ t2 = .blocked (.fifoFull 1) ∧ s2.fifos.e0.entries = [200] ∧
    t3 = .stepped ∧ c3.pc = 4 ∧ c3.pendingWb = none ∧ s3.fifos.e0.entries = [200] ∧
    s3.fifos.e1.entries = [2, 3, 4, 5, 6, 7, 8, 9, 107] := by
  repeat constructor

def waitEvtWords : List W := [encAddi 10 30 0]

theorem litmus3a_stale_1bit_barrier_does_not_block :
    let (c, _, t) := stepCore 1 { eventMask := 2 }
      { eventBits := 2, imems := ⟨{}, loadWordsImem 0 waitEvtWords, {}, {}⟩ } {}
    t = .stepped ∧ c.pc = 4 :=
  ⟨rfl, rfl⟩

theorem litmus3b_2bit_alternating_barrier_blocks_then_wakes :
    let s : BioSharedState :=
      { eventBits := 2, imems := ⟨{}, loadWordsImem 0 waitEvtWords, {}, {}⟩ }
    let c : BioCoreState := { eventMask := 4 }
    (stepCore 1 c s {}).2.2 = .blocked .event ∧
    (stepCore 1 c { s with eventBits := 6 } {}).2.2 = .stepped :=
  ⟨rfl, rfl⟩

structure AltBarrierState where
  cRound : Nat
  wRound : Nat
  bit0   : Bool
  bit1   : Bool

def AltBarrierInv (N : Nat) (s : AltBarrierState) : Prop :=
  s.cRound ≤ N ∧ s.wRound ≤ s.cRound ∧ s.cRound ≤ s.wRound + 1 ∧
  (s.cRound = s.wRound + 1 →
    (if s.wRound % 2 = 0 then s.bit0 = true ∧ s.bit1 = false
     else s.bit1 = true ∧ s.bit0 = false)) ∧
  (s.cRound = s.wRound →
    (if s.wRound % 2 = 0 then s.bit0 = false else s.bit1 = false))

inductive AltBarrierStep (N : Nat) : AltBarrierState → AltBarrierState → Prop where
  | stutter {s} : AltBarrierStep N s s
  | coordFinish {s} (hlt : s.cRound < N) (hsync : s.cRound = s.wRound) :
      AltBarrierStep N s
        { s with
          cRound := s.cRound + 1
          bit0 := if s.cRound % 2 = 0 then true else false
          bit1 := if s.cRound % 2 = 0 then false else true }
  | workerWake {s} (hlt : s.wRound < N)
      (hbit : if s.wRound % 2 = 0 then s.bit0 = true else s.bit1 = true) :
      AltBarrierStep N s { s with wRound := s.wRound + 1 }

theorem altBarrier_inv_preserve (N s s')
    (hi : AltBarrierInv N s) (hs : AltBarrierStep N s s') : AltBarrierInv N s' := by
  cases hs <;> grind [AltBarrierInv]

theorem altBarrier_safely (N : Nat) :
    Safely (fun s R => ∀ s', AltBarrierStep N s s' → R s')
      (fun s => s.wRound ≤ s.cRound ∧ s.cRound ≤ s.wRound + 1) ⟨0, 0, false, false⟩ :=
  ⟨AltBarrierInv N, by simp [AltBarrierInv],
    fun _ h => .inr ⟨_, (altBarrier_inv_preserve N _ · h), fun _ => id⟩⟩

def altBarrierRank (N : Nat) (s : AltBarrierState) : Nat :=
  (N - s.cRound) + (N - s.wRound)

theorem altBarrier_rank_mono (N s s')
    (_ : AltBarrierInv N s) (hs : AltBarrierStep N s s') :
    altBarrierRank N s' ≤ altBarrierRank N s := by
  cases hs <;> grind [altBarrierRank]

theorem altBarrier_fair_terminates (N) (tr : Nat → AltBarrierState)
    (hi : ∀ i, AltBarrierInv N (tr i))
    (hs : ∀ i, AltBarrierStep N (tr i) (tr (i + 1)))
    (hf : WeakFairOn
      (fun i => 0 < altBarrierRank N (tr i))
      (fun i => altBarrierRank N (tr (i + 1)) < altBarrierRank N (tr i))) :
    LeadsTo (fun _ => True) (fun i => (tr i).cRound = N ∧ (tr i).wRound = N) :=
  (leadsTo_rank_zero_of_wf1 _ (fun i => altBarrier_rank_mono N _ _ (hi i) (hs i)) hf).mono
    (fun _ => id) fun i _ => by
      have ⟨_, _, _⟩ := hi i
      grind [altBarrierRank]

def noUndefined {Data : Type} {addrW : Nat} : Kraken.Effects Data addrW → Prop
  | .nonmem_load _ _ _ k => ∀ v m, noUndefined (k v m)
  | .nonmem_store _ _ _ k => ∀ m, noUndefined (k m)
  | @Kraken.Effects.undefined _ _ _ _ _ => False
  | .require_read_access _ k | .require_write_access _ k | .require_exec_access _ k =>
    noUndefined (k ())
  | _ => True

def vexMmioSharedEnv (e : MmioEnv 32) (t : Nat) : SharedEnv (MemReq 32) MemReq.Reply :=
  .ofTotal (List (MmioEvent 32)) (fun _ _ => True)
    (fun
      | .load a b, l, v, l' => v = e.mmioRead t a b ∧ l' = .read a (v.zeroExtend _) b :: l
      | .store a (bits := b) v, l, (), l' => l' = .write a (v.zeroExtend _) b :: l)
    fun
      | .load a b, _, _ => ⟨e.mmioRead t a b, _, rfl, rfl⟩
      | .store _ _, _, _ => ⟨(), _, rfl⟩

private theorem ofBytes_zeroExtend (w : Nat) (bs : List UInt8) :
    (BitVec.ofBytes (bs.length * 8) bs).zeroExtend w = BitVec.ofBytes w bs := by
  unfold BitVec.ofBytes BitVec.zeroExtend
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hge := Int.ofBytes_ge_zero bs
  have hlt : Int.ofBytes bs < (2 : Int) ^ (bs.length * 8) := by
    have h := Int.ofBytes_lt bs
    have hp : (256 : Int) ^ bs.length = (2 : Int) ^ (bs.length * 8) := by
      rw [show (256 : Int) = 2 ^ 8 by decide, ← Int.pow_mul, Nat.mul_comm]
    omega
  have hcast : ∀ k : Nat, ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]; rfl
  rw [hcast, hcast, Int.emod_eq_of_lt hge hlt]
  have hpos : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
  have hge2 : 0 ≤ Int.ofBytes bs % (2 : Int) ^ w := Int.emod_nonneg _ (by omega)
  have hmod : (((Int.ofBytes bs).toNat % 2 ^ w : Nat) : Int) = Int.ofBytes bs % (2 : Int) ^ w := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hge, hcast]
  omega

theorem evalEffectsMmio_of_allEnv (p v o t u) {e : RISCV.Effects 32} {post} (l)
    (he : e.AllEnv (vexMmioSharedEnv v t) l post) (hd : noUndefined e) :
    ∃ s' l', evalEffectsMmio p v o t l e u = some (s', l') ∧ post s' l' := by
  induction e generalizing l with
  | done s => exact ⟨s, l, rfl, he⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () l he hd
  | nonmem_load d _ _ _ ih => exact ih _ d _ ((he.2 _ rfl).2 ⟨⟩ _ _ ⟨rfl, rfl⟩) (hd _ _)
  | nonmem_store d _ bs _ ih =>
    have hstep := (he.2 _ rfl).2 ⟨⟩ () _ rfl
    rw [ofBytes_zeroExtend] at hstep
    exact ih d _ hstep (hd _)
  | _ => contradiction

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
