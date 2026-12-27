/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.KahnExec

/-!
# Global FIFO Streams, Skeleton Match & `hAtClk0` Bridge (`X25519_3Bio.KahnStream`)

Defines the exact 4-channel global FIFO stream for `FullExecData`, proves the generic
`evsToSpec` + `evsNl` → `TraceMatchesSpec` bridge, proves skeleton equality for all 3 cores,
and discharges `hAtClk0` (all 4 FIFOs empty and C1/C2 in their `clk0`-independent startup
prefixes at C0's `idxClk0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Global 4-FIFO Stream Definitions -/

/-- Rotate an 8-word list to `[w7, w0, w1, w2, w3, w4, w5, w6]`. -/
noncomputable def rot7Get (ws : List (BitVec 32)) (j : Nat) : BitVec 32 :=
  if j = 0 then ws.getD 7 0#32 else ws.getD (j - 1) 0#32

/-- Global FIFO 0 word stream (`kW`, 255 ladder rounds, final swap `x3W`, `gW`, 20 SG rounds,
`zInv`, C2 ack `0#32`). -/
noncomputable def fifo0Word (kW : List (BitVec 32)) (d : FullExecData) (i : Nat) : BitVec 32 :=
  if i < 8 then kW.getD i 0#32
  else if h1 : i < 4088 then
    let r := (i - 8) / 16
    let j := (i - 8) % 16
    let rd := d.rds ⟨r, by omega⟩
    if j < 8 then rd.x3W.getD j 0#32 else rot7Get rd.z2New (j - 8)
  else if i < 4096 then d.sgFin.x3W.getD (i - 4088) 0#32
  else if i < 4104 then d.sgFin.gW.getD (i - 4096) 0#32
  else if h2 : i < 4180 then
    let s := d.sgFin.sgFull ⟨(i - 4104) / 4, by omega⟩
    match (i - 4104) % 4 with
    | 0 => s.u | 1 => s.v | 2 => s.q | _ => s.r
  else if i = 4180 then d.sgFin.uLast
  else if i = 4181 then d.sgFin.vLast
  else if i < 4190 then d.sgFin.zInv.getD (i - 4182) 0#32
  else 0#32

/-- Global FIFO 1 word stream (`uW`, `x1W`, 255 ladder rounds, final swap `mask + x2W`, `g0`,
19 SG rounds `(f0', g0')`). -/
noncomputable def fifo1Word (uW : List (BitVec 32)) (d : FullExecData) (i : Nat) : BitVec 32 :=
  if i < 8 then uW.getD i 0#32
  else if i < 16 then d.x1W.getD (i - 8) 0#32
  else if h1 : i < 6391 then
    let r := (i - 16) / 25
    let j := (i - 16) % 25
    let rd := d.rds ⟨r, by omega⟩
    if j = 0 then rd.mask
    else if j < 9 then rd.x2W.getD (j - 1) 0#32
    else if j < 17 then rd.aW.getD (j - 9) 0#32
    else rd.t2W.getD (j - 17) 0#32
  else if i = 6391 then d.sgFin.finalMask
  else if i < 6400 then d.sgFin.x2W.getD (i - 6392) 0#32
  else if i = 6400 then d.sgFin.gW.getD 0 0#32
  else if h2 : i < 6439 then
    let s := d.sgFin.sgFull ⟨(i - 6401) / 2, by omega⟩
    if (i - 6401) % 2 = 0 then s.f0' else s.g0'
  else 0#32

/-- Global FIFO 2 word stream (`x1W`, 255 ladder rounds, final swap `mask + z2Fin`, 20 SG rounds,
`fSign`, `outW`, final canonical 8-word `outCanon` at `8519..8526`). -/
noncomputable def fifo2Word (d : FullExecData) (i : Nat) : BitVec 32 :=
  if i < 8 then d.x1W.getD i 0#32
  else if h1 : i < 8423 then
    let r := (i - 8) / 33
    let j := (i - 8) % 33
    let rd := d.rds ⟨r, by omega⟩
    if j = 0 then rd.mask
    else if j < 9 then rd.x3New.getD (j - 1) 0#32
    else if j < 17 then rot7Get rd.z2W (j - 9)
    else if j < 25 then rd.bW.getD (j - 17) 0#32
    else rot7Get rd.daW (j - 25)
  else if i = 8423 then d.sgFin.finalMask
  else if i < 8432 then d.sgFin.z2Fin.getD (i - 8424) 0#32
  else if h2 : i < 8508 then
    let s := d.sgFin.sgFull ⟨(i - 8432) / 4, by omega⟩
    match (i - 8432) % 4 with
    | 0 => s.u | 1 => s.v | 2 => s.q | _ => s.r
  else if i = 8508 then d.sgFin.uLast
  else if i = 8509 then d.sgFin.vLast
  else if i = 8510 then d.sgFin.fSign
  else if i < 8519 then d.sgFin.outW.getD (i - 8511) 0#32
  else if i < 8527 then d.sgFin.outCanon.getD (i - 8519) 0#32
  else 0#32

/-- Global FIFO 3 word stream (255 ladder rounds `z3 + cb + eW`, final swap `z3W`, and final
cycle count word at `6128`). -/
noncomputable def fifo3Word (clk0 clk1 : BitVec 30) (d : FullExecData) (i : Nat) : BitVec 32 :=
  if h1 : i < 6120 then
    let r := i / 24
    let j := i % 24
    let rd := d.rds ⟨r, by omega⟩
    if j < 8 then rot7Get rd.z3W j
    else if j < 16 then rot7Get rd.cbW (j - 8)
    else rd.eW.getD (j - 16) 0#32
  else if i < 6128 then d.sgFin.z3W.getD (i - 6120) 0#32
  else (((0#2 ++ clk1) - (0#2 ++ clk0)) <<< 2).ushiftRight 2

/-- Unified 4-FIFO global word stream from `(kW, uW, clk0, clk1, d)`. -/
noncomputable def dataStream (kW uW : List (BitVec 32)) (clk0 clk1 : BitVec 30)
    (d : FullExecData) (f : FifoId) (i : Nat) : BitVec 32 :=
  match f.val with
  | 0 => fifo0Word kW d i
  | 1 => fifo1Word uW d i
  | 2 => fifo2Word d i
  | _ => fifo3Word clk0 clk1 d i

/-! ## 2. Non-Local Event Filter & `TraceMatchesSpec` Bridge -/

/-- Filter concrete events to non-local `CommEvent`s. -/
noncomputable def evsNl (evs : List (BitVec 32 × CommEvent)) : List CommEvent :=
  (evs.map Prod.snd).filter fun e => evToTag e != .local

/-- Non-local event payload check at non-local index `k` on core `cid`. -/
def NlEvOk (stream : FifoId → Nat → BitVec 32) (clk0 clk1 : BitVec 30)
    (cid : Fin 3) (k : Nat) : CommEvent → Prop
  | .local => True
  | .push f v => v = stream f (nlPushIdx cid f k)
  | .pop f v => v = stream f (nlPopIdx cid f k)
  | .setEv m => m = bitMask24 (mask24ToFin3 m)
  | .clrEv m => m = bitMask24 (mask24ToFin3 m)
  | .waitEv m obs => m = bitMask32 (mask32ToFin3 m) ∧ obs = (nlWaitObs cid k).zeroExtend 32
  | .readClk c => cid.val = 0 ∧ c = if k = 17 then clk0 else clk1
  | .halt => True

/-- Segment-wise non-local payload predicate starting at index `base`. -/
def NlSegOk (P : Nat → CommEvent → Prop) (base : Nat) (l : List CommEvent) : Prop :=
  ∀ (j : Nat) (hj : j < l.length), P (base + j) (l[j]'hj)

end

public section

theorem dataStream_init0 {kW uW : List (BitVec 32)} (clk0 clk1 : BitVec 30) (d : FullExecData)
    (hk : kW.length = 8) :
    streamSlice (dataStream kW uW clk0 clk1 d 0) 0 8 = kW := by
  apply List.ext_getElem
  · simp [streamSlice, hk]
  · intro i h1 h2
    simp only [streamSlice, List.getElem_ofFn, Nat.zero_add]
    change fifo0Word kW d i = kW[i]'h2
    unfold fifo0Word
    have hi : i < 8 := by omega
    simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

theorem dataStream_init1 {kW uW : List (BitVec 32)} (clk0 clk1 : BitVec 30) (d : FullExecData)
    (hu : uW.length = 8) :
    streamSlice (dataStream kW uW clk0 clk1 d 1) 0 8 = uW := by
  apply List.ext_getElem
  · simp [streamSlice, hu]
  · intro i h1 h2
    simp only [streamSlice, List.getElem_ofFn, Nat.zero_add]
    change fifo1Word uW d i = uW[i]'h2
    unfold fifo1Word
    have hi : i < 8 := by omega
    simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

theorem dataStream_clk1_indep (kW uW : List (BitVec 32)) (clk0 clk1 clk1' : BitVec 30)
    (d : FullExecData) (f : FifoId) (i : Nat) (h : f = 3 → i < 6128) :
    dataStream kW uW clk0 clk1 d f i = dataStream kW uW clk0 clk1' d f i := by
  rcases f with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 => rfl
  | 3 =>
    have hlt : i < 6128 := h rfl
    change fifo3Word clk0 clk1 d i = fifo3Word clk0 clk1' d i
    unfold fifo3Word
    by_cases h1 : i < 6120
    · simp only [h1, ↓reduceDIte]
    · simp only [h1, ↓reduceDIte, hlt, ↓reduceIte]
  | _ + 4 => omega

theorem dataStream_out (kW uW : List (BitVec 32)) (clk0 clk1 : BitVec 30) (d : FullExecData)
    (hlen : d.sgFin.outCanon.length = 8) :
    streamSlice (dataStream kW uW clk0 clk1 d 2) 8519 (8519 + 8) = d.sgFin.outCanon := by
  apply List.ext_getElem
  · simp [streamSlice, hlen]
  · intro i h1 h2
    simp only [streamSlice, List.getElem_ofFn]
    change fifo2Word d (8519 + i) = d.sgFin.outCanon[i]'h2
    unfold fifo2Word
    have hi : i < 8 := by omega
    have hlo : ¬(8519 + i < 8) ∧ ¬(8519 + i < 8423) ∧ ¬(8519 + i = 8423) ∧
        ¬(8519 + i < 8432) ∧ ¬(8519 + i < 8508) ∧ ¬(8519 + i = 8508) ∧
        ¬(8519 + i = 8509) ∧ ¬(8519 + i = 8510) ∧ ¬(8519 + i < 8519) ∧
        8519 + i < 8527 := by omega
    simp only [hlo, ↓reduceIte, ↓reduceDIte, show 8519 + i - 8519 = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem evsNl_append (a b : List (BitVec 32 × CommEvent)) :
    evsNl (a ++ b) = evsNl a ++ evsNl b := by
  simp [evsNl, List.map_append, List.filter_append]

theorem evsNl_flatten (bs : List (List (BitVec 32 × CommEvent))) :
    evsNl bs.flatten = (bs.map evsNl).flatten := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [List.flatten_cons, evsNl_append, ih]

theorem evsNl_of_allLocal {evs : List (BitVec 32 × CommEvent)} (h : AllLocalEvs evs) :
    evsNl evs = [] := by
  unfold evsNl
  rw [List.filter_eq_nil_iff]
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  rw [h p hp]
  decide

theorem nlSegOk_nil (P : Nat → CommEvent → Prop) (base : Nat) :
    NlSegOk P base [] ↔ True :=
  ⟨fun _ => trivial, fun _ _ hj => by simp at hj⟩

theorem nlSegOk_cons (P : Nat → CommEvent → Prop) (base : Nat) (e : CommEvent)
    (rest : List CommEvent) :
    NlSegOk P base (e :: rest) ↔ P base e ∧ NlSegOk P (base + 1) rest := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), fun j hj => ?_⟩
    have := h (j + 1) (Nat.succ_lt_succ hj)
    simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using this
  · rintro ⟨h0, hr⟩ j hj
    cases j with
    | zero => simpa using h0
    | succ k =>
      have := hr k (Nat.lt_of_succ_lt_succ hj)
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using this

theorem nlSegOk_getElem {P : Nat → CommEvent → Prop} {base : Nat} {l : List CommEvent}
    (h : NlSegOk P base l) : ∀ (j : Nat) (hj : j < l.length), P (base + j) (l[j]'hj) := h

theorem nlSegOk_append {P : Nat → CommEvent → Prop} {base : Nat} {a b : List CommEvent}
    (ha : NlSegOk P base a) (hb : NlSegOk P (base + a.length) b) : NlSegOk P base (a ++ b) := by
  intro j hj
  by_cases hlt : j < a.length
  · rw [List.getElem_append_left hlt]
    exact ha j hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hlt2 : j - a.length < b.length := by
      rw [List.length_append] at hj
      omega
    have hEq : base + a.length + (j - a.length) = base + j := by omega
    simpa only [hEq] using hb (j - a.length) hlt2

theorem nlSegOk_flatten_ofFn {P : Nat → CommEvent → Prop} {base n L : Nat}
    (f : Fin n → List CommEvent) (hlen : ∀ i, (f i).length = L)
    (hseg : ∀ i, NlSegOk P (base + i.val * L) (f i)) :
    NlSegOk P base (List.ofFn f).flatten := by
  induction n generalizing base with
  | zero =>
    intro j hj
    simp at hj
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine nlSegOk_append (by simpa using hseg ⟨0, Nat.zero_lt_succ m⟩) ?_
    rw [hlen 0]
    refine ih (fun i => f i.succ) (fun i => hlen i.succ) fun i => ?_
    have h := hseg i.succ
    have hEq : base + L + i.val * L = base + (i.val + 1) * L := by
      rw [Nat.succ_mul]
      omega
    simpa only [Fin.val_succ, hEq] using h

private theorem filter_getElem_of_pred {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), p (l[i]'hi) = true →
      ∃ hlt : ((l.take i).filter p).length < (l.filter p).length,
        (l.filter p)[((l.take i).filter p).length]'hlt = l[i]'hi
  | [], _, hi, _ => by simp at hi
  | a :: rest, 0, _, hp => by
    simp only [List.take_zero, List.filter_nil, List.length_nil, List.getElem_cons_zero] at hp ⊢
    simp only [List.filter_cons, hp, ↓reduceIte]
    exact ⟨Nat.zero_lt_succ _, rfl⟩
  | a :: rest, i + 1, hi, hp => by
    simp only [List.getElem_cons_succ] at hp ⊢
    obtain ⟨hlt, heq⟩ := filter_getElem_of_pred p rest i (Nat.lt_of_succ_lt_succ hi) hp
    simp only [List.take_succ_cons, List.filter_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, List.length_cons]
      exact ⟨Nat.succ_lt_succ hlt, heq⟩
    · simp [hpa]
      exact ⟨hlt, heq⟩

private theorem evsNl_eq_of_tags {evs : List (BitVec 32 × CommEvent)} {i : Nat}
    (hi : i < evs.length) (hne : evToTag (evs[i]'hi).2 ≠ .local) :
    let tags := evs.map fun e => evToTag e.2
    ∃ hlt : nonLocBefore tags i < (evsNl evs).length,
      (evsNl evs)[nonLocBefore tags i]'hlt = (evs[i]'hi).2 := by
  have hmap : ∀ l : List (BitVec 32 × CommEvent),
      (nonLoc (l.map fun e => evToTag e.2)).length = (evsNl l).length := fun l => by
    unfold nonLoc evsNl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.filter_cons]
      cases h : (evToTag p.2 != CommTag.local) <;> simp [ih]
  have hpre : nonLocBefore (evs.map fun e => evToTag e.2) i =
      (((evs.map Prod.snd).take i).filter fun e => evToTag e != .local).length := by
    have htake : (evs.map fun e => evToTag e.2).take i =
        (evs.take i).map fun e => evToTag e.2 := (List.map_take ..).symm
    have htake2 : (evs.map Prod.snd).take i = (evs.take i).map Prod.snd := (List.map_take ..).symm
    unfold nonLocBefore
    rw [htake, htake2, hmap (evs.take i)]
    rfl
  have hp : (evToTag ((evs.map Prod.snd)[i]'(by simpa using hi)) != CommTag.local) = true := by
    simp only [List.getElem_map, bne_iff_ne]
    exact hne
  obtain ⟨hlt, heq⟩ := filter_getElem_of_pred (fun e => evToTag e != .local) (evs.map Prod.snd)
    i (by simpa using hi) hp
  refine ⟨by rw [hpre]; exact hlt, ?_⟩
  simp only [evsNl, hpre]
  rw [heq, List.getElem_map]

private theorem ev_eq_local_of_tag {e : CommEvent} (h : evToTag e = .local) : e = .local := by
  cases e <;> simp [evToTag] at h ⊢

theorem nonLocBefore_c0_clk0 : nonLocBefore c0Tags c0RefStageA.length = 17 := by
  have h1 : c0Tags = (c0RefStageA.map fun e => evToTag e.2) ++
      ((c0RefStageB ++ c0RefStageC).map fun e => evToTag e.2) := by
    unfold c0Tags c0RefAll
    rw [List.append_assoc, List.map_append]
  have h2 : c0Tags.take c0RefStageA.length = c0RefStageA.map fun e => evToTag e.2 := by
    rw [h1, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  unfold nonLocBefore
  rw [h2]
  change (evsNonLoc c0RefStageA).length = 17
  have hA : evsNonLoc c0RefStageA = c0NlStageA := rfl
  rw [hA]
  rfl

theorem nonLocBefore_c0_clk1_eq :
    nonLocBefore c0Tags (c0RefStageA.length + c0RefStageB.length) = 15494 := by
  have h1 : c0Tags = ((c0RefStageA ++ c0RefStageB).map fun e => evToTag e.2) ++
      (c0RefStageC.map fun e => evToTag e.2) := by
    unfold c0Tags c0RefAll
    rw [List.map_append]
  have hlen : ((c0RefStageA ++ c0RefStageB).map fun e => evToTag e.2).length =
      c0RefStageA.length + c0RefStageB.length := by simp
  have hAll : nonLoc c0Tags =
      nonLoc ((c0RefStageA ++ c0RefStageB).map fun e => evToTag e.2) ++ c0NlStageC := by
    rw [h1, nonLoc_append]
    rfl
  have hTake : c0Tags.take (c0RefStageA.length + c0RefStageB.length) =
      (c0RefStageA ++ c0RefStageB).map fun e => evToTag e.2 := by
    rw [h1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hLenAll := congrArg List.length (nonLoc_c0Tags.symm.trans hAll)
  rw [c0NlAll_len, List.length_append] at hLenAll
  have hcLen : c0NlStageC.length = 3 := rfl
  unfold nonLocBefore
  rw [hTake]
  omega

/-- Generic bridge: `evsToSpec` match + `NlSegOk` yields full `TraceMatchesSpec` for `cid`. -/
theorem traceMatchesSpec_of_spec_and_nl (stream : FifoId → Nat → BitVec 32)
    (clk0 clk1 : BitVec 30) (cid : Fin 3)
    (evs : List (BitVec 32 × CommEvent))
    (hSpec : evsToSpec evs = evsToSpec
      (match cid.val with | 0 => c0RefAll | 1 => c1RefAll | _ => c2RefAll))
    (hNl : NlSegOk (NlEvOk stream clk0 clk1 cid) 0 (evsNl evs)) :
    TraceMatchesSpec x25519StaticKahn3 stream clk0 clk1 cid
      (match cid.val with | 0 => c0Pcs | 1 => c1Pcs | _ => c2Pcs)
      (match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags) evs := by
  have hAux : ∀ (ref : List (BitVec 32 × CommEvent))
      (hTags : (match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags) =
        ref.map fun e => evToTag e.2)
      (hTags0 : cid = 0 → ref.map (fun e => evToTag e.2) = c0Tags),
      evsToSpec evs = evsToSpec ref →
      TraceMatchesSpec x25519StaticKahn3 stream clk0 clk1 cid (ref.map Prod.fst)
        (ref.map fun e => evToTag e.2) evs := by
    intro ref hTags hTags0 hSp
    have hLenEvs : evs.length = ref.length := by
      have := congrArg List.length hSp
      simpa [evsToSpec] using this
    have hLenTags : evs.length = (ref.map fun e => evToTag e.2).length := by
      rw [List.length_map, hLenEvs]
    have hTagsEvs : (evs.map fun e => evToTag e.2) = ref.map fun e => evToTag e.2 := by
      have h2 := congrArg (List.map Prod.snd) hSp
      simpa [evsToSpec, List.map_map, Function.comp_def] using h2
    refine ⟨hLenTags, fun i hi hp he => ?_⟩
    have hEntry : (evsToSpec evs)[i]'(by simpa [evsToSpec] using he) =
        (evsToSpec ref)[i]'(by simpa [evsToSpec, hLenEvs] using he) := by
      simp only [hSp]
    simp only [evsToSpec, List.getElem_map, Prod.mk.injEq] at hEntry
    have hPc : (evs[i]'he).1 = (ref.map Prod.fst)[i]'hp := by
      rw [List.getElem_map]
      exact hEntry.1
    have hTag : evToTag (evs[i]'he).2 = (ref.map fun e => evToTag e.2)[i]'hi := by
      rw [List.getElem_map]
      exact hEntry.2
    refine ⟨hPc, ?_⟩
    by_cases hloc : evToTag (evs[i]'he).2 = .local
    · have heL := ev_eq_local_of_tag hloc
      rw [← hTag, hloc, heL]
      trivial
    · obtain ⟨hlt, hget⟩ := evsNl_eq_of_tags he hloc
      have hok := nlSegOk_getElem hNl _ hlt
      rw [Nat.zero_add, hget, hTagsEvs, ← hTags] at hok
      rw [← hTag]
      cases hev : (evs[i]'he).2 with
      | «local» =>
        rw [hev] at hloc
        exact absurd rfl hloc
      | push f v =>
        rw [hev] at hok
        exact ⟨rfl, hok⟩
      | pop f v =>
        rw [hev] at hok
        exact ⟨rfl, hok⟩
      | setEv m =>
        rw [hev] at hok
        exact hok
      | clrEv m =>
        rw [hev] at hok
        exact hok
      | waitEv m obs =>
        rw [hev] at hok
        exact hok
      | readClk c =>
        rw [hev] at hok
        have hcid0 : cid = 0 := Fin.ext hok.1
        subst hcid0
        have hT0 := hTags0 rfl
        have hi0 : i < c0Tags.length := hT0 ▸ hi
        have htag0 : c0Tags[i]'hi0 = .readClk := by
          have h1 : (ref.map fun e => evToTag e.2)[i]'hi = .readClk := by
            rw [← hTag, hev]
            rfl
          have h2 : c0Tags[i]'hi0 = (ref.map fun e => evToTag e.2)[i]'hi := by
            simp only [← hT0]
          exact h2.trans h1
        have hCases := x25519StaticKahn3_hNoOtherClk0 i hi0 htag0
        rcases hCases with hEq | hEq
        · have hok' := hok.2
          change c = if nonLocBefore c0Tags i = 17 then clk0 else clk1 at hok'
          rw [hEq, nonLocBefore_c0_clk0] at hok'
          change c = if i = c0RefStageA.length then clk0 else clk1
          rw [hEq]
          simpa using hok'
        · have hok' := hok.2
          change c = if nonLocBefore c0Tags i = 17 then clk0 else clk1 at hok'
          rw [hEq, nonLocBefore_c0_clk1_eq] at hok'
          have hne : c0RefStageA.length + c0RefStageB.length ≠ c0RefStageA.length := by
            have := x25519StaticKahn3_hClkLt0
            have := x25519StaticKahn3_hClkLt1
            omega
          change c = if i = c0RefStageA.length then clk0 else clk1
          rw [hEq, ite_eq_right]
          · simpa using hok'
          · exact fun hc => absurd hc hne
      | halt => trivial
  rcases cid with ⟨_ | _ | _ | _, hc⟩
  · exact hAux c0RefAll rfl (fun _ => rfl) hSpec
  · exact hAux c1RefAll rfl (fun h => by cases h) hSpec
  · exact hAux c2RefAll rfl (fun h => by cases h) hSpec
  · omega

/-! ## 3. Skeleton Match (`evsToSpec`) for Cores `0, 1, 2` -/

theorem evsToSpec_append (a b : List (BitVec 32 × CommEvent)) :
    evsToSpec (a ++ b) = evsToSpec a ++ evsToSpec b := by
  simp [evsToSpec, List.map_append]

theorem evsToSpec_flatten (bs : List (List (BitVec 32 × CommEvent))) :
    evsToSpec bs.flatten = (bs.map evsToSpec).flatten := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [List.flatten_cons, evsToSpec_append, ih]

private theorem evsToSpec_list8_map {f : BitVec 32 → List (BitVec 32 × CommEvent)}
    (hf : ∀ x y, evsToSpec (f x) = evsToSpec (f y))
    (g : List (BitVec 32) → List (BitVec 32 × CommEvent))
    (hNil : g [] = []) (hCons : ∀ w ws, g (w :: ws) = f w ++ g ws)
    {a b : List (BitVec 32)} (ha : a.length = b.length) :
    evsToSpec (g a) = evsToSpec (g b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rw [hNil]
    | cons _ _ => simp at ha
  | cons x xs ih =>
    cases b with
    | nil => simp at ha
    | cons y ys =>
      rw [hCons, hCons, evsToSpec_append, evsToSpec_append, hf x y, ih (Nat.succ.inj ha)]

private theorem evsToSpec_list2_map {f : BitVec 32 → BitVec 32 → List (BitVec 32 × CommEvent)}
    (hf : ∀ x1 y1 x2 y2, evsToSpec (f x1 y1) = evsToSpec (f x2 y2))
    (g : List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × CommEvent))
    (hNil : ∀ b, g [] b = []) (hCons : ∀ x xs y ys, g (x :: xs) (y :: ys) = f x y ++ g xs ys)
    {a1 b1 a2 b2 : List (BitVec 32)} (h1 : a1.length = b1.length) (h2 : a1.length = a2.length)
    (h3 : a2.length = b2.length) :
    evsToSpec (g a1 b1) = evsToSpec (g a2 b2) := by
  induction a1 generalizing b1 a2 b2 with
  | nil =>
    cases a2 with
    | nil => rw [hNil, hNil]
    | cons _ _ => simp at h2
  | cons x1 xs1 ih =>
    rcases b1 with _ | ⟨y1, ys1⟩
    · simp at h1
    rcases a2 with _ | ⟨x2, xs2⟩
    · simp at h2
    rcases b2 with _ | ⟨y2, ys2⟩
    · simp at h3
    rw [hCons, hCons, evsToSpec_append, evsToSpec_append, hf x1 y1 x2 y2,
      ih (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)]

theorem c0StageAEvs_spec {kW uW : List (BitVec 32)} (hk : kW.length = 8) (hu : uW.length = 8) :
    evsToSpec (c0StageAEvs kW uW) = evsToSpec c0RefStageA := by
  unfold c0RefStageA c0StageAEvs
  simp only [evsToSpec_append]
  congr 2
  exact evsToSpec_list2_map (f := fun k u => [(0x0b60#32, .pop 0 k), (0x0b62#32, .local),
    (0x0b64#32, .pop 1 u), (0x0b66#32, .local), (0x0b68#32, .local), (0x0b6a#32, .local),
    (0x0b6c#32, .local)]) (fun _ _ _ _ => rfl) c0PopKuLoopEvs (fun _ => rfl) (fun _ _ _ _ => rfl)
    (hk.trans hu.symm) (hk.trans (by rfl)) rfl

theorem c0StageAEvs_len {kW uW : List (BitVec 32)} (hk : kW.length = 8) (hu : uW.length = 8) :
    (c0StageAEvs kW uW).length = c0RefStageA.length := by
  have := congrArg List.length (c0StageAEvs_spec hk hu)
  simpa [evsToSpec] using this

theorem c0StageBEvsOf_spec (clk0 : BitVec 30) (d : FullExecData)
    (hx1 : d.x1W.length = 8)
    (hrds : ∀ i : Fin 255, (d.rds i).x2W.length = 8 ∧ (d.rds i).x3W.length = 8)
    (hsx2 : d.sgFin.x2W.length = 8) (hsx3 : d.sgFin.x3W.length = 8)
    (hsg : d.sgFin.gW.length = 8) (hsz : d.sgFin.zInv.length = 8)
    (hso : d.sgFin.outW.length = 8) :
    evsToSpec (c0StageBEvsOf clk0 d) = evsToSpec c0RefStageB := by
  have hBcast : evsToSpec (c0BcastX1LoopEvs d.x1W) = evsToSpec (c0BcastX1LoopEvs z8) :=
    evsToSpec_list8_map (f := fun w => [(0x0b96#32, .local), (0x0b98#32, .push 1 w),
      (0x0b9a#32, .push 2 w), (0x0b9c#32, .local), (0x0b9e#32, .local), (0x0ba0#32, .local)])
      (fun _ _ => rfl) c0BcastX1LoopEvs rfl (fun _ _ => rfl) (hx1.trans rfl)
  have hInit : evsToSpec (c0StageBInitEvs clk0 d.x1W) = evsToSpec c0RefStageBInit := by
    unfold c0RefStageBInit c0StageBInitEvs
    simp only [evsToSpec_append, hBcast]
    rfl
  have hP0 : ∀ {a b : List (BitVec 32)}, a.length = 8 → b.length = 8 →
      evsToSpec (c0P0LoopEvs (a.drop 1) (b.drop 1)) =
      evsToSpec (c0P0LoopEvs (z8.drop 1) (z8.drop 1)) := fun ha hb =>
    evsToSpec_list2_map (f := fun x2 x3 => [(0x0bf2#32, .local), (0x0bf4#32, .push 1 x2),
      (0x0bf6#32, .pop 0 x3)] ++ c0LocEvs [0x0bf8, 0x0bfa, 0x0bfc, 0x0bfe, 0x0c00, 0x0c02, 0x0c04])
      (fun _ _ _ _ => rfl) c0P0LoopEvs (fun _ => rfl) (fun _ _ _ _ => rfl)
      (by simp [ha, hb]) (by simp [ha, z8]) (by simp [z8])
  have hEt2 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7,
      evsToSpec (c0FeET2Evs a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7) =
      evsToSpec (c0FeET2Evs 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32
        0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    have hs : ∀ e, evsToSpec (et2LoopStepEvs e) = evsToSpec (et2LoopStepEvs 0#32) := fun _ => by
      unfold et2LoopStepEvs
      simp only [evsToSpec_append]
      rfl
    have hf : ∀ pc r, evsToSpec (et2FoldEvs pc r) = evsToSpec (et2FoldEvs pc 0#32) :=
      fun _ _ => rfl
    unfold c0FeET2Evs
    simp only [evsToSpec_append, hs, hf]
    rfl
  have hLr : ∀ i : Fin 255,
      evsToSpec (let r := d.rds i
        c0LadderRoundEvs r.mask (ladderEvBit i.1) (ladderWaitObs i.1) r.x2W r.x3W r.z2New
          r.aW r.bW r.eW r.t2W (c0LadderTailKind i.1)) =
      evsToSpec (c0RefLadderRound i.1) := fun i => by
    have hBa : ∀ pc a b, evsToSpec (c0BaLimbEvs pc a b) = evsToSpec (c0BaLimbEvs pc 0#32 0#32) :=
      fun _ _ _ => by unfold c0BaLimbEvs; simp only [evsToSpec_append]; rfl
    have hPb : ∀ bw a7, evsToSpec (c0PushBEvs bw a7) = evsToSpec (c0PushBEvs z8 0#32) :=
      fun _ _ => rfl
    unfold c0RefLadderRound c0LadderRoundEvs
    simp only [evsToSpec_append, hP0 (hrds i).1 (hrds i).2, hBa, hPb, hEt2]
    rfl
  have hFswLoop : evsToSpec (c0FswLoopEvs (d.sgFin.x2W.drop 1) (d.sgFin.x3W.drop 1)) =
      evsToSpec (c0FswLoopEvs (z8.drop 1) (z8.drop 1)) :=
    evsToSpec_list2_map (f := fun x2 x3 => [(0x0e14#32, .local), (0x0e16#32, .push 1 x2),
      (0x0e18#32, .pop 0 x3)] ++ c0LocEvs [0x0e1a, 0x0e1c, 0x0e1e, 0x0e20, 0x0e22, 0x0e24, 0x0e26])
      (fun _ _ _ _ => rfl) c0FswLoopEvs (fun _ => rfl) (fun _ _ _ _ => rfl)
      (by simp [hsx2, hsx3]) (by simp [hsx2, z8]) (by simp [z8])
  have hPopF0 : ∀ {ws : List (BitVec 32)}, ws.length = 8 →
      evsToSpec (c0PopF0Evs ws) = evsToSpec (c0PopF0Evs z8) := fun hw => by
    unfold c0PopF0Evs
    simp only [evsToSpec_append]
    congr 2
    exact evsToSpec_list8_map (f := fun w => [(0x0efe#32, .pop 0 w), (0x0f00#32, .local),
      (0x0f02#32, .local), (0x0f04#32, .local), (0x0f06#32, .local)]) (fun _ _ => rfl)
      c0PopF0LoopEvs rfl (fun _ _ => rfl) (hw.trans rfl)
  have hFsw : evsToSpec (c0FinalSwapSgInitEvs d.sgFin.finalMask d.sgFin.x2W d.sgFin.x3W
      d.sgFin.gW) = evsToSpec c0RefFswSgInit := by
    unfold c0RefFswSgInit c0FinalSwapSgInitEvs
    simp only [evsToSpec_append, hFswLoop, hPopF0 hsg]
    rfl
  have hSgF : ∀ i : Fin 19, evsToSpec (let s := d.sgFin.sgFull i
      c0SgRoundFullEvs (19 - i.1) s.u s.v s.q s.r s.f0' s.g0') =
      evsToSpec (c0RefSgFull (19 - i.1)) := fun i => by
    unfold c0RefSgFull c0SgRoundFullEvs
    simp only [evsToSpec_append]
    rfl
  have hSgL : evsToSpec (c0SgRoundLastEvs d.sgFin.uLast d.sgFin.vLast d.sgFin.fSign) =
      evsToSpec c0RefSgLast := by
    unfold c0RefSgLast c0SgRoundLastEvs
    simp only [evsToSpec_append]
    rfl
  have hOutL : evsToSpec (c0OutLoopEvs d.sgFin.outW) = evsToSpec (c0OutLoopEvs z8) :=
    evsToSpec_list8_map (f := fun w => [(0x0ee0#32, .local), (0x0ee2#32, .push 2 w),
      (0x0ee4#32, .local), (0x0ee6#32, .local), (0x0ee8#32, .local)]) (fun _ _ => rfl)
      c0OutLoopEvs rfl (fun _ _ => rfl) (hso.trans rfl)
  have hFin : evsToSpec (c0StageBFinishEvs d.sgFin.zInv d.sgFin.outW 0#32) =
      evsToSpec c0RefStageBFin := by
    unfold c0RefStageBFin c0StageBFinishEvs
    simp only [evsToSpec_append, hPopF0 hsz, hOutL]
  unfold c0StageBEvsOf c0RefStageB
  simp only [evsToSpec_append, evsToSpec_flatten, List.map_ofFn, Function.comp_def,
    hInit, hLr, hFsw, hSgF, hSgL, hFin]

theorem c0StageBEvsOf_len (clk0 : BitVec 30) (d : FullExecData)
    (hx1 : d.x1W.length = 8)
    (hrds : ∀ i : Fin 255, (d.rds i).x2W.length = 8 ∧ (d.rds i).x3W.length = 8)
    (hsx2 : d.sgFin.x2W.length = 8) (hsx3 : d.sgFin.x3W.length = 8)
    (hsg : d.sgFin.gW.length = 8) (hsz : d.sgFin.zInv.length = 8)
    (hso : d.sgFin.outW.length = 8) :
    (c0StageBEvsOf clk0 d).length = c0RefStageB.length := by
  have := congrArg List.length (c0StageBEvsOf_spec clk0 d hx1 hrds hsx2 hsx3 hsg hsz hso)
  simpa [evsToSpec] using this

theorem c0StageCEvs_spec (clk0 clk1 : BitVec 30) :
    evsToSpec (c0StageCEvs clk0 clk1) = evsToSpec c0RefStageC := by
  simp only [c0RefStageC, c0StageCEvs, evsToSpec, List.map, evToTag]

theorem c1StartToLoopEvs_spec {x1W : List (BitVec 32)} (hx1 : x1W.length = 8) :
    evsToSpec (c1StartToLoopEvs 1#32 x1W) = evsToSpec c1RefStart := by
  unfold c1RefStart c1StartToLoopEvs
  simp only [evsToSpec_append]
  congr 2
  exact evsToSpec_list8_map (f := fun w => [(0x0c12#32, .pop 1 w), (0x0c14#32, .local),
    (0x0c16#32, .local), (0x0c1a#32, .local), (0x0c1c#32, .local), (0x0c1e#32, .local)])
    (fun _ _ => rfl) c1PopX1LoopEvs rfl (fun _ _ => rfl) (hx1.trans rfl)

theorem c1StartToLoopEvs_len {x1W : List (BitVec 32)} (hx1 : x1W.length = 8) :
    (c1StartToLoopEvs 1#32 x1W).length = c1RefStart.length := by
  have := congrArg List.length (c1StartToLoopEvs_spec hx1)
  simpa [evsToSpec] using this

theorem c1All_spec (d : FullExecData) (hx1 : d.x1W.length = 8)
    (hsx3 : d.sgFin.x3W.length = 8) (hsx2 : d.sgFin.x2W.length = 8)
    (hsz3 : d.sgFin.z3W.length = 8) (hsz2 : d.sgFin.z2Fin.length = 8) :
    evsToSpec (c1StartToLoopEvs 1#32 d.x1W ++ c1PostEvsOf d) = evsToSpec c1RefAll := by
  have hMul : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      evsToSpec (c1FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7) =
      evsToSpec (c1FeMulEvs 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32) :=
    fun _ _ _ _ _ _ _ _ => by unfold c1FeMulEvs; simp only [evsToSpec_append]; rfl
  have hStep : ∀ pc b, evsToSpec (p1BfifoStepEvs pc b) = evsToSpec (p1BfifoStepEvs pc 0#32) :=
    fun _ _ => by unfold p1BfifoStepEvs; simp only [evsToSpec, List.map_cons]; rfl
  have hQuad : ∀ pc b0 b1 b2 b3,
      evsToSpec (p1BfifoQuadEvs pc b0 b1 b2 b3) =
      evsToSpec (p1BfifoQuadEvs pc 0#32 0#32 0#32 0#32) := fun _ _ _ _ _ => by
    unfold p1BfifoQuadEvs
    simp only [evsToSpec_append, hStep]
  have hBfifo : ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7,
      evsToSpec (c1FeMulBfifoEvs a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7) =
      evsToSpec (c1FeMulBfifoEvs 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32
        0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    unfold c1FeMulBfifoEvs p1BfifoLoopEvs
    simp only [evsToSpec_append, hQuad]
    rfl
  have hLr : ∀ i : Fin 255,
      evsToSpec (let r := d.rds i
        c1LadderRoundEvs r.mask r.x3W r.x2W r.x3New r.z2W r.z3W r.z2New r.aW r.daW
          r.cbW r.t2W r.eW) = evsToSpec c1RefLadderRound := fun _ => by
    unfold c1RefLadderRound c1LadderRoundEvs
    have hP0x : ∀ pc a b c, evsToSpec (c1P0xLimbEvs pc a b c) =
        evsToSpec (c1P0xLimbEvs pc 0#32 0#32 0#32) := fun _ _ _ _ => rfl
    have hP0z : ∀ pc a b c, evsToSpec (c1P0zLimbEvs pc a b c) =
        evsToSpec (c1P0zLimbEvs pc 0#32 0#32 0#32) := fun _ _ _ _ => rfl
    have hD : ∀ pc sz a b, evsToSpec (c1DacbLimbEvs pc sz a b) =
        evsToSpec (c1DacbLimbEvs pc sz 0#32 0#32) := fun _ _ _ _ => rfl
    simp only [evsToSpec_append, hP0x, hP0z, hD, hMul, hBfifo]
    rfl
  have hFpush : evsToSpec (c1FpushLoopEvs d.sgFin.x3W d.sgFin.x2W) =
      evsToSpec (c1FpushLoopEvs z8 z8) :=
    evsToSpec_list2_map (f := fun x3 x2 => [(0x0f06#32, .local), (0x0f08#32, .push 0 x3),
      (0x0f0a#32, .pop 1 x2), (0x0f0c#32, .local), (0x0f0e#32, .local), (0x0f10#32, .local)])
      (fun _ _ _ _ => rfl) c1FpushLoopEvs (fun _ => rfl) (fun _ _ _ _ => rfl)
      (hsx3.trans hsx2.symm) (hsx3.trans rfl) rfl
  have hFswZ : evsToSpec (c1FswZLoopEvs d.sgFin.z3W d.sgFin.z2Fin) =
      evsToSpec (c1FswZLoopEvs z8 z8) :=
    evsToSpec_list2_map (f := fun z3 zO => [(0x0f14#32, .local), (0x0f16#32, .pop 3 z3),
      (0x0f18#32, .local), (0x0f1a#32, .local), (0x0f1c#32, .local), (0x0f1e#32, .push 2 zO),
      (0x0f20#32, .local), (0x0f22#32, .local), (0x0f24#32, .local)])
      (fun _ _ _ _ => rfl) c1FswZLoopEvs (fun _ => rfl) (fun _ _ _ _ => rfl)
      (hsz3.trans hsz2.symm) (hsz3.trans rfl) rfl
  have hFsw : evsToSpec (c1FinalSwapEvs d.sgFin.finalMask d.sgFin.x3W d.sgFin.x2W d.sgFin.z3W
      d.sgFin.z2Fin ++ c1SgInitEvs (d.sgFin.gW.getD 0 0#32)) = evsToSpec c1RefFswSgInit := by
    unfold c1RefFswSgInit c1FinalSwapEvs c1SgInitEvs
    simp only [evsToSpec_append, hFpush, hFswZ]
    rfl
  have hSgF : ∀ i : Fin 19, evsToSpec (let s := d.sgFin.sgFull i
      c1SgRoundFullEvs s.u s.v s.q s.r s.f0' s.g0') = evsToSpec c1RefSgFull := fun _ => by
    unfold c1RefSgFull c1SgRoundFullEvs
    simp only [evsToSpec_append]
    rfl
  have hSgL : evsToSpec (c1SgRoundLastEvs d.sgFin.uLast d.sgFin.vLast) =
      evsToSpec c1RefSgLast := by
    unfold c1RefSgLast c1SgRoundLastEvs
    simp only [evsToSpec_append]
    rfl
  have hOfFnRep : ∀ {α : Type} (n : Nat) (x : α), List.ofFn (fun _ : Fin n => x) =
      List.replicate n x := fun n x => by apply List.ext_getElem <;> simp
  unfold c1PostEvsOf c1RefAll
  simp only [evsToSpec_append, evsToSpec_flatten, List.map_ofFn, Function.comp_def,
    List.map_replicate, c1StartToLoopEvs_spec hx1, hLr, hSgF, hSgL, hOfFnRep]
  rw [← evsToSpec_append, hFsw]
  simp only [List.append_assoc]

theorem c2StartToLoopEvs_spec {x1W : List (BitVec 32)} (hx1 : x1W.length = 8) :
    evsToSpec (c2StartToLoopEvs x1W) = evsToSpec c2RefStart := by
  unfold c2RefStart c2StartToLoopEvs
  simp only [evsToSpec_append]
  congr 2
  exact evsToSpec_list8_map (f := fun w => [(0x0a70#32, .pop 2 w), (0x0a72#32, .local),
    (0x0a76#32, .local), (0x0a7a#32, .local), (0x0a7c#32, .local), (0x0a7e#32, .local)])
    (fun _ _ => rfl) c2InitLoopEvs rfl (fun _ _ => rfl) (hx1.trans rfl)

theorem c2StartToLoopEvs_len {x1W : List (BitVec 32)} (hx1 : x1W.length = 8) :
    (c2StartToLoopEvs x1W).length = c2RefStart.length := by
  have := congrArg List.length (c2StartToLoopEvs_spec hx1)
  simpa [evsToSpec] using this

theorem c2All_spec (d : FullExecData) (hx1 : d.x1W.length = 8)
    (hsz3 : d.sgFin.z3W.length = 8) (hsz2 : d.sgFin.z2Fin.length = 8)
    (hsg : d.sgFin.gW.length = 8) (hsz : d.sgFin.zInv.length = 8)
    (hso : d.sgFin.outW.length = 8) (hsc : d.sgFin.outCanon.length = 8) :
    evsToSpec (c2StartToLoopEvs d.x1W ++ c2PostEvsOf d) = evsToSpec c2RefAll := by
  have hMul : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      evsToSpec (c2FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7) =
      evsToSpec (c2FeMulEvs 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32) :=
    fun _ _ _ _ _ _ _ _ => by unfold c2FeMulEvs; simp only [evsToSpec_append]; rfl
  have hLr : ∀ i : Fin 255,
      evsToSpec (let r := d.rds i
        c2LadderRoundEvs r.mask (ladderEvBit i.1) r.z3W r.x3New r.z2W r.bW r.cbW r.daW) =
      evsToSpec (c2RefLadderRound i.1) := fun i => by
    have hPz : ∀ ws, evsToSpec (c2PushZ3Evs ws) = evsToSpec (c2PushZ3Evs z8) := fun _ => rfl
    have hPx : ∀ ws, evsToSpec (c2PopX3Evs ws) = evsToSpec (c2PopX3Evs z8) := fun _ => rfl
    have hC : ∀ pc w, evsToSpec (c2CLimbEvs pc w) = evsToSpec (c2CLimbEvs pc 0#32) :=
      fun _ _ => by unfold c2CLimbEvs; simp only [evsToSpec_append]; rfl
    have hCb : ∀ ws, evsToSpec (c2PushCbEvs ws) = evsToSpec (c2PushCbEvs z8) := fun _ => rfl
    have hDa : ∀ pc w, evsToSpec (c2DaCbLimbEvs pc w) = evsToSpec (c2DaCbLimbEvs pc 0#32) :=
      fun _ _ => by unfold c2DaCbLimbEvs; simp only [evsToSpec_append]; rfl
    unfold c2RefLadderRound c2LadderRoundEvs
    simp only [evsToSpec_append, hPz, hPx, hC, hMul, hCb, hDa]
    rfl
  have hPop18 : ∀ {ws : List (BitVec 32)}, ws.length = 8 →
      evsToSpec (c2PopX18Evs ws) = evsToSpec (c2PopX18Evs z8) := fun hw => by
    unfold c2PopX18Evs
    simp only [evsToSpec_append]
    congr 2
    exact evsToSpec_list8_map (f := fun w => [(0x0e2a#32, .pop 2 w), (0x0e2c#32, .local),
      (0x0e30#32, .local), (0x0e32#32, .local), (0x0e34#32, .local)]) (fun _ _ => rfl)
      c2PopX18LoopEvs rfl (fun _ _ => rfl) (hw.trans rfl)
  have hPush16 : ∀ {ws : List (BitVec 32)}, ws.length = 8 →
      evsToSpec (c2PushX16Evs ws) = evsToSpec (c2PushX16Evs z8) := fun hw => by
    unfold c2PushX16Evs
    simp only [evsToSpec_append]
    congr 2
    exact evsToSpec_list8_map (f := fun w => [(0x0e3e#32, .local), (0x0e42#32, .push 0 w),
      (0x0e44#32, .local), (0x0e46#32, .local), (0x0e48#32, .local)]) (fun _ _ => rfl)
      c2PushX16LoopEvs rfl (fun _ _ => rfl) (hw.trans rfl)
  have hZ3Fin : evsToSpec (c2PushZ3FinLoopEvs d.sgFin.z3W) =
      evsToSpec (c2PushZ3FinLoopEvs z8) :=
    evsToSpec_list8_map (f := fun w => [(0x0d12#32, .local), (0x0d16#32, .push 3 w),
      (0x0d18#32, .local), (0x0d1a#32, .local), (0x0d1c#32, .local)]) (fun _ _ => rfl)
      c2PushZ3FinLoopEvs rfl (fun _ _ => rfl) (hsz3.trans rfl)
  have hFsw : evsToSpec (c2FinalSwapFreezeEvs d.sgFin.finalMask d.sgFin.z3W d.sgFin.z2Fin
      d.sgFin.gW ++ c2SgInitEvs) = evsToSpec c2RefFswSgInit := by
    unfold c2RefFswSgInit c2FinalSwapFreezeEvs
    simp only [evsToSpec_append, hZ3Fin, hPop18 hsz2, hPush16 hsg]
    rfl
  have hSgP : ∀ p : Fin 9, evsToSpec (let s0 := d.sgFin.sgFull ⟨2 * p.1, by omega⟩
      let s1 := d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩
      c2SgPairFullEvs s0.u s0.v s0.q s0.r s1.u s1.v s1.q s1.r) =
      evsToSpec c2RefSgPairFull := fun _ => by
    unfold c2RefSgPairFull c2SgPairFullEvs
    simp only [evsToSpec_append]
    rfl
  have hSgL : evsToSpec (let s18 := d.sgFin.sgFull ⟨18, by decide⟩
      c2SgPairLastEvs s18.u s18.v s18.q s18.r d.sgFin.uLast d.sgFin.vLast) =
      evsToSpec c2RefSgPairLast := by
    unfold c2RefSgPairLast c2SgPairLastEvs
    simp only [evsToSpec_append]
    rfl
  have hOutP : evsToSpec (c2OutPushLoopEvs d.sgFin.outCanon) =
      evsToSpec (c2OutPushLoopEvs z8) :=
    evsToSpec_list8_map (f := fun w => [(0x0e14#32, .local), (0x0e18#32, .push 2 w),
      (0x0e1a#32, .local), (0x0e1c#32, .local), (0x0e1e#32, .local)]) (fun _ _ => rfl)
      c2OutPushLoopEvs rfl (fun _ _ => rfl) (hsc.trans rfl)
  have hFin : evsToSpec (c2FinishOutEvs d.sgFin.fSign d.sgFin.zInv d.sgFin.outW d.sgFin.outCanon) =
      evsToSpec c2RefFin := by
    unfold c2RefFin c2FinishOutEvs
    simp only [evsToSpec_append, hPush16 hsz, hPop18 hso, hOutP]
    rfl
  have hOfFnRep : ∀ {α : Type} (n : Nat) (x : α), List.ofFn (fun _ : Fin n => x) =
      List.replicate n x := fun n x => by apply List.ext_getElem <;> simp
  unfold c2PostEvsOf c2RefAll
  simp only [evsToSpec_append, evsToSpec_flatten, List.map_ofFn, Function.comp_def,
    List.map_replicate, c2StartToLoopEvs_spec hx1, hLr, hSgP, hSgL, hFin, hOfFnRep]
  rw [← evsToSpec_append, hFsw]
  simp only [List.append_assoc]

/-! ## 4. `hAtClk0` Proof (All 4 FIFOs Empty & C1/C2 Within Startup Prefix at `idxClk0`) -/

private theorem nonLocBefore_c1_start : nonLocBefore c1Tags c1RefStart.length = 9 := by
  have h1 : c1Tags = (c1RefStart.map fun e => evToTag e.2) ++
      ((List.replicate 255 c1RefLadderRound).flatten ++ c1RefFswSgInit ++
        (List.replicate 19 c1RefSgFull).flatten ++ c1RefSgLast).map fun e => evToTag e.2 := by
    unfold c1Tags c1RefAll
    simp only [List.append_assoc, List.map_append]
  have h2 : c1Tags.take c1RefStart.length = c1RefStart.map fun e => evToTag e.2 := by
    rw [h1, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  unfold nonLocBefore
  rw [h2]
  rfl

private theorem nonLocBefore_c2_start : nonLocBefore c2Tags c2RefStart.length = 8 := by
  have h1 : c2Tags = (c2RefStart.map fun e => evToTag e.2) ++
      (((List.ofFn fun r : Fin 255 => c2RefLadderRound r.val).flatten ++ c2RefFswSgInit ++
        (List.replicate 9 c2RefSgPairFull).flatten ++ c2RefSgPairLast ++ c2RefFin).map
          fun e => evToTag e.2) := by
    unfold c2Tags c2RefAll
    simp only [List.append_assoc, List.map_append]
  have h2 : c2Tags.take c2RefStart.length = c2RefStart.map fun e => evToTag e.2 := by
    rw [h1, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  unfold nonLocBefore
  rw [h2]
  change (evsNonLoc c2RefStart).length = 8
  have hS : evsNonLoc c2RefStart = c2NlStart := rfl
  rw [hS]
  rfl

theorem x25519_hAtClk0 (p1 p2 : Nat)
    (h : x25519StaticKahn3.SInv x25519StaticKahn3.idxClk0 p1 p2) :
    (∀ f : FifoId, x25519StaticKahn3.totPop f x25519StaticKahn3.idxClk0 p1 p2 =
      x25519StaticKahn3.totPush f x25519StaticKahn3.idxClk0 p1 p2) ∧
    p1 ≤ c1RefStart.length ∧ p2 ≤ c2RefStart.length := by
  rcases h with ⟨hp0, hp1, hp2, hNl⟩
  have hk0 : nonLocBefore c0Tags c0RefStageA.length = 17 := nonLocBefore_c0_clk0
  change NlInv (nonLocBefore c0Tags c0RefStageA.length) (nonLocBefore c1Tags p1)
    (nonLocBefore c2Tags p2) at hNl
  rw [hk0] at hNl
  let k1 := nonLocBefore c1Tags p1
  let k2 := nonLocBefore c2Tags p2
  have hk1Le : k1 ≤ 22932 := hNl.2.1
  have hk2Le : k2 ≤ 12888 := hNl.2.2.1
  have hk2Lt : k2 < 12784 := Classical.byContradiction fun hge => by
    have := hNl.2.2.2.2.2.2.2.1 (by omega)
    omega
  have h1Pop0 : c1NlCnt (.pop 1) k1 = 0 := by
    have hF1 := (hNl.2.2.2.1 1).1
    have hP01 : nlPush 0 1 17 = 0 := by decide
    have hR01 : nlPop 0 1 17 = 8 := by decide
    have hP11 : nlPush 1 1 k1 = 0 := by
      have hM : c1NlCnt (.push 1) k1 ≤ c1NlCnt (.push 1) 22932 := by
        rw [← c1NlAll_take_count _ k1 hk1Le, ← c1NlAll_take_count _ 22932 (Nat.le_refl _)]
        exact count_take_mono c1NlAll _ hk1Le
      have hZ : c1NlCnt (.push 1) 22932 = 0 := by decide
      exact Nat.eq_zero_of_le_zero (hZ ▸ hM)
    have hP21 : nlPush 2 1 k2 = 0 := by
      have hM : c2NlCnt (.push 1) k2 ≤ c2NlCnt (.push 1) 12783 := by
        rw [← c2NlAll_take_count _ k2 hk2Le, ← c2NlAll_take_count _ 12783 (by omega)]
        exact count_take_mono c2NlAll _ (by omega)
      have hZ : c2NlCnt (.push 1) 12783 = 0 := by decide
      exact Nat.eq_zero_of_le_zero (hZ ▸ hM)
    have hR21 : nlPop 2 1 k2 = 0 := by
      have hM : c2NlCnt (.pop 1) k2 ≤ c2NlCnt (.pop 1) 12888 := by
        rw [← c2NlAll_take_count _ k2 hk2Le, ← c2NlAll_take_count _ 12888 (Nat.le_refl _)]
        exact count_take_mono c2NlAll _ hk2Le
      have hZ : c2NlCnt (.pop 1) 12888 = 0 := by decide
      exact Nat.eq_zero_of_le_zero (hZ ▸ hM)
    unfold nlTotPop nlTotPush x25519InitFifoLen at hF1
    change nlPop 0 1 17 + c1NlCnt (.pop 1) k1 + nlPop 2 1 k2 ≤
      8 + nlPush 0 1 17 + nlPush 1 1 k1 + nlPush 2 1 k2 at hF1
    omega
  have hk1_le1 : k1 ≤ 1 := Classical.byContradiction fun hgt => by
    have hM : c1NlCnt (.pop 1) 2 ≤ c1NlCnt (.pop 1) k1 := by
      rw [← c1NlAll_take_count _ 2 (by omega), ← c1NlAll_take_count _ k1 hk1Le]
      exact count_take_mono c1NlAll _ (by omega)
    have h1 : c1NlCnt (.pop 1) 2 = 1 := by decide
    omega
  have h2Pop0 : c2NlCnt (.pop 2) k2 = 0 := by
    have hF2 := (hNl.2.2.2.1 2).1
    have hP02 : nlPush 0 2 17 = 0 := by decide
    have hP12 : nlPush 1 2 k1 = 0 := by
      have hM : c1NlCnt (.push 2) k1 ≤ c1NlCnt (.push 2) 1 := by
        rw [← c1NlAll_take_count _ k1 hk1Le, ← c1NlAll_take_count _ 1 (by omega)]
        exact count_take_mono c1NlAll _ hk1_le1
      have hZ : c1NlCnt (.push 2) 1 = 0 := by decide
      exact Nat.eq_zero_of_le_zero (hZ ▸ hM)
    have hP22 : nlPush 2 2 k2 = 0 := by
      have hM : c2NlCnt (.push 2) k2 ≤ c2NlCnt (.push 2) 12783 := by
        rw [← c2NlAll_take_count _ k2 hk2Le, ← c2NlAll_take_count _ 12783 (by omega)]
        exact count_take_mono c2NlAll _ (by omega)
      have hZ : c2NlCnt (.push 2) 12783 = 0 := by decide
      exact Nat.eq_zero_of_le_zero (hZ ▸ hM)
    unfold nlTotPop nlTotPush x25519InitFifoLen at hF2
    change nlPop 0 2 17 + nlPop 1 2 k1 + c2NlCnt (.pop 2) k2 ≤
      0 + nlPush 0 2 17 + nlPush 1 2 k1 + nlPush 2 2 k2 at hF2
    omega
  have hk2_eq0 : k2 = 0 := Classical.byContradiction fun hne => by
    have hM : c2NlCnt (.pop 2) 1 ≤ c2NlCnt (.pop 2) k2 := by
      rw [← c2NlAll_take_count _ 1 (by omega), ← c2NlAll_take_count _ k2 hk2Le]
      exact count_take_mono c2NlAll _ (by omega)
    have h1 : c2NlCnt (.pop 2) 1 = 1 := by decide
    omega
  have hp1Le : p1 ≤ c1RefStart.length := Classical.byContradiction fun hgt => by
    have := nonLocBefore_mono c1Tags (Nat.le_of_not_le hgt)
    rw [nonLocBefore_c1_start] at this
    omega
  have hp2Le : p2 ≤ c2RefStart.length := Classical.byContradiction fun hgt => by
    have := nonLocBefore_mono c2Tags (Nat.le_of_not_le hgt)
    rw [nonLocBefore_c2_start] at this
    omega
  refine ⟨fun f => ?_, hp1Le, hp2Le⟩
  have hCnt : ∀ (ts : List CommTag) (x : CommTag) (hx : x ≠ .local) (p : Nat),
      (ts.take p).count x = ((nonLoc ts).take (nonLocBefore ts p)).count x :=
    fun ts x hx p => count_take_eq_nonLoc ts hx p
  have hnePush : CommTag.push f ≠ .local := fun h => CommTag.noConfusion h
  have hnePop : CommTag.pop f ≠ .local := fun h => CommTag.noConfusion h
  have hP0 : countPush c0Tags f c0RefStageA.length = nlPush 0 f 17 := by
    rw [countPush, hCnt c0Tags (.push f) hnePush, nonLoc_c0Tags, hk0,
      c0NlAll_take_count _ 17 (by omega)]
    rfl
  have hR0 : countPop c0Tags f c0RefStageA.length = nlPop 0 f 17 := by
    rw [countPop, hCnt c0Tags (.pop f) hnePop, nonLoc_c0Tags, hk0,
      c0NlAll_take_count _ 17 (by omega)]
    rfl
  have hP1 : countPush c1Tags f p1 = nlPush 1 f k1 := by
    rw [countPush, hCnt c1Tags (.push f) hnePush, nonLoc_c1Tags,
      c1NlAll_take_count _ k1 hk1Le]
    rfl
  have hR1 : countPop c1Tags f p1 = nlPop 1 f k1 := by
    rw [countPop, hCnt c1Tags (.pop f) hnePop, nonLoc_c1Tags,
      c1NlAll_take_count _ k1 hk1Le]
    rfl
  have hP2 : countPush c2Tags f p2 = nlPush 2 f 0 := by
    rw [countPush, hCnt c2Tags (.push f) hnePush, nonLoc_c2Tags,
      c2NlAll_take_count _ k2 hk2Le, hk2_eq0]
    rfl
  have hR2 : countPop c2Tags f p2 = nlPop 2 f 0 := by
    rw [countPop, hCnt c2Tags (.pop f) hnePop, nonLoc_c2Tags,
      c2NlAll_take_count _ k2 hk2Le, hk2_eq0]
    rfl
  change countPop c0Tags f c0RefStageA.length + countPop c1Tags f p1 + countPop c2Tags f p2 =
    x25519InitFifoLen f + countPush c0Tags f c0RefStageA.length + countPush c1Tags f p1 +
      countPush c2Tags f p2
  rw [hP0, hR0, hP1, hR1, hP2, hR2]
  have hFin4 : ∀ (g : FifoId) (m : Fin 2),
      nlPop 0 g 17 + nlPop 1 g m.1 + nlPop 2 g 0 =
        x25519InitFifoLen g + nlPush 0 g 17 + nlPush 1 g m.1 + nlPush 2 g 0 := by
    decide
  exact hFin4 f ⟨k1, by omega⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
