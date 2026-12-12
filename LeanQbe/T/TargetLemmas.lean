module

public import LeanQbe.T.Target
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Combinators and Framing Lemmas for `LeanQbe.T.Target`

Target-generic framing, sequencing, and operand-preservation lemmas shared across
`RegaLemmas`, scalar/vector instruction selection (`Gpr*`, `Vec*`), and `Frame*` proofs.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

@[simp] theorem unpackSlotWords_length (w : SlotWidth) (v : BitVec 512) :
    (unpackSlotWords w v).length = w.slots := by cases w <;> rfl

@[simp] theorem SlotWidth.bits_eq_64_mul_slots (w : SlotWidth) :
    w.bits = 64 * w.slots := by cases w <;> rfl
theorem SlotWidth.slots_le_eight (w : SlotWidth) : w.slots ≤ 8 := by cases w <;> decide
theorem SlotWidth.bits_le_512 (w : SlotWidth) : w.bits ≤ 512 := by cases w <;> decide

@[simp] theorem FlagMask.disjoint_none (reads : FlagMask) :
    FlagMask.disjoint reads FlagMask.none = true := by
  dsimp only [FlagMask.disjoint, FlagMask.none]; simp

private theorem FlagMask.disjoint_iff_bits {reads m : FlagMask} :
    FlagMask.disjoint reads m = true ↔ ∀ i (_ : i < 8), reads[i] = true → m[i] = false := by
  simp only [FlagMask.disjoint, beq_iff_eq]
  constructor
  · intro h i hi hr
    have hi0 : (reads &&& m)[i] = false := by rw [h]; simp
    simp only [BitVec.getElem_and, hr, Bool.true_and] at hi0
    exact hi0
  · intro h
    apply BitVec.eq_of_getElem_eq; intro i hi
    cases hr : reads[i] <;> simp [hr, h i hi]

theorem FlagMask.disjoint_or_iff (reads m₁ m₂ : FlagMask) :
    FlagMask.disjoint reads (m₁ ||| m₂) = true ↔
      FlagMask.disjoint reads m₁ = true ∧ FlagMask.disjoint reads m₂ = true := by
  simp only [FlagMask.disjoint_iff_bits, BitVec.getElem_or, Bool.or_eq_false_iff]
  exact ⟨fun h => ⟨fun i hi hr => (h i hi hr).1, fun i hi hr => (h i hi hr).2⟩,
    fun ⟨h₁, h₂⟩ i hi hr => ⟨h₁ i hi hr, h₂ i hi hr⟩⟩

theorem FlagMask.disjoint_of_sub {reads m₁ m₂ : FlagMask}
    (hsub : m₁ &&& ~~~m₂ = 0#8) (h : FlagMask.disjoint reads m₂ = true) :
    FlagMask.disjoint reads m₁ = true := by
  rw [FlagMask.disjoint_iff_bits] at h ⊢
  intro i hi hr
  have h1 : (m₁ &&& ~~~m₂)[i] = false := by rw [hsub]; simp
  simp only [BitVec.getElem_and, BitVec.getElem_not] at h1
  have h2 := h i hi hr
  cases hm1 : m₁[i] <;> simp_all

namespace Machine
variable {R V C D : Type} {M : Machine R V C D}

@[simp] theorem KeepsGpr.refl (s : M.MData) (clob : List R) : M.KeepsGpr s s clob := fun _ _ => rfl
theorem KeepsGpr.trans {s₁ s₂ s₃ : M.MData} {g₁ g₂ : List R}
    (h₁ : M.KeepsGpr s₁ s₂ g₁) (h₂ : M.KeepsGpr s₂ s₃ g₂) : M.KeepsGpr s₁ s₃ (g₁ ++ g₂) := by
  intro r hr; rw [List.mem_append, not_or] at hr; exact (h₂ r hr.2).trans (h₁ r hr.1)
theorem KeepsGpr.mono {s s' : M.MData} {g₁ g₂ : List R}
    (h : M.KeepsGpr s s' g₁) (hsub : ∀ r ∈ g₁, r ∈ g₂) : M.KeepsGpr s s' g₂ :=
  fun r hr => h r fun h1 => hr (hsub r h1)

@[simp] theorem KeepsVec.refl (s : M.MData) (clob : List V) : M.KeepsVec s s clob := fun _ _ => rfl
theorem KeepsVec.trans {s₁ s₂ s₃ : M.MData} {v₁ v₂ : List V}
    (h₁ : M.KeepsVec s₁ s₂ v₁) (h₂ : M.KeepsVec s₂ s₃ v₂) : M.KeepsVec s₁ s₃ (v₁ ++ v₂) := by
  intro v hv; rw [List.mem_append, not_or] at hv; exact (h₂ v hv.2).trans (h₁ v hv.1)
theorem KeepsVec.mono {s s' : M.MData} {v₁ v₂ : List V}
    (h : M.KeepsVec s s' v₁) (hsub : ∀ v ∈ v₁, v ∈ v₂) : M.KeepsVec s s' v₂ :=
  fun v hv => h v fun h1 => hv (hsub v h1)

@[simp] theorem UpdFlags.refl (cr : C → FlagMask) (s : M.MData) (mask : FlagMask) :
    M.UpdFlags cr s s mask := fun _ _ => rfl
theorem UpdFlags.trans {cr : C → FlagMask} {s₁ s₂ s₃ : M.MData} {m₁ m₂ : FlagMask}
    (h₁ : M.UpdFlags cr s₁ s₂ m₁) (h₂ : M.UpdFlags cr s₂ s₃ m₂) :
    M.UpdFlags cr s₁ s₃ (m₁ ||| m₂) := by
  intro c hc; obtain ⟨h1, h2⟩ := (FlagMask.disjoint_or_iff (cr c) m₁ m₂).mp hc
  exact (h₂ c h2).trans (h₁ c h1)
theorem UpdFlags.mono {cr : C → FlagMask} {s s' : M.MData} {m₁ m₂ : FlagMask}
    (h : M.UpdFlags cr s s' m₁) (hsub : m₁ &&& ~~~m₂ = 0#8) : M.UpdFlags cr s s' m₂ :=
  fun c hc => h c (FlagMask.disjoint_of_sub hsub hc)

@[simp] theorem Frame.refl (cr : C → FlagMask) (s : M.MData)
    (g : List R) (v : List V) (f : FlagMask) :
    M.Frame cr s s g v f := ⟨KeepsGpr.refl s g, KeepsVec.refl s v, UpdFlags.refl cr s f⟩
theorem Frame.trans {cr : C → FlagMask} {s₁ s₂ s₃ : M.MData}
    {g₁ g₂ : List R} {v₁ v₂ : List V} {f₁ f₂ : FlagMask}
    (h₁ : M.Frame cr s₁ s₂ g₁ v₁ f₁) (h₂ : M.Frame cr s₂ s₃ g₂ v₂ f₂) :
    M.Frame cr s₁ s₃ (g₁ ++ g₂) (v₁ ++ v₂) (f₁ ||| f₂) :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
theorem Frame.weaken {cr : C → FlagMask} {s s' : M.MData}
    {g₁ g₂ : List R} {v₁ v₂ : List V} {f₁ f₂ : FlagMask}
    (h : M.Frame cr s s' g₁ v₁ f₁) (hg : ∀ r ∈ g₁, r ∈ g₂) (hv : ∀ v ∈ v₁, v ∈ v₂)
    (hf : f₁ &&& ~~~f₂ = 0#8) : M.Frame cr s s' g₂ v₂ f₂ :=
  ⟨h.1.mono hg, h.2.1.mono hv, h.2.2.mono hf⟩

theorem FallsTo.nil {cr : C → FlagMask} {h : M.Host} {k : Nat}
    {g : List R} {v : List V} {f : FlagMask} {s : M.MData} {Q : M.MData → Prop}
    {post : M.State → Prop} (hq : Q s) : M.FallsTo cr h k [] g v f s Q post :=
  fun _ hk => by simpa using hk s hq (Frame.refl cr s g v f)

theorem FallsTo.conseq {cr : C → FlagMask} {h : M.Host} {k : Nat} {c : List D}
    {g : List R} {v : List V} {f : FlagMask} {s : M.MData} {Q₁ Q₂ : M.MData → Prop}
    {post : M.State → Prop} (hft : M.FallsTo cr h k c g v f s Q₁ post)
    (hq : ∀ s', Q₁ s' → M.Frame cr s s' g v f → Q₂ s') : M.FallsTo cr h k c g v f s Q₂ post :=
  fun hc hk => hft hc fun s' h1 hf => hk s' (hq s' h1 hf) hf

theorem FallsTo.weaken {cr : C → FlagMask} {h : M.Host} {k : Nat} {c : List D}
    {g₁ g₂ : List R} {v₁ v₂ : List V} {f₁ f₂ : FlagMask} {s : M.MData} {Q : M.MData → Prop}
    {post : M.State → Prop} (hft : M.FallsTo cr h k c g₁ v₁ f₁ s Q post)
    (hg : ∀ r ∈ g₁, r ∈ g₂) (hv : ∀ v ∈ v₁, v ∈ v₂) (hf : f₁ &&& ~~~f₂ = 0#8) :
    M.FallsTo cr h k c g₂ v₂ f₂ s Q post :=
  fun hc hk => hft hc fun s' hq hfr => hk s' hq (hfr.weaken hg hv hf)

theorem FallsTo.comp {cr : C → FlagMask} {h : M.Host} {k : Nat} {c₁ c₂ : List D}
    {g₁ g₂ : List R} {v₁ v₂ : List V} {f₁ f₂ : FlagMask} {s : M.MData}
    {Q₁ Q₂ : M.MData → Prop} {post : M.State → Prop}
    (h₁ : M.FallsTo cr h k c₁ g₁ v₁ f₁ s Q₁ post)
    (h₂ : ∀ s', Q₁ s' → M.Frame cr s s' g₁ v₁ f₁ →
      M.FallsTo cr h (k + c₁.length) c₂ g₂ v₂ f₂ s' Q₂ post) :
    M.FallsTo cr h k (c₁ ++ c₂) (g₁ ++ g₂) (v₁ ++ v₂) (f₁ ||| f₂) s Q₂ post :=
  fun hc hk => h₁ hc.append.1 fun s₁ hq₁ hfr₁ => h₂ s₁ hq₁ hfr₁ hc.append.2 fun s₂ hq₂ hfr₂ => by
    simpa [List.length_append, Nat.add_assoc] using hk s₂ hq₂ (hfr₁.trans hfr₂)

theorem PArgHolds.frame {cr : C → FlagMask} {s s' : M.MData}
    {gClob : List R} {vClob : List V} {fClob : FlagMask}
    (hfr : M.Frame cr s s' gClob vClob fClob) {t : Ty} {pa : PArg R V C t} {v : Val t}
    (hh : M.PArgHolds s t pa v) (hg : ∀ r, pa = .gpr r → r ∉ gClob)
    (hv : ∀ vr, pa = .vec vr → vr ∉ vClob)
    (hf : ∀ c (ht : t = .bool), pa = ht ▸ .flag c → FlagMask.disjoint (cr c) fClob = true) :
    M.PArgHolds s' t pa v := by
  cases pa with
  | gpr r => dsimp only [PArgHolds] at hh ⊢; rwa [hfr.1 r (hg r rfl)]
  | vec vr => dsimp only [PArgHolds] at hh ⊢; rwa [hfr.2.1 vr (hv vr rfl)]
  | flag c => dsimp only [PArgHolds] at hh ⊢; rwa [hfr.2.2 c (hf c rfl rfl)]
  | imm _ => exact hh

theorem PArgHoldsZ.frame {isZ : R → Bool} {cr : C → FlagMask} {s s' : M.MData}
    {gClob : List R} {vClob : List V} {fClob : FlagMask}
    (hfr : M.Frame cr s s' gClob vClob fClob) {t : Ty} {pa : PArg R V C t} {v : Val t}
    (hh : M.PArgHoldsZ isZ s t pa v) (hg : ∀ r, pa = .gpr r → r ∉ gClob)
    (hv : ∀ vr, pa = .vec vr → vr ∉ vClob)
    (hf : ∀ c (ht : t = .bool), pa = ht ▸ .flag c → FlagMask.disjoint (cr c) fClob = true) :
    M.PArgHoldsZ isZ s' t pa v := by
  cases pa with
  | gpr r => dsimp only [PArgHoldsZ] at hh ⊢; rwa [hfr.1 r (hg r rfl)]
  | vec vr => dsimp only [PArgHoldsZ] at hh ⊢; rwa [hfr.2.1 vr (hv vr rfl)]
  | flag c => dsimp only [PArgHoldsZ] at hh ⊢; rwa [hfr.2.2 c (hf c rfl rfl)]
  | imm _ => exact hh

theorem PDstHolds.frame {cr : C → FlagMask} {s s' : M.MData}
    {gClob : List R} {vClob : List V} {fClob : FlagMask}
    (hfr : M.Frame cr s s' gClob vClob fClob) {t : Ty} {pd : PDst R V C t} {v : Val t}
    (hh : M.PDstHolds s t pd v) (hg : ∀ r, pd = .gpr r → r ∉ gClob)
    (hv : ∀ vr, pd = .vec vr → vr ∉ vClob)
    (hf : ∀ c (ht : t = .bool), pd = ht ▸ .flag c → FlagMask.disjoint (cr c) fClob = true) :
    M.PDstHolds s' t pd v := by
  cases pd with
  | gpr r => dsimp only [PDstHolds] at hh ⊢; rwa [hfr.1 r (hg r rfl)]
  | vec vr => dsimp only [PDstHolds] at hh ⊢; rwa [hfr.2.1 vr (hv vr rfl)]
  | flag c => dsimp only [PDstHolds] at hh ⊢; rwa [hfr.2.2 c (hf c rfl rfl)]

theorem AbiHolds.frame {s s' : M.MData} {gClob : List R} {vClob : List V}
    (hkg : M.KeepsGpr s s' gClob) (hkv : M.KeepsVec s s' vClob)
    {t : Ty} {a : AbiReg R V t} {v : Val t} (hh : M.AbiHolds s t a v)
    (hg : ∀ r, a = .gpr r → r ∉ gClob) (hv : ∀ vr, a = .vec vr → vr ∉ vClob) :
    M.AbiHolds s' t a v := by
  cases a with
  | gpr r => dsimp only [AbiHolds] at hh ⊢; rwa [hkg r (hg r rfl)]
  | vec vr => dsimp only [AbiHolds] at hh ⊢; rwa [hkv vr (hv vr rfl)]

end Machine

theorem VecHolds.of_setWidth_eq {v v' : BitVec 512} {w : SlotWidth} {t : Ty} {val : Val t}
    (hle : t.size ≤ w.bits) (heq : v'.setWidth w.bits = v.setWidth w.bits)
    (h : VecHolds v t val) : VecHolds v' t val := by
  refine ⟨h.1, ?_⟩
  rw [← BitVec.setWidth_setWidth_of_le v' hle, heq, BitVec.setWidth_setWidth_of_le v hle, h.2]

/-- Pack a list of 64-bit stack-slot granules into a 512-bit vector word starting at bit `shift`. -/
private def packSlotWordsAux : List (BitVec 64) → Nat → BitVec 512
  | [], _ => 0#512
  | w :: ws, shift => (w.setWidth 512 <<< shift) ||| packSlotWordsAux ws (shift + 64)

/-- Pack `w.slots` 64-bit slot granules into a 512-bit vector word
(inverse to `unpackSlotWords`). -/
def packSlotWords (w : SlotWidth) (ws : List (BitVec 64)) : BitVec 512 :=
  packSlotWordsAux (ws.take w.slots) 0

private theorem getLsbD_packSlotWordsAux (ws : List (BitVec 64)) (k idx : Nat) (hidx : idx < 512) :
    (packSlotWordsAux ws (64 * k)).getLsbD idx =
      if k ≤ idx / 64 then
        match ws[idx / 64 - k]? with
        | some w => w.getLsbD (idx % 64)
        | none => false
      else false := by
  induction ws generalizing k with
  | nil => simp [packSlotWordsAux]
  | cons w ws ih =>
    have hih := ih (k + 1)
    rw [Nat.mul_add, Nat.mul_one] at hih
    simp only [packSlotWordsAux, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hih]
    by_cases hlt : idx < 64 * k
    · have hkgt : ¬(k ≤ idx / 64) := by omega
      have hk1gt : ¬(k + 1 ≤ idx / 64) := by omega
      simp [hlt, hkgt, hk1gt]
    · have hk1 : ¬(idx < 64 * k) := hlt
      by_cases heq : idx / 64 = k
      · have hmod : idx - 64 * k = idx % 64 := by omega
        have hmodlt : idx % 64 < 512 := by omega
        simp [hk1, heq, hmod, hidx, hmodlt, Nat.not_succ_le_self]
      · have hk1ge : k + 1 ≤ idx / 64 := by omega
        have hge : k ≤ idx / 64 := by omega
        have hwfalse : w.getLsbD (idx - 64 * k) = false :=
          BitVec.getLsbD_of_ge w (idx - 64 * k) (by omega)
        have hget : (w :: ws)[idx / 64 - k]? = ws[idx / 64 - (k + 1)]? := by
          have : idx / 64 - k = (idx / 64 - (k + 1)) + 1 := by omega
          rw [this]; rfl
        simp [hk1, hwfalse, hk1ge, hget, hge]

private theorem extractLsb'_packSlotWordsAux (ws : List (BitVec 64)) (j : Nat)
    (hj512 : 64 * j + 64 ≤ 512) (hjlen : j < ws.length) :
    (packSlotWordsAux ws 0).extractLsb' (64 * j) 64 = ws[j] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have h := getLsbD_packSlotWordsAux ws 0 (64 * j + i) (by omega)
  simp only [Nat.mul_zero] at h
  rw [h]
  have hdiv : (64 * j + i) / 64 = j := by omega
  have hmod : (64 * j + i) % 64 = i := by omega
  simp [hdiv, hmod, List.getElem?_eq_getElem hjlen]

private theorem unpackSlotWords_getElem (w : SlotWidth) (v : BitVec 512) (j : Nat)
    (hj : j < w.slots) :
    (unpackSlotWords w v)[j]'(by rw [unpackSlotWords_length]; exact hj) =
      v.extractLsb' (64 * j) 64 := by
  cases w <;> simp only [SlotWidth.slots] at hj
  · rcases j with _ | j <;> first | rfl | omega
  · rcases j with _ | _ | j <;> first | rfl | omega
  · rcases j with _ | _ | _ | _ | j <;> first | rfl | omega
  · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega

theorem unpackSlotWords_packSlotWords (w : SlotWidth) (ws : List (BitVec 64))
    (hlen : ws.length = w.slots) : unpackSlotWords w (packSlotWords w ws) = ws := by
  refine List.ext_getElem (by rw [unpackSlotWords_length, hlen]) fun j _ hj2 => ?_
  have hj : j < w.slots := hlen ▸ hj2
  have hwle : 64 * j + 64 ≤ 512 := by have := w.slots_le_eight; omega
  have htake : ws.take w.slots = ws := List.take_of_length_le (Nat.le_of_eq hlen)
  rw [unpackSlotWords_getElem w (packSlotWords w ws) j hj, packSlotWords, htake]
  exact extractLsb'_packSlotWordsAux ws j hwle hj2

namespace FrameTarget
variable {R V C D : Type} {M : Machine R V C D} {f : FrameIsa R D} {condReads : C → FlagMask}

theorem sp_disj (ft : FrameTarget M f condReads) :
    f.sp ∉ f.scratch ∧ f.sp ∉ f.allocatable ∧ f.sp ∉ f.calleeSaved ∧
    f.sp ∉ f.argRegs ∧ f.sp ∉ f.retRegs ∧ f.sp ∉ f.raRegs :=
  ft.spec.sp_disj

theorem scratch_disj (ft : FrameTarget M f condReads) : ∀ r ∈ f.scratch,
    r ∉ f.allocatable ∧ r ∉ f.calleeSaved ∧ r ∉ f.argRegs ∧ r ∉ f.retRegs :=
  ft.spec.scratch_disj

theorem cs_disj (ft : FrameTarget M f condReads) :
    ∀ r ∈ f.calleeSaved, r ∉ f.allocatable ∧ r ∉ f.argRegs ∧ r ∉ f.retRegs :=
  ft.spec.cs_disj

theorem ra_disj (ft : FrameTarget M f condReads) : ∀ r ∈ f.raRegs,
    r ∉ f.allocatable ∧ r ∉ f.scratch ∧ r ∉ f.calleeSaved ∧ r ∉ f.argRegs ∧ r ∉ f.retRegs :=
  ft.spec.ra_disj

theorem argRegs_nodup (ft : FrameTarget M f condReads) : f.argRegs.Nodup :=
  ft.spec.argRegs_nodup

theorem retRegs_nodup (ft : FrameTarget M f condReads) : f.retRegs.Nodup :=
  ft.spec.retRegs_nodup

theorem retAddr_region (ft : FrameTarget M f condReads) :
    ∀ a ra m, ft.RetAddr a ra m → region a f.raBytes m :=
  ft.spec.retAddr_region

theorem raReg_of_raRegs (ft : FrameTarget M f condReads) : ∀ s s' ra,
    (∀ r ∈ f.raRegs, M.getGpr s' r = M.getGpr s r) → ft.raReg s ra → ft.raReg s' ra :=
  ft.spec.raReg_of_raRegs

theorem slots_le_frameSize (ft : FrameTarget M f condReads) : ∀ ns, 8 * ns ≤ f.frameSize ns :=
  ft.spec.slots_le_frameSize

theorem spOk_frame (ft : FrameTarget M f condReads) :
    ∀ sp ns, ft.spEntry sp → ft.spOk (sp - BitVec.ofNat 64 (f.frameSize ns)) :=
  ft.spec.spOk_frame

theorem spEntry_call (ft : FrameTarget M f condReads) : ∀ sp ns, ft.spEntry sp →
    ft.spEntry (sp - BitVec.ofNat 64 (f.frameSize ns) - BitVec.ofNat 64 f.raBytes) :=
  ft.spec.spEntry_call

theorem labelAddr_eq (ft : FrameTarget M f condReads) : ∀ {h} {k : Nat} {l},
    (M.prog h)[k]? = some (f.label l) →
    (∀ j < k, (M.prog h)[j]? ≠ some (f.label l)) → M.labelAddr h l = M.addrOf h k :=
  ft.spec.labelAddr_eq

theorem label_spec (ft : FrameTarget M f condReads) : ∀ {h} {k : Nat} {l s post},
    (M.prog h)[k]? = some (f.label l) → M.Run h (k + 1) s post → M.Run h k s post :=
  ft.spec.label_spec

theorem prologue_spec (ft : FrameTarget M f condReads) : ∀ {h k ns s ra G post},
    ft.raReg s ra → ft.spEntry (M.getGpr s f.sp) → f.frameSize ns + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ ft.RetAddr (M.getGpr s f.sp) ra ⋆
      region (M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize ns)) (f.frameSize ns) ⋆ G) →
    M.FallsTo condReads h k (f.prologue ns).1 (f.sp :: f.raRegs ++ f.scratch) [] (f.prologue ns).2 s
      (fun s' => M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize ns) ∧
        (M.mem s' =⋆ ft.Saved (M.getGpr s f.sp) ra ns ⋆
          region (M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize ns)) (8 * ns) ⋆ G)) post :=
  ft.spec.prologue_spec

theorem epilogue_spec (ft : FrameTarget M f condReads) : ∀ {h k ns s ra G post},
    ft.spOk (M.getGpr s f.sp) → f.frameSize ns + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ ft.Saved (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize ns)) ra ns ⋆ G) →
    M.FallsTo condReads h k (f.epilogue ns).1 (f.sp :: f.raRegs ++ f.scratch) [] (f.epilogue ns).2 s
      (fun s' => M.getGpr s' f.sp = M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize ns) ∧
        ft.raReg s' ra ∧
        (M.mem s' =⋆ ft.RetAddr (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize ns)) ra ⋆
          region (M.getGpr s f.sp + BitVec.ofNat 64 (8 * ns))
            (f.frameSize ns - 8 * ns) ⋆ G)) post :=
  ft.spec.epilogue_spec

theorem slotSt_spec (ft : FrameTarget M f condReads) : ∀ {h k i r s G post},
    r ∉ f.scratch → ft.spOk (M.getGpr s f.sp) →
    (M.mem s =⋆ region (M.getGpr s f.sp + BitVec.ofNat 64 (8 * i)) 8 ⋆ G) →
    M.FallsTo condReads h k (f.slotSt i r) f.scratch [] FlagMask.none s
      (fun s' => M.mem s' =⋆
        cell64 (M.getGpr s f.sp + BitVec.ofNat 64 (8 * i)) (M.getGpr s r) ⋆ G) post :=
  ft.spec.slotSt_spec

theorem slotLd_spec (ft : FrameTarget M f condReads) : ∀ {h k i rd v s G post},
    rd ∉ f.scratch → ft.spOk (M.getGpr s f.sp) →
    (M.mem s =⋆ cell64 (M.getGpr s f.sp + BitVec.ofNat 64 (8 * i)) v ⋆ G) →
    M.FallsTo condReads h k (f.slotLd rd i) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = v ∧ M.mem s' = M.mem s) post :=
  ft.spec.slotLd_spec

theorem canonAbi_spec (ft : FrameTarget M f condReads) : ∀ {h k t r v s post},
    (t = .bool ∨ ∃ n ∈ f.bitWidths, t = .bits n) → r ∉ f.scratch →
    GprHolds (M.getGpr s r) t v →
    M.FallsTo condReads h k (f.canonAbi t r).1 (r :: f.scratch) [] (f.canonAbi t r).2 s
      (fun s' => AbiGprHolds (M.getGpr s' r) t v ∧ M.mem s' = M.mem s) post :=
  ft.spec.canonAbi_spec

theorem call_spec (ft : FrameTarget M f condReads) : ∀ {h k sym s G post},
    (f.call sym).IsInfixAt (M.prog h) k →
    (M.mem s =⋆ region (M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes) f.raBytes ⋆ G) →
    (∀ s', M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes →
      M.Frame condReads s s' (f.sp :: f.raRegs ++ f.scratch) [] FlagMask.all →
      ft.raReg s' (M.addrOf h (k + (f.call sym).length)) →
      (M.mem s' =⋆
        ft.RetAddr (M.getGpr s' f.sp) (M.addrOf h (k + (f.call sym).length)) ⋆ G) →
      Eventually (M.step h) post (M.mkState s' (M.labelAddr h sym))) →
    M.Run h k s post :=
  ft.spec.call_spec

theorem exitJmp_spec (ft : FrameTarget M f condReads) : ∀ {h k sym s post},
    (f.exitJmp sym).IsInfixAt (M.prog h) k →
    (∀ s', M.Frame condReads s s' f.scratch [] FlagMask.none → M.mem s' = M.mem s →
      Eventually (M.step h) post (M.mkState s' (M.labelAddr h sym))) →
    M.Run h k s post :=
  ft.spec.exitJmp_spec

theorem ret_spec (ft : FrameTarget M f condReads) : ∀ {h k s ra R post},
    f.ret.IsInfixAt (M.prog h) k → ft.raReg s ra →
    (M.mem s =⋆ ft.RetAddr (M.getGpr s f.sp) ra ⋆ R) →
    (∀ s', M.KeepsGpr s s' (f.sp :: f.scratch) → M.KeepsVec s s' [] →
      M.getGpr s' f.sp = M.getGpr s f.sp + BitVec.ofNat 64 f.raBytes →
      M.mem s' = M.mem s → Eventually (M.step h) post (M.mkState s' ra)) →
    M.Run h k s post :=
  ft.spec.ret_spec

theorem enterFn_spec (ft : FrameTarget M f condReads) :
    ∀ {fn h k nslots saved s ra G post},
    f.enterFn? = some fn →
    ft.raReg s ra → ft.spEntry (M.getGpr s f.sp) →
    saved.Nodup → (∀ r ∈ saved, r ∈ f.calleeSaved) →
    f.frameSize (nslots + saved.length) + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ ft.RetAddr (M.getGpr s f.sp) ra ⋆
      region (M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize (nslots + saved.length)))
        (f.frameSize (nslots + saved.length)) ⋆ G) →
    M.FallsTo condReads h k (fn nslots saved).1 (f.sp :: f.raRegs ++ f.scratch) []
      (fn nslots saved).2 s
      (fun s' => M.getGpr s' f.sp =
          M.getGpr s f.sp - BitVec.ofNat 64 (f.frameSize (nslots + saved.length)) ∧
        (M.mem s' =⋆ region (M.getGpr s' f.sp) (8 * nslots) ⋆
          ft.CsFrame (M.getGpr s f.sp) ra nslots (saved.map (M.getGpr s)) ⋆ G)) post :=
  ft.spec.enterFn_spec

theorem leaveFn_spec (ft : FrameTarget M f condReads) :
    ∀ {fn h k nslots saved s₀ s ra G post},
    f.leaveFn? = some fn →
    saved.Nodup → (∀ r ∈ saved, r ∈ f.calleeSaved) →
    ft.spOk (M.getGpr s f.sp) →
    f.frameSize (nslots + saved.length) + f.raBytes ≤ 2 ^ 64 →
    (M.mem s =⋆ region (M.getGpr s f.sp) (8 * nslots) ⋆
      ft.CsFrame (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize (nslots + saved.length)))
        ra nslots (saved.map (M.getGpr s₀)) ⋆ G) →
    M.FallsTo condReads h k (fn nslots saved).1
      (saved ++ (f.sp :: f.raRegs ++ f.scratch)) [] (fn nslots saved).2 s
      (fun s' => M.getGpr s' f.sp =
          M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize (nslots + saved.length)) ∧
        ft.raReg s' ra ∧
        (∀ r ∈ saved, M.getGpr s' r = M.getGpr s₀ r) ∧
        (M.mem s' =⋆
          ft.RetAddr (M.getGpr s f.sp + BitVec.ofNat 64 (f.frameSize (nslots + saved.length)))
            ra ⋆
          region (M.getGpr s f.sp) (f.frameSize (nslots + saved.length)) ⋆ G)) post :=
  ft.spec.leaveFn_spec

theorem callIdxReg_disj (ft : FrameTarget M f condReads) : ∀ {r}, f.callIdxReg? = some r →
    r ∈ f.allocatable ∧ r ∉ f.argRegs ∧ r ∉ f.scratch ∧ r ∉ f.calleeSaved ∧
    r ∉ f.raRegs ∧ r ≠ f.sp :=
  ft.spec.callIdxReg_disj

theorem callTable_spec (ft : FrameTarget M f condReads) : ∀ {h k tblName r} {idx : BitVec 32}
    {s G post},
    f.callIdxReg? = some r →
    (f.callTable tblName r).IsInfixAt (M.prog h) k →
    AbiGprHolds (M.getGpr s r) i32 idx →
    (M.mem s =⋆ region (M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes) f.raBytes ⋆ G) →
    (∀ s', M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes →
      M.Frame condReads s s' (f.sp :: f.raRegs ++ f.scratch) [] FlagMask.all →
      ft.raReg s' (M.addrOf h (k + (f.callTable tblName r).length)) →
      (M.mem s' =⋆
        ft.RetAddr (M.getGpr s' f.sp) (M.addrOf h (k + (f.callTable tblName r).length)) ⋆ G) →
      Eventually (M.step h) post
        (M.mkState s' (M.ofBits
          (M.addrBits (M.labelAddr h tblName) +
            BitVec.ofNat 64 (f.tableStride * idx.toNat))))) →
    M.Run h k s post :=
  ft.spec.callTable_spec

theorem roAddr_spec (ft : FrameTarget M f condReads) : ∀ {fn h k rd sym s post},
    f.roAddr? = some fn → rd ∉ f.scratch → rd ≠ f.sp →
    M.FallsTo condReads h k (fn rd sym) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = M.addrBits (M.labelAddr h sym) ∧ M.mem s' = M.mem s) post :=
  ft.spec.roAddr_spec

theorem spOff_spec (ft : FrameTarget M f condReads) : ∀ {fn h k rd off s post},
    f.spOff? = some fn → rd ∉ f.scratch → rd ≠ f.sp →
    M.FallsTo condReads h k (fn rd off) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = M.getGpr s f.sp + BitVec.ofNat 64 off ∧
        M.mem s' = M.mem s) post :=
  ft.spec.spOff_spec

theorem spFrame_aligned (ft : FrameTarget M f condReads) :
    f.spOff?.isSome = true →
    ∀ sp ns, ft.spEntry sp → (sp - BitVec.ofNat 64 (f.frameSize ns)).toNat % 16 = 0 :=
  ft.spec.spFrame_aligned

theorem callIndReg_disj (ft : FrameTarget M f condReads) : ∀ {r}, f.callIndReg? = some r →
    r ∈ f.allocatable ∧ r ∉ f.argRegs ∧ r ∉ f.scratch ∧ r ∉ f.calleeSaved ∧
    r ∉ f.raRegs ∧ r ≠ f.sp :=
  ft.spec.callIndReg_disj

theorem callInd_spec (ft : FrameTarget M f condReads) : ∀ {fn h k r s G post},
    f.callIndReg? = some r → f.callInd? = some fn →
    (fn r).IsInfixAt (M.prog h) k →
    (M.mem s =⋆ region (M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes) f.raBytes ⋆ G) →
    (∀ s', M.getGpr s' f.sp = M.getGpr s f.sp - BitVec.ofNat 64 f.raBytes →
      M.Frame condReads s s' (f.sp :: f.raRegs ++ f.scratch) [] FlagMask.all →
      ft.raReg s' (M.addrOf h (k + (fn r).length)) →
      (M.mem s' =⋆ ft.RetAddr (M.getGpr s' f.sp) (M.addrOf h (k + (fn r).length)) ⋆ G) →
      Eventually (M.step h) post (M.mkState s' (M.ofBits (M.getGpr s r)))) →
    M.Run h k s post :=
  ft.spec.callInd_spec

theorem fnAddr_spec (ft : FrameTarget M f condReads) : ∀ {fn h k rd sym s post},
    f.fnAddr? = some fn → rd ∉ f.scratch → rd ≠ f.sp →
    M.FallsTo condReads h k (fn rd sym) (rd :: f.scratch) [] FlagMask.none s
      (fun s' => M.getGpr s' rd = M.addrBits (M.labelAddr h sym) ∧ M.mem s' = M.mem s) post :=
  ft.spec.fnAddr_spec

end FrameTarget

theorem Target.FnSpec_iff_FnSpecGen (T : Target) {h : T.mach.Host} {sym : Sym}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    T.FnSpec h sym spec n nX ↔ T.FnSpecGen h none (T.mach.labelAddr h sym) spec n nX :=
  Iff.rfl

theorem Target.FnSpecRo_iff_FnSpecGen (T : Target) {h : T.mach.Host} {ro : RoState} {sym : Sym}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    T.FnSpecRo h ro sym spec n nX ↔
      T.FnSpecGen h (some ro) (T.mach.labelAddr h sym) spec n nX :=
  Iff.rfl

theorem Target.FnSpecGen.of_spec {T : Target} {h : T.mach.Host} {ro? : Option RoState}
    {addr : T.mach.Addr} {as bs : List Ty} {spec₁ spec₂ : Spec as bs} {n nX : Nat}
    (him : ∀ args m Q X, spec₂ args m Q X → spec₁ args m Q X)
    (hf : T.FnSpecGen h ro? addr spec₁ n nX) :
    T.FnSpecGen h ro? addr spec₂ n nX := by
  cases ro? with
  | none => exact fun args m Q X hs => hf args m Q X (him args m Q X hs)
  | some _ => exact fun args m Q X hs => hf args m Q X (him args m Q X hs)

theorem Target.CodeAddrOk_empty (T : Target) (h : T.mach.Host) :
    T.CodeAddrOk h RoState.empty :=
  fun _ _ hp => by cases hp

theorem Target.CodeSpecOk_empty (T : Target) (h : T.mach.Host) (ro : RoState) (n nX : Nat) :
    T.CodeSpecOk h ro (fun _ _ _ _ _ _ _ => False) n nX :=
  fun _ _ _ _ _ _ _ h => False.elim h

theorem Target.TablesOk.mono {T : Target} {h : T.mach.Host} {t₁ t₂ : List CallTable}
    (ht : T.TablesOk h t₂) (hsub : ∀ tbl ∈ t₁, tbl ∈ t₂) : T.TablesOk h t₁ :=
  fun tbl hmem => ht tbl (hsub tbl hmem)

theorem Target.FnSpecRo_empty_iff (T : Target) {h : T.mach.Host} {sym : Sym} {as bs : List Ty}
    {spec : Spec as bs} {n nX : Nat} :
    T.FnSpecRo h RoState.empty sym spec n nX ↔ T.FnSpec h sym spec n nX := by
  have hemp : ∀ (R : Mem 64 → Prop), (Eq (∅ : Mem 64) ⋆ R) = R := fun R => by
    rw [eq_empty_eq_emp]; exact Std.ExtHashMap.emp_sep R
  constructor
  · intro hf args m Q X hspec s ra R hargs hra hsp hmem
    have h1 := hf args m Q X hspec s ra R hargs hra hsp (by simpa [RoState.empty, hemp] using hmem)
    simpa [RoState.empty, hemp] using h1
  · intro hf
    exact Target.FnSpecRo.of_fnSpec T hf

/-! ## 3. Shared BitVec Flag Bridges (`sub` zero, carry/no-borrow, and signed `(N != V)`) -/

private theorem int_add_emod_self (d m : Int) : (d + m) % m = d % m := by
  rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]

/-- Relates `d.bmod m` negative/overflow XOR to `d < 0` when `-(2 * H) < d < 2 * H` and
`m = 2 * H` (`H > 0`). Shared by x86-64 `SF != OF` and AArch64 `N != V` subtraction proofs. -/
theorem bmod_two_pow_slt_iff (m : Nat) (H : Int) (hm : (m : Int) = 2 * H) (hpos : 0 < H)
    (d : Int) (hd1 : -(2 * H) < d) (hd2 : d < 2 * H) :
    (decide (d.bmod m < 0) != (d.bmod m != d)) = decide (d < 0) := by
  have hpow2 : ((m : Int) + 1) / 2 = H := by omega
  have hbmod : d.bmod m =
      if d < -H then d + 2 * H else if H ≤ d then d - 2 * H else d := by
    rw [Int.bmod_def, hpow2, hm]
    by_cases hlt : d < -H
    · have hmod : d % (2 * H) = d + 2 * H := by
        rw [← int_add_emod_self d (2 * H)]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      simp only [hlt, ↓reduceIte, hmod]
      split <;> first | rfl | (exfalso; omega)
    · by_cases hge : H ≤ d
      · have hmod : d % (2 * H) = d := Int.emod_eq_of_lt (by omega) (by omega)
        simp only [hlt, hge, ↓reduceIte, hmod]
        split <;> first | rfl | (exfalso; omega)
      · by_cases h0 : 0 ≤ d
        · have hmod : d % (2 * H) = d := Int.emod_eq_of_lt h0 (by omega)
          simp only [hlt, hge, ↓reduceIte, hmod]
          split <;> first | rfl | (exfalso; omega)
        · have hmod : d % (2 * H) = d + 2 * H := by
            rw [← int_add_emod_self d (2 * H)]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          simp only [hlt, hge, ↓reduceIte, hmod]
          split <;> first | (exfalso; omega) | omega
  rw [hbmod]
  by_cases hlt : d < -H
  · have hn0 : ¬ (d + 2 * H < 0) := by omega
    have hne : d + 2 * H ≠ d := by omega
    simp only [hlt, ↓reduceIte, hn0, decide_false, Bool.false_bne]
    simpa [show d < 0 by omega] using hne
  · by_cases hge : H ≤ d
    · have hn0 : d - 2 * H < 0 := by omega
      have hne : d - 2 * H ≠ d := by omega
      simp only [hlt, hge, ↓reduceIte, hn0, decide_true, Bool.true_bne]
      simpa [show ¬ d < 0 by omega] using hne
    · simp only [hlt, hge, ↓reduceIte, bne_self_eq_false, Bool.bne_false]

/-- Width-polymorphic signed comparison flag bridge (`n > 0`):
`((x - y).msb != ((x - y).toInt != x.toInt - y.toInt)) = x.slt y`. -/
theorem bitvec_sub_slt_iff {n : Nat} (hn : 0 < n) (x y : BitVec n) :
    ((x - y).msb != ((x - y).toInt != x.toInt - y.toInt)) = x.slt y := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_sub, BitVec.slt]
  have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have h2pow : ((2 ^ n : Nat) : Int) = 2 * ((2 ^ (n - 1) : Nat) : Int) := by
    have hnat : 2 ^ n = 2 * 2 ^ (n - 1) := by
      calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) hn1
        _ = 2 * 2 ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hpos : (0 : Int) < ((2 ^ (n - 1) : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (a := 2) (n := n - 1) (by decide)
  have hx1 := @BitVec.le_toInt n x; have hx2 := @BitVec.toInt_lt n x
  have hy1 := @BitVec.le_toInt n y; have hy2 := @BitVec.toInt_lt n y
  have hpowInt : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) := by norm_cast
  rw [← hpowInt] at hx1 hx2 hy1 hy2
  have heq := bmod_two_pow_slt_iff (2 ^ n) ((2 ^ (n - 1) : Nat) : Int) h2pow hpos
    (x.toInt - y.toInt) (by omega) (by omega)
  by_cases hlt : x.toInt < y.toInt
  · have hlt' : x.toInt - y.toInt < 0 := by omega
    simpa [hlt, hlt'] using heq
  · have hlt' : ¬ x.toInt - y.toInt < 0 := by omega
    simpa [hlt, hlt'] using heq

/-- Zero-flag bridge for `x - y == 0#n`. -/
theorem bitvec_sub_eq_zero_iff {n : Nat} (x y : BitVec n) :
    (x - y == 0#n) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [← BitVec.sub_add_cancel x y, h, BitVec.zero_add],
    fun h => by subst h; exact BitVec.sub_self x⟩

/-- Carry / no-borrow bridge for subtraction: `(x - y).toNat == x.toNat - y.toNat` in `Int`
equals `!x.ult y`. -/
theorem bitvec_sub_noBorrow_iff {n : Nat} (x y : BitVec n) :
    (((x - y).toNat : Int) == (x.toNat : Int) - (y.toNat : Int)) = !x.ult y := by
  have hx := x.isLt; have hy := y.isLt
  by_cases hyx : y.toNat ≤ x.toNat
  · have hmod : (x - y).toNat = x.toNat - y.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hyx)
    have hnult : x.ult y = false := decide_eq_false (by omega)
    simp [hmod, Int.ofNat_sub hyx, hnult]
  · have hult : x.ult y = true := decide_eq_true (by omega)
    rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega), hult]
    simp only [Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    omega

end LeanQbe.T
