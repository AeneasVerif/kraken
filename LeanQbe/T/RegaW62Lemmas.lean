module

public import LeanQbe.T.RegaLemmas1
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.Logic.MemLemmas

/-!
# Wave 6.2-A Checked Lowering Proofs (`T.RegaW62Lemmas`)

Verifies all `RegaW62` symbolic-allocator extensions (`OPT-7` + `OPT-10`):
* Operand / address lookup (`tryGpr_ok`, `findGprFor_ok`, `tryVec_ok`, `tryFlag_ok`,
  `tryArgPref_ok`, `tryArg_ok`, `pickPArgsCode_ok`, `pickPArgs_ok`, `tryAddr_ok`, `tryAddrZext_ok`).
* Scratch-constant-aware lowering (`lowerLoadScr_ok`, `lowerStoreScr_ok`, `lowerOpScr_ok`).
* Zero-cost reg op elision (`elideRegOp?_ok`), load-truncation fusion (`tryLoadTrunc_ok`), and
  dead-low widening multiply (`tryMulHi_ok`).
* Cross-block `.gprZ` entry/parameter checking (`LocZOk`, `LiveZOk`, `ParamZVal`, `ParamsZOk`,
  `holdsZLoc_ok`, `entryZOk_ok`, `buildEntryBaseZ_ok`, `bindBlockParamsZ_ok`).
* Label-cleanliness helpers (`*_some`, `*_clean`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Rega

/-! ## Pure helpers & Cross-Block `.gprZ` Invariants -/

theorem zip_levels_mem {G : VCtx} : ∀ {ts : List Ty} {rvs : Tup Val ts} {nv : Nat} {p},
    p ∈ (Tup.zip rvs (Tup.levels ts nv) : VCtx) ++ G → p ∈ G ∨ (nv ≤ p.2.2 ∧ p.2.2 < nv + ts.length)
  | [], _, _, _, h => Or.inl (by simpa [Tup.zip] using h)
  | _ :: _, _, nv, p, h => by
    simp only [Tup.zip, Tup.levels, List.cons_append, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨Nat.le_refl _, by simp⟩
    · rcases zip_levels_mem h with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Nat.le_of_succ_le h.1, ?_⟩
        rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact h.2

/-- Canonical ABI zero-extension obligation for a live entry `(sa, loc)`. -/
@[expose]
def LocZOk {R V C D : Type} (M : Machine R V C D) (G : VCtx) (s : M.MData)
    (σ : List (BitVec 64)) (sa : SymArg) : Loc R V C → Prop
  | .gpr r => match sa with
    | .var _ => SymZ G (M.getGpr s r) sa
    | .immBits _ c => M.getGpr s r = c
    | .immBool b => M.getGpr s r = (if b then 1#64 else 0#64)
    | .immVec _ _ => False
  | .slot i w => w = .w64 ∧ match sa with
    | .var _ => ∃ w64, σ[i]? = some w64 ∧ SymZ G w64 sa
    | _ => False
  | .vec _ | .flag _ => False

/-- Pairwise `.gprZ` obligations across an `Entry.live` / `Entry.liveZ` list. -/
@[expose]
def LiveZOk {R V C D : Type} (M : Machine R V C D) (G : VCtx) (s : M.MData)
    (σ : List (BitVec 64)) : List (SymArg × Loc R V C) → List Bool → Prop
  | [], _ | _, [] => True
  | (sa, loc) :: rest, z :: zs => (z = true → LocZOk M G s σ sa loc) ∧ LiveZOk M G s σ rest zs

/-- Canonical ABI zero-extension obligation for a block parameter value placed at `loc`. -/
@[expose]
def ParamZVal {R V C D : Type} (M : Machine R V C D) (s : M.MData) (σ : List (BitVec 64))
    (t : Ty) (v : Val t) : Loc R V C → Prop
  | .gpr r => AbiGprHolds (M.getGpr s r) t v
  | .slot i w => w = .w64 ∧ ∃ w64, σ[i]? = some w64 ∧ AbiGprHolds w64 t v
  | .vec _ | .flag _ => False

/-- Pairwise `.gprZ` obligations across block parameters `(ts, xs, ploc, plocZ)`. -/
@[expose]
def ParamsZOk {R V C D : Type} (M : Machine R V C D) (s : M.MData) (σ : List (BitVec 64)) :
    (ts : List Ty) → Tup Val ts → List (Loc R V C) → List Bool → Prop
  | [], (), _, _ | _, _, [], _ | _, _, _, [] => True
  | t :: ts, (v, vs), loc :: locs, z :: zs =>
    (z = true → ParamZVal M s σ t v loc) ∧ ParamsZOk M s σ ts vs locs zs

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

/-! ## Operand and address lookups -/

theorem tryGpr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {sa : SymArg}
    {k : T.Reg → Option α} {res : α} (h : tryGpr T.toIsa st.regs sa k = some res) :
    ∃ r, k r = some res ∧ r ∉ T.frame.scratch ∧ GprSym G (T.mach.getGpr s r) sa := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gpr r =>
    simp only at hk; split at hk
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨r, hk, by simpa using hc.1, gprSym_match (hA.regs _ hmem) hc.2⟩
    · simp at hk
  | gprZ r =>
    simp only at hk; split at hk
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨r, hk, by simpa using hc.1, gprSym_match (hA.regs _ hmem).1 hc.2⟩
    · simp at hk
  | vec _ | flag _ => simp at hk

theorem findGprFor_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {sa : SymArg} {r : T.Reg}
    (h : findGprFor T.toIsa true st.regs sa = some r) :
    r ∉ T.frame.scratch ∧ GprSym G (T.mach.getGpr s r) sa := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gpr r' =>
    simp only at hk; split at hk
    · next hc =>
      simp only [Option.some.injEq] at hk; subst hk
      simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hc
      exact ⟨by simpa using hc.1, gprSym_match (hA.regs _ hmem) hc.2⟩
    · simp at hk
  | gprZ r' =>
    simp only at hk; split at hk
    · next hc =>
      simp only [Option.some.injEq] at hk; subst hk
      simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hc
      exact ⟨by simpa using hc.1, gprSym_match (hA.regs _ hmem).1 hc.2⟩
    · simp at hk
  | vec _ | flag _ => simp at hk

theorem findGprZFor_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {x : Nat} {r : T.Reg}
    (h : findGprZFor T.toIsa st.regs x = some r) :
    r ∉ T.frame.scratch ∧ SymZ G (T.mach.getGpr s r) (.var x) := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gprZ r' =>
    simp only at hk; split at hk
    · next hc =>
      simp only [Option.some.injEq] at hk; subst hk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain rfl := symArgEq_eq hc.2
      exact ⟨by simpa using hc.1, (hA.regs _ hmem).2⟩
    · simp at hk
  | gpr _ | vec _ | flag _ => simp at hk

theorem tryVec_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {sa : SymArg}
    {k : T.VReg → Option α} {res : α} (h : tryVec T.toIsa st.regs sa k = some res) :
    ∃ v, k v = some res ∧ v ∉ T.vec.vecScratch ∧ VecSym G .w512 (T.mach.getVec s v) sa := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | vec v =>
    simp only at hk; split at hk
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have := hA.regs _ hmem
      rw [symArgEq_eq hc.2] at this
      exact ⟨v, hk, by simpa using hc.1, this⟩
    · simp at hk
  | gpr _ | gprZ _ | flag _ => simp at hk

theorem tryFlag_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {pref : List T.Cond}
    {sa : SymArg} {k : T.Cond → Option α} {res : α}
    (h : tryFlag T.toIsa st.regs pref sa k = some res) :
    ∃ c, k c = some res ∧ FlagSym G (T.mach.evalCond s c) sa := by
  rcases orElse_eq_some h with h | h
  · obtain ⟨c, -, hk⟩ := List.exists_of_findSome?_eq_some h
    split at hk
    · next hc =>
      obtain ⟨⟨sa', rl⟩, hmem, hp⟩ := List.any_eq_true.mp hc
      simp only [Bool.and_eq_true] at hp
      have := hA.regs _ hmem
      rw [regLocEq_eq hp.2, symArgEq_eq hp.1] at this
      exact ⟨c, hk, this⟩
    · simp at hk
  · obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
    cases rl with
    | flag c =>
      simp only at hk; split at hk
      · next hc =>
        have := hA.regs _ hmem
        rw [symArgEq_eq hc] at this
        exact ⟨c, hk, this⟩
      · simp at hk
    | gpr _ | gprZ _ | vec _ => simp at hk

theorem tryArgPref_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {pref : List T.Cond}
    {preferReg : Bool} {t : Ty} {a₁ : Arg Val t} {a : Arg VNat t}
    {k : PArg T.Reg T.VReg T.Cond t → Option α} {res : α}
    (hrel : ArgRel G t a₁ a) (h : tryArgPref T.toIsa st pref preferReg t a k = some res) :
    ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
      (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧ T.mach.PArgHolds s t pa a₁.val := by
  cases hrel with
  | var hm =>
    cases t with
    | bool =>
      rcases orElse_eq_some h with h | h
      · obtain ⟨c, hk, hf⟩ := tryFlag_ok hA h
        exact ⟨.flag c, hk, by simp [PArg.gprs], by simp, (hf _ _ hm).symm⟩
      · obtain ⟨r, hk, hr, hg⟩ := tryGpr_ok hA h
        exact ⟨.gpr r, hk, by simpa [PArg.gprs] using hr, by simp, hg _ _ hm⟩
    | bits _ =>
      obtain ⟨r, hk, hr, hg⟩ := tryGpr_ok hA h
      exact ⟨.gpr r, hk, by simpa [PArg.gprs] using hr, by simp, hg _ _ hm⟩
    | pair _ _ =>
      obtain ⟨v, hk, hv, hg⟩ := tryVec_ok hA h
      exact ⟨.vec v, hk, by simp [PArg.gprs], by rintro _ ⟨⟩; exact hv, (hg _ _ hm).2⟩
    | float _ => simp [tryArgPref] at h
  | imm c =>
    have imm : k (.imm c) = some res → ∃ pa, k pa = some res ∧
      (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
        (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧ T.mach.PArgHolds s t pa (Arg.imm c).val :=
      fun hk => ⟨.imm _, hk, by simp [PArg.gprs], by simp, by cases t <;> rfl⟩
    cases t with
    | bool =>
      rcases orElse_eq_some h with h | h
      · obtain ⟨c', hk, hf⟩ := tryFlag_ok hA h
        exact ⟨.flag c', hk, by simp [PArg.gprs], by simp, hf⟩
      rcases orElse_eq_some h with h | h
      · exact imm h
      · obtain ⟨r, hk, hr, hg⟩ := tryGpr_ok hA h
        exact ⟨.gpr r, hk, by simpa [PArg.gprs] using hr, by simp, hg⟩
    | bits w =>
      have regArm : tryGpr T.toIsa st.regs (.immBits w (c.setWidth 64)) (fun r => k (.gpr r)) =
            some res →
          ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
            (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧
            T.mach.PArgHolds s (.bits w) pa (Arg.imm c).val := by
        intro hr
        obtain ⟨r, hk, hns, hg⟩ := tryGpr_ok hA hr
        refine ⟨.gpr r, hk, by simpa [PArg.gprs] using hns, by simp, hg.1, ?_⟩
        rw [hg.2]
        exact (BitVec.setWidth_setWidth_of_le c hg.1).trans (BitVec.setWidth_eq c)
      dsimp only [tryArgPref] at h
      split at h
      · rcases orElse_eq_some h with h | h
        · exact regArm h
        · exact imm h
      · rcases orElse_eq_some h with h | h
        · exact imm h
        · split at h
          · exact regArm h
          · simp at h
    | pair a b =>
      rcases orElse_eq_some h with h | h
      · exact imm h
      split at h
      · simp at h
      · obtain ⟨v, hk, hv, hg⟩ := tryVec_ok hA h
        exact ⟨.vec v, hk, by simp [PArg.gprs], by rintro _ ⟨⟩; exact hv,
          immVec_vecHolds (vecWidth?_spec ‹_›).1 hg.2⟩
    | float _ => simp [tryArgPref] at h

theorem tryArg_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {pref : List T.Cond} {t : Ty}
    {a₁ : Arg Val t} {a : Arg VNat t} {k : PArg T.Reg T.VReg T.Cond t → Option α} {res : α}
    (hrel : ArgRel G t a₁ a) (h : tryArg T.toIsa st pref t a k = some res) :
    ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
      (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧ T.mach.PArgHolds s t pa a₁.val :=
  tryArgPref_ok hA hrel h

theorem pickPArgsCode_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {pref : List T.Cond}
    {sig₀ rs₀ : List Ty} (code : OpCode sig₀ rs₀) :
    ∀ {sig : List Ty} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
      {k : Tup (PArg T.Reg T.VReg T.Cond) sig → Option α} {res : α},
    TRel (ArgRel G) args₁ args → pickPArgsCode T.toIsa st pref code args k = some res →
    ∃ pas, k pas = some res ∧ (∀ r ∈ tupArgGprs pas, r ∉ T.frame.scratch) ∧
      (∀ v ∈ tupArgVecs pas, v ∉ T.vec.vecScratch) ∧ TRel (T.mach.PArgHolds s) pas (vals args₁) :=
          by
  intro sig args₁ args k res hrel h
  induction hrel generalizing res with
  | nil => exact ⟨(), h, by simp [tupArgGprs], by simp [tupArgVecs], .nil⟩
  | cons ha _ ih =>
    simp only [pickPArgsCode] at h
    obtain ⟨pa, hk, hg, hv, hp⟩ := tryArgPref_ok hA ha h
    obtain ⟨pas, hk', hg', hv', hp'⟩ := ih (k := fun pas => k (pa, pas)) hk
    refine ⟨(pa, pas), hk', ?_, ?_, .cons hp hp'⟩
    · cases pa <;> simp_all [tupArgGprs, PArg.gprs]
    · cases pa <;> simp_all [tupArgVecs]

theorem pickPArgs_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {pref : List T.Cond} :
    ∀ {sig : List Ty} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
      {k : Tup (PArg T.Reg T.VReg T.Cond) sig → Option α} {res : α},
    TRel (ArgRel G) args₁ args → pickPArgs T.toIsa st pref args k = some res →
    ∃ pas, k pas = some res ∧ (∀ r ∈ tupArgGprs pas, r ∉ T.frame.scratch) ∧
      (∀ v ∈ tupArgVecs pas, v ∉ T.vec.vecScratch) ∧ TRel (T.mach.PArgHolds s) pas (vals args₁) :=
          by
  intro sig args₁ args k res hrel h
  induction hrel generalizing res with
  | nil => exact ⟨(), h, by simp [tupArgGprs], by simp [tupArgVecs], .nil⟩
  | cons ha _ ih =>
    simp only [pickPArgs] at h
    obtain ⟨pa, hk, hg, hv, hp⟩ := tryArg_ok hA ha h
    obtain ⟨pas, hk', hg', hv', hp'⟩ := ih (k := fun pas => k (pa, pas)) hk
    refine ⟨(pa, pas), hk', ?_, ?_, .cons hp hp'⟩
    · cases pa <;> simp_all [tupArgGprs, PArg.gprs]
    · cases pa <;> simp_all [tupArgVecs]

theorem findAddrCseGpr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {base idx sh : Nat} {d : BitVec 64}
    {r : T.Reg} {off : Int64} (h : findAddrCseGpr T.toIsa st base idx sh d = some (r, off))
    {vb vi : BitVec 64} (hmb : ⟨i64, vb, base⟩ ∈ G) (hmi : ⟨i64, vi, idx⟩ ∈ G) :
    r ∉ T.frame.scratch ∧
      T.mach.getGpr s r + off.toBitVec = vb + (vi <<< sh) + d := by
  unfold findAddrCseGpr at h
  split at h; · simp at h
  obtain ⟨⟨sa', rl⟩, hmem, hb⟩ := List.exists_of_findSome?_eq_some h
  cases sa' with
  | immBool _ | immBits _ _ | immVec _ _ => cases rl <;> simp at hb
  | var p =>
    have check : ∀ (r' : T.Reg), GprSym G (T.mach.getGpr s r') (.var p) →
        (if T.frame.scratch.contains r' then none
         else match addrDefOf true st.defs p with
           | some (.addrSum b' i' sh' d') =>
             if Nat.beq b' base && Nat.beq i' idx && Nat.beq sh' sh &&
                 (d' == d || d' == 0#64) then
               some (r', Int64.ofBitVec (d - d'))
             else none
           | _ => none) = some (r, off) →
        r ∉ T.frame.scratch ∧
          T.mach.getGpr s r + off.toBitVec = vb + (vi <<< sh) + d := by
      intro r' hgp hc
      split at hc; · simp at hc
      rename_i hns
      have hrns : r' ∉ T.frame.scratch := by simpa using hns
      cases hdef : addrDefOf true st.defs p with
      | none => simp [hdef] at hc
      | some df =>
        cases df with
        | addrSum b' i' sh' d' =>
          simp only [hdef] at hc; split at hc
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
            obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩ := hcond
            have hdp := addrDefOf_ok hA.defs hdef
            obtain ⟨vp, hmp⟩ := hdp.2
            obtain ⟨vb', vi', hmb', hmi', hvp⟩ := hdp.1 vp hmp
            obtain rfl := hA.ctx_uniq hmb' hmb
            obtain rfl := hA.ctx_uniq hmi' hmi
            have hgr : T.mach.getGpr s r' = vp := by
              simpa [GprHolds, BitVec.setWidth_eq] using (hgp i64 vp hmp).2
            refine ⟨hrns, ?_⟩
            rw [hgr, hvp, Int64.toBitVec_ofBitVec, BitVec.add_assoc,
              BitVec.add_comm d' (d - d'), BitVec.sub_add_cancel]
          · simp at hc
        | _ => simp [hdef] at hc
    cases rl with
    | gpr r' => exact check r' (hA.regs _ hmem) hb
    | gprZ r' => exact check r' (hA.regs _ hmem).1 hb
    | vec _ | flag _ => simp at hb

theorem tryAddr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {vh : VariantHint} {α : Type}
    {a₁ : Arg Val i64} {a : Arg VNat i64} {k : AddrArg T.Reg → Option α} {res : α}
    (hrel : ArgRel G i64 a₁ a) (h : tryAddr T.toIsa st vh a k = some res) :
    ∃ aa, k aa = some res ∧ (∀ r ∈ aa.regs, r ∉ T.frame.scratch) ∧
      aa.eval (T.mach.getGpr s) = a₁.val := by
  have reg : ∀ {r : T.Reg} {d : Int64} {x : BitVec 64}, k (.baseDisp r d) = some res →
      findGprFor T.toIsa true st.regs (.immBits 64 x) = some r ∨
        (∃ y v, findGprFor T.toIsa true st.regs (.var y) = some r ∧ ⟨i64, v, y⟩ ∈ G ∧ x = v) →
      x + d.toBitVec = a₁.val →
      ∃ aa, k aa = some res ∧ (∀ r ∈ aa.regs, r ∉ T.frame.scratch) ∧
        aa.eval (T.mach.getGpr s) = a₁.val := by
    intro r d x hk hr hx
    rcases hr with hr | ⟨y, v, hr, hm, rfl⟩ <;> obtain ⟨hs, hg⟩ := findGprFor_ok hA hr <;>
      refine ⟨.baseDisp r d, hk, by simpa [AddrArg.regs] using hs, ?_⟩
    · simp only [GprSym, BitVec.setWidth_eq] at hg; simp [AddrArg.eval, hg.2, ← hx]
    · have := (hg _ _ hm).2; simp only [BitVec.setWidth_eq] at this; simp [AddrArg.eval, this, ← hx]
  cases hrel with
  | imm c =>
    rcases orElse_eq_some h with h | h
    · exact ⟨.imm c, h, by simp [AddrArg.regs], rfl⟩
    · obtain ⟨r, hr, hk⟩ := Option.bind_eq_some_iff.mp h
      exact reg hk (Or.inl hr) (by simp [Arg.val])
  | var hm =>
    rename_i v x
    simp only [tryAddr] at h
    rcases orElse_eq_some h with h | h
    · split at h
      · rename_i off base d hdef _
        split at h
        · next hd =>
          obtain ⟨rb, hr, hk⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨vb, hmb, hv⟩ := (hA.defs _ _ hdef).2.1 v hm
          exact reg hk (Or.inr ⟨_, _, hr, hmb, rfl⟩) (by simp_all [Arg.val])
        · simp at h
      · simp at h
    rcases orElse_eq_some h with h | h
    · obtain ⟨r, hr, hk⟩ := Option.bind_eq_some_iff.mp h
      exact reg hk (Or.inr ⟨_, _, hr, hm, rfl⟩) (by simp [Arg.val])
    rcases orElse_eq_some h with h | h
    · split at h
      · next base d hdef =>
        obtain ⟨rb, hr, hk⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vb, hmb, hv⟩ := (hA.defs _ _ hdef).2.1 v hm
        exact reg hk (Or.inr ⟨_, _, hr, hmb, rfl⟩)
          (by simp [Arg.val, hv, Int64.toBitVec_ofBitVec])
      · next base idx sh d hdef =>
        obtain ⟨vb, vi, hmb, hmi, hv⟩ := (hA.defs _ _ hdef).1 v hm
        rcases orElse_eq_some h with h1 | h1
        · obtain ⟨⟨rp, off⟩, hfc, hk⟩ := Option.bind_eq_some_iff.mp h1
          obtain ⟨hrns, hev⟩ := findAddrCseGpr_ok hA hfc hmb hmi
          exact ⟨.baseDisp rp off, hk, by simpa [AddrArg.regs] using hrns,
            by simp [Arg.val, AddrArg.eval, hev, hv]⟩
        · obtain ⟨sc, hsc, r1⟩ := Option.bind_eq_some_iff.mp h1
          obtain ⟨rb, hrb, r2⟩ := Option.bind_eq_some_iff.mp r1
          obtain ⟨ri, hri, hk⟩ := Option.bind_eq_some_iff.mp r2
          obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hrb
          obtain ⟨hsi, hgi⟩ := findGprFor_ok hA hri
          have hb := (hgb _ _ hmb).2
          have hi := (hgi _ _ hmi).2
          simp only [BitVec.setWidth_eq] at hb hi
          have hsh : sc.shift = sh := by
            rcases sh with _ | _ | _ | _ | _ <;> simp [AddrScale.ofShift?] at hsc <;>
              subst hsc <;> rfl
          refine ⟨.baseIdxDisp rb ri sc (Int64.ofBitVec d), hk, fun r hr => ?_, ?_⟩
          · simp only [AddrArg.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> assumption
          · simp [Arg.val, AddrArg.eval, hb, hi, hv, hsh, Int64.toBitVec_ofBitVec]
      · next c hdef => exact ⟨.imm c, h, by simp [AddrArg.regs], (hA.defs _ _ hdef v hm).symm⟩
      · simp at h
    · split at h
      · next base idx sh d hdef =>
        obtain ⟨vb, vi, hmb, hmi, hv⟩ := (addrDefOf_ok hA.defs hdef).1 v hm
        rcases orElse_eq_some h with h1 | h1
        · obtain ⟨⟨rp, off⟩, hfc, hk⟩ := Option.bind_eq_some_iff.mp h1
          obtain ⟨hrns, hev⟩ := findAddrCseGpr_ok hA hfc hmb hmi
          exact ⟨.baseDisp rp off, hk, by simpa [AddrArg.regs] using hrns,
            by simp [Arg.val, AddrArg.eval, hev, hv]⟩
        · obtain ⟨sc, hsc, r0⟩ := Option.bind_eq_some_iff.mp h1
          have hsh : sc.shift = sh := by
            rcases sh with _ | _ | _ | _ | _ <;> simp [AddrScale.ofShift?] at hsc <;>
              subst hsc <;> rfl
          rcases orElse_eq_some r0 with r1 | h2
          · obtain ⟨rb, hrb, r2⟩ := Option.bind_eq_some_iff.mp r1
            obtain ⟨ri, hri, hk⟩ := Option.bind_eq_some_iff.mp r2
            obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hrb
            obtain ⟨hsi, hgi⟩ := findGprFor_ok hA hri
            have hb := (hgb _ _ hmb).2
            have hi := (hgi _ _ hmi).2
            simp only [BitVec.setWidth_eq] at hb hi
            refine ⟨.baseIdxDisp rb ri sc (Int64.ofBitVec d), hk, fun r hr => ?_, ?_⟩
            · simp only [AddrArg.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> assumption
            · simp [Arg.val, AddrArg.eval, hb, hi, hv, hsh, Int64.toBitVec_ofBitVec]
          · split at h2; · simp at h2
            obtain ⟨⟨rbVar, ridxVar, zv⟩, hzx, h2⟩ := Option.bind_eq_some_iff.mp h2
            obtain ⟨rb, hrb, r2⟩ := Option.bind_eq_some_iff.mp h2
            obtain ⟨ri, hri, hk⟩ := Option.bind_eq_some_iff.mp r2
            obtain ⟨vb', vi', hmb', hmi', hsum⟩ := zextAddrSumVar_ok (d := d) hA.defs hmb hmi hzx
            obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hrb
            obtain ⟨hsi, hgi⟩ := findGprZFor_ok hA hri
            have hb := (hgb _ _ hmb').2
            have hi := (hgi _ _ hmi').2
            simp only [BitVec.setWidth_eq] at hb
            refine ⟨.baseIdxDisp rb ri sc (Int64.ofBitVec d), hk, fun r hr => ?_, ?_⟩
            · simp only [AddrArg.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> assumption
            · simp [Arg.val, AddrArg.eval, hb, hi, hv, hsum, hsh, Int64.toBitVec_ofBitVec]
      · simp at h

theorem tryAddrZext_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type}
    {a₁ : Arg Val i64} {a : Arg VNat i64}
    {k : T.Reg → T.Reg → AddrScale → Int64 → Option α} {res : α}
    (hrel : ArgRel G i64 a₁ a) (h : tryAddrZext T.toIsa st a k = some res) :
    ∃ rb ri sc disp, ∃ vb : BitVec 64, ∃ vi : BitVec 32,
      k rb ri sc disp = some res ∧ rb ∉ T.frame.scratch ∧ ri ∉ T.frame.scratch ∧
      GprHolds (T.mach.getGpr s rb) i64 vb ∧
      GprHolds (T.mach.getGpr s ri) (.bits 32) vi ∧
      vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec = a₁.val := by
  cases hrel with
  | imm _ => simp [tryAddrZext] at h
  | var hm =>
    rename_i v x
    simp only [tryAddrZext] at h
    cases hdef : addrDefOf T.toIsa.gpr.addrCse st.defs x with
    | none => simp [hdef] at h
    | some df =>
      cases df with
      | addrSum base idx sh d =>
        rw [hdef] at h; dsimp only at h
        cases hz : zextAddrSumVar? st.defs base idx sh with
        | none => simp [hz] at h
        | some p =>
          rw [hz] at h; rcases p with ⟨rbVar, ridxVar, zv⟩
          obtain ⟨sc, hsc, r1⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨rb, hrb, r2⟩ := Option.bind_eq_some_iff.mp r1
          obtain ⟨ri, hri, hk⟩ := Option.bind_eq_some_iff.mp r2
          obtain ⟨vb0, vi0, hb0, hi0, hv⟩ := (addrDefOf_ok hA.defs hdef).1 v hm
          obtain ⟨vb, vi, hmb, hmi, hsum⟩ := zextAddrSumVar_ok (d := d) hA.defs hb0 hi0 hz
          obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hrb
          have hriOk : ri ∉ T.frame.scratch ∧ GprHolds (T.mach.getGpr s ri) (.bits 32) vi := by
            split at hri
            · obtain ⟨hsi, hgi⟩ := findGprZFor_ok hA hri
              exact ⟨hsi, (hgi _ _ hmi).toGprHolds⟩
            · obtain ⟨hsi, hgi⟩ := findGprFor_ok hA hri
              exact ⟨hsi, hgi _ _ hmi⟩
          have hsh : sc.shift = sh := by
            rcases sh with _ | _ | _ | _ | _ <;> simp [AddrScale.ofShift?] at hsc <;>
              subst hsc <;> rfl
          refine ⟨rb, ri, sc, Int64.ofBitVec d, vb, vi, hk, hsb, hriOk.1, hgb _ _ hmb,
            hriOk.2, ?_⟩
          simp only [Arg.val]
          rw [hv, hsum, hsh, Int64.toBitVec_ofBitVec]
      | _ => simp [hdef] at h

/-! ## Scratch-constant-aware Load / Store / Op Specs -/

theorem lowerLoadAddrScr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {t : Ty} {d : T.Reg}
    {a₁ : Arg Val i64} {a : Arg VNat i64} {v : Val t}
    {c : List T.Directive} {clob : FlagMask} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)} {k : Nat}
    (hA : Agree T G nv st s σ) (hrel : ArgRel G i64 a₁ a)
    (hd : d ∉ T.frame.scratch)
    (hlv : loadVal (T.mach.mem s) t a₁.val = some v)
    (hl : lowerLoadAddrScr T.toIsa st vh t d a = some (c, clob, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch) [] clob s
      (fun s' =>
        (if T.gpr.zeroExtLoad then AbiGprHolds (T.mach.getGpr s' d) t v
         else GprHolds (T.mach.getGpr s' d) t v) ∧
        (T.gpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
          T.mach.getGpr s' d = (ht ▸ v).setWidth 64) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [d] saOut) s') post := by
  have runPlainAddr : ∀ {aa : AddrArg T.Reg},
      (∀ r ∈ aa.regs, r ∉ T.frame.scratch) → aa.eval (T.mach.getGpr s) = a₁.val →
      T.gpr.load t d aa = some (c, clob) → scrOut = [] → saOut = none →
      T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch) [] clob s
        (fun s' =>
          (if T.gpr.zeroExtLoad then AbiGprHolds (T.mach.getGpr s' d) t v
           else GprHolds (T.mach.getGpr s' d) t v) ∧
          (T.gpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
            T.mach.getGpr s' d = (ht ▸ v).setWidth 64) ∧
          T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
          ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [d] saOut) s') post := by
    intro aa hreg hev hld rfl rfl
    have hlm : loadVal (T.mach.mem s) t (aa.eval (T.mach.getGpr s)) = some v := hev ▸ hlv
    by_cases hze : T.gpr.zeroExtLoad = true
    · refine (T.gprSpec.load_zext hze hld hd hreg hlm).conseq fun s' ⟨hab, hm⟩ _ => ?_
      refine ⟨by simp [hze, hab], fun _ ht => ?_, hm, scrOk_nil _ _ _, trivial⟩
      subst ht; exact hab.2
    · have hzf : T.gpr.zeroExtLoad = false := Bool.eq_false_iff.mpr hze
      by_cases hzu : T.gpr.zeroUpper32Load = true
      · by_cases ht32 : t = .bits 32
        · subst ht32
          exact (T.gprSpec.load_zero32 hzu hld hd hreg hlm).conseq fun s' ⟨h32, hm⟩ _ =>
            ⟨by simp [hzf]; exact ⟨by decide, by rw [h32]; simp⟩, fun _ _ => h32, hm,
             scrOk_nil _ _ _, trivial⟩
        · exact (T.gprSpec.load_spec hld hd hreg hlm).conseq fun s' ⟨hg, hm⟩ _ =>
            ⟨by simp [hzf, hg], fun _ ht => absurd ht ht32, hm, scrOk_nil _ _ _, trivial⟩
      · exact (T.gprSpec.load_spec hld hd hreg hlm).conseq fun s' ⟨hg, hm⟩ _ =>
          ⟨by simp [hzf, hg], fun hz => absurd hz hzu, hm, scrOk_nil _ _ _, trivial⟩
  have runPlainZext : ∀ {rb ri sc disp} {vb : BitVec 64} {vi : BitVec 32},
      rb ∉ T.frame.scratch → ri ∉ T.frame.scratch →
      GprHolds (T.mach.getGpr s rb) i64 vb → GprHolds (T.mach.getGpr s ri) (.bits 32) vi →
      vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec = a₁.val →
      T.gpr.loadZextIdx t d rb ri sc disp = some (c, clob) → scrOut = [] → saOut = none →
      T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch) [] clob s
        (fun s' =>
          (if T.gpr.zeroExtLoad then AbiGprHolds (T.mach.getGpr s' d) t v
           else GprHolds (T.mach.getGpr s' d) t v) ∧
          (T.gpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
            T.mach.getGpr s' d = (ht ▸ v).setWidth 64) ∧
          T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
          ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [d] saOut) s') post := by
    intro rb ri sc disp vb vi hrb hri hvb hvi hev hld rfl rfl
    have hlm : loadVal (T.mach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) =
        some v := hev ▸ hlv
    by_cases hze : T.gpr.zeroExtLoad = true
    · refine (T.gprSpec.loadZextIdx_zext hze hld hd hrb hri hvb hvi hlm).conseq
        fun s' ⟨hab, hm⟩ _ => ?_
      refine ⟨by simp [hze, hab], fun _ ht => ?_, hm, scrOk_nil _ _ _, trivial⟩
      subst ht; exact hab.2
    · have hzf : T.gpr.zeroExtLoad = false := Bool.eq_false_iff.mpr hze
      by_cases hzu : T.gpr.zeroUpper32Load = true
      · by_cases ht32 : t = .bits 32
        · subst ht32
          exact (T.gprSpec.loadZextIdx_zero32 hzu hld hd hrb hri hvb hvi hlm).conseq
            fun s' ⟨h32, hm⟩ _ =>
              ⟨by simp [hzf]; exact ⟨by decide, by rw [h32]; simp⟩, fun _ _ => h32, hm,
               scrOk_nil _ _ _, trivial⟩
        · exact (T.gprSpec.loadZextIdx_spec hld hd hrb hri hvb hvi hlm).conseq
            fun s' ⟨hg, hm⟩ _ =>
              ⟨by simp [hzf, hg], fun _ ht => absurd ht ht32, hm, scrOk_nil _ _ _, trivial⟩
      · exact (T.gprSpec.loadZextIdx_spec hld hd hrb hri hvb hvi hlm).conseq
          fun s' ⟨hg, hm⟩ _ =>
            ⟨by simp [hzf, hg], fun hz => absurd hz hzu, hm, scrOk_nil _ _ _, trivial⟩
  unfold lowerLoadAddrScr at hl
  rcases orElse_eq_some hl with h1 | hl
  · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
    exact T.gprSpecExt.loadAddrScr_spec hfn hk hd hreg hA.scrConsts_ok hA.scrAddr_ok (hev ▸ hlv)
  rcases orElse_eq_some hl with h2 | hl
  · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ := tryAddrZext_ok hA hrel htz
    exact T.gprSpecExt.loadZextIdxAddrScr_spec hfn hk hd hrb hri hA.scrConsts_ok hA.scrAddr_ok
      hvb hvi (hev ▸ hlv)
  · obtain ⟨⟨c', cl', scr'⟩, hfb, heq⟩ := Option.map_eq_some_iff.mp hl
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    rcases orElse_eq_some hfb with h1 | hfb
    · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
      exact (T.gprSpec.loadScr_spec hfn hk hd hreg hA.scrConsts_ok (hev ▸ hlv)).conseq
        fun s' ⟨h1, h2, h3, h4⟩ _ => ⟨h1, h2, h3, h4, trivial⟩
    rcases orElse_eq_some hfb with h2 | h3
    · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ :=
        tryAddrZext_ok hA hrel htz
      exact (T.gprSpec.loadZextIdxScr_spec hfn hk hd hrb hri hA.scrConsts_ok hvb hvi
        (hev ▸ hlv)).conseq fun s' ⟨h1, h2, h3, h4⟩ _ => ⟨h1, h2, h3, h4, trivial⟩
    · obtain ⟨⟨c'', cl''⟩, hta, heq'⟩ := Option.map_eq_some_iff.mp h3
      rcases heq' with ⟨rfl, rfl, rfl⟩
      rcases orElse_eq_some hta with hta | htz
      · obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
        exact runPlainAddr hreg hev hk rfl rfl
      · obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ :=
          tryAddrZext_ok hA hrel htz
        exact runPlainZext hrb hri hvb hvi hev hk rfl rfl

theorem lowerLoadScr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {t : Ty} {d : T.Reg}
    {a₁ : Arg Val i64} {a : Arg VNat i64} {v : Val t}
    {c : List T.Directive} {clob : FlagMask} {scrOut : List (T.Reg × BitVec 64)} {k : Nat}
    (hA : Agree T G nv st s σ) (hrel : ArgRel G i64 a₁ a)
    (hd : d ∉ T.frame.scratch)
    (hlv : loadVal (T.mach.mem s) t a₁.val = some v)
    (hl : lowerLoadScr T.toIsa st vh t d a = some (c, clob, scrOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch) [] clob s
      (fun s' =>
        (if T.gpr.zeroExtLoad then AbiGprHolds (T.mach.getGpr s' d) t v
         else GprHolds (T.mach.getGpr s' d) t v) ∧
        (T.gpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
          T.mach.getGpr s' d = (ht ▸ v).setWidth 64) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s') post := by
  obtain ⟨⟨_, _, _, sa⟩, hl', he⟩ := Option.map_eq_some_iff.mp hl
  rcases he with ⟨rfl, rfl, rfl⟩
  exact (lowerLoadAddrScr_ok hA hrel hd hlv hl').conseq
    fun _ ⟨h1, h2, h3, h4, _⟩ _ => ⟨h1, h2, h3, h4⟩

theorem lowerStoreAddrScr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {t : Ty}
    {pa : PArg T.Reg T.VReg T.Cond t} {v : Val t} {a₁ : Arg Val i64} {a : Arg VNat i64}
    {c : List T.Directive} {clob : FlagMask} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)} {k : Nat}
    (hA : Agree T G nv st s σ) (hrel : ArgRel G i64 a₁ a)
    (hpg : ∀ r ∈ pa.gprs, r ∉ T.frame.scratch) (hp : T.mach.PArgHolds s t pa v)
    (hsok : storeOk (T.mach.mem s) t a₁.val)
    (hl : lowerStoreAddrScr T.toIsa st vh t pa a = some (c, clob, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c T.frame.scratch [] clob s
      (fun s' => T.mach.mem s' = storeMem (T.mach.mem s) t a₁.val v ∧
        ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? saOut s') post := by
  unfold lowerStoreAddrScr at hl
  rcases orElse_eq_some hl with h1 | hl
  · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
    refine (T.gprSpecExt.storeAddrScr_spec hfn hk (fun r hr => (List.mem_append.mp hr).elim
      (hpg r) (hreg r)) hA.scrConsts_ok hA.scrAddr_ok hp (hev ▸ hsok)).conseq
      fun s' ⟨hm, hscr, hsa⟩ _ => ?_
    rw [hev] at hm; exact ⟨hm, hscr, hsa⟩
  rcases orElse_eq_some hl with h2 | hl
  · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ := tryAddrZext_ok hA hrel htz
    refine (T.gprSpecExt.storeZextIdxAddrScr_spec hfn hk hpg hrb hri hA.scrConsts_ok
      hA.scrAddr_ok hp hvb hvi (hev ▸ hsok)).conseq fun s' ⟨hm, hscr, hsa⟩ _ => ?_
    rw [hev] at hm; exact ⟨hm, hscr, hsa⟩
  · obtain ⟨⟨c', cl', scr'⟩, hfb, heq⟩ := Option.map_eq_some_iff.mp hl
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    rcases orElse_eq_some hfb with h1 | hfb
    · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
      refine (T.gprSpec.storeScr_spec hfn hk (fun r hr => (List.mem_append.mp hr).elim
        (hpg r) (hreg r)) hA.scrConsts_ok hp (hev ▸ hsok)).conseq fun s' ⟨hm, hscr⟩ _ => ?_
      rw [hev] at hm; exact ⟨hm, hscr, trivial⟩
    rcases orElse_eq_some hfb with h2 | h3
    · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ :=
        tryAddrZext_ok hA hrel htz
      refine (T.gprSpec.storeZextIdxScr_spec hfn hk hpg hrb hri hA.scrConsts_ok hp hvb hvi
        (hev ▸ hsok)).conseq fun s' ⟨hm, hscr⟩ _ => ?_
      rw [hev] at hm; exact ⟨hm, hscr, trivial⟩
    · obtain ⟨⟨c'', cl''⟩, hta, heq'⟩ := Option.map_eq_some_iff.mp h3
      rcases heq' with ⟨rfl, rfl, rfl⟩
      rcases orElse_eq_some hta with hta | htz
      · obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
        refine (T.gprSpec.store_spec hk (fun r hr => (List.mem_append.mp hr).elim
          (hpg r) (hreg r)) hp (hev ▸ hsok)).conseq fun s' hm _ => ?_
        rw [hev] at hm; exact ⟨hm, scrOk_nil _ _ _, trivial⟩
      · obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ :=
          tryAddrZext_ok hA hrel htz
        refine (T.gprSpec.storeZextIdx_spec hk hpg hrb hri hp hvb hvi
          (hev ▸ hsok)).conseq fun s' hm _ => ?_
        rw [hev] at hm; exact ⟨hm, scrOk_nil _ _ _, trivial⟩

theorem lowerStoreScr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {t : Ty}
    {pa : PArg T.Reg T.VReg T.Cond t} {v : Val t} {a₁ : Arg Val i64} {a : Arg VNat i64}
    {c : List T.Directive} {clob : FlagMask} {scrOut : List (T.Reg × BitVec 64)} {k : Nat}
    (hA : Agree T G nv st s σ) (hrel : ArgRel G i64 a₁ a)
    (hpg : ∀ r ∈ pa.gprs, r ∉ T.frame.scratch) (hp : T.mach.PArgHolds s t pa v)
    (hsok : storeOk (T.mach.mem s) t a₁.val)
    (hl : lowerStoreScr T.toIsa st vh t pa a = some (c, clob, scrOut)) :
    T.mach.FallsTo T.gpr.condReads host k c T.frame.scratch [] clob s
      (fun s' => T.mach.mem s' = storeMem (T.mach.mem s) t a₁.val v ∧
        ScrOk T.mach T.frame.scratch scrOut s') post := by
  obtain ⟨⟨_, _, _, sa⟩, hl', he⟩ := Option.map_eq_some_iff.mp hl
  rcases he with ⟨rfl, rfl, rfl⟩
  exact (lowerStoreAddrScr_ok hA hrel hpg hp hsok hl').conseq
    fun _ ⟨h1, h2, _⟩ _ => ⟨h1, h2⟩

theorem lowerOpAddrScr_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa} {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs}
    {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {c : List T.Directive} {clob : FlagMask} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ)
    (hpg : ∀ r ∈ tupArgGprs pas, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hph : TRel (T.mach.PArgHolds s) pas vs) (hwp : code.wp vs P)
    (hl : lowerOpAddrScr T.toIsa st vh code pas dsts = some (c, clob, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            T.gpr.zeroExtOp code pas dsts = true →
            (∀ {h1 : rs = [.bool]}, dsts = h1 ▸ (.gpr rd, ()) →
              T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = none) →
            (∀ {w} {h1 : rs = [.bits w]}, Nat.ble w 64 = true →
              T.gpr.aluZeroOut? w (h1 ▸ code) (.gpr rd) = none) →
            (T.gpr.opScr?.isSome = true ∨
              ∀ {co w pa pb pd} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
                code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) →
                pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
                (T.gpr.cmpFlagsOut? co w pa pb pd).isNone = true) →
            AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {rd} {h1 : rs = [.bits 32]}, dsts = h1 ▸ (.gpr rd, ()) →
            T.gpr.zeroUpper32Op code pas dsts = true →
            (usePlainOp T.toIsa code pas dsts ||
              (T.gpr.opAddrScr?.isNone && T.gpr.opScr?.isNone) ||
              T.gpr.zeroExtOp code pas dsts) = true →
            T.mach.getGpr s' rd = (h1 ▸ rvs).1.setWidth 64) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            T.gpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk T.mach T.gpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false) ∧
          (∀ {rd cc} {h1 : rs = [.bool]}, dsts = h1 ▸ (.gpr rd, ()) →
            isCmpOp (h1 ▸ code) = false →
            T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = some cc →
            T.mach.evalCond s' cc = (h1 ▸ rvs).1) ∧
          (∀ {w pd eqNe} {h1 : rs = [.bits w]}, Nat.ble w 64 = true → clob ≠ FlagMask.none →
            dsts = h1 ▸ (pd, ()) → T.gpr.aluZeroOut? w (h1 ▸ code) pd = some eqNe →
            FlagCmpOk T.mach T.gpr s' (h1 ▸ rvs).1 0#w eqNe)) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  have hkNone : ∀ s', ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
      (killScrAddr (tupDstGprs dsts) none) s' := by intro _; simp [killScrAddr, ScrAddrOk]
  unfold lowerOpAddrScr at hl
  by_cases hup : usePlainOp T.toIsa code pas dsts = true
  · simp only [hup, ↓reduceIte] at hl
    obtain ⟨⟨c', cl'⟩, hop, heq⟩ := Option.map_eq_some_iff.mp hl
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    cases rs with
    | nil => simp [usePlainOp] at hup
    | cons r0 rs0 =>
      cases rs0 with
      | cons _ _ => simp [usePlainOp] at hup
      | nil =>
        cases r0 with
        | float _ | pair _ _ => simp [usePlainOp] at hup
        | bool =>
          rcases dsts with ⟨pd, ⟨⟩⟩
          cases pd with
          | flag _ | vec _ => simp [usePlainOp] at hup
          | gpr rd =>
            have hbf? : (T.gpr.boolFlagOut? code pas (.gpr rd)).isSome = true := by
              dsimp only [usePlainOp] at hup
              exact ((Bool.and_eq_true _ _).mp hup).2
            obtain ⟨cc, hbf⟩ := Option.isSome_iff_exists.mp hbf?
            refine (T.gprSpec.op_boolFlag_spec hbf hop hpg hdg hph hwp).conseq
              fun s' ⟨⟨b, hP, hpd, hev⟩, hm⟩ _ => ?_
            refine ⟨⟨(b, ()), hP, .cons hpd .nil,
              (fun {t0 ht rd'} hdr' _ hnobf _ _ => by
                obtain rfl : Ty.bool = t0 := (List.cons.inj ht).1
                cases ht; cases hdr'
                have hn := hnobf (h1 := rfl) rfl; rw [hbf] at hn; cases hn),
              (fun {_ h1} => by cases h1),
              (fun {co w _ _ _ _} {h1 h2 he} => by
                cases h1; cases h2; cases he; simp [usePlainOp, isCmpOp] at hup),
              (fun {rd' cc' h1} hrd' _ hbf' => by
                cases h1; cases hrd'; rw [hbf] at hbf'; cases hbf'; exact hev),
              (fun {_ _ _ h1} => by cases h1)⟩, hm, scrOk_nil _ _ _, hkNone _⟩
        | bits w =>
          rcases dsts with ⟨pd, ⟨⟩⟩
          dsimp only [usePlainOp] at hup
          simp only [Bool.and_eq_true] at hup
          obtain ⟨eqNe, halu⟩ := Option.isSome_iff_exists.mp hup.2
          have hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch :=
            fun r hr => hdg r (by simpa [tupDstGprs] using hr)
          by_cases hcl : cl' = FlagMask.none
          · by_cases hzu32 : w = 32 ∧ ∃ rd, pd = .gpr rd ∧
                T.gpr.zeroUpper32Op code pas (.gpr rd, ()) = true
            · obtain ⟨rfl, rd, rfl, hzu⟩ := hzu32
              refine (T.gprSpec.op_zero32 hzu hop rfl hpg (hdg rd (by simp [tupDstGprs]))
                hph hwp).conseq
                fun s' ⟨⟨rv, hP, h32⟩, hm⟩ _ => ?_
              have hgp : GprHolds (T.mach.getGpr s' rd) (.bits 32) rv :=
                ⟨by decide, by rw [h32, BitVec.setWidth_setWidth_of_le _ (by decide),
                  BitVec.setWidth_eq]⟩
              refine ⟨⟨(rv, ()), hP, .cons hgp .nil, ?_, ?_, ?_, ?_, ?_⟩, hm,
                scrOk_nil _ _ _, hkNone _⟩
              · intro _ ht rd' hdr' _ _ hnoalu _
                cases ht; cases hdr'
                have hn := hnoalu (h1 := rfl) hup.1.2; rw [halu] at hn; cases hn
              · intro rd' h1 hdr' _ _; cases h1; cases hdr'; exact h32
              · rintro _ _ _ _ _ _ _ ⟨⟩
              · intro _ _ h1; cases h1
              · intro _ _ _ _ _ hne; exact absurd hcl hne
            · refine (T.gprSpec.op_spec hop hpg hdg hph hwp).conseq
                fun s' ⟨⟨rvs, hP, htr⟩, hm⟩ _ => ?_
              refine ⟨⟨rvs, hP, htr, ?_, ?_, ?_, ?_, ?_⟩, hm, scrOk_nil _ _ _, hkNone _⟩
              · intro _ ht rd' hdr' _ _ hnoalu _
                cases ht; cases hdr'
                have hn := hnoalu (h1 := rfl) hup.1.2; rw [halu] at hn; cases hn
              · intro rd h1 hdr hzu _; cases h1; cases hdr; exact absurd ⟨rfl, rd, rfl, hzu⟩ hzu32
              · rintro _ _ _ _ _ _ _ ⟨⟩
              · intro _ _ h1; cases h1
              · intro _ _ _ _ _ hne; exact absurd hcl hne
          · have htd : tupDstGprs (ts := [.bits w]) (pd, ()) = pd.gprs := by simp [tupDstGprs]
            rw [htd]
            refine (T.gprSpec.op_aluZero_spec halu hcl hop hpg hdg1 hph hwp).conseq
              fun s' ⟨⟨rv, hP, hpd, h32, hfl⟩, hm⟩ _ => ?_
            refine ⟨⟨(rv, ()), hP, .cons hpd .nil, ?_, ?_, ?_, ?_, ?_⟩, hm,
              scrOk_nil _ _ _, hkNone _⟩
            · intro _ ht rd' hdr' _ _ hnoalu _
              cases ht; cases hdr'; have hn := hnoalu (h1 := rfl) hup.1.2; rw [halu] at hn; cases hn
            · intro rd h1 hdr hzu _; cases h1; cases hdr; exact h32 rd rfl rfl hzu
            · rintro _ _ _ _ _ _ _ ⟨⟩
            · intro _ _ h1; cases h1
            · intro w' pd' eqNe' h1 _ _ hpd' halu'
              cases h1; cases hpd'; rw [halu] at halu'; cases halu'; exact hfl
  · have hupF : usePlainOp T.toIsa code pas dsts = false := Bool.eq_false_iff.mpr hup
    simp only [hupF, Bool.false_eq_true, ↓reduceIte] at hl
    have hnoBf : ∀ {rd} {h1 : rs = [.bool]}, dsts = h1 ▸ (.gpr rd, ()) →
        isCmpOp (h1 ▸ code) = false →
        T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = none := by
      rintro rd rfl rfl hnc
      exact Option.eq_none_iff_forall_ne_some.mpr fun c hc =>
        hup (by simp [usePlainOp, hnc, hc])
    cases hfnA : T.gpr.opAddrScr? with
    | some fnA =>
      rw [hfnA] at hl; dsimp only at hl
      by_cases halu : ∃ (w : Nat) (eqNe : Bool) (h1 : rs = [.bits w])
          (pd : PDst T.Reg T.VReg T.Cond (.bits w)),
          Nat.ble w 64 = true ∧ clob ≠ FlagMask.none ∧ dsts = h1 ▸ (pd, ()) ∧
          T.gpr.aluZeroOut? w (h1 ▸ code) pd = some eqNe
      · rcases halu with ⟨w, eqNe, rfl, pd, hw, hcl, rfl, halu_eq⟩
        have hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch :=
          fun r hr => hdg r (by simpa [tupDstGprs] using hr)
        have htd : tupDstGprs (ts := [.bits w]) (pd, ()) = pd.gprs := by simp [tupDstGprs]
        rw [htd]
        refine (T.gprSpecExt.opAddrScr_aluZero_spec hfnA halu_eq hcl hl hpg hdg1
            hA.scrConsts_ok hA.scrAddr_ok hph hwp).conseq
          fun s' ⟨⟨rv, hP, hpd, h32, hfl⟩, hm, hs, hsa⟩ _ => ?_
        refine ⟨⟨(rv, ()), hP, .cons hpd .nil, ?_, ?_, ?_, ?_, ?_⟩, hm, hs, hsa⟩
        · intro _ ht rd' hdr' _ _ hnoalu _
          cases ht; cases hdr'; have hn := hnoalu (h1 := rfl) hw; rw [halu_eq] at hn; cases hn
        · intro rd h1 hdr hzu _; cases h1; cases hdr; exact h32 rd rfl rfl hzu
        · rintro _ _ _ _ _ _ _ ⟨⟩
        · intro _ _ h1; cases h1
        · intro w' pd' eqNe' h1 _ _ hpd' halu'
          cases h1; cases hpd'; rw [halu_eq] at halu'; cases halu'; exact hfl
      · refine (T.gprSpecExt.opAddrScr_spec hfnA hl hpg hdg hA.scrConsts_ok hA.scrAddr_ok
            hph hwp).conseq
          fun s' ⟨⟨rvs, hp, htr, hz, hfc⟩, hm, hs, hsa⟩ _ => ?_
        refine ⟨⟨rvs, hp, htr, ?_, ?_, ?_, ?_, ?_⟩, hm, hs, hsa⟩
        · intro _ ht rd hdr hzb _ _ _; exact hz hdr hzb
        · intro rd h1 hdr _ _
          cases h1; cases hdr
          simp only [hupF, hfnA, Option.isNone_some, Bool.false_and, Bool.false_or] at *
          exact (hz (ht := rfl) rfl ‹_›).2
        · intro co w pa pb pd lf h1 h2 _he hpas hdsts hcmo
          exact @hfc co w pa pb pd lf h1 h2 _he hpas hdsts hcmo
        · intro rd cc h1 hdr hnc hc
          cases h1; cases hdr; have hn := hnoBf (h1 := rfl) rfl hnc; rw [hn] at hc; cases hc
        · intro w pd eqNe h1 hw hcl hdr hc
          exact absurd ⟨w, eqNe, h1, pd, hw, hcl, hdr, hc⟩ halu
    | none =>
      rw [hfnA] at hl; dsimp only at hl
      have hnoAlu : ∀ {w pd} {h1 : rs = [.bits w]}, Nat.ble w 64 = true →
          dsts = h1 ▸ (pd, ()) →
          T.gpr.aluZeroOut? w (h1 ▸ code) pd = none := by
        rintro w pd rfl hw rfl
        exact Option.eq_none_iff_forall_ne_some.mpr fun e he =>
          hup (by simp [usePlainOp, hfnA, hw, he])
      cases hfn : T.gpr.opScr? with
      | some fn =>
        rw [hfn] at hl; dsimp only at hl
        obtain ⟨⟨c', cl', s'⟩, hl', heq⟩ := Option.map_eq_some_iff.mp hl
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        refine (T.gprSpec.opScr_spec hfn hl' hpg hdg hA.scrConsts_ok hph hwp).conseq
          fun s' ⟨⟨rvs, hp, htr, hz, hfc⟩, hm, hs⟩ _ => ?_
        refine ⟨⟨rvs, hp, htr, ?_, ?_, ?_, ?_, ?_⟩, hm, hs, hkNone _⟩
        · intro _ ht rd hdr hzb _ _ _; exact hz hdr hzb
        · intro rd h1 hdr _ hok
          cases h1; cases hdr
          simp only [hupF, Option.isNone_some, Bool.and_false, Bool.false_or] at hok
          exact (hz (ht := rfl) rfl hok).2
        · intro co w pa pb pd lf h1 h2 _he hpas hdsts hcmo
          exact @hfc co w pa pb pd lf h1 h2 _he hpas hdsts hcmo
        · intro rd cc h1 hdr hnc hc
          cases h1; cases hdr; have hn := hnoBf (h1 := rfl) rfl hnc; rw [hn] at hc; cases hc
        · intro w pd eqNe h1 hw _ hdr hc
          cases h1; cases hdr; have hn := hnoAlu (h1 := rfl) hw rfl; rw [hn] at hc; cases hc
      | none =>
        rw [hfn] at hl; dsimp only at hl
        obtain ⟨p, hop, heq⟩ := Option.map_eq_some_iff.mp hl
        rcases p with ⟨c', cl'⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        by_cases hcmp : ∃ (co : CmpOp) (w : Nat) (pa pb : PArg T.Reg T.VReg T.Cond (.bits w))
              (pd : PDst T.Reg T.VReg T.Cond .bool) (lf : Bool)
              (h1 : sig = [.bits w, .bits w]) (h2 : rs = [.bool]),
              code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) ∧
              pas = h1 ▸ (pa, pb, ()) ∧ dsts = h2 ▸ (pd, ()) ∧
              T.gpr.cmpFlagsOut? co w pa pb pd = some lf
        · rcases hcmp with ⟨co, w, pa, pb, pd, lf, rfl, rfl, rfl, rfl, rfl, hcmo⟩
          have hP : P (co.evalBits (vs.1) (vs.2.1), ()) := by
            simpa [OpCode.wp_cmp, liftCmp] using hwp
          have hpg1 : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch := fun r hr =>
            hpg r ((List.mem_append.mp hr).elim (fun h => List.mem_append_left _ h)
              fun h => List.mem_append_right _ (by simpa [tupArgGprs] using h))
          have hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch := fun r hr =>
            hdg r (by simpa [tupDstGprs] using hr)
          rcases hph with _ | ⟨hpa, _ | ⟨hpb, -⟩⟩
          have htd : tupDstGprs (ts := [.bool]) (pd, ()) = pd.gprs := by simp [tupDstGprs]
          rw [htd]
          refine (T.gprSpec.op_cmpFlags_spec hcmo hop hpg1 hdg1 hpa hpb).conseq
            fun s' ⟨hd, hfl, hm⟩ _ => ?_
          refine ⟨⟨_, hP, .cons hd .nil, ?_, ?_, ?_, ?_, ?_⟩, hm, scrOk_nil _ _ _, hkNone _⟩
          · intro t0 ht rd _ _ _ _ hscr
            cases ht; rcases hscr with hscr | hscr
            · simp at hscr
            · have hc := hscr (co := co) (w := w) (pa := pa) (pb := pb) (pd := pd)
                (h1 := rfl) (h2 := rfl) rfl rfl rfl
              simp [hcmo] at hc
          · intro _ h1; cases h1
          · intro co' w' pa' pb' pd' lf' h1' h2' he' hpas' hdsts' hcmo'
            cases h1'; cases h2'; cases he'; cases hpas'; cases hdsts'
            rw [hcmo] at hcmo'; cases hcmo'; exact hfl
          · intro rd cc h1 hdr hnc hc; cases h1; cases hnc
          · intro w' pd' eqNe h1; cases h1
        · by_cases hz : ∃ t0, ∃ ht : rs = [t0], ∃ rd, dsts = ht ▸ (.gpr rd, ()) ∧
              T.gpr.zeroExtOp code pas dsts = true
          · rcases hz with ⟨t0, ht, rd, rfl, hz0⟩; subst ht
            have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
            refine (T.gprSpec.op_zext hz0 hop hpg hrd hph hwp).conseq
              fun s' ⟨⟨rv, hp, hab⟩, hm⟩ _ => ?_
            have htr : TRel (as := [t0]) (T.mach.PDstHolds s') (.gpr rd, ()) (rv, ()) :=
              .cons hab.toGprHolds .nil
            refine ⟨⟨(rv, ()), hp, htr, ?_, ?_, ?_, ?_, ?_⟩, hm, scrOk_nil _ _ _, hkNone _⟩
            · intro t0' ht' rd' hrd' _ _ _ _
              obtain rfl : t0 = t0' := (List.cons.inj ht').1; cases hrd'; exact hab
            · intro rd' h1 hdr' _ _
              obtain rfl : t0 = .bits 32 := (List.cons.inj h1).1; cases hdr'; exact hab.2
            · intro co w pa pb pd lf h1 h2 _he hpas' hdsts' hcmo'
              exact absurd ⟨co, w, pa, pb, pd, lf, h1, h2, _he, hpas', hdsts', hcmo'⟩ hcmp
            · intro rd' cc h1 hdr hnc hc
              cases h1; cases hdr; have hn := hnoBf (h1 := rfl) rfl hnc; rw [hn] at hc; cases hc
            · intro w' pd' eqNe h1 hw _ hdr hc
              cases h1; cases hdr; have hn := hnoAlu (h1 := rfl) hw rfl; rw [hn] at hc; cases hc
          · by_cases hz32 : ∃ (h1 : rs = [.bits 32]) (rd : T.Reg),
                dsts = h1 ▸ (.gpr rd, ()) ∧ T.gpr.zeroUpper32Op code pas dsts = true
            · rcases hz32 with ⟨rfl, rd, rfl, hzu⟩
              have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
              refine (T.gprSpec.op_zero32 hzu hop rfl hpg hrd hph hwp).conseq
                fun s' ⟨⟨rv, hp, h32⟩, hm⟩ _ => ?_
              have hgp : GprHolds (T.mach.getGpr s' rd) (.bits 32) rv :=
                ⟨by decide, by rw [h32, BitVec.setWidth_setWidth_of_le _ (by decide),
                  BitVec.setWidth_eq]⟩
              refine ⟨⟨(rv, ()), hp, .cons hgp .nil, ?_, ?_, ?_, ?_, ?_⟩, hm,
                scrOk_nil _ _ _, hkNone _⟩
              · intro t0 ht rd' hdr' hzb _ _ _; exact absurd ⟨t0, ht, rd', hdr', hzb⟩ hz
              · intro rd' h1 hdr' _ _; cases h1; cases hdr'; exact h32
              · intro co w pa pb pd lf h1 h2 he hpas' hdsts' hcmo'
                exact absurd ⟨co, w, pa, pb, pd, lf, h1, h2, he, hpas', hdsts', hcmo'⟩ hcmp
              · intro rd' cc h1 hdr hnc hc; cases h1
              · intro w pd eqNe h1 hw _ hdr hc
                cases h1; cases hdr; have hn := hnoAlu (h1 := rfl) hw rfl; rw [hn] at hc; cases hc
            · refine (T.gprSpec.op_spec hop hpg hdg hph hwp).conseq
                fun s' ⟨⟨rvs, hp, htr⟩, hm⟩ _ => ?_
              refine ⟨⟨rvs, hp, htr, ?_, ?_, ?_, ?_, ?_⟩, hm, scrOk_nil _ _ _, hkNone _⟩
              · intro t0 ht rd hdr' hzb _ _ _; exact absurd ⟨t0, ht, rd, hdr', hzb⟩ hz
              · intro rd h1 hdr hzu _; exact absurd ⟨h1, rd, hdr, hzu⟩ hz32
              · intro co w pa pb pd lf h1 h2 he hpas' hdsts' hcmo'
                exact absurd ⟨co, w, pa, pb, pd, lf, h1, h2, he, hpas', hdsts', hcmo'⟩ hcmp
              · intro rd cc h1 hdr hnc hc
                cases h1; cases hdr; have hn := hnoBf (h1 := rfl) rfl hnc; rw [hn] at hc; cases hc
              · intro w pd eqNe h1 hw _ hdr hc
                cases h1; cases hdr; have hn := hnoAlu (h1 := rfl) hw rfl; rw [hn] at hc; cases hc

theorem lowerOpScr_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa} {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs}
    {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {c : List T.Directive} {clob : FlagMask} {scrOut : List (T.Reg × BitVec 64)}
    (hA : Agree T G nv st s σ)
    (hpg : ∀ r ∈ tupArgGprs pas, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hph : TRel (T.mach.PArgHolds s) pas vs) (hwp : code.wp vs P)
    (hl : lowerOpScr T.toIsa st vh code pas dsts = some (c, clob, scrOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            T.gpr.zeroExtOp code pas dsts = true →
            (∀ {h1 : rs = [.bool]}, dsts = h1 ▸ (.gpr rd, ()) →
              T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = none) →
            (∀ {w} {h1 : rs = [.bits w]}, Nat.ble w 64 = true →
              T.gpr.aluZeroOut? w (h1 ▸ code) (.gpr rd) = none) →
            (T.gpr.opScr?.isSome = true ∨
              ∀ {co w pa pb pd} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
                code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) →
                pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
                (T.gpr.cmpFlagsOut? co w pa pb pd).isNone = true) →
            AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {rd} {h1 : rs = [.bits 32]}, dsts = h1 ▸ (.gpr rd, ()) →
            T.gpr.zeroUpper32Op code pas dsts = true →
            (usePlainOp T.toIsa code pas dsts ||
              (T.gpr.opAddrScr?.isNone && T.gpr.opScr?.isNone) ||
              T.gpr.zeroExtOp code pas dsts) = true →
            T.mach.getGpr s' rd = (h1 ▸ rvs).1.setWidth 64) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            T.gpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk T.mach T.gpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false) ∧
          (∀ {rd cc} {h1 : rs = [.bool]}, dsts = h1 ▸ (.gpr rd, ()) →
            isCmpOp (h1 ▸ code) = false →
            T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = some cc →
            T.mach.evalCond s' cc = (h1 ▸ rvs).1) ∧
          (∀ {w pd eqNe} {h1 : rs = [.bits w]}, Nat.ble w 64 = true → clob ≠ FlagMask.none →
            dsts = h1 ▸ (pd, ()) → T.gpr.aluZeroOut? w (h1 ▸ code) pd = some eqNe →
            FlagCmpOk T.mach T.gpr s' (h1 ▸ rvs).1 0#w eqNe)) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s') post := by
  obtain ⟨⟨_, _, _, sa⟩, hl', he⟩ := Option.map_eq_some_iff.mp hl
  rcases he with ⟨rfl, rfl, rfl⟩
  exact (lowerOpAddrScr_ok hA hpg hdg hph hwp hl').conseq
    fun _ ⟨h1, h2, h3, _⟩ _ => ⟨h1, h2, h3⟩

/-! ## `elideRegOp?_ok`, `tryLoadTrunc_ok`, `tryMulHi_ok` (`OPT-10b` / `OPT-10c`) -/

theorem hasVarGprW_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {x : Nat} {rd : T.Reg}
    (h : hasVarGprW T.toIsa st.regs x rd = true) :
    GprSym G (T.mach.getGpr s rd) (.var x) := by
  simp only [hasVarGprW, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨sa', rl'⟩, hmem, he1, he2⟩ := h
  obtain rfl := symArgEq_iff.mp he1
  have h0 := hA.regs _ hmem
  cases rl' with
  | gpr r' => simp only [regLocMatchesGpr, beq_iff_eq] at he2; subst he2; exact h0
  | gprZ r' => simp only [regLocMatchesGpr, beq_iff_eq] at he2; subst he2; exact h0.1
  | _ => simp [regLocMatchesGpr] at he2

theorem holdsVarGprZ_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {x : Nat} {rd : T.Reg}
    (h : holdsVarGprZ T.toIsa st.regs x rd = true) :
    GprSym G (T.mach.getGpr s rd) (.var x) ∧ SymZ G (T.mach.getGpr s rd) (.var x) := by
  simp only [holdsVarGprZ, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨sa', rl'⟩, hmem, he1, he2⟩ := h
  obtain rfl := symArgEq_eq he1
  obtain rfl := regLocEq_eq he2
  exact hA.regs _ hmem

theorem setWidth_widen_64 {w l : Nat} (x : BitVec w) (h : w ≤ l) :
    (x.setWidth l).setWidth 64 = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth]
  by_cases hjw : j < w
  · simp [hjw, show j < l by omega]
  · simp [BitVec.getLsbD_of_ge x j (by omega)]

theorem elideRegOp?_ok {zl lazyT : Bool} {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64} {ts sig : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {rd : T.Reg} {isZ addZ32 : Bool} {goal : Prop}
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hargs : TRel (ArgRel G) args₁ args) (hwp : code.wp (vals args₁) P)
    (hel : elideRegOp? T.toIsa st lazyT code args dsts = some (rd, isZ, addZ32))
    (kont : ∀ (rvs : Tup Val ts), P rvs →
      Agree T (Tup.zip rvs (Tup.levels ts nv) ++ G) (nv + ts.length)
        { st with
          regs := match ts with
            | [_] => (.var nv, if isZ then RegLoc.gprZ rd else .gpr rd) :: st.regs
            | _ => st.regs
          defs := match recordDefC T.toIsa.gpr.addrCse st.defs code args with
            | some df => st.defs.insert nv df | none => st.defs
          zeroExt32 := if addZ32 && !st.zeroExt32.contains rd then rd :: st.zeroExt32
                       else st.zeroExt32 } s σ →
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st.memDefs →
      Inv T hints s₀ ra n Rf m s σ zl →
      goal) :
    goal := by
  let G' : Tup Val ts → VCtx := fun rvs => Tup.zip rvs (Tup.levels ts nv) ++ G
  have hMgrow : ∀ rvs : Tup Val ts,
      MemDefsOk (G' rvs) m (nv + ts.length) st.memDefs := fun rvs =>
    hM.grow (Nat.le_add_right _ _)
      (fun p hp => (zip_levels_mem hp).imp id (·.1))
      (fun _ h => List.mem_append_right _ h)
  have hwp' : code.wp (vals args₁) (fun rvs => P rvs ∧
      ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
        0 < ts.length ∧ DefOk (G' rvs) nv df) := by
    cases hd : recordDefC T.toIsa.gpr.addrCse st.defs code args with
    | none => exact OpCode.wp_mono code _ (fun r hp => ⟨hp, by simp⟩) hwp
    | some df =>
      exact OpCode.wp_mono code _ (fun r hp => ⟨hp.1, fun df' he => by cases he; exact hp.2⟩)
        (wp_recordDefC hA.defs hargs hA.ctx_lt hwp hd)
  have hnone : ∀ x, nv ≤ x → st.vecWidths.find? x = none := fun x hx =>
    Option.eq_none_iff_forall_ne_some.mpr fun w h => absurd (hA.vw_lt _ _ h) (Nat.not_lt.mpr hx)
  have finish1 : ∀ {t0 : Ty} (ht : ts = [t0]) (rv : Val t0)
      (hnp : ∀ a b, t0 ≠ .pair a b) (hP : P (ht ▸ (rv, ())))
      (hdef : ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
        0 < 1 ∧ DefOk (G' (ht ▸ (rv, ()))) nv df)
      (hreg : RegLocOk T.mach (G' (ht ▸ (rv, ()))) s (.var nv)
        (if isZ then RegLoc.gprZ rd else .gpr rd))
      (hz32 : addZ32 = true → T.mach.getGpr s rd = ((T.mach.getGpr s rd).setWidth 32).setWidth 64),
      goal := by
    intro t0 ht rv hnp hP hdef hreg hz32
    subst ht
    have hA0 : Agree T (⟨t0, rv, nv⟩ :: G) (nv + 1) st s σ :=
      hA.extend (Nat.le_succ nv)
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => Or.inr (h ▸ Nat.le_refl _)) Or.inl)
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ Nat.lt_succ_self _)
          fun h => Nat.lt_succ_of_lt (hA.ctx_lt p h))
        (fun _ h => List.mem_cons_of_mem _ h) (ctx_uniq_cons hA.ctx_lt hA.ctx_uniq)
        (fun _ _ => rfl) (fun x w hx hle => absurd (hnone x hle) (by simp [hx]))
        (fun p hp hle _ => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hnp
          · exact absurd (hA.ctx_lt p hp) (Nat.not_lt.mpr hle))
    have hd1 : ∀ y d, Trie.find? (match recordDefC T.toIsa.gpr.addrCse st.defs code args with
        | some df => st.defs.insert nv df | none => st.defs) y = some d →
        DefOk (G' (rv, ())) y d ∧ y < nv + 1 := by
      intro y d hy; split at hy
      · rw [Trie.find?_insert] at hy; split at hy
        · cases hy; subst_vars; exact ⟨(hdef _ ‹_›).2, Nat.lt_succ_self _⟩
        · exact ⟨hA0.defs y d hy, hA0.defs_lt y d hy⟩
      · exact ⟨hA0.defs y d hy, hA0.defs_lt y d hy⟩
    have hzk : ∀ r ∈ (if addZ32 && !st.zeroExt32.contains rd then rd :: st.zeroExt32
        else st.zeroExt32), T.mach.getGpr s r = ((T.mach.getGpr s r).setWidth 32).setWidth 64 := by
      intro r hr; split at hr
      · next ha =>
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hz32 ((Bool.and_eq_true _ _).mp ha).1
        · exact hA0.zeroExt32_ok r hr'
      · exact hA0.zeroExt32_ok r hr
    refine kont (rv, ()) hP ?_ (hMgrow _) hI
    exact { hA0 with
      regs := fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hreg) (hA0.regs p)
      regs_lt := fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ by simp [symArgScopeOk])
        (hA0.regs_lt p)
      defs := fun y d hy => (hd1 y d hy).1
      defs_lt := fun y d hy => (hd1 y d hy).2
      zeroExt32_ok := hzk
      subZext_ok := fun y m c1 hsf => by
        have hynv : y < nv := (hA.subZext_ok y m c1 hsf).1
        obtain ⟨_, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA0.subZext_ok y m c1 hsf
        refine ⟨Nat.lt_succ_of_lt hynv, hm, fun b d hd' => ?_, vx, hG,
          fun p hp heq => ?_, hSg, hSz⟩
        · dsimp only at hd'; split at hd'
          · rw [Trie.find?_insert] at hd'; split at hd'
            · rename_i he; exact absurd he (Nat.ne_of_lt hynv)
            · exact hnd b d hd'
          · exact hnd b d hd'
        · rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only at heq; cases heq; exact absurd hynv (Nat.lt_irrefl _)
          · exact hR p hp' heq }
  cases code with
  | zext m0 n0 =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with
    | imm _ => simp [elideRegOp?] at hel
    | var x =>
      cases d0 with
      | vec _ => simp [elideRegOp?] at hel
      | gpr rd0 =>
        dsimp only [elideRegOp?] at hel; split at hel
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hel
          rcases hel with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq] at hc
          obtain ⟨⟨hn, _⟩, hsrc⟩ := hc
          rcases args₁ with ⟨a₁, ⟨⟩⟩; cases hargs with | cons ha₁ _ =>
          cases ha₁ with | var hmG =>
          rename_i vx
          simp only [OpCode.wp, vals, Arg.val] at hwp'
          obtain ⟨hmn, hP, hdef⟩ := hwp'
          have hw : T.mach.getGpr s rd0 = (vx.setWidth n0).setWidth 64 := by
            rcases hsrc with hgz | ⟨⟨rfl, hzer⟩, hhas⟩
            · have hz := (holdsVarGprZ_ok hA hgz).2 _ vx hmG
              rw [hz.2, setWidth_widen_64 vx hmn]
            · have hgs := (hasVarGprW_ok hA hhas) (.bits 32) vx hmG
              have hzk := hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer)
              rw [hzk, hgs.2, ← setWidth_widen_64 vx hmn]
          refine finish1 rfl (vx.setWidth n0) (fun _ _ h => by cases h) hP hdef ?_ ?_
          · exact ⟨fun t' v' hm' => by
              cases mem_cons_top hA.ctx_lt hm'
              exact ⟨hn, by rw [hw, BitVec.setWidth_setWidth_of_le _ hn, BitVec.setWidth_eq]⟩,
              fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hw⟩⟩
          · intro h32
            obtain rfl : n0 = 32 := Nat.beq_eq.mp h32
            rw [hw, setWidth_32_64_val]
        · simp at hel
  | trunc m0 n0 =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with
    | imm _ => simp [elideRegOp?] at hel
    | var x =>
      cases d0 with
      | vec _ => simp [elideRegOp?] at hel
      | gpr rd0 =>
        dsimp only [elideRegOp?] at hel; split at hel; · simp at hel
        rename_i hc
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.ble_eq] at hc
        obtain ⟨⟨hnm, hn⟩, hhas⟩ := hc
        rcases args₁ with ⟨a₁, ⟨⟩⟩; cases hargs with | cons ha₁ _ =>
        cases ha₁ with | var hmG =>
        rename_i vx
        simp only [OpCode.wp, vals, Arg.val] at hwp'
        obtain ⟨-, hP, hdef⟩ := hwp'
        have hgs := (hasVarGprW_ok hA hhas) (.bits m0) vx hmG
        have hw : (T.mach.getGpr s rd0).setWidth n0 = vx.setWidth n0 := by
          rw [← BitVec.setWidth_setWidth_of_le (T.mach.getGpr s rd0) hnm, hgs.2]
        have hzkCase : n0 = 32 → st.zeroExt32.contains rd0 = true →
            T.mach.getGpr s rd0 = ((vx.setWidth 32).setWidth 64) := by
          rintro rfl hzer
          have hzk := hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer)
          rw [hzk, ← BitVec.setWidth_setWidth_of_le (T.mach.getGpr s rd0) hnm, hgs.2]
        split at hel
        · split at hel
          · rename_i hzer
            simp only [Option.some.injEq, Prod.mk.injEq] at hel
            rcases hel with ⟨rfl, rfl, rfl⟩
            have h32 : n0 = 32 := by
              have : _ := ‹(T.toIsa.gpr.elideZext32 && Nat.beq n0 32 && _) = true›
              simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact this.1.2
            subst h32
            have hab : T.mach.getGpr s rd0 = (vx.setWidth 32).setWidth 64 := hzkCase rfl hzer
            refine finish1 rfl (vx.setWidth 32) (fun _ _ h => by cases h) hP hdef ?_ ?_
            · exact ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hw⟩,
                fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hab⟩⟩
            · intro _; exact hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer)
          · split at hel
            · simp only [Option.some.injEq, Prod.mk.injEq] at hel
              rcases hel with ⟨rfl, rfl, rfl⟩
              refine finish1 rfl (vx.setWidth n0) (fun _ _ h => by cases h) hP hdef ?_
                (fun h => by cases h)
              exact fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hw⟩
            · simp at hel
        · simp only [Option.some.injEq, Prod.mk.injEq] at hel
          rcases hel with ⟨rfl, rfl, rfl⟩
          by_cases hz : (Nat.beq n0 32 && st.zeroExt32.contains rd0) = true
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hz
            obtain ⟨rfl, hzer⟩ := hz
            have hab : T.mach.getGpr s rd0 = (vx.setWidth 32).setWidth 64 := hzkCase rfl hzer
            refine finish1 rfl (vx.setWidth 32) (fun _ _ h => by cases h) hP hdef ?_ ?_
            · simp only [hzer]
              exact ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hw⟩,
                fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hab⟩⟩
            · intro _; exact hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer)
          · have hzf : (Nat.beq n0 32 && st.zeroExt32.contains rd0) = false :=
              Bool.eq_false_iff.mpr hz
            refine finish1 rfl (vx.setWidth n0) (fun _ _ h => by cases h) hP hdef ?_
              (fun h => absurd h hz)
            simp only [hzf]
            exact fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hw⟩
  | ofBool n0 =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with
    | imm _ => simp [elideRegOp?] at hel
    | var x =>
      cases d0 with
      | vec _ => simp [elideRegOp?] at hel
      | gpr rd0 =>
        dsimp only [elideRegOp?] at hel; split at hel
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hel
          rcases hel with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
          rcases args₁ with ⟨a₁, ⟨⟩⟩; cases hargs with | cons ha₁ _ =>
          cases ha₁ with | var hmG =>
          rename_i b
          simp only [OpCode.wp, vals, Arg.val] at hwp'
          obtain ⟨hP, hdef⟩ := hwp'
          have hzb := (holdsVarGprZ_ok hA hc.2).2 .bool b hmG
          have hw : T.mach.getGpr s rd0 = (BitVec.ofNat n0 b.toNat).setWidth 64 := by
            rw [hzb]; cases b
            · simp
            · have hpow : (1 : Nat) < 2 ^ n0 :=
                Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hc.1.1)
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hpow]
          refine finish1 rfl (BitVec.ofNat n0 b.toNat) (fun _ _ h => by cases h) hP hdef ?_ ?_
          · exact ⟨fun t' v' hm' => by
              cases mem_cons_top hA.ctx_lt hm'
              exact ⟨hc.1.2,
                by rw [hw, BitVec.setWidth_setWidth_of_le _ hc.1.2, BitVec.setWidth_eq]⟩,
              fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hc.1.2, hw⟩⟩
          · intro h32
            obtain rfl : n0 = 32 := Nat.beq_eq.mp h32
            rw [hw, setWidth_32_64_val]
        · simp at hel
  | copy t0 =>
    cases t0 with
    | float _ | pair _ _ => simp [elideRegOp?] at hel
    | bits n0 =>
      rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a with
      | imm _ => simp [elideRegOp?] at hel
      | var x =>
        cases d0 with
        | vec _ => simp [elideRegOp?] at hel
        | gpr rd0 =>
          dsimp only [elideRegOp?] at hel; split at hel; · simp at hel
          rename_i hn
          replace hn : n0 ≤ 64 := by simpa [Nat.ble_eq] using hn
          rcases args₁ with ⟨a₁, ⟨⟩⟩; cases hargs with | cons ha₁ _ =>
          cases ha₁ with | var hmG =>
          rename_i vx
          simp only [OpCode.wp, vals, Arg.val] at hwp'
          obtain ⟨hP, hdef⟩ := hwp'
          split at hel
          · rename_i hgz
            simp only [Option.some.injEq, Prod.mk.injEq] at hel
            rcases hel with ⟨rfl, rfl, rfl⟩
            have hzv := (holdsVarGprZ_ok hA hgz).2 (.bits n0) vx hmG
            refine finish1 rfl vx (fun _ _ h => by cases h) hP hdef ?_ ?_
            · exact ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hzv.toGprHolds,
                fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hzv⟩
            · intro h32
              obtain rfl : n0 = 32 := Nat.beq_eq.mp h32
              rw [hzv.2, setWidth_32_64_val]
          split at hel; · simp at hel
          rename_i hhas
          replace hhas : hasVarGprW T.toIsa st.regs x rd0 = true := by simpa using hhas
          have hgs := (hasVarGprW_ok hA hhas) (.bits n0) vx hmG
          split at hel
          · split at hel
            · rename_i hzer
              simp only [Option.some.injEq, Prod.mk.injEq] at hel
              rcases hel with ⟨rfl, rfl, rfl⟩
              have h32 : n0 = 32 := by
                have : _ := ‹(T.toIsa.gpr.elideZext32 && Nat.beq n0 32 && _) = true›
                simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact this.1.2
              subst h32
              have hzk := hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer)
              have hab : T.mach.getGpr s rd0 = vx.setWidth 64 := by
                rw [hzk, hgs.2]
              refine finish1 rfl vx (fun _ _ h => by cases h) hP hdef ?_ (fun _ => hzk)
              exact ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hgs,
                fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hab⟩⟩
            · simp at hel
          · simp only [Option.some.injEq, Prod.mk.injEq] at hel
            rcases hel with ⟨rfl, rfl, rfl⟩
            by_cases hz : (Nat.beq n0 32 && st.zeroExt32.contains rd0) = true
            · simp only [Bool.and_eq_true, Nat.beq_eq] at hz
              obtain ⟨rfl, hzer⟩ := hz
              have hzk := hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer)
              have hab : T.mach.getGpr s rd0 = vx.setWidth 64 := by rw [hzk, hgs.2]
              refine finish1 rfl vx (fun _ _ h => by cases h) hP hdef ?_ (fun _ => hzk)
              simp only [hzer]
              exact ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hgs,
                fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hab⟩⟩
            · have hzf : (Nat.beq n0 32 && st.zeroExt32.contains rd0) = false :=
                Bool.eq_false_iff.mpr hz
              refine finish1 rfl vx (fun _ _ h => by cases h) hP hdef ?_
                (fun h => absurd h hz)
              simp only [hzf]
              exact fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hgs
    | bool =>
      rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a with
      | imm _ => simp [elideRegOp?] at hel
      | var x =>
        cases d0 with
        | vec _ | flag _ => simp [elideRegOp?] at hel
        | gpr rd0 =>
          dsimp only [elideRegOp?] at hel
          rcases args₁ with ⟨a₁, ⟨⟩⟩; cases hargs with | cons ha₁ _ =>
          cases ha₁ with | var hmG =>
          rename_i b
          simp only [OpCode.wp, vals, Arg.val] at hwp'
          obtain ⟨hP, hdef⟩ := hwp'
          split at hel
          · rename_i hgz
            simp only [Option.some.injEq, Prod.mk.injEq] at hel
            rcases hel with ⟨rfl, rfl, rfl⟩
            have hzb := (holdsVarGprZ_ok hA hgz).2 .bool b hmG
            refine finish1 rfl b (fun _ _ h => by cases h) hP hdef ?_ (fun h => by cases h)
            exact ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hzb.toGprHolds,
              fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hzb⟩
          · split at hel
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hel
              rcases hel with ⟨rfl, rfl, rfl⟩
              have hgs := (hasVarGprW_ok hA hc.1) .bool b hmG
              refine finish1 rfl b (fun _ _ h => by cases h) hP hdef ?_ (fun h => by cases h)
              exact fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hgs
            · simp at hel
  | bitcast t0 u0 hsz =>
    cases t0 <;> cases u0 <;> try (simp [elideRegOp?] at hel; done)
    rename_i m0 n0
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with
    | imm _ => simp [elideRegOp?] at hel
    | var x =>
      cases d0 with
      | vec _ => simp [elideRegOp?] at hel
      | gpr rd0 =>
        dsimp only [elideRegOp?] at hel; split at hel; · simp at hel
        rename_i hc
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq,
          Nat.ble_eq] at hc
        obtain ⟨rfl, hn⟩ := hc
        rcases args₁ with ⟨a₁, ⟨⟩⟩; cases hargs with | cons ha₁ _ =>
        cases ha₁ with | var hmG =>
        rename_i vx
        simp only [OpCode.wp, vals, Arg.val, toBits, ofBits, BitVec.cast_eq] at hwp'
        obtain ⟨hP, hdef⟩ := hwp'
        split at hel
        · rename_i hgz
          simp only [Option.some.injEq, Prod.mk.injEq] at hel
          rcases hel with ⟨rfl, rfl, rfl⟩
          have hzv := (holdsVarGprZ_ok hA hgz).2 (.bits m0) vx hmG
          refine finish1 rfl vx (fun _ _ h => by cases h) hP hdef ?_ ?_
          · exact ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hzv.toGprHolds,
              fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hzv⟩
          · intro h32
            obtain rfl : m0 = 32 := Nat.beq_eq.mp h32
            rw [hzv.2, setWidth_32_64_val]
        split at hel; · simp at hel
        rename_i hhas
        replace hhas : hasVarGprW T.toIsa st.regs x rd0 = true := by simpa using hhas
        have hgs := (hasVarGprW_ok hA hhas) (.bits m0) vx hmG
        split at hel
        · split at hel
          · rename_i hzer
            simp only [Option.some.injEq, Prod.mk.injEq] at hel
            rcases hel with ⟨rfl, rfl, rfl⟩
            have h32 : m0 = 32 := by
              have : _ := ‹(T.toIsa.gpr.elideZext32 && Nat.beq m0 32 && _) = true›
              simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact this.1.2
            subst h32
            have hzk := hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer)
            have hab : T.mach.getGpr s rd0 = vx.setWidth 64 := by rw [hzk, hgs.2]
            refine finish1 rfl vx (fun _ _ h => by cases h) hP hdef ?_ (fun _ => hzk)
            exact ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hgs,
              fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hab⟩⟩
          · simp at hel
        · simp only [Option.some.injEq, Prod.mk.injEq] at hel
          rcases hel with ⟨rfl, rfl, rfl⟩
          by_cases hz : (Nat.beq m0 32 && st.zeroExt32.contains rd0) = true
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hz
            obtain ⟨rfl, hzer⟩ := hz
            have hzk := hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer)
            have hab : T.mach.getGpr s rd0 = vx.setWidth 64 := by rw [hzk, hgs.2]
            refine finish1 rfl vx (fun _ _ h => by cases h) hP hdef ?_ (fun _ => hzk)
            simp only [hzer]
            exact ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hgs,
              fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hn, hab⟩⟩
          · have hzf : (Nat.beq m0 32 && st.zeroExt32.contains rd0) = false :=
              Bool.eq_false_iff.mpr hz
            refine finish1 rfl vx (fun _ _ h => by cases h) hP hdef ?_
              (fun h => absurd h hz)
            simp only [hzf]
            exact fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hgs
  | _ => simp [elideRegOp?] at hel

theorem tryLoadTrunc_ok {zl : Bool} {G : VCtx} {nv k : Nat} {vh : VariantHint}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask}
    {isZ z32 : Bool} {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : tryLoadTrunc T.toIsa st vh code args dsts = some (c, clob, isZ, z32, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (isZ = true → ∃ (t0 : Ty) (ht : ts = [t0]) (rd : T.Reg),
            dsts = ht ▸ (.gpr rd, ()) ∧ AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (z32 = true → ∃ (ht : ts = [.bits 32]) (rd : T.Reg),
            dsts = ht ▸ (.gpr rd, ()) ∧ T.mach.getGpr s' rd = (ht ▸ rvs).1.setWidth 64)) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  cases code <;> try (simp [tryLoadTrunc] at h; done)
  rename_i m0 n0
  rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
  cases a with
  | imm _ => simp [tryLoadTrunc] at h
  | var x =>
    cases d0 with
    | vec _ => simp [tryLoadTrunc] at h
    | gpr rd =>
      dsimp only [tryLoadTrunc] at h; split at h; · simp at h
      rename_i hc
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true,
        Nat.beq_eq, Nat.blt_eq] at hc
      obtain ⟨⟨⟨hm, hn⟩, hnm⟩, hgt⟩ := hc
      cases hmd : st.memDefs.find? x with
      | none => simp [hmd] at h
      | some p =>
        rcases p with ⟨tm, addr⟩
        cases tm with
        | bool | float _ | pair _ _ => simp [hmd] at h
        | bits m' =>
          simp only [hmd] at h
          split at h
          · rename_i hm'
            obtain rfl : m' = m0 := Nat.beq_eq.mp hm'
            obtain ⟨⟨c0, cl0, scr0, sa0⟩, hl, he⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at he
            rcases he with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            rcases args₁ with ⟨a₁, ⟨⟩⟩; cases hargs with | cons ha₁ _ =>
            cases ha₁ with | var hmx =>
            rename_i vx
            obtain ⟨-, hlv0⟩ := hM x (.bits m') addr hmd
            obtain ⟨b₁, hb₁, hlv⟩ := hlv0 vx hmx
            have hlvS : loadVal (T.mach.mem s) (.bits n0) b₁.val = some (vx.setWidth n0) :=
              loadVal_bits_truncate (or_assoc.mp hm) (or_assoc.mp hn) hnm
                (loadVal_frame hI.2.2.2.1 hlv)
            have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
            simp only [OpCode.wp, vals, Arg.val] at hwp
            refine fun hinf kont =>
              (lowerLoadAddrScr_ok hA hb₁ hrd hlvS hl) hinf fun s' ⟨hgr, hzu, hm0, hscr, hsa⟩ hfr =>
              kont s' ⟨⟨(vx.setWidth n0, ()), hwp.2, ?_, ?_, ?_⟩, hm0, hscr, by
                simpa [tupDstGprs] using hsa⟩ (by simpa [tupDstGprs] using hfr)
            · by_cases hze : T.gpr.zeroExtLoad = true
              · simp only [hze, ↓reduceIte] at hgr; exact .cons hgr.toGprHolds .nil
              · have hzf : T.gpr.zeroExtLoad = false := Bool.eq_false_iff.mpr hze
                simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hgr; exact .cons hgr .nil
            · intro hz
              simp only [Bool.or_eq_true] at hz
              refine ⟨.bits n0, rfl, rd, rfl, ?_⟩
              rcases hz with hze | hzu
              · simpa [hze] using hgr
              · simp only [Bool.and_eq_true, Nat.beq_eq] at hzu
                obtain ⟨rfl, hzu'⟩ := hzu
                exact ⟨by decide, hzu hzu' rfl⟩
            · intro hzu
              simp only [Bool.and_eq_true, Nat.beq_eq] at hzu
              obtain ⟨rfl, hzu'⟩ := hzu
              exact ⟨rfl, rd, rfl, hzu hzu' rfl⟩
          · simp at h

theorem keep_of_frame {s s' : T.mach.MData} {gs : List T.Reg}
    (hk : T.mach.KeepsGpr s s' (gs ++ T.frame.scratch))
    (hgs : ∀ r ∈ gs, isAllocGpr T.toIsa hints.saved r = true) :
    ∀ r, isMoveGpr T.toIsa hints.saved r = false → T.mach.getGpr s' r = T.mach.getGpr s r := by
  intro r hr
  simp only [isMoveGpr, Bool.or_eq_false_iff] at hr
  refine hk r fun hm => ?_
  rcases List.mem_append.mp hm with hm | hm
  · simp [hgs r hm] at hr
  · simp [hm] at hr

theorem tryMulHi_ok {zl : Bool} (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved)
    {G : VCtx} {nv k : Nat} {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {m : Mem 64} {ts sig : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {dhi : T.Reg}
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hargs : TRel (ArgRel G) args₁ args) (hwp : code.wp (vals args₁) P)
    (h : tryMulHi T.toIsa hints st nv code args = some (c, clob, dhi))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (kont : ∀ (rvs : Tup Val ts) s', P rvs →
      Agree T (Tup.zip rvs (Tup.levels ts nv) ++ G) (nv + ts.length)
        { st with
          regs := (.var (nv + 1), .gpr dhi) ::
            killRegs T.toIsa (dhi :: T.frame.scratch) [] clob st.regs
          zeroExt32 := killZeroExt (dhi :: T.frame.scratch) st.zeroExt32
          flags := killFlags T.toIsa clob st.flags
          scrConsts := []
          scrAddr := none } s' σ →
      MemDefsOk (Tup.zip rvs (Tup.levels ts nv) ++ G) m (nv + ts.length) st.memDefs →
      Inv T hints s₀ ra n Rf m s' σ zl → T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have finishMul : ∀ {n0 : Nat} {ht : ts = [.bits n0, .bits n0]} {lo hi : BitVec n0}
      {s' : T.mach.MData}
      (hs : hints.dest.find? (nv + 1) = some (.gpr dhi))
      (hdg : isAllocGpr T.toIsa hints.saved dhi = true)
      (hP : P (ht ▸ (lo, hi, ())))
      (hg : GprHolds (T.mach.getGpr s' dhi) (.bits n0) hi)
      (hm' : T.mach.mem s' = T.mach.mem s)
      (hfr : T.mach.Frame T.gpr.condReads s s' (dhi :: T.frame.scratch) [] clob),
      T.mach.Run host (k + c.length) s' post := by
    intro n0 ht lo hi s' _ hdg hP hg hm' hfr
    subst ht
    let G' : VCtx := Tup.zip (lo, hi, ()) (Tup.levels [.bits n0, .bits n0] nv) ++ G
    have hMgrow : MemDefsOk G' m (nv + 2) st.memDefs :=
      hM.grow (by omega) (fun p hp => (zip_levels_mem hp).imp id (·.1))
        (fun _ hp => List.mem_append_right _ hp)
    have hK := hA.kill hfr
    have hnone : ∀ x, nv ≤ x → st.vecWidths.find? x = none := fun x hx =>
      Option.eq_none_iff_forall_ne_some.mpr fun w hw => absurd (hA.vw_lt _ _ hw) (by omega)
    have hA1 := hK.extend (G' := G') (nv' := nv + 2) (by omega)
      (fun p hp => (zip_levels_mem hp).imp id (·.1))
      (fun p hp => (zip_levels_mem hp).elim
        (fun h => Nat.lt_trans (hA.ctx_lt p h) (by omega)) (fun h => h.2))
      (fun _ hp => List.mem_append_right _ hp)
      (ctx_uniq_zip hA.ctx_lt hA.ctx_uniq [.bits n0, .bits n0] (lo, hi, ()) nv (Nat.le_refl _))
      (fun x _ => rfl)
      (fun x w hx hle => absurd (hnone x hle) (by simp [hx]))
      (fun p hp hle _ => by
        simp only [G', Tup.zip, Tup.levels, List.cons_append, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · intro a b hc; cases hc
        · intro a b hc; cases hc
        · exact absurd (hA.ctx_lt p hp) (Nat.not_lt.mpr hle))
    have hreg : RegLocOk T.mach G' s' (.var (nv + 1)) (.gpr dhi) := by
      intro t' v' hm''
      simp only [G', Tup.zip, Tup.levels, List.cons_append, List.mem_cons] at hm''
      rcases hm'' with hm1 | hm2 | hmG
      · cases hm1
      · cases hm2; exact hg
      · exact absurd (hA.ctx_lt _ hmG) (Nat.not_lt.mpr (Nat.le_succ nv))
    have hA2 : Agree T G' (nv + 2)
        { regs := (.var (nv + 1), .gpr dhi) ::
            killRegs T.toIsa (dhi :: T.frame.scratch) [] clob st.regs
          slots := st.slots, defs := st.defs, vecWidths := st.vecWidths
          memDefs := st.memDefs
          zeroExt32 := killZeroExt (dhi :: T.frame.scratch) st.zeroExt32
          flags := killFlags T.toIsa clob st.flags, scrConsts := [], scrAddr := none,
          subZext := st.subZext } s' σ :=
      { hA1 with
        regs := fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ hreg) (hA1.regs p)
        regs_lt := fun p hp => (List.mem_cons.mp hp).elim
          (fun e => e ▸ by simp [symArgScopeOk]) (hA1.regs_lt p)
        subZext_ok := fun y m c1 hsf => by
          have hynv : y < nv := (hK.subZext_ok y m c1 hsf).1
          obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA1.subZext_ok y m c1 hsf
          refine ⟨hy, hm, hnd, vx, hG, fun p hp heq => ?_, hSg, hSz⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only at heq; cases heq; omega
          · exact hR p hp' heq }
    have halloc : ∀ r ∈ [dhi], isAllocGpr T.toIsa hints.saved r = true := by simpa using hdg
    exact kont (lo, hi, ()) s' hP hA2 hMgrow (hI.keep hm' (keep_of_frame hfr.1 halloc))
  cases hmh : T.gpr.mulHi? with
  | none => simp [tryMulHi, hmh] at h
  | some fn =>
    cases code with
    | umulw n0 =>
      rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
      cases hargs with | cons ha hb => cases hb with | cons hb _ =>
      dsimp only [tryMulHi] at h; rw [hmh] at h; dsimp only at h
      cases hd : hints.dest.find? (nv + 1) with
      | none => rw [hd] at h; cases h
      | some loc =>
        rw [hd] at h
        cases loc with
        | vec _ | flag _ | slot _ _ => cases h
        | gpr rd =>
          dsimp only at h
          by_cases hgd : (isAllocGpr T.toIsa hints.saved rd && isGprTy T.toIsa (.bits n0)) = true
          · simp only [hgd, ↓reduceIte] at h
            simp only [Bool.and_eq_true] at hgd
            obtain ⟨pa, hka, hpa, -, hpaH⟩ := tryArg_ok hA ha h
            obtain ⟨pb, hkb, hpb, -, hpbH⟩ := tryArg_ok hA hb hka
            obtain ⟨⟨c0, cl0⟩, hm, he⟩ := Option.map_eq_some_iff.mp hkb
            simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, rfl⟩
            have hrd : rd ∉ T.frame.scratch := not_scratch_of_isAllocGpr hsv hgd.1
            have hargsS : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch :=
              fun r hr => (List.mem_append.mp hr).elim (hpa r) (hpb r)
            refine T.gprSpec.mulHi_spec hmh hm hargsS hrd hpaH hpbH hc fun s' ⟨hg, hm'⟩ hfr => ?_
            simp only [OpCode.wp, vals] at hwp
            exact finishMul (ht := rfl) hd hgd.1 hwp hg hm' hfr
          · simp [hgd] at h
    | smulw n0 =>
      rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
      cases hargs with | cons ha hb => cases hb with | cons hb _ =>
      dsimp only [tryMulHi] at h; rw [hmh] at h; dsimp only at h
      cases hd : hints.dest.find? (nv + 1) with
      | none => rw [hd] at h; cases h
      | some loc =>
        rw [hd] at h
        cases loc with
        | vec _ | flag _ | slot _ _ => cases h
        | gpr rd =>
          dsimp only at h
          by_cases hgd : (isAllocGpr T.toIsa hints.saved rd && isGprTy T.toIsa (.bits n0)) = true
          · simp only [hgd, ↓reduceIte] at h
            simp only [Bool.and_eq_true] at hgd
            obtain ⟨pa, hka, hpa, -, hpaH⟩ := tryArg_ok hA ha h
            obtain ⟨pb, hkb, hpb, -, hpbH⟩ := tryArg_ok hA hb hka
            obtain ⟨⟨c0, cl0⟩, hm, he⟩ := Option.map_eq_some_iff.mp hkb
            simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, rfl⟩
            have hrd : rd ∉ T.frame.scratch := not_scratch_of_isAllocGpr hsv hgd.1
            have hargsS : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch :=
              fun r hr => (List.mem_append.mp hr).elim (hpa r) (hpb r)
            refine T.gprSpec.mulHi_spec hmh hm hargsS hrd hpaH hpbH hc fun s' ⟨hg, hm'⟩ hfr => ?_
            simp only [OpCode.wp, vals] at hwp
            exact finishMul (ht := rfl) hd hgd.1 hwp hg hm' hfr
          · simp [hgd] at h
    | _ => simp [tryMulHi, hmh] at h

theorem tryArg_trunc_ok {G : VCtx} {nv m n : Nat} (hmn : m ≤ n)
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    (hA : Agree T G nv st s σ) {α : Type} {other₁ : Arg Val (.bits n)}
    {other : Arg VNat (.bits n)} {k : PArg T.Reg T.VReg T.Cond (.bits m) → Option α} {res : α}
    (hrel : ArgRel G (.bits n) other₁ other)
    (h : tryArg T.toIsa st [] (.bits m) (truncArgBits m other) k = some res) :
    ∃ pb, k pb = some res ∧ (∀ r ∈ pb.gprs, r ∉ T.frame.scratch) ∧
      T.mach.PArgHolds s (.bits m) pb (other₁.val.truncate m) := by
  cases hrel with
  | imm c =>
    dsimp only [truncArgBits] at h
    obtain ⟨pb, hk, hpb, -, hp⟩ :=
      tryArg_ok hA (t := .bits m) (a₁ := .imm (c.truncate m)) (a := .imm (c.truncate m))
        (ArgRel.imm (G := G) (t := .bits m) (c.truncate m)) h
    exact ⟨pb, hk, hpb, hp⟩
  | var hmy =>
    rename_i vy y
    dsimp only [truncArgBits] at h
    obtain ⟨r, hk, hr, hg⟩ := tryGpr_ok hA h
    obtain ⟨hn, hgw⟩ := hg (.bits n) vy hmy
    refine ⟨.gpr r, hk, by simpa [PArg.gprs] using hr, Nat.le_trans hmn hn, ?_⟩
    change (T.mach.getGpr s r).setWidth m = vy.setWidth m
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hj' : j < n := Nat.lt_of_lt_of_le hj hmn
    simp [hj, ← hgw, hj']

theorem widenSubZext_evalBits {co : CmpOp} {m : Nat} (hm : m = 8 ∨ m = 16)
    (hco : cmpIsUnsignedOrEq co = true) (vx c2 : BitVec m) (c1 : BitVec 64)
    (hwz : widenSubZextOk co m c1 c2 = true) :
    co.evalBits (vx.setWidth 32 - (c1.truncate m).setWidth 32) (c2.setWidth 32) =
      co.evalBits (vx - c1.truncate m) c2 := by
  have hm32 : m ≤ 32 := by rcases hm with rfl | rfl <;> omega
  have hlim : (1 <<< m : Nat) = 2 ^ m := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h2m : 2 ^ m ≤ 2 ^ 16 := by rcases hm with rfl | rfl <;> decide
  have hc1eq : (c1.setWidth m).toNat = (c1.truncate m).toNat := rfl
  have ha : (vx.setWidth 32).toNat = vx.toNat := by
    rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le vx.isLt (Nat.pow_le_pow_right (by decide) hm32))]
  have hb : ((c1.truncate m).setWidth 32).toNat = (c1.truncate m).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (c1.truncate m).isLt (Nat.pow_le_pow_right (by decide) hm32))]
  have hl32 : (vx.setWidth 32 - (c1.truncate m).setWidth 32).toNat =
      (2 ^ 32 - (c1.truncate m).toNat + vx.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, ha, hb]
  have hlm : (vx - c1.truncate m).toNat =
      (2 ^ m - (c1.truncate m).toNat + vx.toNat) % 2 ^ m := BitVec.toNat_sub _ _
  have hc2 : (c2.setWidth 32).toNat = c2.toNat := by
    rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le c2.isLt (Nat.pow_le_pow_right (by decide) hm32))]
  have ha_lt := vx.isLt
  have hb_lt := (c1.truncate m).isLt
  have hc_lt := c2.isLt
  by_cases hle : (c1.truncate m).toNat ≤ vx.toNat
  · have hn32 : (vx.setWidth 32 - (c1.truncate m).setWidth 32).toNat =
        vx.toNat - (c1.truncate m).toNat := by
      rw [hl32, show 2 ^ 32 - (c1.truncate m).toNat + vx.toNat =
          2 ^ 32 + (vx.toNat - (c1.truncate m).toNat) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hnm : (vx - c1.truncate m).toNat = vx.toNat - (c1.truncate m).toNat := by
      rw [hlm, show 2 ^ m - (c1.truncate m).toNat + vx.toNat =
          2 ^ m + (vx.toNat - (c1.truncate m).toNat) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have heq : (vx.setWidth 32 - (c1.truncate m).setWidth 32 = c2.setWidth 32) ↔
        (vx - c1.truncate m = c2) :=
      ⟨fun h => BitVec.eq_of_toNat_eq (by rw [hnm, ← hn32, h, hc2]),
       fun h => BitVec.eq_of_toNat_eq (by rw [hn32, hc2, ← hnm, h])⟩
    cases co <;> simp only [cmpIsUnsignedOrEq] at hco <;> try (cases hco; done)
    all_goals simp only [CmpOp.evalBits, BitVec.ult, BitVec.ule, Ne, hn32, hnm, hc2, heq]
  · have hn32 : (vx.setWidth 32 - (c1.truncate m).setWidth 32).toNat =
        2 ^ 32 - (c1.truncate m).toNat + vx.toNat := by
      rw [hl32, Nat.mod_eq_of_lt (by omega)]
    have hnm : (vx - c1.truncate m).toNat = 2 ^ m - (c1.truncate m).toNat + vx.toNat := by
      rw [hlm, Nat.mod_eq_of_lt (by omega)]
    have hgt32 : (c2.setWidth 32).toNat <
        (vx.setWidth 32 - (c1.truncate m).setWidth 32).toNat := by omega
    cases co <;> simp only [cmpIsUnsignedOrEq] at hco <;> try (cases hco; done)
    · simp only [widenSubZextOk, hlim, hc1eq] at hwz
      have hne32 : vx.setWidth 32 - (c1.truncate m).setWidth 32 ≠ c2.setWidth 32 :=
        fun h => Nat.ne_of_lt hgt32 (congrArg BitVec.toNat h).symm
      have hnem : vx - c1.truncate m ≠ c2 := fun h => by
        have : (c1.truncate m).toNat + c2.toNat < 2 ^ m := by
          simpa [Nat.blt_eq] using hwz
        have hltm : c2.toNat < (vx - c1.truncate m).toNat := by omega
        exact Nat.ne_of_lt hltm (congrArg BitVec.toNat h).symm
      simp [CmpOp.evalBits, hne32, hnem]
    · simp only [widenSubZextOk, hlim, hc1eq] at hwz
      have hne32 : vx.setWidth 32 - (c1.truncate m).setWidth 32 ≠ c2.setWidth 32 :=
        fun h => Nat.ne_of_lt hgt32 (congrArg BitVec.toNat h).symm
      have hnem : vx - c1.truncate m ≠ c2 := fun h => by
        have : (c1.truncate m).toNat + c2.toNat < 2 ^ m := by
          simpa [Nat.blt_eq] using hwz
        have hltm : c2.toNat < (vx - c1.truncate m).toNat := by omega
        exact Nat.ne_of_lt hltm (congrArg BitVec.toNat h).symm
      simp [CmpOp.evalBits, hne32, hnem]
    · simp only [widenSubZextOk, hlim, hc1eq] at hwz
      have hgem : c2.toNat ≤ (vx - c1.truncate m).toNat := by
        have : (c1.truncate m).toNat + c2.toNat ≤ 2 ^ m := by simpa [Nat.ble_eq] using hwz
        omega
      simp only [CmpOp.evalBits, BitVec.ult]
      rw [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hgt32)),
        decide_eq_false (Nat.not_lt.mpr hgem)]
    · simp only [widenSubZextOk, hlim, hc1eq] at hwz
      have hgtm : c2.toNat < (vx - c1.truncate m).toNat := by
        have : (c1.truncate m).toNat + c2.toNat < 2 ^ m := by simpa [Nat.blt_eq] using hwz
        omega
      simp only [CmpOp.evalBits, BitVec.ule]
      rw [decide_eq_false (Nat.not_le.mpr hgt32), decide_eq_false (Nat.not_le.mpr hgtm)]
    · simp only [widenSubZextOk, hlim, hc1eq] at hwz
      have hgtm : c2.toNat < (vx - c1.truncate m).toNat := by
        have : (c1.truncate m).toNat + c2.toNat < 2 ^ m := by simpa [Nat.blt_eq] using hwz
        omega
      simp only [CmpOp.evalBits, BitVec.ult]
      rw [decide_eq_true hgt32, decide_eq_true hgtm]
    · simp only [widenSubZextOk, hlim, hc1eq] at hwz
      have hgem : c2.toNat ≤ (vx - c1.truncate m).toNat := by
        have : (c1.truncate m).toNat + c2.toNat ≤ 2 ^ m := by simpa [Nat.ble_eq] using hwz
        omega
      simp only [CmpOp.evalBits, BitVec.ule]
      rw [decide_eq_true (Nat.le_of_lt hgt32), decide_eq_true hgem]

private theorem tryGpr_var_mem {I : Isa} {R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)} {α : Type}
    {y : Nat} {k : I.Reg → Option α} {res : α}
    (h : tryGpr I R (.var y) k = some res) :
    ∃ r, k r = some res ∧ r ∉ I.frame.scratch ∧
      ∃ p ∈ R, p.1 = .var y ∧ (p.2 = .gpr r ∨ p.2 = .gprZ r) := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gpr r =>
    simp only at hk; split at hk
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hsy : symArgEq sa' (.var y) = true := by
        cases sa' <;> simp [symArgMatchesGpr] at hc <;> simpa [symArgEq] using hc.2
      exact ⟨r, hk, by simpa using hc.1, (sa', .gpr r), hmem, symArgEq_eq hsy, Or.inl rfl⟩
    · simp at hk
  | gprZ r =>
    simp only at hk; split at hk
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hsy : symArgEq sa' (.var y) = true := by
        cases sa' <;> simp [symArgMatchesGpr] at hc <;> simpa [symArgEq] using hc.2
      exact ⟨r, hk, by simpa using hc.1, (sa', .gprZ r), hmem, symArgEq_eq hsy, Or.inr rfl⟩
    · simp at hk
  | vec _ | flag _ => simp at hk

theorem widenSubZextPair_ok {co : CmpOp} {G : VCtx} {nv m : Nat}
    (hco : cmpIsUnsignedOrEq co = true)
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    (hA : Agree T G nv st s σ) {a₁ b₁ : Arg Val (.bits m)} {a b : Arg VNat (.bits m)}
    {pa pb : PArg T.Reg T.VReg T.Cond (.bits 32)}
    (ha : ArgRel G (.bits m) a₁ a) (hb : ArgRel G (.bits m) b₁ b)
    (h : widenSubZextPair T.toIsa st co m a b = some (pa, pb)) :
    (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch) ∧
      ∃ va32 vb32 : BitVec 32,
        T.mach.PArgHolds s (.bits 32) pa va32 ∧
        T.mach.PArgHolds s (.bits 32) pb vb32 ∧
        co.evalBits va32 vb32 = co.evalBits a₁.val b₁.val := by
  have goVarImm : ∀ {co' : CmpOp} {y : Nat} {vy c2 : BitVec m} {ry : T.Reg},
      cmpIsUnsignedOrEq co' = true → ⟨.bits m, vy, y⟩ ∈ G →
      (∃ m' c1, st.subZext.find? y = some (m', c1) ∧ m' = m ∧ widenSubZextOk co' m c1 c2 = true) →
      (ry ∉ T.frame.scratch ∧ ∃ p ∈ st.regs, p.1 = .var y ∧ (p.2 = .gpr ry ∨ p.2 = .gprZ ry)) →
      co'.evalBits ((T.mach.getGpr s ry).setWidth 32) (c2.setWidth 32) = co'.evalBits vy c2 := by
    intro co' y vy c2 ry hco' hmy ⟨m', c1, hsf, heq, hwz⟩ ⟨_, p, hp, hp1, hp2⟩
    subst heq
    obtain ⟨_, hm816, _, vx, hG, hR, -, -⟩ := hA.subZext_ok y m' c1 hsf
    obtain rfl := hG.2 vy hmy
    rw [(hR p hp hp1).1 ry hp2]
    exact widenSubZext_evalBits hm816 hco' vx c2 c1 hwz
  cases ha with
  | var hmy =>
    rename_i vy y
    cases hb with
    | var _ => simp [widenSubZextPair] at h
    | imm c2 =>
      dsimp only [widenSubZextPair] at h
      cases hsf : st.subZext.find? y with
      | none => simp [hsf] at h
      | some p =>
        rcases p with ⟨m', c1⟩; simp only [hsf] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Nat.beq_eq] at hc
          obtain ⟨ry, hk, hrs, hmem⟩ := tryGpr_var_mem h
          cases hk
          refine ⟨by simpa [PArg.gprs] using hrs, (T.mach.getGpr s ry).setWidth 32,
            c2.setWidth 32, ⟨by decide, rfl⟩, rfl,
            goVarImm hco hmy ⟨m', c1, hsf, hc.1, hc.2⟩ ⟨hrs, hmem⟩⟩
        · simp at h
  | imm c2 =>
    cases hb with
    | imm _ => simp [widenSubZextPair] at h
    | var hmy =>
      rename_i vy y
      dsimp only [widenSubZextPair] at h
      cases hsf : st.subZext.find? y with
      | none => simp [hsf] at h
      | some p =>
        rcases p with ⟨m', c1⟩; simp only [hsf] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Nat.beq_eq] at hc
          obtain ⟨ry, hk, hrs, hmem⟩ := tryGpr_var_mem h
          cases hk
          have hcos : cmpIsUnsignedOrEq co.swap = true := by
            cases co <;> simp_all [CmpOp.swap, cmpIsUnsignedOrEq]
          refine ⟨by simpa [PArg.gprs] using hrs, c2.setWidth 32,
            (T.mach.getGpr s ry).setWidth 32, rfl, ⟨by decide, rfl⟩, ?_⟩
          have hev := goVarImm hcos hmy ⟨m', c1, hsf, hc.1, hc.2⟩ ⟨hrs, hmem⟩
          simpa [CmpOp.swap_evalBits] using hev
        · simp at h

theorem cmpMemAnyRes_with_flags {G : VCtx} {nv k w : Nat} (hw : w ≤ 64)
    {st : SymState T.toIsa} {co : CmpOp} {lhs rhs : SymArg}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond} {va vb : BitVec w} {s : T.mach.MData}
    (hA_fl : FlagFactOk T G s st.flags) (hA_flt : FlagFactScope nv st.flags)
    (hlhs : SymBits G w va lhs) (hrhs : SymBits G w vb rhs)
    (hlhsAt : SymValAt G w va lhs) (hrhsAt : SymValAt G w vb rhs)
    (hsl : symArgScopeOk nv lhs = true) (hsr : symArgScopeOk nv rhs = true)
    (hres : cmpMemRes T.toIsa st co w lhs rhs pd c clob = (c, clob, flPost, ex))
    (hPlain : T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧ T.mach.mem s' = T.mach.mem s)
      post)
    (hZext : T.gpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
      T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
        (fun s' => AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits va vb) ∧
          T.mach.mem s' = T.mach.mem s) post)
    (hFlags : ∀ lf, T.gpr.cmpMemFlagsOut? co pd = some lf →
      T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
        (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
          FlagCmpOk T.mach T.gpr s' (if lf then va else vb) (if lf then vb else va) false ∧
          T.mach.mem s' = T.mach.mem s) post) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        T.mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        ((T.gpr.zeroExtBoolCmp && (T.gpr.cmpMemFlagsOut? co pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits va vb) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  unfold cmpMemRes at hres
  cases hcmo : T.gpr.cmpMemFlagsOut? co pd with
  | none =>
    rw [hcmo] at hres; simp only [Prod.mk.injEq] at hres
    rcases hres with ⟨-, -, rfl, rfl⟩
    by_cases hz : T.gpr.zeroExtBoolCmp = true
    · cases pd with
      | flag _ | vec _ =>
        refine hPlain.conseq fun s' ⟨hd, hm⟩ hfr =>
          ⟨hd, (fun _ _ h => by cases h), hA_fl.kill hfr, hA_flt.kill, (fun _ h => nomatch h), hm⟩
      | gpr rd =>
        refine (hZext hz rd rfl).conseq fun s' ⟨hd, hm⟩ hfr =>
          ⟨hd.toGprHolds, fun _ _ h => by cases h; exact hd,
            hA_fl.kill hfr, hA_flt.kill, (fun _ h => nomatch h), hm⟩
    · have hzf : T.gpr.zeroExtBoolCmp = false := Bool.eq_false_iff.mpr hz
      refine hPlain.conseq fun s' ⟨hd, hm⟩ hfr =>
        ⟨hd, fun hz' => by simp [hzf] at hz',
          hA_fl.kill hfr, hA_flt.kill, (fun _ h => nomatch h), hm⟩
  | some lf =>
    rw [hcmo] at hres; simp only [Prod.mk.injEq] at hres
    rcases hres with ⟨-, -, rfl, rfl⟩
    refine (hFlags lf hcmo).conseq fun s' ⟨hd, hfl, hm⟩ _ => ?_
    refine ⟨hd, fun hz' => by simp at hz',
      ⟨hw, if lf then va else vb, if lf then vb else va, ?_, ?_, ?_, ?_, hfl⟩,
      ⟨?_, ?_⟩, fun cc hcc => ?_, hm⟩
    · cases lf <;> simp [hlhsAt, hrhsAt]
    · cases lf <;> simp [hlhs, hrhs]
    · cases lf <;> simp [hlhsAt, hrhsAt]
    · cases lf <;> simp [hlhs, hrhs]
    · cases lf <;> simp [hsl, hsr]
    · cases lf <;> simp [hsl, hsr]
    · cases pd <;> simp at hcc
      have hf := hfl (if lf then co else co.swap) cc (by simp) hcc
      rw [hf]; cases lf <;> simp [CmpOp.swap_evalBits]

theorem cmpMemRes_with_flags {G : VCtx} {nv k w : Nat} (hw : w ≤ 64)
    {st : SymState T.toIsa} {co : CmpOp} {lhs rhs : SymArg}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond} {a : AddrArg T.Reg}
    {pb : PArg T.Reg T.VReg T.Cond (.bits w)} {va vb : BitVec w} {s : T.mach.MData}
    (hA_fl : FlagFactOk T G s st.flags) (hA_flt : FlagFactScope nv st.flags)
    (hlhs : SymBits G w va lhs) (hrhs : SymBits G w vb rhs)
    (hlhsAt : SymValAt G w va lhs) (hrhsAt : SymValAt G w vb rhs)
    (hsl : symArgScopeOk nv lhs = true) (hsr : symArgScopeOk nv rhs = true)
    (hres : cmpMemRes T.toIsa st co w lhs rhs pd c clob = (c, clob, flPost, ex))
    (hcm : T.gpr.cmpMem co w a pb pd = some (c, clob))
    (hreg : ∀ r ∈ a.regs ++ pb.gprs, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (hlm : loadVal (T.mach.mem s) (.bits w) (a.eval (T.mach.getGpr s)) = some va)
    (hpb : T.mach.PArgHolds s (.bits w) pb vb) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        T.mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        ((T.gpr.zeroExtBoolCmp && (T.gpr.cmpMemFlagsOut? co pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits va vb) ∧
        T.mach.mem s' = T.mach.mem s) post :=
  cmpMemAnyRes_with_flags hw hA_fl hA_flt hlhs hrhs hlhsAt hrhsAt hsl hsr hres
    (T.gprSpec.cmpMem_spec hcm hreg hdg hlm hpb)
    (fun hz rd hdr => by
      subst hdr
      exact T.gprSpec.cmpMem_zext hz hcm hreg (hdg rd (by simp [PDst.gprs])) hlm hpb)
    (fun lf hcmo => T.gprSpec.cmpMem_flags_spec hcmo hcm hreg hdg hlm hpb)

theorem cmpMemZextIdxRes_with_flags {G : VCtx} {nv k w : Nat} (hw : w ≤ 64)
    {st : SymState T.toIsa} {co : CmpOp} {lhs rhs : SymArg}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond} {rb ri : T.Reg} {sc : AddrScale} {disp : Int64}
    {pb : PArg T.Reg T.VReg T.Cond (.bits w)} {va vb_arg : BitVec w} {vb : BitVec 64}
    {vi : BitVec 32} {s : T.mach.MData}
    (hA_fl : FlagFactOk T G s st.flags) (hA_flt : FlagFactScope nv st.flags)
    (hlhs : SymBits G w va lhs) (hrhs : SymBits G w vb_arg rhs)
    (hlhsAt : SymValAt G w va lhs) (hrhsAt : SymValAt G w vb_arg rhs)
    (hsl : symArgScopeOk nv lhs = true) (hsr : symArgScopeOk nv rhs = true)
    (hres : cmpMemRes T.toIsa st co w lhs rhs pd c clob = (c, clob, flPost, ex))
    (hcm : T.gpr.cmpMemZextIdx co w rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ T.frame.scratch) (hri : ri ∉ T.frame.scratch)
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (hvb : GprHolds (T.mach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (T.mach.getGpr s ri) (.bits 32) vi)
    (hlm : loadVal (T.mach.mem s) (.bits w)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : T.mach.PArgHolds s (.bits w) pb vb_arg) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        T.mach.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧
        ((T.gpr.zeroExtBoolCmp && (T.gpr.cmpMemFlagsOut? co pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits va vb_arg)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits va vb_arg) ∧
        T.mach.mem s' = T.mach.mem s) post :=
  cmpMemAnyRes_with_flags hw hA_fl hA_flt hlhs hrhs hlhsAt hrhsAt hsl hsr hres
    (T.gprSpecExt.cmpMemZextIdx_spec hcm hrb hri hpb_ns hdg hvb hvi hlm hpb)
    (fun hz rd hdr => by
      subst hdr
      exact T.gprSpecExt.cmpMemZextIdx_zext hz hcm hrb hri hpb_ns
        (hdg rd (by simp [PDst.gprs])) hvb hvi hlm hpb)
    (fun lf hcmo =>
      T.gprSpecExt.cmpMemZextIdx_flags_spec hcmo hcm hrb hri hpb_ns hdg hvb hvi hlm hpb)

theorem tryMoveZextOp?_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {isZ z32 : Bool}
    (hA : Agree T G nv st s σ)
    (hargs : TRel (ArgRel G) args₁ args)
    (hwp : code.wp (vals args₁) P)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryMoveZextOp? T.toIsa st code args dsts = some (c, clob, isZ, z32))
    (fin : z32 = false → ∀ s',
      (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
        (isZ = true → ∀ {t0} {ht : ts = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
          AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1)) →
      T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ {rd} (ht : ts = [.bits 32]),
      dsts = (ht ▸ (PDst.gpr rd, ())) → ∀ s' (rv : BitVec 32), P (ht ▸ (rv, ())) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have widenFr : ∀ {rd : T.Reg} {s' : T.mach.MData},
      T.mach.Frame T.gpr.condReads s s' [rd] [] FlagMask.none →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] FlagMask.none :=
    fun hfr => ⟨fun r hr => hfr.1 r (fun h => by
      simp only [List.mem_singleton] at h; exact hr (by simp [h])),
      hfr.2.1, hfr.2.2⟩
  cases code with
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with
    | imm _ => simp [tryMoveZextOp?] at h
    | var x =>
      cases d0 with
      | vec _ => simp [tryMoveZextOp?] at h
      | gpr rd =>
        dsimp only [tryMoveZextOp?] at h
        split at h
        · rename_i hgd
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hgd
          obtain ⟨⟨hm32, hn64⟩, _⟩ := hgd
          obtain ⟨rs, hrs, heq⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          rcases hargs with _ | ⟨ha, -⟩
          cases ha with | var hmx =>
          rename_i vx
          obtain ⟨-, hsymZ⟩ := findGprZFor_ok hA hrs
          have habX : AbiGprHolds (T.mach.getGpr s rs) (.bits m) vx := hsymZ _ _ hmx
          simp only [OpCode.wp_zext, vals, Arg.val] at hwp
          obtain ⟨hmn, hP⟩ := hwp
          refine T.gprSpec.mov_spec hinf fun s' ⟨hgr, hm⟩ hfr => ?_
          have hgrEq : T.mach.getGpr s' rd = (vx.zeroExtend n).setWidth 64 := by
            rw [hgr, habX.2, BitVec.zeroExtend_eq_setWidth, setWidth_widen_64 vx hmn]
          have habR : AbiGprHolds (T.mach.getGpr s' rd) (.bits n) (vx.zeroExtend n) := ⟨hn64, hgrEq⟩
          have hghR : GprHolds (T.mach.getGpr s' rd) (.bits n) (vx.zeroExtend n) :=
            ⟨hn64, by rw [hgrEq, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]⟩
          by_cases h32 : Nat.beq n 32 = true
          · have hn32 : n = 32 := Nat.beq_eq.mp h32
            subst hn32
            exact fin32 h32 rfl rfl s' (vx.zeroExtend 32) hP hgrEq hm (widenFr hfr)
          · have h32f : Nat.beq n 32 = false := Bool.eq_false_iff.mpr h32
            refine fin h32f s' ⟨(vx.zeroExtend n, ()), hP, .cons hghR .nil, ?_⟩ hm
              (by simpa [tupDstGprs, tupFlatMap, PDst.gprs] using widenFr hfr)
            intro _ t0 ht rd' hdr'
            cases ht; have hpr : rd = rd' := PDst.gpr.inj (Prod.mk.inj hdr').1
            subst hpr; exact habR
        · simp at h
  | ofBool n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with
    | imm _ => simp [tryMoveZextOp?] at h
    | var x =>
      cases d0 with
      | vec _ => simp [tryMoveZextOp?] at h
      | gpr rd =>
        dsimp only [tryMoveZextOp?] at h
        split at h
        · rename_i hgd
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hgd
          obtain ⟨⟨hn0, hn64⟩, _⟩ := hgd
          obtain ⟨rs, hrs, heq⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          rcases hargs with _ | ⟨ha, -⟩
          cases ha with | var hmx =>
          rename_i vb
          obtain ⟨-, hsymZ⟩ := findGprZFor_ok hA hrs
          have habX : AbiGprHolds (T.mach.getGpr s rs) .bool vb := hsymZ _ _ hmx
          simp only [OpCode.wp_ofBool, vals, Arg.val] at hwp
          refine T.gprSpec.mov_spec hinf fun s' ⟨hgr, hm⟩ hfr => ?_
          have hgrEq : T.mach.getGpr s' rd = (BitVec.ofNat n vb.toNat).setWidth 64 := by
            rw [hgr, habX]
            have h1lt : 1 < 2 ^ n := Nat.one_lt_two_pow_iff.mpr (by omega)
            cases vb <;> apply BitVec.eq_of_toNat_eq <;> simp [Nat.mod_eq_of_lt h1lt]
          have habR : AbiGprHolds (T.mach.getGpr s' rd) (.bits n) (BitVec.ofNat n vb.toNat) :=
            ⟨hn64, hgrEq⟩
          have hghR : GprHolds (T.mach.getGpr s' rd) (.bits n) (BitVec.ofNat n vb.toNat) :=
            ⟨hn64, by rw [hgrEq, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]⟩
          by_cases h32 : Nat.beq n 32 = true
          · have hn32 : n = 32 := Nat.beq_eq.mp h32
            subst hn32
            exact fin32 h32 rfl rfl s' (BitVec.ofNat 32 vb.toNat) hwp hgrEq hm (widenFr hfr)
          · have h32f : Nat.beq n 32 = false := Bool.eq_false_iff.mpr h32
            refine fin h32f s' ⟨(BitVec.ofNat n vb.toNat, ()), hwp, .cons hghR .nil, ?_⟩ hm
              (by simpa [tupDstGprs, tupFlatMap, PDst.gprs] using widenFr hfr)
            intro _ t0 ht rd' hdr'
            cases ht; have hpr : rd = rd' := PDst.gpr.inj (Prod.mk.inj hdr').1
            subst hpr; exact habR
        · simp at h
  | copy t =>
    cases t with
    | bool =>
      rcases args with ⟨a, ⟨⟩⟩; rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a with
      | imm _ => simp [tryMoveZextOp?] at h
      | var x =>
        cases d0 with
        | vec _ | flag _ => simp [tryMoveZextOp?] at h
        | gpr rd =>
          dsimp only [tryMoveZextOp?] at h
          split at h
          · obtain ⟨rs, hrs, heq⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl, rfl, rfl⟩
            rcases hargs with _ | ⟨ha, -⟩
            cases ha with | var hmx =>
            rename_i vb
            obtain ⟨-, hsymZ⟩ := findGprZFor_ok hA hrs
            have habX : AbiGprHolds (T.mach.getGpr s rs) .bool vb := hsymZ _ _ hmx
            simp only [OpCode.wp_copy, vals, Arg.val] at hwp
            refine T.gprSpec.mov_spec hinf fun s' ⟨hgr, hm⟩ hfr => ?_
            have habR : AbiGprHolds (T.mach.getGpr s' rd) .bool vb := by rw [hgr]; exact habX
            have hghR : GprHolds (T.mach.getGpr s' rd) .bool vb := by
              change (T.mach.getGpr s' rd).setWidth 8 = BitVec.ofNat 8 vb.toNat
              rw [habR]; cases vb <;> decide
            refine fin rfl s' ⟨(vb, ()), hwp, .cons hghR .nil, ?_⟩ hm
              (by simpa [tupDstGprs, tupFlatMap, PDst.gprs] using widenFr hfr)
            intro _ t0 ht rd' hdr'
            cases ht; have hpr : rd = rd' := PDst.gpr.inj (Prod.mk.inj hdr').1
            subst hpr; exact habR
          · simp at h
    | _ => simp [tryMoveZextOp?] at h
  | _ => simp [tryMoveZextOp?] at h

theorem tryMulAdd_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hA : Agree T G nv st s σ)
    (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryMulAdd T.toIsa st code args dsts = some (c, clob, z32))
    (fin : z32 = false → ∀ s', (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) →
      T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ {rd} (ht : ts = [.bits 32]),
      dsts = (ht ▸ (PDst.gpr rd, ())) → ∀ s' (rv : BitVec 32), P (ht ▸ (rv, ())) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  unfold tryMulAdd at h
  cases hma : T.gpr.mulAdd? with
  | none => simp [hma] at h
  | some mulAddFn =>
    rw [hma] at h
    cases code with
    | add t =>
      cases t with
      | bits w =>
        rcases args with ⟨aa, ba, ⟨⟩⟩; rcases args₁ with ⟨aa₁, ba₁, ⟨⟩⟩
        rcases dsts with ⟨d0, ⟨⟩⟩
        cases aa with | imm _ => dsimp only at h; cases h | var a =>
        cases ba with | imm _ => dsimp only at h; cases h | var b =>
        cases d0 with | vec _ => dsimp only at h; cases h | gpr rd =>
        dsimp only at h; split at h; · simp at h
        rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
        cases ha with | var hmaG => cases hb with | var hmbG =>
        rename_i va vb
        simp only [OpCode.wp_add, vals, Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true,
          ite_false] at hwp
        have hrdNS : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs, tupFlatMap, PDst.gprs])
        have runAdd : ∀ (mVar accVar : Nat) (vm va' : BitVec w),
            ⟨.bits w, vm, mVar⟩ ∈ G → ⟨.bits w, va', accVar⟩ ∈ G →
            P (va' + vm, ()) →
            (match st.defs.find? mVar with
             | some (.mulVarVar w' x y) =>
               if Nat.beq w' w then
                 (findGprFor T.toIsa true st.regs (.var x)).bind fun rx =>
                   (findGprFor T.toIsa true st.regs (.var y)).bind fun ry =>
                     (findGprFor T.toIsa true st.regs (.var accVar)).bind fun ra =>
                       (mulAddFn w false rx ry ra rd).map fun (c, cl) =>
                         (c, cl, Nat.beq w 32 && T.toIsa.gpr.zeroUpper32MulAdd)
               else none
             | _ => none) = some (c, clob, z32) →
            T.mach.Run host k s post := by
          intro mVar accVar vm va' hmmG hmaG' hP hgo
          cases hdef : st.defs.find? mVar with
          | none => simp [hdef] at hgo
          | some df =>
            cases df with
            | mulVarVar w' x y =>
              simp only [hdef] at hgo
              split at hgo
              · rename_i hweq
                obtain rfl : w' = w := Nat.beq_eq.mp hweq
                obtain ⟨rx, hrx, hgo⟩ := Option.bind_eq_some_iff.mp hgo
                obtain ⟨ry, hry, hgo⟩ := Option.bind_eq_some_iff.mp hgo
                obtain ⟨ra, hra, hgo⟩ := Option.bind_eq_some_iff.mp hgo
                obtain ⟨⟨c0, cl0⟩, hfn, hex⟩ := Option.map_eq_some_iff.mp hgo
                simp only [Prod.mk.injEq] at hex
                rcases hex with ⟨rfl, rfl, rfl⟩
                obtain ⟨-, hfun⟩ := hA.defs mVar _ hdef
                obtain ⟨vx, vy, hmx, hmy, hvmEq⟩ := hfun vm hmmG
                obtain ⟨hrxNS, hgx⟩ := findGprFor_ok hA hrx
                obtain ⟨hryNS, hgy⟩ := findGprFor_ok hA hry
                obtain ⟨hraNS, hga⟩ := findGprFor_ok hA hra
                have hrxH := hgx _ _ hmx
                have hryH := hgy _ _ hmy
                have hraH := hga _ _ hmaG'
                rw [hvmEq] at hP
                refine T.gprSpecExt.mulAdd_spec hma hfn hrxNS hryNS hraNS hrdNS hrxH hryH hraH hinf
                  fun s' ⟨hrdH, hz32, hm⟩ hfr => ?_
                by_cases hz : (Nat.beq w' 32 && T.toIsa.gpr.zeroUpper32MulAdd) = true
                · have hzb := hz; simp only [Bool.and_eq_true] at hzb
                  obtain ⟨hw32, hzu⟩ := hzb
                  obtain rfl := Nat.beq_eq.mp hw32
                  exact fin32 hz rfl rfl s' _ hP (hz32 rfl hzu) hm hfr
                · have hzf : (Nat.beq w' 32 && T.toIsa.gpr.zeroUpper32MulAdd) = false :=
                    Bool.eq_false_iff.mpr hz
                  exact fin hzf s' ⟨(_, ()), hP, .cons hrdH .nil⟩ hm
                    (by simpa [tupDstGprs, tupFlatMap, PDst.gprs] using hfr)
              · simp at hgo
            | _ => simp [hdef] at hgo
        rcases orElse_eq_some h with h1 | h2
        · exact runAdd a b va vb hmaG hmbG (by rw [BitVec.add_comm]; exact hwp) h1
        · exact runAdd b a vb va hmbG hmaG hwp h2
      | _ => dsimp only at h; cases h
    | sub t =>
      cases t with
      | bits w =>
        rcases args with ⟨aa, ba, ⟨⟩⟩; rcases args₁ with ⟨aa₁, ba₁, ⟨⟩⟩
        rcases dsts with ⟨d0, ⟨⟩⟩
        cases aa with | imm _ => dsimp only at h; cases h | var a =>
        cases ba with | imm _ => dsimp only at h; cases h | var b =>
        cases d0 with | vec _ => dsimp only at h; cases h | gpr rd =>
        dsimp only at h; split at h; · simp at h
        rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
        cases ha with | var hmaG => cases hb with | var hmbG =>
        rename_i va vb
        simp only [OpCode.wp_sub, vals, Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true,
          ite_false] at hwp
        have hrdNS : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs, tupFlatMap, PDst.gprs])
        cases hdef : st.defs.find? b with
        | none => simp [hdef] at h
        | some df =>
          cases df with
          | mulVarVar w' x y =>
            simp only [hdef] at h
            split at h
            · rename_i hweq
              obtain rfl : w' = w := Nat.beq_eq.mp hweq
              obtain ⟨rx, hrx, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨ry, hry, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨⟨c0, cl0⟩, hfn, hex⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl, rfl⟩
              obtain ⟨-, hfun⟩ := hA.defs b _ hdef
              obtain ⟨vx, vy, hmx, hmy, hvmEq⟩ := hfun vb hmbG
              obtain ⟨hrxNS, hgx⟩ := findGprFor_ok hA hrx
              obtain ⟨hryNS, hgy⟩ := findGprFor_ok hA hry
              obtain ⟨hraNS, hga⟩ := findGprFor_ok hA hra
              have hrxH := hgx _ _ hmx
              have hryH := hgy _ _ hmy
              have hraH := hga _ _ hmaG
              rw [hvmEq] at hwp
              refine T.gprSpecExt.mulAdd_spec hma hfn hrxNS hryNS hraNS hrdNS hrxH hryH hraH hinf
                fun s' ⟨hrdH, hz32, hm⟩ hfr => ?_
              by_cases hz : (Nat.beq w' 32 && T.toIsa.gpr.zeroUpper32MulAdd) = true
              · have hzb := hz; simp only [Bool.and_eq_true] at hzb
                obtain ⟨hw32, hzu⟩ := hzb
                obtain rfl := Nat.beq_eq.mp hw32
                exact fin32 hz rfl rfl s' _ hwp (hz32 rfl hzu) hm hfr
              · have hzf : (Nat.beq w' 32 && T.toIsa.gpr.zeroUpper32MulAdd) = false :=
                  Bool.eq_false_iff.mpr hz
                exact fin hzf s' ⟨(_, ()), hwp, .cons hrdH .nil⟩ hm
                  (by simpa [tupDstGprs, tupFlatMap, PDst.gprs] using hfr)
            · simp at h
          | _ => simp [hdef] at h
      | _ => dsimp only at h; cases h
    | _ => simp at h

end Lemmas

theorem sext_and_eq_zero_iff {m n : Nat} (hmn : m ≤ n) (vu : BitVec m) (c : BitVec n)
    (hc : (c.truncate m).zeroExtend n = c) :
    (vu &&& c.truncate m = 0#m) ↔ (vu.signExtend n &&& c = 0#n) := by
  change (vu &&& c.setWidth m = 0#m) ↔ (vu.signExtend n &&& c = 0#n)
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff]
    by_cases hjm : j < m
    · have hb := congrArg (fun x => x.getLsbD j) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        hjm, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
      rcases hb with hb | hb
      · left; simp only [BitVec.getLsbD_signExtend, hj, hjm, decide_true, Bool.true_and, ↓reduceIte]
        exact hb
      · exact Or.inr hb
    · right
      rw [← hc]
      simp [BitVec.getLsbD_setWidth, hjm]
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hb := congrArg (fun x => x.getLsbD j) h
    have hjn : j < n := Nat.lt_of_lt_of_le hj hmn
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero, hj, hjn, decide_true, Bool.true_and, ↓reduceIte] at hb ⊢
    exact hb

theorem zext_and_eq_zero_iff {m n : Nat} (hmn : m ≤ n) (vu : BitVec m) (ov : BitVec n) :
    (vu &&& ov.truncate m = 0#m) ↔ (vu.zeroExtend n &&& ov = 0#n) := by
  change (vu &&& ov.setWidth m = 0#m) ↔ (vu.setWidth n &&& ov = 0#n)
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff]
    by_cases hjm : j < m
    · have hb := congrArg (fun x => x.getLsbD j) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        hjm, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
      rcases hb with hb | hb
      · left; simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]; exact hb
      · exact Or.inr hb
    · left; simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
      exact BitVec.getLsbD_of_ge vu j (Nat.le_of_not_lt hjm)
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hb := congrArg (fun x => x.getLsbD j) h
    have hjn : j < n := Nat.lt_of_lt_of_le hj hmn
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
      hj, hjn, decide_true, Bool.true_and] at hb ⊢
    exact hb

theorem rmwOp_eval_truncate {m n : Nat} (hmn : m ≤ n) (op : RmwOp)
    (a : BitVec m) (b : BitVec n) :
    (op.eval (a.zeroExtend n) b).truncate m = op.eval a (b.truncate m) := by
  have hdvd : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 hmn
  have ha : (a.zeroExtend n).truncate m = a := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hj, Nat.lt_of_lt_of_le hj hmn]
  have add_tr : ∀ x y : BitVec n, (x + y).truncate m = x.truncate m + y.truncate m := by
    intro x y; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
  cases op with
  | add => exact (add_tr (a.zeroExtend n) b).trans (by rw [ha]; rfl)
  | sub =>
    have h0 : (0#n).truncate m = 0#m := BitVec.eq_of_toNat_eq (by simp [BitVec.truncate])
    have hneg : (-b).truncate m = -(b.truncate m) := by
      calc (-b).truncate m
          = 0#m + (-b).truncate m := (BitVec.zero_add _).symm
        _ = (-(b.truncate m) + b.truncate m) + (-b).truncate m := by
          rw [BitVec.add_comm (-(b.truncate m)), ← BitVec.sub_eq_add_neg, BitVec.sub_self]
        _ = -(b.truncate m) + (b.truncate m + (-b).truncate m) := BitVec.add_assoc _ _ _
        _ = -(b.truncate m) + (b + (-b)).truncate m := by rw [← add_tr]
        _ = -(b.truncate m) + 0#m := by
          rw [← BitVec.sub_eq_add_neg, BitVec.sub_self, h0]
        _ = -(b.truncate m) := BitVec.add_zero _
    dsimp only [RmwOp.eval]
    rw [BitVec.sub_eq_add_neg, add_tr, ha, hneg, ← BitVec.sub_eq_add_neg]
  | and | or | xor =>
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [RmwOp.eval, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      BitVec.getLsbD_setWidth, hj, Nat.lt_of_lt_of_le hj hmn, decide_true, Bool.true_and]

end Rega
end LeanQbe.T
