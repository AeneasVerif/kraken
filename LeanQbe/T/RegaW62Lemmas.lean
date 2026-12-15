module

public import LeanQbe.T.RegaLemmas1
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.RegaProofKit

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

namespace LeanQbe.T
namespace Rega

/-! ## Pure helpers & Cross-Block `.gprZ` Invariants -/

public theorem zip_levels_mem {G : VCtx} : ∀ {ts : List Ty} {rvs : Tup Val ts} {nv : Nat} {p},
    p ∈ (Tup.zip rvs (Tup.levels ts nv) : VCtx) ++ G → p ∈ G ∨ (nv ≤ p.2.2 ∧ p.2.2 < nv + ts.length)
  | [], _, _, _, h => Or.inl h
  | _ :: _, _, nv, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
    · rcases zip_levels_mem h with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Nat.le_of_succ_le h.1, ?_⟩
        rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact h.2

/-- Canonical ABI zero-extension obligation for a live entry `(sa, loc)`. -/
@[expose]
public def LocZOk {R V C D : Type} (M : Machine R V C D) (G : VCtx) (s : M.MData)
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
public def LiveZOk {R V C D : Type} (M : Machine R V C D) (G : VCtx) (s : M.MData)
    (σ : List (BitVec 64)) : List (SymArg × Loc R V C) → List Bool → Prop
  | [], _ | _, [] => True
  | (sa, loc) :: rest, z :: zs => (z = true → LocZOk M G s σ sa loc) ∧ LiveZOk M G s σ rest zs

/-- Canonical ABI zero-extension obligation for a block parameter value placed at `loc`. -/
@[expose]
public def ParamZVal {R V C D : Type} (M : Machine R V C D) (s : M.MData) (σ : List (BitVec 64))
    (t : Ty) (v : Val t) : Loc R V C → Prop
  | .gpr r => AbiGprHolds (M.getGpr s r) t v
  | .slot i w => w = .w64 ∧ ∃ w64, σ[i]? = some w64 ∧ AbiGprHolds w64 t v
  | .vec _ | .flag _ => False

/-- Pairwise `.gprZ` obligations across block parameters `(ts, xs, ploc, plocZ)`. -/
@[expose]
public def ParamsZOk {R V C D : Type} (M : Machine R V C D) (s : M.MData) (σ : List (BitVec 64)) :
    (ts : List Ty) → Tup Val ts → List (Loc R V C) → List Bool → Prop
  | [], (), _, _ | _, _, [], _ | _, _, _, [] => True
  | t :: ts, (v, vs), loc :: locs, z :: zs =>
    (z = true → ParamZVal M s σ t v loc) ∧ ParamsZOk M s σ ts vs locs zs

private theorem opt_map_tup4_eq {α₁ α₂ α₃ α₄ β : Type} {o : Option β}
    {f₁ : β → α₁} {f₂ : β → α₂} {f₃ : β → α₃} {f₄ : β → α₄}
    {a₁ : α₁} {a₂ : α₂} {a₃ : α₃} {a₄ : α₄} {P : Prop}
    (h : o.map (fun x => (f₁ x, f₂ x, f₃ x, f₄ x)) = some (a₁, a₂, a₃, a₄))
    (k : ∀ x, o = some x → f₁ x = a₁ → f₂ x = a₂ → f₃ x = a₃ → f₄ x = a₄ → P) : P := by
  cases o with | none => cases h | some x => cases h; exact k x rfl rfl rfl rfl rfl

private theorem opt_map_tup6_ok {α₁ α₂ α₃ α₄ β₁ : Type}
    {o : Option (α₁ × α₂ × α₃ × α₄)} {z1 z2 : β₁} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₁}
    {a₃ : α₃} {a₄ : α₄} {P : Prop}
    (h : o.map (fun (c, cl, scr, sa) => (c, cl, z1, z2, scr, sa)) = some (a₁, a₂, b₁, b₂, a₃, a₄))
    (k : o = some (a₁, a₂, a₃, a₄) → z1 = b₁ → z2 = b₂ → P) : P := by
  cases o with | none => cases h | some p => cases h; exact k rfl rfl rfl

private theorem opt_map_tup4_none {α₁ α₂ α₃ β : Type} {o : Option (α₁ × α₂ × α₃)}
    {a₁ : α₁} {a₂ : α₂} {a₃ : α₃} {a₄ : Option β} {P : Prop}
    (h : o.map (fun (c, cl, scr) => (c, cl, scr, (none : Option β))) = some (a₁, a₂, a₃, a₄))
    (k : o = some (a₁, a₂, a₃) → a₄ = none → P) : P := by
  cases o with | none => cases h | some p => cases h; exact k rfl rfl

private theorem opt_map_tup3_nil {α₁ α₂ β : Type} {o : Option (α₁ × α₂)}
    {a₁ : α₁} {a₂ : α₂} {a₃ : List β} {P : Prop}
    (h : o.map (fun (c, cl) => (c, cl, ([] : List β))) = some (a₁, a₂, a₃))
    (k : o = some (a₁, a₂) → a₃ = [] → P) : P := by
  cases o with | none => cases h | some p => cases h; exact k rfl rfl

private theorem opt_map_tup4_nil_none {α₁ α₂ β γ : Type} {o : Option (α₁ × α₂)}
    {a₁ : α₁} {a₂ : α₂} {a₃ : List β} {a₄ : Option γ} {P : Prop}
    (h : o.map (fun (c, cl) => (c, cl, ([] : List β), (none : Option γ))) = some (a₁, a₂, a₃, a₄))
    (k : o = some (a₁, a₂) → a₃ = [] → a₄ = none → P) : P := by
  cases o with | none => cases h | some p => cases h; exact k rfl rfl rfl

private theorem opt_some_tup3_eq {α₁ α₂ α₃ : Type} {a₁ x₁ : α₁} {a₂ x₂ : α₂} {a₃ x₃ : α₃} {P : Prop}
    (h : some (a₁, a₂, a₃) = some (x₁, x₂, x₃)) (k : a₁ = x₁ → a₂ = x₂ → a₃ = x₃ → P) : P := by
  cases h; exact k rfl rfl rfl

private theorem none_ne_some {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) : P :=
  nomatch h

private theorem isNone_ne_some {α : Type} {o : Option α} {x : α} {P : Prop}
    (h1 : o.isNone = true) (h2 : o = some x) : P := by
  rw [h2] at h1; cases h1

private theorem tupDstGprs_one {R V C : Type} {t : Ty} (pd : PDst R V C t) :
    tupDstGprs (ts := [t]) (pd, ()) = pd.gprs := List.append_nil _

private theorem trel1_var_inv {G : VCtx} {t : Ty} {a₁ : Tup (Arg Val) [t]} {x : Nat}
    (h : TRel (ArgRel G) a₁ (.var x, ())) : ∃ v : Val t, a₁ = (.var v, ()) ∧ ⟨t, v, x⟩ ∈ G := by
  rcases a₁ with ⟨a, ⟨⟩⟩
  cases h with | cons ha _ => cases ha with | var hm => exact ⟨_, rfl, hm⟩

private theorem trel2_inv {R V C : Type} {Rel : ∀ t, PArg R V C t → Val t → Prop}
    {t₁ t₂ : Ty} {pa : PArg R V C t₁} {pb : PArg R V C t₂}
    {vs : Tup Val [t₁, t₂]} (h : TRel Rel (pa, pb, ()) vs) :
    Rel t₁ pa vs.1 ∧ Rel t₂ pb vs.2.1 := by
  rcases vs with ⟨va, vb, ⟨⟩⟩
  cases h with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3⟩

private theorem addrScale_shift_eq {sh : Nat} {sc : AddrScale}
    (h : AddrScale.ofShift? sh = some sc) : sc.shift = sh := by
  rcases sh with _ | _ | _ | _ | _ <;> cases h <;> rfl

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

/-! ## Operand and address lookups -/

public theorem tryGpr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {sa : SymArg}
    {k : T.Reg → Option α} {res : α} (h : tryGpr T.toIsa st.regs sa k = some res) :
    ∃ r, k r = some res ∧ r ∉ T.frame.scratch ∧ GprSym G (T.mach.getGpr s r) sa := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gpr r =>
    dsimp only at hk; rega_peelIf hc at hk; obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
    exact ⟨r, hk, by simpa using hc1, gprSym_match (hA.regs _ hmem) hc2⟩
  | gprZ r =>
    dsimp only at hk; rega_peelIf hc at hk; obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
    exact ⟨r, hk, by simpa using hc1, gprSym_match (hA.regs _ hmem).1 hc2⟩
  | vec _ | flag _ => rega_absurd hk

public theorem findGprFor_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {sa : SymArg} {r : T.Reg}
    (h : findGprFor T.toIsa true st.regs sa = some r) :
    r ∉ T.frame.scratch ∧ GprSym G (T.mach.getGpr s r) sa := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gpr r' =>
    dsimp only at hk; rega_peelIf hc at hk; cases hk
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or] at hc
    exact ⟨by simpa using hc.1, gprSym_match (hA.regs _ hmem) hc.2⟩
  | gprZ r' =>
    dsimp only at hk; rega_peelIf hc at hk; cases hk
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or] at hc
    exact ⟨by simpa using hc.1, gprSym_match (hA.regs _ hmem).1 hc.2⟩
  | vec _ | flag _ => rega_absurd hk

private theorem findGprZFor_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {x : Nat} {r : T.Reg}
    (h : findGprZFor T.toIsa st.regs x = some r) :
    r ∉ T.frame.scratch ∧ SymZ G (T.mach.getGpr s r) (.var x) := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gprZ r' =>
    dsimp only at hk; rega_peelIf hc at hk; cases hk
    obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc; obtain rfl := symArgEq_eq hc2
    exact ⟨by simpa using hc1, (hA.regs _ hmem).2⟩
  | gpr _ | vec _ | flag _ => rega_absurd hk

private theorem tryVec_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {sa : SymArg}
    {k : T.VReg → Option α} {res : α} (h : tryVec T.toIsa st.regs sa k = some res) :
    ∃ v, k v = some res ∧ v ∉ T.vec.vecScratch ∧ VecSym G .w512 (T.mach.getVec s v) sa := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | vec v =>
    dsimp only at hk; rega_peelIf hc at hk; obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
    have := hA.regs _ hmem; rw [symArgEq_eq hc2] at this; exact ⟨v, hk, by simpa using hc1, this⟩
  | gpr _ | gprZ _ | flag _ => rega_absurd hk

private theorem tryFlag_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {pref : List T.Cond}
    {sa : SymArg} {k : T.Cond → Option α} {res : α}
    (h : tryFlag T.toIsa st.regs pref sa k = some res) :
    ∃ c, k c = some res ∧ FlagSym G (T.mach.evalCond s c) sa := by
  rcases orElse_eq_some h with h | h
  · obtain ⟨c, -, hk⟩ := List.exists_of_findSome?_eq_some h
    rega_peelIf hc at hk
    obtain ⟨⟨sa', rl⟩, hmem, hp⟩ := List.any_eq_true.mp hc
    obtain ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.mp hp; have := hA.regs _ hmem
    rw [regLocEq_eq hp2, symArgEq_eq hp1] at this; exact ⟨c, hk, this⟩
  · obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
    cases rl with
    | flag c =>
      dsimp only at hk; rega_peelIf hc at hk; have := hA.regs _ hmem; rw [symArgEq_eq hc] at this
      exact ⟨c, hk, this⟩
    | gpr _ | gprZ _ | vec _ => rega_absurd hk

private theorem tryArg_mkGpr {s : T.mach.MData} {α : Type} {t : Ty} {v : Val t}
    {k : PArg T.Reg T.VReg T.Cond t → Option α} {res : α} {r : T.Reg}
    (hk : k (.gpr r) = some res) (hr : r ∉ T.frame.scratch) (hp : T.mach.PArgHolds s t (.gpr r) v) :
    ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
      (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧ T.mach.PArgHolds s t pa v :=
  ⟨.gpr r, hk, fun _ h => List.mem_singleton.mp h ▸ hr, (fun _ h => by cases h), hp⟩

private theorem tryArg_mkVec {s : T.mach.MData} {α : Type} {t : Ty} {v : Val t}
    {k : PArg T.Reg T.VReg T.Cond t → Option α} {res : α} {vr : T.VReg}
    (hk : k (.vec vr) = some res) (hv : vr ∉ T.vec.vecScratch)
    (hp : T.mach.PArgHolds s t (.vec vr) v) :
    ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
      (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧ T.mach.PArgHolds s t pa v :=
  ⟨.vec vr, hk, (fun _ h => by cases h), (fun _ h => by cases h; exact hv), hp⟩

private theorem tryArg_mkFlag {s : T.mach.MData} {α : Type} {v : Val .bool}
    {k : PArg T.Reg T.VReg T.Cond .bool → Option α} {res : α} {c : T.Cond}
    (hk : k (.flag c) = some res) (hp : T.mach.PArgHolds s .bool (.flag c) v) :
    ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
      (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧ T.mach.PArgHolds s .bool pa v :=
  ⟨.flag c, hk, (fun _ h => by cases h), (fun _ h => by cases h), hp⟩

private theorem tryArg_mkImm {s : T.mach.MData} {α : Type} {t : Ty} {c : Val t}
    {k : PArg T.Reg T.VReg T.Cond t → Option α} {res : α} (hk : k (.imm c) = some res) :
    ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
      (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧ T.mach.PArgHolds s t pa (Arg.imm c).val :=
  ⟨.imm c, hk, (fun _ h => by cases h), (fun _ h => by cases h), by cases t <;> rfl⟩

public theorem tryArgPref_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {pref : List T.Cond}
    {preferReg : Bool} {t : Ty} {a₁ : Arg Val t} {a : Arg VNat t}
    {k : PArg T.Reg T.VReg T.Cond t → Option α} {res : α}
    (hrel : ArgRel G t a₁ a) (h : tryArgPref T.toIsa st pref preferReg t a k = some res) :
    ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
      (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧ T.mach.PArgHolds s t pa a₁.val := by
  cases hrel with
  | var hm =>
    rename_i v0 x
    cases t with
    | bool =>
      rcases orElse_eq_some h with h | h
      · obtain ⟨c, hk, hf⟩ := tryFlag_ok hA h
        exact tryArg_mkFlag hk (hf _ _ hm).symm
      · obtain ⟨r, hk, hr, hg⟩ := tryGpr_ok hA h
        exact tryArg_mkGpr hk hr (hg _ _ hm)
    | bits _ => obtain ⟨r, hk, hr, hg⟩ := tryGpr_ok hA h; exact tryArg_mkGpr hk hr (hg _ _ hm)
    | pair ta tb =>
      dsimp only [tryArgPref] at h; rcases orElse_eq_some h with h | h
      · obtain ⟨v, hk, hv, hg⟩ := tryVec_ok hA h
        exact tryArg_mkVec hk hv (hg _ _ hm).2
      · cases hwt : vecWidth? T.toIsa (.pair ta tb) with
        | none =>
          revert h; cases hdx : st.defs.find? x with | none => exact none_ne_some | some df =>
          cases df <;> (try rw [hwt]; exact none_ne_some)
        | some wt =>
          revert h; cases hdx : st.defs.find? x with | none => exact none_ne_some | some df =>
          cases df with
          | vecConst w c =>
            intro h; rw [hwt] at h; dsimp only at h; rega_peelIf _ at h
            obtain ⟨v, hk, hv, hg⟩ := tryVec_ok hA h
            have hdef := hA.defs x (.vecConst w c) hdx (.pair ta tb) v0 hm
            have hg2 : (T.mach.getVec s v).setWidth w.bits =
                ((toBits (.pair ta tb) v0).setWidth 512).setWidth w.bits := by
              rw [hdef.2]; exact hg.2
            exact tryArg_mkVec hk hv (immVec_vecHolds hdef.1 hg2)
          | _ => rw [hwt]; exact none_ne_some
    | float _ => obtain ⟨v, hk, hv, hg⟩ := tryVec_ok hA h; exact tryArg_mkVec hk hv (hg _ _ hm).2
  | imm c =>
    cases t with
    | bool =>
      rcases orElse_eq_some h with h | h
      · obtain ⟨c', hk, hf⟩ := tryFlag_ok hA h
        exact tryArg_mkFlag hk hf
      rcases orElse_eq_some h with h | h
      · exact tryArg_mkImm h
      · obtain ⟨r, hk, hr, hg⟩ := tryGpr_ok hA h
        exact tryArg_mkGpr hk hr hg
    | bits w =>
      have regArm : tryGpr T.toIsa st.regs (.immBits w (c.setWidth 64)) (fun r => k (.gpr r)) =
            some res →
          ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
            (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧
            T.mach.PArgHolds s (.bits w) pa (Arg.imm c).val := by
        intro hr; obtain ⟨r, hk, hns, hg⟩ := tryGpr_ok hA hr; refine tryArg_mkGpr hk hns ⟨hg.1, ?_⟩
        rw [hg.2]; exact (BitVec.setWidth_setWidth_of_le c hg.1).trans (BitVec.setWidth_eq c)
      dsimp only [tryArgPref] at h
      cases hpr : (Nat.ble w 64 && preferReg) <;>
        simp only [hpr, Bool.false_eq_true, ↓reduceIte] at h
      case true =>
        rcases orElse_eq_some h with h | h
        · exact regArm h
        · exact tryArg_mkImm h
      case false =>
        rcases orElse_eq_some h with h | h
        · exact tryArg_mkImm h
        · rega_peelIf _ at h; exact regArm h
    | pair a b | float a =>
      dsimp only [tryArgPref] at h; rcases orElse_eq_some h with h | h
      · exact tryArg_mkImm h
      cases hvw : vecWidth? T.toIsa _ <;> rw [hvw] at h
      · exact none_ne_some h
      · obtain ⟨v, hk, hv, hg⟩ := tryVec_ok hA h
        exact tryArg_mkVec hk hv (immVec_vecHolds (vecWidth?_spec hvw).1 hg.2)

public theorem tryArg_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {pref : List T.Cond} {t : Ty}
    {a₁ : Arg Val t} {a : Arg VNat t} {k : PArg T.Reg T.VReg T.Cond t → Option α} {res : α}
    (hrel : ArgRel G t a₁ a) (h : tryArg T.toIsa st pref t a k = some res) :
    ∃ pa, k pa = some res ∧ (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
      (∀ v, pa = .vec v → v ∉ T.vec.vecScratch) ∧ T.mach.PArgHolds s t pa a₁.val :=
  tryArgPref_ok hA hrel h

private theorem pickPArgs_cons_ok {t : Ty} {ts : List Ty} {s : T.mach.MData}
    {pa : PArg T.Reg T.VReg T.Cond t} {pas : Tup (PArg T.Reg T.VReg T.Cond) ts}
    {v : Val t} {vs : Tup Val ts}
    (hg : ∀ r ∈ pa.gprs, r ∉ T.frame.scratch) (hv : ∀ x, pa = .vec x → x ∉ T.vec.vecScratch)
    (hp : T.mach.PArgHolds s t pa v) (hg' : ∀ r ∈ tupArgGprs pas, r ∉ T.frame.scratch)
    (hv' : ∀ x ∈ tupArgVecs pas, x ∉ T.vec.vecScratch) (hp' : TRel (T.mach.PArgHolds s) pas vs) :
    (∀ r ∈ tupArgGprs (ts := t :: ts) (pa, pas), r ∉ T.frame.scratch) ∧
      (∀ x ∈ tupArgVecs (ts := t :: ts) (pa, pas), x ∉ T.vec.vecScratch) ∧
      TRel (T.mach.PArgHolds s) (as := t :: ts) (pa, pas) (v, vs) :=
  ⟨fun _ hr => (List.mem_append.mp hr).elim (hg _) (hg' _), fun x hx =>
    (List.mem_append.mp hx).elim (fun h1 => by
      cases pa with
      | vec v' => exact hv x (List.mem_singleton.mp h1 ▸ rfl)
      | _ => cases h1) (hv' x), .cons hp hp'⟩

public theorem pickPArgsCode_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {pref : List T.Cond}
    {sig₀ rs₀ : List Ty} (code : OpCode sig₀ rs₀) :
    ∀ {idx : Nat} {sig : List Ty} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
      {k : Tup (PArg T.Reg T.VReg T.Cond) sig → Option α} {res : α},
    TRel (ArgRel G) args₁ args → pickPArgsCode T.toIsa st pref code idx args k = some res →
    ∃ pas, k pas = some res ∧ (∀ r ∈ tupArgGprs pas, r ∉ T.frame.scratch) ∧
      (∀ v ∈ tupArgVecs pas, v ∉ T.vec.vecScratch) ∧ TRel (T.mach.PArgHolds s) pas (vals args₁) :=
          by
  intro idx sig args₁ args k res hrel h
  induction hrel generalizing idx res with
  | nil => exact ⟨(), h, by simp [tupArgGprs], by simp [tupArgVecs], .nil⟩
  | cons ha _ ih =>
    dsimp only [pickPArgsCode] at h; obtain ⟨pa, hk, hg, hv, hp⟩ := tryArgPref_ok hA ha h
    obtain ⟨pas, hk', hg', hv', hp'⟩ := ih (k := fun pas => k (pa, pas)) hk
    exact ⟨(pa, pas), hk', pickPArgs_cons_ok hg hv hp hg' hv' hp'⟩

private theorem pickPArgs_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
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
    dsimp only [pickPArgs] at h; obtain ⟨pa, hk, hg, hv, hp⟩ := tryArg_ok hA ha h
    obtain ⟨pas, hk', hg', hv', hp'⟩ := ih (k := fun pas => k (pa, pas)) hk
    exact ⟨(pa, pas), hk', pickPArgs_cons_ok hg hv hp hg' hv' hp'⟩

private theorem findAddrCseGpr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {base idx sh : Nat} {d : BitVec 64}
    {r : T.Reg} {off : Int64} (h : findAddrCseGpr T.toIsa st base idx sh d = some (r, off))
    {vb vi : BitVec 64} (hmb : ⟨i64, vb, base⟩ ∈ G) (hmi : ⟨i64, vi, idx⟩ ∈ G) :
    r ∉ T.frame.scratch ∧
      T.mach.getGpr s r + off.toBitVec = vb + (vi <<< sh) + d := by
  delta findAddrCseGpr at h
  rega_peelIf _ at h
  obtain ⟨⟨sa', rl⟩, hmem, hb⟩ := List.exists_of_findSome?_eq_some h
  cases sa' with
  | immBool _ | immBits _ _ | immVec _ _ => cases rl <;> rega_absurd hb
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
      rega_peelIf hns at hc
      have hrns : r' ∉ T.frame.scratch := by simpa using hns
      cases hdef : addrDefOf true st.defs p with
      | none => rw [hdef] at hc; rega_absurd hc
      | some df =>
        rw [hdef] at hc
        cases df with
        | addrSum b' i' sh' d' =>
          dsimp only at hc; rega_peelIf hcond at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, Nat.beq_eq] at hcond; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩ := hcond
          have hdp := addrDefOf_ok hA.defs hdef; obtain ⟨vp, hmp⟩ := hdp.2
          obtain ⟨vb', vi', hmb', hmi', hvp⟩ := hdp.1 vp hmp; obtain rfl := hA.ctx_uniq hmb' hmb
          obtain rfl := hA.ctx_uniq hmi' hmi; have hgr : T.mach.getGpr s r' = vp :=
            (BitVec.setWidth_eq _).symm.trans (hgp i64 vp hmp).2
          refine ⟨hrns, ?_⟩
          rw [hgr, hvp, Int64.toBitVec_ofBitVec, BitVec.add_assoc,
            BitVec.add_comm d' (d - d'), BitVec.sub_add_cancel]
        | _ => rega_absurd hc
    cases rl with
    | gpr r' => exact check r' (hA.regs _ hmem) hb
    | gprZ r' => exact check r' (hA.regs _ hmem).1 hb
    | vec _ | flag _ => rega_absurd hb

private theorem tryAddr_reg {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {a₁ : Arg Val i64}
    {k : AddrArg T.Reg → Option α} {res : α} {r : T.Reg} {d : Int64} {x : BitVec 64}
    (hk : k (.baseDisp r d) = some res)
    (hr : findGprFor T.toIsa true st.regs (.immBits 64 x) = some r ∨
      (∃ y v, findGprFor T.toIsa true st.regs (.var y) = some r ∧ ⟨i64, v, y⟩ ∈ G ∧ x = v))
    (hx : x + d.toBitVec = a₁.val) :
    ∃ aa, k aa = some res ∧ (∀ r ∈ aa.regs, r ∉ T.frame.scratch) ∧
      aa.eval (T.mach.getGpr s) = a₁.val := by
  rcases hr with hr | ⟨y, v, hr, hm, rfl⟩ <;> obtain ⟨hs, hg⟩ := findGprFor_ok hA hr <;>
    refine ⟨.baseDisp r d, hk, fun _ hr' => List.mem_singleton.mp hr' ▸ hs, ?_⟩
  · have h2 : T.mach.getGpr s r = x :=
      (BitVec.setWidth_eq _).symm.trans (hg.2.trans (BitVec.setWidth_eq _))
    exact congrArg (· + d.toBitVec) h2 |>.trans hx
  · have h2 : T.mach.getGpr s r = x := (BitVec.setWidth_eq _).symm.trans (hg _ _ hm).2
    exact congrArg (· + d.toBitVec) h2 |>.trans hx

private theorem tryAddr_baseIdx {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {v vb vi d : BitVec 64}
    {base idx sh : Nat} {sc : AddrScale} {k : AddrArg T.Reg → Option α} {res : α}
    (hmb : ⟨i64, vb, base⟩ ∈ G) (hmi : ⟨i64, vi, idx⟩ ∈ G)
    (hv : v = vb + (vi <<< sh) + d) (hsc : AddrScale.ofShift? sh = some sc)
    (hr1 : (findGprFor T.toIsa true st.regs (.var base)).bind (fun rb =>
      (findGprFor T.toIsa true st.regs (.var idx)).bind fun ri =>
        k (.baseIdxDisp rb ri sc (Int64.ofBitVec d))) = some res) :
    ∃ aa, k aa = some res ∧ (∀ r ∈ aa.regs, r ∉ T.frame.scratch) ∧
      aa.eval (T.mach.getGpr s) = v := by
  obtain ⟨rb, hrb, r2⟩ := Option.bind_eq_some_iff.mp hr1
  obtain ⟨ri, hri, hk⟩ := Option.bind_eq_some_iff.mp r2
  obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hrb; obtain ⟨hsi, hgi⟩ := findGprFor_ok hA hri
  have hb : T.mach.getGpr s rb = vb := (BitVec.setWidth_eq _).symm.trans (hgb _ _ hmb).2
  have hi : T.mach.getGpr s ri = vi := (BitVec.setWidth_eq _).symm.trans (hgi _ _ hmi).2
  have hsh := addrScale_shift_eq hsc
  refine ⟨.baseIdxDisp rb ri sc (Int64.ofBitVec d), hk, fun r hr => ?_, ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hsb
    · exact List.mem_singleton.mp hr ▸ hsi
  · change T.mach.getGpr s rb + (T.mach.getGpr s ri <<< sc.shift) + (Int64.ofBitVec d).toBitVec = v
    rw [hb, hi, hsh, Int64.toBitVec_ofBitVec, ← hv]

private theorem tryAddr_cse {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type}
    {base idx sh : Nat} {d v vb vi : BitVec 64} {k : AddrArg T.Reg → Option α} {res : α}
    (hmb : ⟨i64, vb, base⟩ ∈ G) (hmi : ⟨i64, vi, idx⟩ ∈ G) (hv : v = vb + (vi <<< sh) + d)
    (h1 : (findAddrCseGpr T.toIsa st base idx sh d).bind (fun (rp, off) => k (.baseDisp rp off)) =
      some res) :
    ∃ aa, k aa = some res ∧ (∀ r ∈ aa.regs, r ∉ T.frame.scratch) ∧
      aa.eval (T.mach.getGpr s) = v := by
  obtain ⟨⟨rp, off⟩, hfc, hk⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨hrns, hev⟩ := findAddrCseGpr_ok hA hfc hmb hmi
  exact ⟨.baseDisp rp off, hk, fun _ hr => List.mem_singleton.mp hr ▸ hrns,
    hev.trans hv.symm⟩

public theorem tryAddr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {vh : VariantHint} {α : Type}
    {a₁ : Arg Val i64} {a : Arg VNat i64} {k : AddrArg T.Reg → Option α} {res : α}
    (hrel : ArgRel G i64 a₁ a) (h : tryAddr T.toIsa st vh a k = some res) :
    ∃ aa, k aa = some res ∧ (∀ r ∈ aa.regs, r ∉ T.frame.scratch) ∧
      aa.eval (T.mach.getGpr s) = a₁.val := by
  cases hrel with
  | imm c =>
    rcases orElse_eq_some h with h | h
    · exact ⟨.imm c, h, (fun _ hr => by cases hr), rfl⟩
    · obtain ⟨r, hr, hk⟩ := Option.bind_eq_some_iff.mp h
      exact tryAddr_reg hA hk (Or.inl hr) (by simp [Arg.val])
  | var hm =>
    rename_i v x; dsimp only [tryAddr] at h; rcases orElse_eq_some h with h | h
    · cases vh with
      | disp off =>
        revert h; cases hdef : st.defs.find? x with | none => exact none_ne_some | some df =>
        cases df with
        | addImm64 base d =>
          intro h; dsimp only at h; rega_peelIf hd at h
          obtain ⟨rb, hr, hk⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨vb, hmb, hv⟩ := (hA.defs _ _ hdef).2.1 v hm
          exact tryAddr_reg hA hk (Or.inr ⟨_, _, hr, hmb, rfl⟩)
            (by simp [Arg.val, hv, beq_iff_eq.mp hd])
        | _ => exact none_ne_some
      | _ => revert h; cases st.defs.find? x <;> exact none_ne_some
    rcases orElse_eq_some h with h | h
    · obtain ⟨r, hr, hk⟩ := Option.bind_eq_some_iff.mp h
      exact tryAddr_reg hA hk (Or.inr ⟨_, _, hr, hm, rfl⟩) (by simp [Arg.val])
    rcases orElse_eq_some h with h | h
    · revert h; cases hdef : st.defs.find? x with | none => exact none_ne_some | some df =>
      cases df with
      | addImm64 base d =>
        intro h; dsimp only at h; obtain ⟨rb, hr, hk⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vb, hmb, hv⟩ := (hA.defs _ _ hdef).2.1 v hm
        exact tryAddr_reg hA hk (Or.inr ⟨_, _, hr, hmb, rfl⟩)
          (by simp [Arg.val, hv, Int64.toBitVec_ofBitVec])
      | addrSum base idx sh d =>
        intro h; dsimp only at h; obtain ⟨vb, vi, hmb, hmi, hv⟩ := (hA.defs _ _ hdef).1 v hm
        rcases orElse_eq_some h with h1 | h1
        · exact tryAddr_cse hA hmb hmi hv h1
        · obtain ⟨sc, hsc, r1⟩ := Option.bind_eq_some_iff.mp h1
          exact tryAddr_baseIdx hA hmb hmi hv hsc r1
      | imm64 c =>
        intro h; dsimp only at h
        exact ⟨.imm c, h, (fun _ hr => by cases hr), (hA.defs _ _ hdef v hm).symm⟩
      | _ => exact none_ne_some
    · revert h
      cases hdef : addrDefOf T.toIsa.gpr.addrCse st.defs x with
      | none => exact none_ne_some
      | some df =>
        cases df with
        | addrSum base idx sh d =>
          intro h; dsimp only at h
          obtain ⟨vb, vi, hmb, hmi, hv⟩ := (addrDefOf_ok hA.defs hdef).1 v hm
          rcases orElse_eq_some h with h1 | h1
          · exact tryAddr_cse hA hmb hmi hv h1
          · obtain ⟨sc, hsc, r0⟩ := Option.bind_eq_some_iff.mp h1
            rcases orElse_eq_some r0 with r1 | h2
            · exact tryAddr_baseIdx hA hmb hmi hv hsc r1
            · rega_peelIf _ at h2
              obtain ⟨⟨rbVar, ridxVar, zv⟩, hzx, h2⟩ := Option.bind_eq_some_iff.mp h2
              obtain ⟨rb, hrb, r2⟩ := Option.bind_eq_some_iff.mp h2
              obtain ⟨ri, hri, hk⟩ := Option.bind_eq_some_iff.mp r2
              obtain ⟨vb', vi', hmb', hmi', hsum⟩ := zextAddrSumVar_ok (d := d) hA.defs hmb hmi hzx
              obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hrb; obtain ⟨hsi, hgi⟩ := findGprZFor_ok hA hri
              have hb : T.mach.getGpr s rb = vb' :=
                (BitVec.setWidth_eq _).symm.trans (hgb _ _ hmb').2
              have hi := (hgi _ _ hmi').2; have hsh := addrScale_shift_eq hsc
              refine ⟨.baseIdxDisp rb ri sc (Int64.ofBitVec d), hk, fun r hr => ?_, ?_⟩
              · rcases List.mem_cons.mp hr with rfl | hr
                · exact hsb
                · exact List.mem_singleton.mp hr ▸ hsi
              · change T.mach.getGpr s rb + (T.mach.getGpr s ri <<< sc.shift) +
                  (Int64.ofBitVec d).toBitVec = v
                rw [hb, hi, hsh, Int64.toBitVec_ofBitVec, ← hsum, ← hv]
        | _ => exact none_ne_some

public theorem tryAddrZext_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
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
  | imm _ => cases h
  | var hm =>
    rename_i v x; dsimp only [tryAddrZext] at h
    cases hdef : addrDefOf T.toIsa.gpr.addrCse st.defs x with
    | none => rw [hdef] at h; rega_absurd h
    | some df =>
      rw [hdef] at h
      cases df with
      | addrSum base idx sh d =>
        dsimp only at h
        cases hz : zextAddrSumVar? st.defs base idx sh with
        | none => rw [hz] at h; rega_absurd h
        | some p =>
          rw [hz] at h; rcases p with ⟨rbVar, ridxVar, zv⟩
          obtain ⟨sc, hsc, r1⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨rb, hrb, r2⟩ := Option.bind_eq_some_iff.mp r1
          obtain ⟨ri, hri, hk⟩ := Option.bind_eq_some_iff.mp r2
          obtain ⟨vb0, vi0, hb0, hi0, hv⟩ := (addrDefOf_ok hA.defs hdef).1 v hm
          obtain ⟨vb, vi, hmb, hmi, hsum⟩ := zextAddrSumVar_ok (d := d) hA.defs hb0 hi0 hz
          obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hrb
          have hriOk : ri ∉ T.frame.scratch ∧ GprHolds (T.mach.getGpr s ri) (.bits 32) vi := by
            cases hzo : T.toIsa.addrZextGprZOnly <;>
              simp only [hzo, Bool.false_eq_true, ↓reduceIte] at hri
            · obtain ⟨hsi, hgi⟩ := findGprFor_ok hA hri
              exact ⟨hsi, hgi _ _ hmi⟩
            · obtain ⟨hsi, hgi⟩ := findGprZFor_ok hA hri
              exact ⟨hsi, (hgi _ _ hmi).toGprHolds⟩
          have hsh := addrScale_shift_eq hsc
          refine ⟨rb, ri, sc, Int64.ofBitVec d, vb, vi, hk, hsb, hriOk.1, hgb _ _ hmb,
            hriOk.2, ?_⟩
          simp only [Arg.val]; rw [hv, hsum, hsh, Int64.toBitVec_ofBitVec]
      | _ => exact none_ne_some h

/-! ## Scratch-constant-aware Load / Store / Op Specs -/

private def LoadAddrScrPost (T : Target) (t : Ty) (d : T.Reg) (v : Val t)
    (s : T.mach.MData) (scrOut : List (T.Reg × BitVec 64)) (saOut : Option (ScrAddr T.Reg))
    (s' : T.mach.MData) : Prop :=
  (if T.gpr.zeroExtLoad then AbiGprHolds (T.mach.getGpr s' d) t v
   else GprHolds (T.mach.getGpr s' d) t v) ∧
  (T.gpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
    T.mach.getGpr s' d = (ht ▸ v).setWidth 64) ∧
  T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
  ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [d] saOut) s'

private theorem lowerLoadAddrScr_plain {t : Ty} {d : T.Reg} {v : Val t} {s : T.mach.MData}
    {c : List T.Directive} {clob : FlagMask} {k : Nat}
    (hZ : T.gpr.zeroExtLoad = true → T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch)
      [] clob s (fun s' => AbiGprHolds (T.mach.getGpr s' d) t v ∧
        T.mach.mem s' = T.mach.mem s) post)
    (h32 : T.gpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
      T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch) [] clob s
        (fun s' => T.mach.getGpr s' d = (ht ▸ v).setWidth 64 ∧
          T.mach.mem s' = T.mach.mem s) post)
    (hP : T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch) [] clob s
      (fun s' => GprHolds (T.mach.getGpr s' d) t v ∧ T.mach.mem s' = T.mach.mem s) post) :
    T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch) [] clob s
      (LoadAddrScrPost T t d v s [] none) post := by
  by_cases hze : T.gpr.zeroExtLoad = true
  · refine (hZ hze).conseq fun s' h _ =>
      ⟨by simp [hze, h.1], fun _ ht => by subst ht; exact h.1.2, h.2, scrOk_nil _ _ _, trivial⟩
  · have hzf : T.gpr.zeroExtLoad = false := Bool.eq_false_iff.mpr hze
    by_cases hzu : T.gpr.zeroUpper32Load = true
    · by_cases ht32 : t = .bits 32
      · subst ht32
        exact (h32 hzu rfl).conseq fun s' h _ =>
          ⟨by simp [hzf]; exact ⟨by decide, by rw [h.1]; simp⟩, fun _ _ => h.1, h.2,
            scrOk_nil _ _ _, trivial⟩
      · exact hP.conseq fun s' h _ =>
          ⟨by simp [hzf, h.1], fun _ ht => absurd ht ht32, h.2, scrOk_nil _ _ _, trivial⟩
    · exact hP.conseq fun s' h _ =>
        ⟨by simp [hzf, h.1], fun hz => absurd hz hzu, h.2, scrOk_nil _ _ _, trivial⟩

public theorem lowerLoadAddrScr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {t : Ty} {d : T.Reg}
    {a₁ : Arg Val i64} {a : Arg VNat i64} {v : Val t}
    {c : List T.Directive} {clob : FlagMask} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)} {k : Nat} (hA : Agree T G nv st s σ) (hrel : ArgRel G i64 a₁ a)
    (hd : d ∉ T.frame.scratch) (hlv : loadVal (T.mach.mem s) t a₁.val = some v)
    (hl : lowerLoadAddrScr T.toIsa st vh t d a = some (c, clob, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch) [] clob s
      (fun s' =>
        (if T.gpr.zeroExtLoad then AbiGprHolds (T.mach.getGpr s' d) t v
         else GprHolds (T.mach.getGpr s' d) t v) ∧
        (T.gpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
          T.mach.getGpr s' d = (ht ▸ v).setWidth 64) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [d] saOut) s') post := by
  change T.mach.FallsTo T.gpr.condReads host k c (d :: T.frame.scratch) [] clob s
    (LoadAddrScrPost T t d v s scrOut saOut) post
  delta lowerLoadAddrScr at hl; rcases orElse_eq_some hl with h1 | hl
  · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
    exact T.gprSpecExt.loadAddrScr_spec hfn hk hd hreg hA.scrConsts_ok hA.scrAddr_ok (hev ▸ hlv)
  rcases orElse_eq_some hl with h2 | hl
  · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ := tryAddrZext_ok hA hrel htz
    exact T.gprSpecExt.loadZextIdxAddrScr_spec hfn hk hd hrb hri hA.scrConsts_ok hA.scrAddr_ok
      hvb hvi (hev ▸ hlv)
  · refine opt_map_tup4_none hl fun hfb hsa => ?_; subst hsa; clear hl
    rcases orElse_eq_some hfb with h1 | hfb
    · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
      exact (T.gprSpec.loadScr_spec hfn hk hd hreg hA.scrConsts_ok (hev ▸ hlv)).conseq
        fun _ h _ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial⟩
    rcases orElse_eq_some hfb with h2 | h3
    · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ :=
        tryAddrZext_ok hA hrel htz
      exact (T.gprSpec.loadZextIdxScr_spec hfn hk hd hrb hri hA.scrConsts_ok hvb hvi
        (hev ▸ hlv)).conseq fun _ h _ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial⟩
    · refine opt_map_tup3_nil h3 fun hta hscr => ?_; subst hscr; clear h3
      rcases orElse_eq_some hta with hta | htz
      · obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
        have hlm := hev ▸ hlv
        exact lowerLoadAddrScr_plain (fun hze => T.gprSpec.load_zext hze hk hd hreg hlm)
          (fun hzu ht => by subst ht; exact T.gprSpec.load_zero32 hzu hk hd hreg hlm)
          (T.gprSpec.load_spec hk hd hreg hlm)
      · obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ :=
          tryAddrZext_ok hA hrel htz
        have hlm := hev ▸ hlv; exact lowerLoadAddrScr_plain
          (fun hze => T.gprSpec.loadZextIdx_zext hze hk hd hrb hri hvb hvi hlm)
          (fun hzu ht => by
            subst ht; exact T.gprSpec.loadZextIdx_zero32 hzu hk hd hrb hri hvb hvi hlm)
          (T.gprSpec.loadZextIdx_spec hk hd hrb hri hvb hvi hlm)

public theorem lowerStoreAddrScr_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {t : Ty}
    {pa : PArg T.Reg T.VReg T.Cond t} {v : Val t} {a₁ : Arg Val i64} {a : Arg VNat i64}
    {c : List T.Directive} {clob : FlagMask} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)} {k : Nat} (hA : Agree T G nv st s σ) (hrel : ArgRel G i64 a₁ a)
    (hpg : ∀ r ∈ pa.gprs, r ∉ T.frame.scratch) (hp : T.mach.PArgHolds s t pa v)
    (hsok : storeOk (T.mach.mem s) t a₁.val)
    (hl : lowerStoreAddrScr T.toIsa st vh t pa a = some (c, clob, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c T.frame.scratch [] clob s
      (fun s' => T.mach.mem s' = storeMem (T.mach.mem s) t a₁.val v ∧
        ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? saOut s') post := by
  delta lowerStoreAddrScr at hl; rcases orElse_eq_some hl with h1 | hl
  · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
    exact hev ▸ T.gprSpecExt.storeAddrScr_spec hfn hk (fun r hr => (List.mem_append.mp hr).elim
      (hpg r) (hreg r)) hA.scrConsts_ok hA.scrAddr_ok hp (hev ▸ hsok)
  rcases orElse_eq_some hl with h2 | hl
  · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ := tryAddrZext_ok hA hrel htz
    exact hev ▸ T.gprSpecExt.storeZextIdxAddrScr_spec hfn hk hpg hrb hri hA.scrConsts_ok
      hA.scrAddr_ok hp hvb hvi (hev ▸ hsok)
  · refine opt_map_tup4_none hl fun hfb hsa => ?_; subst hsa; clear hl
    rcases orElse_eq_some hfb with h1 | hfb
    · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
      exact hev ▸ (T.gprSpec.storeScr_spec hfn hk (fun r hr => (List.mem_append.mp hr).elim
        (hpg r) (hreg r)) hA.scrConsts_ok hp (hev ▸ hsok)).conseq fun _ h _ => ⟨h.1, h.2, trivial⟩
    rcases orElse_eq_some hfb with h2 | h3
    · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ :=
        tryAddrZext_ok hA hrel htz
      exact hev ▸ (T.gprSpec.storeZextIdxScr_spec hfn hk hpg hrb hri hA.scrConsts_ok hp hvb hvi
        (hev ▸ hsok)).conseq fun _ h _ => ⟨h.1, h.2, trivial⟩
    · refine opt_map_tup3_nil h3 fun hta hscr => ?_; subst hscr; clear h3
      rcases orElse_eq_some hta with hta | htz
      · obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
        exact hev ▸ (T.gprSpec.store_spec hk (fun r hr => (List.mem_append.mp hr).elim
          (hpg r) (hreg r)) hp (hev ▸ hsok)).conseq fun _ hm _ => ⟨hm, scrOk_nil _ _ _, trivial⟩
      · obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, hev⟩ :=
          tryAddrZext_ok hA hrel htz
        exact hev ▸ (T.gprSpec.storeZextIdx_spec hk hpg hrb hri hp hvb hvi
          (hev ▸ hsok)).conseq fun _ hm _ => ⟨hm, scrOk_nil _ _ _, trivial⟩

private def LowerOpAddrScrPost (T : Target) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg T.Reg T.VReg T.Cond) sig) (dsts : Tup (PDst T.Reg T.VReg T.Cond) rs)
    (vs : Tup Val sig) (P : Tup Val rs → Prop) (clob : FlagMask)
    (scrOut : List (T.Reg × BitVec 64)) (saOut : Option (ScrAddr T.Reg))
    (s s' : T.mach.MData) : Prop :=
  (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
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
  ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr (tupDstGprs dsts) saOut) s'

private theorem lowerOp_aluZero_post {sig : List Ty} {w : Nat} {code : OpCode sig [.bits w]}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {pd : PDst T.Reg T.VReg T.Cond (.bits w)}
    {vs : Tup Val sig} {P : Tup Val [.bits w] → Prop} {clob : FlagMask}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)} {s s' : T.mach.MData}
    {eqNe : Bool} {rv : BitVec w}
    (hw : Nat.ble w 64 = true) (halu : T.gpr.aluZeroOut? w code pd = some eqNe)
    (hP : P (rv, ())) (hpd : T.mach.PDstHolds s' (.bits w) pd rv)
    (h32 : ∀ rd, w = 32 → pd = .gpr rd → T.gpr.zeroUpper32Op code pas (.gpr rd, ()) = true →
      T.mach.getGpr s' rd = rv.setWidth 64)
    (hfl : FlagCmpOk T.mach T.gpr s' rv 0#w eqNe)
    (hm : T.mach.mem s' = T.mach.mem s) (hs : ScrOk T.mach T.frame.scratch scrOut s')
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
      (killScrAddr (tupDstGprs (ts := [.bits w]) (pd, ())) saOut) s') :
    LowerOpAddrScrPost T code pas (pd, ()) vs P clob scrOut saOut s s' := by
  refine ⟨⟨(rv, ()), hP, .cons hpd .nil, ?_, ?_, ?_, ?_, ?_⟩, hm, hs, hsa⟩
  · intro _ ht rd' hdr' _ _ hnoalu _
    cases ht; cases hdr'; have hn := hnoalu (h1 := rfl) hw; rw [halu] at hn; cases hn
  · intro rd h1 hdr hzu _; cases h1; cases hdr; exact h32 rd rfl rfl hzu
  · rintro _ _ _ _ _ _ _ ⟨⟩
  · intro _ _ h1; cases h1
  · intro w' pd' eqNe' h1 _ _ hpd' halu'
    cases h1; cases hpd'; rw [halu] at halu'; cases halu'; exact hfl

private theorem lowerOp_scr_post {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {clob : FlagMask}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)} {s s' : T.mach.MData}
    {rvs : Tup Val rs} (hupF : usePlainOp T.toIsa code pas dsts = false)
    (hscrSome : (T.gpr.opAddrScr?.isNone && T.gpr.opScr?.isNone) = false)
    (hnoBf : ∀ {rd} {h1 : rs = [.bool]}, dsts = h1 ▸ (.gpr rd, ()) →
      isCmpOp (h1 ▸ code) = false → T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = none)
    (hnoAlu : ∀ {w pd eqNe} {h1 : rs = [.bits w]}, Nat.ble w 64 = true → clob ≠ FlagMask.none →
      dsts = h1 ▸ (pd, ()) → T.gpr.aluZeroOut? w (h1 ▸ code) pd = some eqNe → False)
    (hp : P rvs) (htr : TRel (T.mach.PDstHolds s') dsts rvs)
    (hz : ∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
      T.gpr.zeroExtOp code pas dsts = true → AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1)
    (hfc : ∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
        {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
      pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
      T.gpr.cmpFlagsOut? co w pa pb pd = some lf →
      FlagCmpOk T.mach T.gpr s'
        (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
        (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)
    (hm : T.mach.mem s' = T.mach.mem s) (hs : ScrOk T.mach T.frame.scratch scrOut s')
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
      (killScrAddr (tupDstGprs dsts) saOut) s') :
    LowerOpAddrScrPost T code pas dsts vs P clob scrOut saOut s s' := by
  refine ⟨⟨rvs, hp, htr, ?_, ?_, ?_, ?_, ?_⟩, hm, hs, hsa⟩
  · intro _ ht rd hdr hzb _ _ _; exact hz hdr hzb
  · intro rd h1 hdr _ hok
    cases h1; cases hdr
    simp only [hupF, hscrSome, Bool.false_or] at hok; exact (hz (ht := rfl) rfl hok).2
  · intro co w pa pb pd lf h1 h2 _he hpas hdsts hcmo
    exact @hfc co w pa pb pd lf h1 h2 _he hpas hdsts hcmo
  · intro rd cc h1 hdr hnc hc
    cases h1; cases hdr; have hn := hnoBf (h1 := rfl) rfl hnc; rw [hn] at hc; cases hc
  · intro w pd eqNe h1 hw hcl hdr hc; exact (@hnoAlu w pd eqNe h1 hw hcl hdr hc).elim

private def LowerOpGoal (host : T.mach.Host) (k : Nat) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg T.Reg T.VReg T.Cond) sig) (dsts : Tup (PDst T.Reg T.VReg T.Cond) rs)
    (vs : Tup Val sig) (P : Tup Val rs → Prop) (c : List T.Directive) (clob : FlagMask)
    (scrOut : List (T.Reg × BitVec 64)) (saOut : Option (ScrAddr T.Reg)) (s : T.mach.MData)
    (post : T.mach.State → Prop) : Prop :=
  T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
    (LowerOpAddrScrPost T code pas dsts vs P clob scrOut saOut s) post

private theorem scrAddrOk_kill_none (ds : List T.Reg) (s' : T.mach.MData) :
    ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr ds none) s' :=
  trivial

private theorem lowerOp_plain_bool_post {sig : List Ty} {code : OpCode sig [.bool]}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {vs : Tup Val sig} {P : Tup Val [.bool] → Prop}
    {clob : FlagMask} {s s' : T.mach.MData} {rd : T.Reg} {cc : T.Cond} {b : Bool}
    (hup : usePlainOp T.toIsa code pas (.gpr rd, ()) = true)
    (hbf : T.gpr.boolFlagOut? code pas (.gpr rd) = some cc) (hP : P (b, ()))
    (hpd : T.mach.PDstHolds s' .bool (.gpr rd) b) (hev : T.mach.evalCond s' cc = b)
    (hm : T.mach.mem s' = T.mach.mem s) :
    LowerOpAddrScrPost T code pas (.gpr rd, ()) vs P clob [] none s s' :=
  ⟨⟨(b, ()), hP, .cons hpd .nil,
    (fun {_ ht _} hdr' _ hnobf _ _ => by
      cases (List.cons.inj ht).1; cases hdr'
      have hn := hnobf (h1 := rfl) rfl; rw [hbf] at hn; cases hn),
    (fun {_ h1} => by cases h1),
    (fun {_ _ _ _ _ _} {h1 h2 he} => by cases h1; cases h2; cases he; cases hup),
    (fun {_ _ h1} hrd' _ hbf' => by
      cases h1; cases hrd'; rw [hbf] at hbf'; cases hbf'; exact hev),
    (fun {_ _ _ h1} => by cases h1)⟩, hm, scrOk_nil _ _ _, scrAddrOk_kill_none _ _⟩

private theorem lowerOp_plain_z32_post {sig : List Ty} {code : OpCode sig [.bits 32]}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {vs : Tup Val sig} {P : Tup Val [.bits 32] → Prop}
    {clob : FlagMask} {s s' : T.mach.MData} {rd : T.Reg} {eqNe : Bool} {rv : BitVec 32}
    (halu : T.gpr.aluZeroOut? 32 code (.gpr rd) = some eqNe) (hcl : clob = FlagMask.none)
    (hP : P (rv, ())) (h32 : T.mach.getGpr s' rd = rv.setWidth 64)
    (hm : T.mach.mem s' = T.mach.mem s) :
    LowerOpAddrScrPost T code pas (.gpr rd, ()) vs P clob [] none s s' :=
  ⟨⟨(rv, ()), hP,
    .cons ⟨by decide, by rw [h32, BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq]⟩ .nil,
    (fun {_ ht _} hdr' _ _ hnoalu _ => by
      cases ht; cases hdr'
      have hn := hnoalu (h1 := rfl) rfl; rw [halu] at hn; cases hn),
    (fun {_ h1} hdr' _ _ => by cases h1; cases hdr'; exact h32),
    (by rintro _ _ _ _ _ _ _ ⟨⟩), (fun {_ _ h1} => by cases h1),
    (fun {_ _ _ _ _} hne => absurd hcl hne)⟩, hm, scrOk_nil _ _ _, scrAddrOk_kill_none _ _⟩

private theorem lowerOp_plain_bits_post {sig : List Ty} {w : Nat} {code : OpCode sig [.bits w]}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {pd : PDst T.Reg T.VReg T.Cond (.bits w)}
    {vs : Tup Val sig} {P : Tup Val [.bits w] → Prop} {clob : FlagMask} {s s' : T.mach.MData}
    {eqNe : Bool} {rvs : Tup Val [.bits w]}
    (hw : Nat.ble w 64 = true) (halu : T.gpr.aluZeroOut? w code pd = some eqNe)
    (hcl : clob = FlagMask.none)
    (hzu32 : ¬(w = 32 ∧ ∃ rd, pd = .gpr rd ∧ T.gpr.zeroUpper32Op code pas (.gpr rd, ()) = true))
    (hP : P rvs) (htr : TRel (T.mach.PDstHolds s') (pd, ()) rvs)
    (hm : T.mach.mem s' = T.mach.mem s) :
    LowerOpAddrScrPost T code pas (pd, ()) vs P clob [] none s s' :=
  ⟨⟨rvs, hP, htr,
    (fun {_ ht _} hdr' _ _ hnoalu _ => by
      cases ht; cases hdr'
      have hn := hnoalu (h1 := rfl) hw; rw [halu] at hn; cases hn),
    (fun {rd h1} hdr hzu _ => by cases h1; cases hdr; exact absurd ⟨rfl, rd, rfl, hzu⟩ hzu32),
    (by rintro _ _ _ _ _ _ _ ⟨⟩), (fun {_ _ h1} => by cases h1),
    (fun {_ _ _ _ _} hne => absurd hcl hne)⟩, hm, scrOk_nil _ _ _, scrAddrOk_kill_none _ _⟩

private theorem lowerOp_plain_ok {k : Nat} {vh : VariantHint} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg T.Reg T.VReg T.Cond) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {c : List T.Directive} {clob : FlagMask} {s : T.mach.MData}
    (hpg : ∀ r ∈ tupArgGprs pas, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hph : TRel (T.mach.PArgHolds s) pas vs) (hwp : code.wp vs P)
    (hup : usePlainOp T.toIsa code pas dsts = true)
    (hop : T.gpr.op code pas dsts vh = some (c, clob)) :
    LowerOpGoal host k code pas dsts vs P c clob [] none s post := by
  cases rs with
  | nil => cases hup
  | cons r0 rs0 =>
    cases rs0 with
    | cons _ _ => cases r0 <;> cases hup
    | nil =>
      cases r0 with
      | float _ | pair _ _ => cases hup
      | bool =>
        rcases dsts with ⟨pd, ⟨⟩⟩
        cases pd with
        | flag _ | vec _ => cases hup
        | gpr rd =>
          have hbf? : (T.gpr.boolFlagOut? code pas (.gpr rd)).isSome = true := by
            dsimp only [usePlainOp] at hup; exact ((Bool.and_eq_true _ _).mp hup).2
          obtain ⟨cc, hbf⟩ := Option.isSome_iff_exists.mp hbf?
          exact (T.gprSpec.op_boolFlag_spec hbf hop hpg hdg hph hwp).conseq fun s' h _ =>
            h.1.elim fun _ hr => lowerOp_plain_bool_post hup hbf hr.1 hr.2.1 hr.2.2 h.2
      | bits w =>
        rcases dsts with ⟨pd, ⟨⟩⟩
        dsimp only [usePlainOp] at hup; simp only [Bool.and_eq_true] at hup
        obtain ⟨eqNe, halu⟩ := Option.isSome_iff_exists.mp hup.2; have hw := hup.1.2; clear hup
        have hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch := fun r hr =>
          hdg r (by rw [tupDstGprs_one]; exact hr)
        by_cases hcl : clob = FlagMask.none
        · by_cases hzu32 : w = 32 ∧ ∃ rd, pd = .gpr rd ∧
              T.gpr.zeroUpper32Op code pas (.gpr rd, ()) = true
          · clear hw; obtain ⟨rfl, rd, rfl, hzu⟩ := hzu32
            exact (T.gprSpec.op_zero32 hzu hop rfl hpg (hdg1 rd (List.mem_singleton_self _))
              hph hwp).conseq fun s' h _ =>
                h.1.elim fun _ hr => lowerOp_plain_z32_post halu hcl hr.1 hr.2 h.2
          · exact (T.gprSpec.op_spec hop hpg hdg hph hwp).conseq fun s' h _ =>
              h.1.elim fun _ hr => lowerOp_plain_bits_post hw halu hcl hzu32 hr.1 hr.2 h.2
        · dsimp only [LowerOpGoal]; rw [tupDstGprs_one]
          exact (T.gprSpec.op_aluZero_spec halu hcl hop hpg hdg1 hph hwp).conseq fun s' h _ =>
            h.1.elim fun _ hr =>
              lowerOp_aluZero_post hw halu hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 h.2
                (scrOk_nil _ _ _) (scrAddrOk_kill_none _ _)

private def HasCmpFlags (T : Target) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg T.Reg T.VReg T.Cond) sig) (dsts : Tup (PDst T.Reg T.VReg T.Cond) rs) : Prop :=
  ∃ (co : CmpOp) (w : Nat) (pa pb : PArg T.Reg T.VReg T.Cond (.bits w))
    (pd : PDst T.Reg T.VReg T.Cond .bool) (lf : Bool)
    (h1 : sig = [.bits w, .bits w]) (h2 : rs = [.bool]),
    code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) ∧
    pas = h1 ▸ (pa, pb, ()) ∧ dsts = h2 ▸ (pd, ()) ∧
    T.gpr.cmpFlagsOut? co w pa pb pd = some lf

private def HasAluZero (T : Target) {sig rs : List Ty} (code : OpCode sig rs)
    (dsts : Tup (PDst T.Reg T.VReg T.Cond) rs) (clob : FlagMask) : Prop :=
  ∃ (w : Nat) (eqNe : Bool) (h1 : rs = [.bits w]) (pd : PDst T.Reg T.VReg T.Cond (.bits w)),
    Nat.ble w 64 = true ∧ clob ≠ FlagMask.none ∧ dsts = h1 ▸ (pd, ()) ∧
    T.gpr.aluZeroOut? w (h1 ▸ code) pd = some eqNe

private def HasZeroExt (T : Target) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg T.Reg T.VReg T.Cond) sig) (dsts : Tup (PDst T.Reg T.VReg T.Cond) rs) : Prop :=
  ∃ t0, ∃ ht : rs = [t0], ∃ rd, dsts = ht ▸ (.gpr rd, ()) ∧ T.gpr.zeroExtOp code pas dsts = true

private def HasZero32 (T : Target) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg T.Reg T.VReg T.Cond) sig) (dsts : Tup (PDst T.Reg T.VReg T.Cond) rs) : Prop :=
  ∃ (h1 : rs = [.bits 32]) (rd : T.Reg),
    dsts = h1 ▸ (.gpr rd, ()) ∧ T.gpr.zeroUpper32Op code pas dsts = true

private theorem lowerOp_none_cmp_post {co : CmpOp} {w : Nat}
    {pa pb : PArg T.Reg T.VReg T.Cond (.bits w)} {pd : PDst T.Reg T.VReg T.Cond .bool}
    {vs : Tup Val [.bits w, .bits w]} {P : Tup Val [.bool] → Prop}
    {clob : FlagMask} {s s' : T.mach.MData} {lf : Bool}
    (hfn : T.gpr.opScr? = none) (hcmo : T.gpr.cmpFlagsOut? co w pa pb pd = some lf)
    (hP : P (co.evalBits vs.1 vs.2.1, ()))
    (hpd : T.mach.PDstHolds s' .bool pd (co.evalBits vs.1 vs.2.1))
    (hfc : FlagCmpOk T.mach T.gpr s' (if lf then vs.1 else vs.2.1) (if lf then vs.2.1 else vs.1)
      false)
    (hm : T.mach.mem s' = T.mach.mem s) :
    LowerOpAddrScrPost T (.cmp co (.bits w) .bool rfl) (pa, pb, ()) (pd, ()) vs P clob [] none
      s s' :=
  ⟨⟨_, hP, .cons hpd .nil,
    (fun {_ ht _ _ _ _ _} hscr => by
      cases ht; rcases hscr with hscr | hscr
      · simp [hfn] at hscr
      · have hc := hscr (co := co) (w := w) (pa := pa) (pb := pb) (pd := pd)
          (h1 := rfl) (h2 := rfl) rfl rfl rfl
        simp [hcmo] at hc),
    (fun {_ h1} => by cases h1),
    (fun {_ _ _ _ _ _ h1' h2' he'} hpas' hdsts' hcmo' => by
      cases h1'; cases h2'; cases he'; cases hpas'; cases hdsts'
      rw [hcmo] at hcmo'; cases hcmo'; exact hfc),
    (fun {_ _ h1} _ hnc _ => by cases h1; cases hnc),
    (fun {_ _ _ h1} => by cases h1)⟩, hm, scrOk_nil _ _ _, scrAddrOk_kill_none _ _⟩

private theorem lowerOp_none_noBf {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs}
    (hnoBf : ∀ {rd} {h1 : rs = [.bool]}, dsts = h1 ▸ (.gpr rd, ()) →
      isCmpOp (h1 ▸ code) = false → T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = none)
    {rvs : Tup Val rs} {s' : T.mach.MData} {rd : T.Reg} {cc : T.Cond} {h1 : rs = [.bool]}
    (hdr : dsts = h1 ▸ (.gpr rd, ())) (hnc : isCmpOp (h1 ▸ code) = false)
    (hc : T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = some cc) :
    T.mach.evalCond s' cc = (h1 ▸ rvs).1 := by
  subst h1; rw [hnoBf (h1 := rfl) hdr hnc] at hc; cases hc

private theorem lowerOp_none_noAlu {sig rs : List Ty} {code : OpCode sig rs}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs} {clob : FlagMask}
    (hnoAlu : ∀ {w pd} {h1 : rs = [.bits w]}, Nat.ble w 64 = true →
      dsts = h1 ▸ (pd, ()) → T.gpr.aluZeroOut? w (h1 ▸ code) pd = none)
    {rvs : Tup Val rs} {s' : T.mach.MData} {w : Nat} {pd : PDst T.Reg T.VReg T.Cond (.bits w)}
    {eqNe : Bool} {h1 : rs = [.bits w]} (hw : Nat.ble w 64 = true) (_ : clob ≠ FlagMask.none)
    (hdr : dsts = h1 ▸ (pd, ())) (hc : T.gpr.aluZeroOut? w (h1 ▸ code) pd = some eqNe) :
    FlagCmpOk T.mach T.gpr s' (h1 ▸ rvs).1 0#w eqNe := by
  subst h1; rw [hnoAlu (h1 := rfl) hw hdr] at hc; cases hc

private theorem lowerOp_none_ok {k : Nat} {vh : VariantHint} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg T.Reg T.VReg T.Cond) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {c : List T.Directive} {clob : FlagMask} {s : T.mach.MData}
    (hpg : ∀ r ∈ tupArgGprs pas, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hph : TRel (T.mach.PArgHolds s) pas vs) (hwp : code.wp vs P) (hfn : T.gpr.opScr? = none)
    (hnoBf : ∀ {rd} {h1 : rs = [.bool]}, dsts = h1 ▸ (.gpr rd, ()) →
      isCmpOp (h1 ▸ code) = false → T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = none)
    (hnoAlu : ∀ {w pd} {h1 : rs = [.bits w]}, Nat.ble w 64 = true →
      dsts = h1 ▸ (pd, ()) → T.gpr.aluZeroOut? w (h1 ▸ code) pd = none)
    (hop : T.gpr.op code pas dsts vh = some (c, clob)) :
    LowerOpGoal host k code pas dsts vs P c clob [] none s post := by
  by_cases hcmp : HasCmpFlags T code pas dsts
  · clear hnoBf hnoAlu
    rcases hcmp with ⟨co, w, pa, pb, pd, lf, rfl, rfl, rfl, rfl, rfl, hcmo⟩
    have hP : P (co.evalBits vs.1 vs.2.1, ()) := hwp
    have hpg1 : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch := fun r hr =>
      hpg r ((List.mem_append.mp hr).elim (fun h => List.mem_append_left _ h)
        fun h => List.mem_append_right _
          (by dsimp only [tupArgGprs, tupFlatMap]; exact List.mem_append_left _ h))
    have hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch := fun r hr =>
      hdg r (by rw [tupDstGprs_one]; exact hr)
    obtain ⟨hpa, hpb⟩ := trel2_inv hph; dsimp only [LowerOpGoal]; rw [tupDstGprs_one]
    exact (T.gprSpec.op_cmpFlags_spec hcmo hop hpg1 hdg1 hpa hpb).conseq fun s' h _ =>
      lowerOp_none_cmp_post hfn hcmo hP h.1 h.2.1 h.2.2
  · clear hfn
    by_cases hz : HasZeroExt T code pas dsts
    · rcases hz with ⟨t0, rfl, rd, rfl, hz0⟩
      have hrd : rd ∉ T.frame.scratch :=
        hdg rd (by rw [tupDstGprs_one]; exact List.mem_singleton_self _)
      exact (T.gprSpec.op_zext hz0 hop hpg hrd hph hwp).conseq fun s' h _ =>
        h.1.elim fun rv hr =>
          ⟨⟨(rv, ()), hr.1, .cons hr.2.toGprHolds .nil,
            (fun {_ ht' _} hrd' _ _ _ _ => by cases (List.cons.inj ht').1; cases hrd'; exact hr.2),
            (fun {_ h1} hdr' _ _ => by cases (List.cons.inj h1).1; cases hdr'; exact hr.2.2),
            (fun {co w pa pb pd lf h1 h2 he} hpas' hdsts' hcmo' =>
              absurd ⟨co, w, pa, pb, pd, lf, h1, h2, he, hpas', hdsts', hcmo'⟩ hcmp),
            (fun {rd cc h1} => lowerOp_none_noBf @hnoBf (h1 := h1)),
            (fun {w pd eqNe h1} => lowerOp_none_noAlu @hnoAlu (h1 := h1))⟩,
            h.2, scrOk_nil _ _ _, scrAddrOk_kill_none _ _⟩
    · by_cases hz32 : HasZero32 T code pas dsts
      · rcases hz32 with ⟨rfl, rd, rfl, hzu⟩
        have hrd : rd ∉ T.frame.scratch :=
          hdg rd (by rw [tupDstGprs_one]; exact List.mem_singleton_self _)
        exact (T.gprSpec.op_zero32 hzu hop rfl hpg hrd hph hwp).conseq fun s' h _ =>
          h.1.elim fun rv hr =>
            ⟨⟨(rv, ()), hr.1,
              .cons ⟨by decide, by rw [hr.2, BitVec.setWidth_setWidth_of_le _ (by decide),
                BitVec.setWidth_eq]⟩ .nil,
              (fun {t0 ht rd} hdr' hzb _ _ _ => absurd ⟨t0, ht, rd, hdr', hzb⟩ hz),
              (fun {_ h1} hdr' _ _ => by cases h1; cases hdr'; exact hr.2),
              (fun {co w pa pb pd lf h1 h2 he} hpas' hdsts' hcmo' =>
                absurd ⟨co, w, pa, pb, pd, lf, h1, h2, he, hpas', hdsts', hcmo'⟩ hcmp),
              (fun {rd cc h1} => lowerOp_none_noBf @hnoBf (h1 := h1)),
              (fun {w pd eqNe h1} => lowerOp_none_noAlu @hnoAlu (h1 := h1))⟩,
              h.2, scrOk_nil _ _ _, scrAddrOk_kill_none _ _⟩
      · exact (T.gprSpec.op_spec hop hpg hdg hph hwp).conseq fun s' h _ =>
          h.1.elim fun rvs hr =>
            ⟨⟨rvs, hr.1, hr.2,
              (fun {t0 ht rd} hdr' hzb _ _ _ => absurd ⟨t0, ht, rd, hdr', hzb⟩ hz),
              (fun {rd h1} hdr hzu _ => absurd ⟨h1, rd, hdr, hzu⟩ hz32),
              (fun {co w pa pb pd lf h1 h2 he} hpas' hdsts' hcmo' =>
                absurd ⟨co, w, pa, pb, pd, lf, h1, h2, he, hpas', hdsts', hcmo'⟩ hcmp),
              (fun {rd cc h1} => lowerOp_none_noBf @hnoBf (h1 := h1)),
              (fun {w pd eqNe h1} => lowerOp_none_noAlu @hnoAlu (h1 := h1))⟩,
              h.2, scrOk_nil _ _ _, scrAddrOk_kill_none _ _⟩

public theorem lowerOpAddrScr_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa} {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs}
    {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {c : List T.Directive} {clob : FlagMask} {scrOut : List (T.Reg × BitVec 64)}
    {saOut : Option (ScrAddr T.Reg)} (hA : Agree T G nv st s σ)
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
  change LowerOpGoal host k code pas dsts vs P c clob scrOut saOut s post
  delta lowerOpAddrScr at hl
  by_cases hup : usePlainOp T.toIsa code pas dsts = true
  · simp only [hup, ↓reduceIte] at hl
    refine opt_map_tup4_nil_none hl fun hop hscr hsa => ?_; subst hscr hsa; clear hl
    exact lowerOp_plain_ok hpg hdg hph hwp hup hop
  · have hupF : usePlainOp T.toIsa code pas dsts = false := Bool.eq_false_iff.mpr hup
    simp only [hupF, Bool.false_eq_true, ↓reduceIte] at hl
    have hnoBf : ∀ {rd} {h1 : rs = [.bool]}, dsts = h1 ▸ (.gpr rd, ()) →
        isCmpOp (h1 ▸ code) = false →
        T.gpr.boolFlagOut? (h1 ▸ code) pas (.gpr rd) = none := by
      rintro rd rfl rfl hnc
      exact Option.eq_none_iff_forall_ne_some.mpr fun c hc =>
        hup (by dsimp only [usePlainOp]; simp [hnc, hc])
    cases hfnA : T.gpr.opAddrScr? with
    | some fnA =>
      rw [hfnA] at hl; dsimp only at hl
      by_cases halu : HasAluZero T code dsts clob
      · clear hup hupF hnoBf
        rcases halu with ⟨w, eqNe, rfl, pd, hw, hcl, rfl, halu_eq⟩
        have hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch := fun r hr =>
          hdg r (by rw [tupDstGprs_one]; exact hr)
        dsimp only [LowerOpGoal]; rw [tupDstGprs_one]
        exact (T.gprSpecExt.opAddrScr_aluZero_spec hfnA halu_eq hcl hl hpg hdg1
            hA.scrConsts_ok hA.scrAddr_ok hph hwp).conseq fun s' h _ => by
          rcases h with ⟨⟨rv, hP, hpd, h32, hfl⟩, hm, hs, hsa⟩
          exact lowerOp_aluZero_post hw halu_eq hP hpd h32 hfl hm hs
            (by rw [tupDstGprs_one]; exact hsa)
      · exact (T.gprSpecExt.opAddrScr_spec hfnA hl hpg hdg hA.scrConsts_ok hA.scrAddr_ok
            hph hwp).conseq fun s' h _ => by
          rcases h with ⟨⟨rvs, hp, htr, hz, hfc⟩, hm, hs, hsa⟩
          exact lowerOp_scr_post hupF (by simp [hfnA]) hnoBf
            (fun {w pd eqNe h1} hw hcl hdr hc => absurd ⟨w, eqNe, h1, pd, hw, hcl, hdr, hc⟩ halu)
            hp htr hz @hfc hm hs hsa
    | none =>
      rw [hfnA] at hl; dsimp only at hl
      have hnoAlu : ∀ {w pd} {h1 : rs = [.bits w]}, Nat.ble w 64 = true →
          dsts = h1 ▸ (pd, ()) → T.gpr.aluZeroOut? w (h1 ▸ code) pd = none := by
        rintro w pd rfl hw rfl
        exact Option.eq_none_iff_forall_ne_some.mpr fun e he =>
          hup (by dsimp only [usePlainOp]; simp [hfnA, hw, he])
      cases hfn : T.gpr.opScr? with
      | some fn =>
        rw [hfn] at hl; dsimp only at hl
        refine opt_map_tup4_none hl fun hl' hsa => ?_; subst hsa; clear hl
        exact (T.gprSpec.opScr_spec hfn hl' hpg hdg hA.scrConsts_ok hph hwp).conseq fun s' h _ => by
          rcases h with ⟨⟨rvs, hp, htr, hz, hfc⟩, hm, hs⟩
          exact lowerOp_scr_post hupF (by simp [hfn]) hnoBf
            (fun {w pd eqNe h1} hw _ hdr hc => by
              cases h1; cases hdr; have hn := hnoAlu (h1 := rfl) hw rfl; rw [hn] at hc; cases hc)
            hp htr hz @hfc hm hs (scrAddrOk_kill_none _ _)
      | none =>
        rw [hfn] at hl; dsimp only at hl
        refine opt_map_tup4_nil_none hl fun hop hscr hsa => ?_; subst hscr hsa; clear hl
        exact lowerOp_none_ok hpg hdg hph hwp hfn hnoBf hnoAlu hop

/-! ## `elideRegOp?_ok`, `tryLoadTrunc_ok`, `tryMulHi_ok` (`OPT-10b` / `OPT-10c`) -/

private theorem hasVarGprW_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {x : Nat} {rd : T.Reg}
    (h : hasVarGprW T.toIsa st.regs x rd = true) :
    GprSym G (T.mach.getGpr s rd) (.var x) := by
  simp only [hasVarGprW, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨sa', rl'⟩, hmem, he1, he2⟩ := h; obtain rfl := symArgEq_iff.mp he1
  have h0 := hA.regs _ hmem
  cases rl' with
  | gpr r' => delta regLocMatchesGpr at he2; obtain rfl := beq_iff_eq.mp he2; exact h0
  | gprZ r' => delta regLocMatchesGpr at he2; obtain rfl := beq_iff_eq.mp he2; exact h0.1
  | _ => rega_absurd he2

public theorem holdsVarGprZ_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {x : Nat} {rd : T.Reg}
    (h : holdsVarGprZ T.toIsa st.regs x rd = true) :
    GprSym G (T.mach.getGpr s rd) (.var x) ∧ SymZ G (T.mach.getGpr s rd) (.var x) := by
  simp only [holdsVarGprZ, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨sa', rl'⟩, hmem, he1, he2⟩ := h; obtain rfl := symArgEq_eq he1
  obtain rfl := regLocEq_eq he2; exact hA.regs _ hmem

private theorem setWidth_widen_64 {w l : Nat} (x : BitVec w) (h : w ≤ l) :
    (x.setWidth l).setWidth 64 = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth]
  by_cases hjw : j < w
  · simp [hjw, Nat.lt_of_lt_of_le hjw h]
  · simp [BitVec.getLsbD_of_ge x j (Nat.le_of_not_lt hjw)]

private theorem regaW62_op_isNone {I : Isa} {st : SymState I} {sig ts : List Ty}
    (code : OpCode sig ts) :
    (opTagIn maskElide (opTag code) = false → ∀ (args : Tup (Arg VNat) sig) (lazyT : Bool) dsts,
      (elideRegOp? I st lazyT code args dsts).isNone = true ∧
      (tryMoveZextOp? I st code args dsts).isNone = true) ∧
    (Nat.beq (opTag code) 16 = false → ∀ (args : Tup (Arg VNat) sig) vh dsts,
      (tryLoadTrunc I st vh code args dsts).isNone = true) := by
  induction code <;> refine ⟨fun h _ _ _ => ?_, fun h _ _ _ => ?_⟩ <;>
    first | exact Bool.noConfusion h | exact ⟨rfl, rfl⟩ | rfl

private theorem regaW62_mulHi_isNone {I : Isa} {st : SymState I} {sig ts : List Ty}
    (code : OpCode sig ts) :
    opTagIn maskMulw (opTag code) = false → ∀ (args : Tup (Arg VNat) sig) (h : I.Hints) nv,
      (tryMulHi I h st nv code args).isNone = true := by
  delta tryMulHi
  cases I.gpr.mulHi? with
  | none => intro _ _ _ _; rfl
  | some _ => induction code <;> intro h _ _ _ <;> first | exact Bool.noConfusion h | rfl

private theorem elide_regLoc_bits {G : VCtx} {nv n0 : Nat} {s : T.mach.MData} {rd : T.Reg}
    {rv : BitVec n0} (hlt : ∀ p ∈ G, p.2.2 < nv) (hn : n0 ≤ 64)
    (hw : (T.mach.getGpr s rd).setWidth n0 = rv) :
    RegLocOk T.mach (⟨.bits n0, rv, nv⟩ :: G) s (.var nv) (.gpr rd) := fun _ _ hm' => by
  cases mem_cons_top hlt hm'; exact ⟨hn, hw⟩

private theorem elide_regLocZ_bits {G : VCtx} {nv n0 : Nat} {s : T.mach.MData} {rd : T.Reg}
    {rv : BitVec n0} (hlt : ∀ p ∈ G, p.2.2 < nv) (hn : n0 ≤ 64)
    (hab : T.mach.getGpr s rd = rv.setWidth 64) :
    RegLocOk T.mach (⟨.bits n0, rv, nv⟩ :: G) s (.var nv) (.gprZ rd) :=
  ⟨elide_regLoc_bits hlt hn (by rw [hab, BitVec.setWidth_setWidth_of_le _ hn, BitVec.setWidth_eq]),
   fun _ _ hm' => by cases mem_cons_top hlt hm'; exact ⟨hn, hab⟩⟩

private def ElideRes (T : Target) (G : VCtx) (nv : Nat) (s : T.mach.MData) (ts : List Ty)
    (P : Tup Val ts → Prop) (rd : T.Reg) (isZ addZ32 : Bool) : Prop :=
  ∃ (t0 : Ty) (ht : ts = [t0]) (rv : Val t0),
    ¬IsVecBankTy t0 ∧ P (ht ▸ (rv, ())) ∧
    RegLocOk T.mach (⟨t0, rv, nv⟩ :: G) s (.var nv) (if isZ then .gprZ rd else .gpr rd) ∧
    (addZ32 = true → T.mach.getGpr s rd = ((T.mach.getGpr s rd).setWidth 32).setWidth 64)

private theorem elide_bits_cond {G : VCtx} {nv n0 : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {P : Tup Val [.bits n0] → Prop}
    {rd rd0 : T.Reg} {isZ addZ32 e32 allowLazy : Bool}
    (hA : Agree T G nv st s σ) (rv : BitVec n0) (hn : n0 ≤ 64) (hP : P (rv, ()))
    (hw : (T.mach.getGpr s rd0).setWidth n0 = rv) (he32_32 : e32 = true → n0 = 32)
    (hcond : (if e32 then
        if st.zeroExt32.contains rd0 then some (rd0, true, true)
        else if allowLazy then some (rd0, false, false) else none
      else
        let z32 := Nat.beq n0 32 && st.zeroExt32.contains rd0
        some (rd0, z32, z32)) = some (rd, isZ, addZ32)) :
    ElideRes T G nv s [.bits n0] P rd isZ addZ32 := by
  have mkZ : n0 = 32 → st.zeroExt32.contains rd0 = true →
      ElideRes T G nv s [.bits n0] P rd0 true true := by
    rintro rfl hzer
    have hz := hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer)
    exact ⟨.bits 32, rfl, rv, id, hP,
      elide_regLocZ_bits hA.ctx_lt hn (hz.trans (congrArg (BitVec.setWidth 64) hw)), fun _ => hz⟩
  have mkG : ElideRes T G nv s [.bits n0] P rd0 false false :=
    ⟨.bits n0, rfl, rv, id, hP, elide_regLoc_bits hA.ctx_lt hn hw, fun h => by cases h⟩
  cases he : e32 <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hcond
  · refine opt_some_tup3_eq hcond fun hrd hiz ha32 => ?_; subst hrd hiz ha32; clear hcond
    cases hz : (Nat.beq n0 32 && st.zeroExt32.contains rd0)
    · exact mkG
    · obtain ⟨h32, hzer⟩ := (Bool.and_eq_true _ _).mp hz
      exact mkZ (Nat.beq_eq.mp h32) hzer
  · cases hzer : st.zeroExt32.contains rd0 <;>
      simp only [hzer, Bool.false_eq_true, ↓reduceIte] at hcond
    · rega_peelIf _ at hcond
      refine opt_some_tup3_eq hcond fun hrd hiz ha32 => ?_; subst hrd hiz ha32; clear hcond
      exact mkG
    · refine opt_some_tup3_eq hcond fun hrd hiz ha32 => ?_; subst hrd hiz ha32; clear hcond
      exact mkZ (he32_32 he) hzer

private theorem elide_copy_cond {G : VCtx} {nv n0 x : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {P : Tup Val [.bits n0] → Prop}
    {rd rd0 : T.Reg} {isZ addZ32 e32 : Bool}
    (hA : Agree T G nv st s σ) (vx : BitVec n0) (hn : n0 ≤ 64)
    (hmG : ⟨.bits n0, vx, x⟩ ∈ G) (hP : P (vx, ()))
    (hel : (if holdsVarGprZ T.toIsa st.regs x rd0 then some (rd0, true, Nat.beq n0 32)
      else if !hasVarGprW T.toIsa st.regs x rd0 then none
      else if e32 then if st.zeroExt32.contains rd0 then some (rd0, true, true) else none
        else let z32 := Nat.beq n0 32 && st.zeroExt32.contains rd0; some (rd0, z32, z32)) =
      some (rd, isZ, addZ32))
    (he32_32 : e32 = true → n0 = 32) :
    ElideRes T G nv s [.bits n0] P rd isZ addZ32 := by
  cases hgz : holdsVarGprZ T.toIsa st.regs x rd0 <;>
    simp only [hgz, Bool.false_eq_true, ↓reduceIte] at hel
  · rega_peelIf hhas at hel
    exact elide_bits_cond (allowLazy := false) hA vx hn hP
      ((hasVarGprW_ok hA hhas (.bits n0) vx hmG).2) he32_32 hel
  · refine opt_some_tup3_eq hel fun hrd hiz ha32 => ?_; subst hrd hiz ha32; clear hel
    have hzv := (holdsVarGprZ_ok hA hgz).2 (.bits n0) vx hmG
    exact ⟨.bits n0, rfl, vx, id, hP, elide_regLocZ_bits hA.ctx_lt hn hzv.2,
      fun h32 => by obtain rfl : n0 = 32 := Nat.beq_eq.mp h32; rw [hzv.2, setWidth_32_64_val]⟩

private theorem elideRegOp?_core {lazyT : Bool} {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {ts sig : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {rd : T.Reg} {isZ addZ32 : Bool}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args) (hwp : code.wp (vals args₁) P)
    (hel : elideRegOp? T.toIsa st lazyT code args dsts = some (rd, isZ, addZ32)) :
    ElideRes T G nv s ts P rd isZ addZ32 := by
  cases code using OpCode.cases_elide with
  | other _ hne => exact isNone_ne_some ((regaW62_op_isNone _).1 hne args lazyT dsts).1 hel
  | zext m0 n0 =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with | imm _ => exact none_ne_some hel | var x =>
    cases d0 with | vec _ => exact none_ne_some hel | gpr rd0 =>
    dsimp only [elideRegOp?] at hel; rega_peelIf hc at hel
    refine opt_some_tup3_eq hel fun hrd hiz ha32 => ?_; subst hrd hiz ha32; clear hel
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨⟨hmn, hn⟩, _⟩, hsrc⟩ := hc; obtain ⟨vx, rfl, hmG⟩ := trel1_var_inv hargs
    dsimp only [OpCode.wp, vals, Arg.val] at hwp
    have hw : T.mach.getGpr s rd0 = (vx.setWidth n0).setWidth 64 := by
      rcases hsrc with hgz | ⟨⟨rfl, hzer⟩, hhas⟩
      · rw [(holdsVarGprZ_ok hA hgz).2 _ vx hmG |>.2, setWidth_widen_64 vx hmn]
      · rw [hA.zeroExt32_ok rd0 (List.contains_iff_mem.mp hzer),
          (hasVarGprW_ok hA hhas (.bits 32) vx hmG).2, ← setWidth_widen_64 vx hmn]
    exact ⟨.bits n0, rfl, vx.setWidth n0, id, hwp,
      elide_regLocZ_bits hA.ctx_lt hn hw,
      fun h32 => by obtain rfl : n0 = 32 := Nat.beq_eq.mp h32; rw [hw, setWidth_32_64_val]⟩
  | trunc m0 n0 =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with | imm _ => exact none_ne_some hel | var x =>
    cases d0 with | vec _ => exact none_ne_some hel | gpr rd0 =>
    dsimp only [elideRegOp?] at hel; rega_peelIf hc at hel
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc; obtain ⟨⟨hnm, hn⟩, hhas⟩ := hc
    obtain ⟨vx, rfl, hmG⟩ := trel1_var_inv hargs; dsimp only [OpCode.wp, vals, Arg.val] at hwp
    have hw : (T.mach.getGpr s rd0).setWidth n0 = vx.setWidth n0 := by
      rw [← BitVec.setWidth_setWidth_of_le (T.mach.getGpr s rd0) hnm,
        (hasVarGprW_ok hA hhas (.bits m0) vx hmG).2]
    exact elide_bits_cond hA (vx.setWidth n0) hn hwp hw
      (fun h => by simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact h.1.2) hel
  | ofBool n0 =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with | imm _ => exact none_ne_some hel | var x =>
    cases d0 with | vec _ => exact none_ne_some hel | gpr rd0 =>
    dsimp only [elideRegOp?] at hel; rega_peelIf hc at hel
    refine opt_some_tup3_eq hel fun hrd hiz ha32 => ?_; subst hrd hiz ha32; clear hel
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    obtain ⟨b, rfl, hmG⟩ := trel1_var_inv hargs; dsimp only [OpCode.wp, vals, Arg.val] at hwp
    have hzb := (holdsVarGprZ_ok hA hc.2).2 .bool b hmG
    have hw : T.mach.getGpr s rd0 = (BitVec.ofNat n0 b.toNat).setWidth 64 := by
      rw [hzb]; cases b
      · simp
      · have hpow : (1 : Nat) < 2 ^ n0 :=
          Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hc.1.1)
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hpow]
    exact ⟨.bits n0, rfl, BitVec.ofNat n0 b.toNat, id, hwp,
      elide_regLocZ_bits hA.ctx_lt hc.1.2 hw,
      fun h32 => by obtain rfl : n0 = 32 := Nat.beq_eq.mp h32; rw [hw, setWidth_32_64_val]⟩
  | copy t0 =>
    cases t0 with
    | float _ | pair _ _ => exact none_ne_some hel
    | bits n0 =>
      rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a with | imm _ => exact none_ne_some hel | var x =>
      cases d0 with | vec _ => exact none_ne_some hel | gpr rd0 =>
      dsimp only [elideRegOp?] at hel; rega_peelIf hn at hel
      obtain ⟨vx, rfl, hmG⟩ := trel1_var_inv hargs; dsimp only [OpCode.wp, vals, Arg.val] at hwp
      exact elide_copy_cond hA vx (Nat.ble_eq.mp hn) hmG hwp hel
        (fun h => by simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact h.1.2)
    | bool =>
      rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a with | imm _ => exact none_ne_some hel | var x =>
      cases d0 with | vec _ | flag _ => exact none_ne_some hel | gpr rd0 =>
      dsimp only [elideRegOp?] at hel
      obtain ⟨b, rfl, hmG⟩ := trel1_var_inv hargs; dsimp only [OpCode.wp, vals, Arg.val] at hwp
      cases hgz : holdsVarGprZ T.toIsa st.regs x rd0 <;>
        simp only [hgz, Bool.false_eq_true, ↓reduceIte] at hel
      · rega_peelIf hc at hel
        refine opt_some_tup3_eq hel fun hrd hiz ha32 => ?_; subst hrd hiz ha32; clear hel
        have hgs := (hasVarGprW_ok hA ((Bool.and_eq_true _ _).mp hc).1) .bool b hmG
        exact ⟨.bool, rfl, b, id, hwp,
          (fun _ _ hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hgs), fun h => by cases h⟩
      · refine opt_some_tup3_eq hel fun hrd hiz ha32 => ?_; subst hrd hiz ha32; clear hel
        have hzb := (holdsVarGprZ_ok hA hgz).2 .bool b hmG
        exact ⟨.bool, rfl, b, id, hwp,
          ⟨fun _ _ hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hzb.toGprHolds,
           fun _ _ hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hzb⟩, fun h => by cases h⟩
  | bitcast t0 u0 hsz =>
    cases t0 with | bool | float _ | pair _ _ => exact none_ne_some hel | bits m0 =>
    cases u0 with | bool | float _ | pair _ _ => exact none_ne_some hel | bits n0 =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with | imm _ => exact none_ne_some hel | var x =>
    cases d0 with | vec _ => exact none_ne_some hel | gpr rd0 =>
    dsimp only [elideRegOp?] at hel; rega_peelIf hc at hel
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc; obtain ⟨rfl, hn⟩ := hc
    obtain ⟨vx, rfl, hmG⟩ := trel1_var_inv hargs
    dsimp only [OpCode.wp, vals, Arg.val, toBits, ofBits] at hwp; simp only [BitVec.cast_eq] at hwp
    exact elide_copy_cond hA vx hn hmG hwp hel
      (fun h => by simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact h.1.2)

public theorem elideRegOp?_ok {zl lazyT : Bool} {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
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
  have hwp' : code.wp (vals args₁) (fun rvs => P rvs ∧
      ∀ df, recordDefC T.toIsa.gpr.addrCse st.defs code args = some df →
        0 < ts.length ∧ DefOk (Tup.zip rvs (Tup.levels ts nv) ++ G) nv df) := by
    cases hd : recordDefC T.toIsa.gpr.addrCse st.defs code args with
    | none => exact OpCode.wp_mono code _ (fun r hp => ⟨hp, fun _ h => nomatch h⟩) hwp
    | some df =>
      exact OpCode.wp_mono code _ (fun r hp => ⟨hp.1, fun _ he => by cases he; exact hp.2⟩)
        (wp_recordDefC hA.defs hargs hA.ctx_lt hwp hd)
  obtain ⟨t0, rfl, rv, hnp, ⟨hP, hdef⟩, hreg, hz32⟩ := elideRegOp?_core hA hargs hwp' hel
  have hMgrow : MemDefsOk (Tup.zip (rv, ()) (Tup.levels [t0] nv) ++ G) m (nv + 1) st.memDefs :=
    hM.grow (Nat.le_add_right _ _)
      (fun p hp => (zip_levels_mem hp).imp id (·.1)) (fun _ h => List.mem_append_right _ h)
  have hzk : ∀ r ∈ (if addZ32 && !st.zeroExt32.contains rd then rd :: st.zeroExt32
      else st.zeroExt32), T.mach.getGpr s r = ((T.mach.getGpr s r).setWidth 32).setWidth 64 := by
    intro r hr
    cases ha : (addZ32 && !st.zeroExt32.contains rd) <;>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hr
    · exact hA.zeroExt32_ok r hr
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact hz32 ((Bool.and_eq_true _ _).mp ha).1
      · exact hA.zeroExt32_ok r hr'
  have hA0 : Agree T (⟨t0, rv, nv⟩ :: G) (nv + 1)
      { st with
        defs := match recordDefC T.toIsa.gpr.addrCse st.defs code args with
          | some df => st.defs.insert nv df | none => st.defs } s σ := by
    cases hdf : recordDefC T.toIsa.gpr.addrCse st.defs code args with
    | none => exact hA.bindNonVec rv hnp
    | some df =>
      exact (hA.bindNonVec rv hnp).insertDef (hdef df hdf).2 (Nat.lt_succ_self nv)
        fun _ _ _ hsf => Nat.ne_of_lt (hA.subZext_ok _ _ _ hsf).1
  have hA1 := hA0.pushRegZFresh
    (if addZ32 && !st.zeroExt32.contains rd then rd :: st.zeroExt32 else st.zeroExt32)
    hreg (Nat.lt_succ_self nv) hzk fun _ _ _ hsf => (hA.subZext_ok _ _ _ hsf).1
  exact kont (rv, ()) hP hA1 hMgrow hI

private def TryLoadTruncGoal (host : T.mach.Host) (k : Nat) {ts : List Ty}
    (dsts : Tup (PDst T.Reg T.VReg T.Cond) ts) (P : Tup Val ts → Prop) (c : List T.Directive)
    (clob : FlagMask) (isZ z32 : Bool) (scrOut : List (T.Reg × BitVec 64))
    (saOut : Option (ScrAddr T.Reg)) (s : T.mach.MData) (post : T.mach.State → Prop) : Prop :=
  T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
    (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
        (isZ = true → ∃ (t0 : Ty) (ht : ts = [t0]) (rd : T.Reg),
          dsts = ht ▸ (.gpr rd, ()) ∧ AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
        (z32 = true → ∃ (ht : ts = [.bits 32]) (rd : T.Reg),
          dsts = ht ▸ (.gpr rd, ()) ∧ T.mach.getGpr s' rd = (ht ▸ rvs).1.setWidth 64)) ∧
      T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
        (killScrAddr (tupDstGprs dsts) saOut) s') post

public theorem tryLoadTrunc_ok {zl : Bool} {G : VCtx} {nv k : Nat} {vh : VariantHint}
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
  change TryLoadTruncGoal host k dsts P c clob isZ z32 scrOut saOut s post
  cases code using OpCode.cases_trunc with
  | other _ hne => exact isNone_ne_some ((regaW62_op_isNone _).2 hne args vh dsts) h
  | trunc m0 n0 =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with
    | imm _ => exact none_ne_some h
    | var x =>
      cases d0 with
      | vec _ => exact none_ne_some h
      | gpr rd =>
        dsimp only [tryLoadTrunc] at h; rega_peelIf hc at h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
        obtain ⟨⟨⟨hm, hn⟩, hnm⟩, _⟩ := hc; revert h
        cases hmd : st.memDefs.find? x with
        | none => exact none_ne_some
        | some p =>
          rcases p with ⟨tm, addr⟩
          cases tm with
          | bool | float _ | pair _ _ => exact none_ne_some
          | bits m' =>
            intro h; dsimp only at h; rega_peelIf hm' at h
            obtain rfl : m' = m0 := Nat.beq_eq.mp hm'
            refine opt_map_tup6_ok h fun hl hiz hz32 => ?_; clear h
            obtain ⟨vx, rfl, hmx⟩ := trel1_var_inv hargs
            obtain ⟨-, hlv0⟩ := hM x (.bits m') addr hmd; obtain ⟨b₁, hb₁, hlv⟩ := hlv0 vx hmx
            have hlvS : loadVal (T.mach.mem s) (.bits n0) b₁.val = some (vx.setWidth n0) :=
              loadVal_bits_truncate (or_assoc.mp hm) (or_assoc.mp hn) hnm
                (loadVal_frame hI.2.2.2.1 hlv)
            have hrd : rd ∉ T.frame.scratch :=
              hdg rd (by rw [tupDstGprs_one]; exact List.mem_singleton_self _)
            dsimp only [OpCode.wp, vals, Arg.val] at hwp
            clear hM hI hargs hdg hm hn hnm hmd hlv0 hlv hmx
            dsimp only [TryLoadTruncGoal]; rw [tupDstGprs_one]
            refine (lowerLoadAddrScr_ok hA hb₁ hrd hlvS hl).conseq fun s' h _ => ?_
            rcases h with ⟨hgr, hzu, hm0, hscr, hsa⟩
            refine ⟨⟨(vx.setWidth n0, ()), hwp, ?_, ?_, ?_⟩, hm0, hscr, hsa⟩
            · cases hze : T.gpr.zeroExtLoad <;>
                simp only [hze, Bool.false_eq_true, ↓reduceIte] at hgr
              · exact .cons hgr .nil
              · exact .cons hgr.toGprHolds .nil
            · intro hz
              refine ⟨.bits n0, rfl, rd, rfl, ?_⟩
              rcases (Bool.or_eq_true _ _).mp (hiz.trans hz) with hze | hzu'
              · simpa [hze] using hgr
              · obtain ⟨h32, hzu''⟩ := (Bool.and_eq_true _ _).mp hzu'
                obtain rfl : n0 = 32 := Nat.beq_eq.mp h32; exact ⟨by decide, hzu hzu'' rfl⟩
            · intro hzu'
              obtain ⟨h32, hzu''⟩ := (Bool.and_eq_true _ _).mp (hz32.trans hzu')
              obtain rfl : n0 = 32 := Nat.beq_eq.mp h32; exact ⟨rfl, rd, rfl, hzu hzu'' rfl⟩

public theorem keep_of_frame {s s' : T.mach.MData} {gs : List T.Reg}
    (hk : T.mach.KeepsGpr s s' (gs ++ T.frame.scratch))
    (hgs : ∀ r ∈ gs, isAllocGpr T.toIsa hints.saved r = true) :
    ∀ r, isMoveGpr T.toIsa hints.saved r = false → T.mach.getGpr s' r = T.mach.getGpr s r := by
  intro r hr; simp only [isMoveGpr, Bool.or_eq_false_iff] at hr; refine hk r fun hm => ?_
  rcases List.mem_append.mp hm with hm | hm
  · simp [hgs r hm] at hr
  · simp [hm] at hr

private theorem tryMulHi_run {zl : Bool} (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved)
    {G : VCtx} {nv k n0 : Nat} {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {m : Mem 64} {a₁ b₁ : Arg Val (.bits n0)} {a b : Arg VNat (.bits n0)}
    {P : Tup Val [.bits n0, .bits n0] → Prop} {c : List T.Directive} {clob : FlagMask}
    {dhi rd : T.Reg} {fn} (isSigned : Bool)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hmh : T.gpr.mulHi? = some fn) (ha : ArgRel G (.bits n0) a₁ a) (hb : ArgRel G (.bits n0) b₁ b)
    (hP : P (a₁.val * b₁.val,
      if isSigned then (BitVec.ofInt (n0 + n0) (a₁.val.toInt * b₁.val.toInt)).extractLsb' n0 n0
      else BitVec.ofNat n0 (a₁.val.toNat * b₁.val.toNat / 2 ^ n0), ()))
    (h0 : (if (isAllocGpr T.toIsa hints.saved rd && isGprTy T.toIsa (.bits n0)) = true then
        tryArg T.toIsa st [] (.bits n0) a fun pa =>
          tryArg T.toIsa st [] (.bits n0) b fun pb =>
            (fn isSigned n0 pa pb rd).map fun x => (x.1, x.2, rd)
       else none) = some (c, clob, dhi))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (kont : ∀ (rvs : Tup Val [.bits n0, .bits n0]) s', P rvs →
      Agree T (Tup.zip rvs (Tup.levels [.bits n0, .bits n0] nv) ++ G) (nv + 2)
        { st with
          regs := (.var (nv + 1), .gpr dhi) ::
            killRegs T.toIsa (dhi :: T.frame.scratch) [] clob st.regs
          zeroExt32 := killZeroExt (dhi :: T.frame.scratch) st.zeroExt32
          flags := killFlags T.toIsa clob st.flags
          scrConsts := []
          scrAddr := none } s' σ →
      MemDefsOk (Tup.zip rvs (Tup.levels [.bits n0, .bits n0] nv) ++ G) m (nv + 2) st.memDefs →
      Inv T hints s₀ ra n Rf m s' σ zl → T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  rega_peelIf hgd at h0; simp only [Bool.and_eq_true] at hgd
  obtain ⟨pa, hka, hpa, -, hpaH⟩ := tryArg_ok hA ha h0
  obtain ⟨pb, hkb, hpb, -, hpbH⟩ := tryArg_ok hA hb hka
  obtain ⟨⟨c0, cl0⟩, hm, he⟩ := Option.map_eq_some_iff.mp hkb
  clear h0 hka hkb; simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, rfl⟩
  have hrd : rd ∉ T.frame.scratch := not_scratch_of_isAllocGpr hsv hgd.1
  have hargsS : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch :=
    fun r hr => (List.mem_append.mp hr).elim (hpa r) (hpb r)
  refine T.gprSpec.mulHi_spec hmh hm hargsS hrd hpaH hpbH hc fun s' hgm hfr => ?_
  obtain ⟨hg, hm'⟩ := hgm
  let lo := a₁.val * b₁.val
  let hi := if isSigned then
      (BitVec.ofInt (n0 + n0) (a₁.val.toInt * b₁.val.toInt)).extractLsb' n0 n0
    else BitVec.ofNat n0 (a₁.val.toNat * b₁.val.toNat / 2 ^ n0)
  let G' : VCtx := ⟨.bits n0, lo, nv⟩ :: ⟨.bits n0, hi, nv + 1⟩ :: G
  have hsubG : ∀ p ∈ G, p ∈ G' := fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
  have hMgrow : MemDefsOk G' m (nv + 2) st.memDefs :=
    hM.grow (Nat.le_add_right nv 2)
      (fun p hp => (zip_levels_mem (ts := [.bits n0, .bits n0]) (rvs := (lo, hi, ())) hp).imp
        id (·.1)) hsubG
  have hK := hA.kill hfr; have hA1 := hK.extend (G' := G') (nv' := nv + 2) (Nat.le_add_right nv 2)
    (fun p hp => (zip_levels_mem (ts := [.bits n0, .bits n0]) (rvs := (lo, hi, ())) hp).imp
      id (·.1))
    (fun p hp => (zip_levels_mem (ts := [.bits n0, .bits n0]) (rvs := (lo, hi, ())) hp).elim
      (fun h => Nat.lt_of_lt_of_le (hA.ctx_lt p h) (Nat.le_add_right nv 2)) (fun h => h.2))
    hsubG
    (ctx_uniq_zip hA.ctx_lt hA.ctx_uniq [.bits n0, .bits n0] (lo, hi, ()) nv (Nat.le_refl _))
    (fun x _ => rfl)
    (fun x w hx hle => absurd (hA.vw_lt x w hx) (Nat.not_lt.mpr hle))
    (fun p hp hle _ => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact id
      rcases List.mem_cons.mp hp with rfl | hp
      · exact id
      · exact absurd (hA.ctx_lt p hp) (Nat.not_lt.mpr hle))
  have hreg : RegLocOk T.mach G' s' (.var (nv + 1)) (.gpr rd) := by
    intro t' v' hm''; rcases List.mem_cons.mp hm'' with hm1 | hm''
    · cases hm1
    rcases List.mem_cons.mp hm'' with hm2 | hmG
    · cases hm2; exact hg
    · exact absurd (hA.ctx_lt _ hmG) (Nat.not_lt.mpr (Nat.le_succ nv))
  have hA2 := hA1.pushRegFresh (rl := .gpr rd) hreg (Nat.lt_succ_self (nv + 1))
    fun y m c1 hsf => Nat.lt_succ_of_lt (hK.subZext_ok y m c1 hsf).1
  have halloc : ∀ r ∈ [rd], isAllocGpr T.toIsa hints.saved r = true :=
    fun _ hr => (List.mem_singleton.mp hr) ▸ hgd.1
  exact kont (lo, hi, ()) s' hP hA2 hMgrow (hI.keep hm' (keep_of_frame hfr.1 halloc))

public theorem tryMulHi_ok {zl : Bool} (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved)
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
  cases code using OpCode.cases_mulw with
  | other _ hne => exact isNone_ne_some (regaW62_mulHi_isNone _ hne args hints nv) h
  | umulw n0 | smulw n0 =>
    cases hmh : T.gpr.mulHi? with
    | none => dsimp only [tryMulHi] at h; rw [hmh] at h; exact none_ne_some h
    | some fn =>
      rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
      cases hargs with | cons ha hb => cases hb with | cons hb _ =>
      dsimp only [tryMulHi] at h; rw [hmh] at h; dsimp only at h; revert h
      cases hd : hints.dest.find? (nv + 1) with
      | none => exact none_ne_some
      | some loc =>
        cases loc with
        | vec _ | flag _ | slot _ _ => exact none_ne_some
        | gpr rd =>
          intro h; dsimp only [OpCode.wp, vals] at hwp
          first
          | exact tryMulHi_run hsv false hA hM hI hmh ha hb hwp h hc kont
          | exact tryMulHi_run hsv true hA hM hI hmh ha hb hwp h hc kont

public theorem tryArg_trunc_ok {G : VCtx} {nv m n : Nat} (hmn : m ≤ n)
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    (hA : Agree T G nv st s σ) {α : Type} {other₁ : Arg Val (.bits n)}
    {other : Arg VNat (.bits n)} {k : PArg T.Reg T.VReg T.Cond (.bits m) → Option α} {res : α}
    (hrel : ArgRel G (.bits n) other₁ other)
    (h : tryArg T.toIsa st [] (.bits m) (truncArgBits m other) k = some res) :
    ∃ pb, k pb = some res ∧ (∀ r ∈ pb.gprs, r ∉ T.frame.scratch) ∧
      T.mach.PArgHolds s (.bits m) pb (other₁.val.truncate m) := by
  cases hrel with
  | imm c =>
    dsimp only [truncArgBits] at h; obtain ⟨pb, hk, hpb, -, hp⟩ :=
      tryArg_ok hA (t := .bits m) (a₁ := .imm (c.truncate m)) (a := .imm (c.truncate m))
        (ArgRel.imm (G := G) (t := .bits m) (c.truncate m)) h
    exact ⟨pb, hk, hpb, hp⟩
  | var hmy =>
    rename_i vy y; dsimp only [truncArgBits] at h; obtain ⟨r, hk, hr, hg⟩ := tryGpr_ok hA h
    obtain ⟨hn, hgw⟩ := hg (.bits n) vy hmy
    refine ⟨.gpr r, hk, by simpa [PArg.gprs] using hr, Nat.le_trans hmn hn, ?_⟩
    change (T.mach.getGpr s r).setWidth m = vy.setWidth m; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hj' : j < n := Nat.lt_of_lt_of_le hj hmn
    simp [hj, ← hgw, hj']

private theorem widenSubZext_evalBits {co : CmpOp} {m : Nat} (hm : m = 8 ∨ m = 16)
    (hco : cmpIsUnsignedOrEq co = true) (vx c2 : BitVec m) (c1 : BitVec 64)
    (hwz : widenSubZextOk co m c1 c2 = true) :
    co.evalBits (vx.setWidth 32 - (c1.truncate m).setWidth 32) (c2.setWidth 32) =
      co.evalBits (vx - c1.truncate m) c2 := by
  have hm32 : m ≤ 32 := by rcases hm with rfl | rfl <;> decide
  have h2lt : 2 ^ m + 2 ^ m ≤ 2 ^ 32 := by rcases hm with rfl | rfl <;> decide
  have h2le : 2 ^ m ≤ 2 ^ 32 := Nat.le_trans (Nat.le_add_right _ _) h2lt
  have hlim : (1 <<< m : Nat) = 2 ^ m := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have toNatW : ∀ x : BitVec m, (x.setWidth 32).toNat = x.toNat := fun x => by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt h2le)]
  have hl32 : (vx.setWidth 32 - (c1.truncate m).setWidth 32).toNat =
      (2 ^ 32 - (c1.truncate m).toNat + vx.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, toNatW, toNatW]
  have hlm : (vx - c1.truncate m).toNat =
      (2 ^ m - (c1.truncate m).toNat + vx.toNat) % 2 ^ m := BitVec.toNat_sub _ _
  have hc2 := toNatW c2
  by_cases hle : (c1.truncate m).toNat ≤ vx.toNat
  · have sub_ge : ∀ {K : Nat}, vx.toNat < K → (c1.truncate m).toNat ≤ K →
        (K - (c1.truncate m).toNat + vx.toNat) % K = vx.toNat - (c1.truncate m).toNat := by
      intro K haK hbK
      have h1 : K - (c1.truncate m).toNat + vx.toNat = K + (vx.toNat - (c1.truncate m).toNat) := by
        calc K - (c1.truncate m).toNat + vx.toNat
            = K - (c1.truncate m).toNat +
                ((c1.truncate m).toNat + (vx.toNat - (c1.truncate m).toNat)) := by
              rw [Nat.add_sub_of_le hle]
          _ = K - (c1.truncate m).toNat + (c1.truncate m).toNat +
                (vx.toNat - (c1.truncate m).toNat) := (Nat.add_assoc _ _ _).symm
          _ = K + (vx.toNat - (c1.truncate m).toNat) := by rw [Nat.sub_add_cancel hbK]
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) haK)]
    have hn32 := hl32.trans (sub_ge (Nat.lt_of_lt_of_le vx.isLt h2le)
      (Nat.le_of_lt (Nat.lt_of_lt_of_le (c1.truncate m).isLt h2le)))
    have hnm := hlm.trans (sub_ge vx.isLt (Nat.le_of_lt (c1.truncate m).isLt))
    have heq : (vx.setWidth 32 - (c1.truncate m).setWidth 32 = c2.setWidth 32) ↔
        (vx - c1.truncate m = c2) :=
      ⟨fun h => BitVec.eq_of_toNat_eq (by rw [hnm, ← hn32, h, hc2]),
       fun h => BitVec.eq_of_toNat_eq (by rw [hn32, hc2, ← hnm, h])⟩
    cases co <;> try (cases hco; done)
    all_goals dsimp only [CmpOp.evalBits]
    all_goals simp only [BitVec.ult, BitVec.ule, Ne, hn32, hnm, hc2, heq]
  · have hlt : vx.toNat < (c1.truncate m).toNat := Nat.lt_of_not_le hle
    have sub_lt : ∀ {K : Nat}, (c1.truncate m).toNat < K →
        (K - (c1.truncate m).toNat + vx.toNat) % K = K - (c1.truncate m).toNat + vx.toNat :=
      fun hbK => Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hlt _) (Nat.sub_add_cancel (Nat.le_of_lt hbK)))
    have hn32 := hl32.trans (sub_lt (Nat.lt_of_lt_of_le (c1.truncate m).isLt h2le))
    have hnm := hlm.trans (sub_lt (c1.truncate m).isLt)
    have hgt32 : (c2.setWidth 32).toNat < (vx.setWidth 32 - (c1.truncate m).setWidth 32).toNat := by
      rw [hc2, hn32]
      exact Nat.lt_of_lt_of_le c2.isLt (Nat.le_trans (Nat.le_sub_of_add_le h2lt)
        (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_of_lt (c1.truncate m).isLt) _)
          (Nat.le_add_right _ _)))
    have mkLt : (c1.truncate m).toNat + c2.toNat < 2 ^ m → c2.toNat < (vx - c1.truncate m).toNat :=
      fun h => hnm ▸ Nat.lt_of_lt_of_le (Nat.lt_sub_of_add_lt (Nat.add_comm _ _ ▸ h))
        (Nat.le_add_right _ _)
    have mkLe : (c1.truncate m).toNat + c2.toNat ≤ 2 ^ m → c2.toNat ≤ (vx - c1.truncate m).toNat :=
      fun h => hnm ▸ Nat.le_trans (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ h))
        (Nat.le_add_right _ _)
    have hne32 : vx.setWidth 32 - (c1.truncate m).setWidth 32 ≠ c2.setWidth 32 :=
      fun h => Nat.ne_of_lt hgt32 (congrArg BitVec.toNat h).symm
    cases co <;> try (cases hco; done)
    · dsimp only [widenSubZextOk] at hwz; rw [hlim] at hwz
      have hnem : vx - c1.truncate m ≠ c2 := fun h =>
        Nat.ne_of_lt (mkLt (Nat.blt_eq.mp hwz)) (congrArg BitVec.toNat h).symm
      dsimp only [CmpOp.evalBits]; simp [hne32, hnem]
    · dsimp only [widenSubZextOk] at hwz; rw [hlim] at hwz
      have hnem : vx - c1.truncate m ≠ c2 := fun h =>
        Nat.ne_of_lt (mkLt (Nat.blt_eq.mp hwz)) (congrArg BitVec.toNat h).symm
      dsimp only [CmpOp.evalBits]; simp [hne32, hnem]
    · dsimp only [widenSubZextOk] at hwz; rw [hlim] at hwz
      dsimp only [CmpOp.evalBits]; simp only [BitVec.ult]
      rw [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hgt32)),
        decide_eq_false (Nat.not_lt.mpr (mkLe (Nat.ble_eq.mp hwz)))]
    · dsimp only [widenSubZextOk] at hwz; rw [hlim] at hwz
      dsimp only [CmpOp.evalBits]; simp only [BitVec.ule]
      rw [decide_eq_false (Nat.not_le.mpr hgt32),
        decide_eq_false (Nat.not_le.mpr (mkLt (Nat.blt_eq.mp hwz)))]
    · dsimp only [widenSubZextOk] at hwz; rw [hlim] at hwz
      dsimp only [CmpOp.evalBits]; simp only [BitVec.ult]
      rw [decide_eq_true hgt32, decide_eq_true (mkLt (Nat.blt_eq.mp hwz))]
    · dsimp only [widenSubZextOk] at hwz; rw [hlim] at hwz
      dsimp only [CmpOp.evalBits]; simp only [BitVec.ule]
      rw [decide_eq_true (Nat.le_of_lt hgt32), decide_eq_true (mkLe (Nat.ble_eq.mp hwz))]

private theorem tryGpr_var_mem {I : Isa} {R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)} {α : Type}
    {y : Nat} {k : I.Reg → Option α} {res : α} (h : tryGpr I R (.var y) k = some res) :
    ∃ r, k r = some res ∧ r ∉ I.frame.scratch ∧
      ∃ p ∈ R, p.1 = .var y ∧ (p.2 = .gpr r ∨ p.2 = .gprZ r) := by
  have matchVar : ∀ {sa' : SymArg}, symArgMatchesGpr sa' (.var y) = true → sa' = .var y := by
    intro sa' hc2
    cases sa' with
    | var x' =>
      dsimp only [symArgMatchesGpr] at hc2
      cases hxy : symArgEq (.var x') (.var y) <;> rw [hxy] at hc2
      · rega_absurd hc2
      · exact symArgEq_eq hxy
    | _ => rega_absurd hc2
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gpr r =>
    dsimp only at hk; rega_peelIf hc at hk; obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
    exact ⟨r, hk, by simpa using hc1, (sa', .gpr r), hmem, matchVar hc2, Or.inl rfl⟩
  | gprZ r =>
    dsimp only at hk; rega_peelIf hc at hk; obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
    exact ⟨r, hk, by simpa using hc1, (sa', .gprZ r), hmem, matchVar hc2, Or.inr rfl⟩
  | vec _ | flag _ => rega_absurd hk

public theorem widenSubZextPair_ok {co : CmpOp} {G : VCtx} {nv m : Nat}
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
  have goEval : ∀ {co' : CmpOp} {y m' : Nat} {vy c2 : BitVec m} {c1 : BitVec 64} {ry : T.Reg},
      cmpIsUnsignedOrEq co' = true → ⟨.bits m, vy, y⟩ ∈ G →
      st.subZext.find? y = some (m', c1) → m' = m → widenSubZextOk co' m c1 c2 = true →
      (∃ p ∈ st.regs, p.1 = .var y ∧ (p.2 = .gpr ry ∨ p.2 = .gprZ ry)) →
      co'.evalBits ((T.mach.getGpr s ry).setWidth 32) (c2.setWidth 32) = co'.evalBits vy c2 := by
    intro co' y m' vy c2 c1 ry hco' hmy hsf heq hwz hmem
    subst heq; obtain ⟨_, hm816, _, vx, hG, hR, -, -⟩ := hA.subZext_ok y m' c1 hsf
    obtain rfl := hG.2 vy hmy; obtain ⟨p', hp', hp1, hp2⟩ := hmem
    rw [(hR p' hp' hp1).1 ry hp2]; exact widenSubZext_evalBits hm816 hco' vx c2 c1 hwz
  cases ha with
  | var hmy =>
    rename_i vy y
    cases hb with
    | var _ => cases h
    | imm c2 =>
      dsimp only [widenSubZextPair] at h; revert h
      cases hsf : st.subZext.find? y with | none => exact none_ne_some | some p =>
      rcases p with ⟨m', c1⟩; intro h; dsimp only at h; rega_peelIf hc at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      obtain ⟨ry, hk, hrs, hmem⟩ := tryGpr_var_mem h; cases hk
      exact ⟨fun _ hr => List.mem_singleton.mp (List.append_nil _ ▸ hr) ▸ hrs,
        (T.mach.getGpr s ry).setWidth 32, c2.setWidth 32, ⟨by decide, rfl⟩, rfl,
        goEval hco hmy hsf hc.1 hc.2 hmem⟩
  | imm c2 =>
    cases hb with
    | imm _ => cases h
    | var hmy =>
      rename_i vy y; dsimp only [widenSubZextPair] at h; revert h
      cases hsf : st.subZext.find? y with | none => exact none_ne_some | some p =>
      rcases p with ⟨m', c1⟩; intro h; dsimp only at h; rega_peelIf hc at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      obtain ⟨ry, hk, hrs, hmem⟩ := tryGpr_var_mem h; cases hk
      have hcos : cmpIsUnsignedOrEq co.swap = true := by cases co <;> first | rfl | cases hco
      refine ⟨fun _ hr => List.mem_singleton.mp hr ▸ hrs, c2.setWidth 32,
        (T.mach.getGpr s ry).setWidth 32, rfl, ⟨by decide, rfl⟩, ?_⟩
      dsimp only [Arg.val]; rw [← CmpOp.swap_evalBits, ← CmpOp.swap_evalBits (a := c2)]
      exact goEval hcos hmy hsf hc.1 hc.2 hmem

public theorem cmpMemAnyRes_with_flags {G : VCtx} {nv k w : Nat} (hw : w ≤ 64)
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
  delta cmpMemRes at hres
  cases hcmo : T.gpr.cmpMemFlagsOut? co pd with
  | none =>
    rw [hcmo] at hres; simp only [Prod.mk.injEq] at hres; rcases hres with ⟨-, -, rfl, rfl⟩
    by_cases hz : T.gpr.zeroExtBoolCmp = true
    · cases pd with
      | flag _ | vec _ =>
        exact hPlain.conseq fun _ h hfr =>
          ⟨h.1, (fun _ _ e => by cases e), hA_fl.kill hfr, hA_flt.kill,
            (fun _ e => by cases e), h.2⟩
      | gpr rd =>
        exact (hZext hz rd rfl).conseq fun _ h hfr =>
          ⟨h.1.toGprHolds, (fun _ _ e => by cases e; exact h.1),
            hA_fl.kill hfr, hA_flt.kill, (fun _ e => by cases e), h.2⟩
    · have hzf : T.gpr.zeroExtBoolCmp = false := Bool.eq_false_iff.mpr hz
      exact hPlain.conseq fun _ h hfr =>
        ⟨h.1, fun hz' => by simp [hzf] at hz',
          hA_fl.kill hfr, hA_flt.kill, (fun _ e => by cases e), h.2⟩
  | some lf =>
    rw [hcmo] at hres; simp only [Prod.mk.injEq] at hres; rcases hres with ⟨-, -, rfl, rfl⟩
    refine (hFlags lf hcmo).conseq fun s' h _ => ?_
    obtain ⟨hd, hfl, hm⟩ := h; have hnz : (T.gpr.zeroExtBoolCmp && (some lf).isNone) = true →
        ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits va vb) :=
      fun hz' => by cases ((Bool.and_eq_true _ _).mp hz').2
    cases lf
    · exact ⟨hd, hnz, ⟨hw, vb, va, hrhsAt, hrhs, hlhsAt, hlhs, by exact hfl⟩, ⟨hsr, hsl⟩,
        (fun cc hcc => by
          cases pd with
          | flag _ | vec _ => cases hcc
          | gpr _ =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hfl hcc
            rw [hfl co.swap cc rfl hcc, CmpOp.swap_evalBits]), hm⟩
    · exact ⟨hd, hnz, ⟨hw, va, vb, hlhsAt, hlhs, hrhsAt, hrhs, by exact hfl⟩, ⟨hsl, hsr⟩,
        (fun cc hcc => by
          cases pd with
          | flag _ | vec _ => cases hcc
          | gpr _ =>
            simp only [↓reduceIte] at hfl hcc
            exact hfl co cc rfl hcc), hm⟩

public theorem cmpMemRes_with_flags {G : VCtx} {nv k w : Nat} (hw : w ≤ 64)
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
    (hreg : ∀ r ∈ a.regs ++ pb.gprs, r ∉ T.frame.scratch) (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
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

public theorem cmpMemZextIdxRes_with_flags {G : VCtx} {nv k w : Nat} (hw : w ≤ 64)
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
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ T.frame.scratch) (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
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
      subst hdr; exact T.gprSpecExt.cmpMemZextIdx_zext hz hcm hrb hri hpb_ns
        (hdg rd (by simp [PDst.gprs])) hvb hvi hlm hpb)
    (fun lf hcmo =>
      T.gprSpecExt.cmpMemZextIdx_flags_spec hcmo hcm hrb hri hpb_ns hdg hvb hvi hlm hpb)

private theorem movZext_widenFr {s s' : T.mach.MData} {rd : T.Reg}
    (hfr : T.mach.Frame T.gpr.condReads s s' [rd] [] FlagMask.none) :
    T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] FlagMask.none :=
  ⟨fun r hr => hfr.1 r (fun h => hr (List.mem_singleton.mp h ▸ List.mem_cons_self ..)),
    hfr.2.1, hfr.2.2⟩

private def MoveZextRes (T : Target) (s : T.mach.MData) {ts : List Ty}
    (dsts : Tup (PDst T.Reg T.VReg T.Cond) ts) (P : Tup Val ts → Prop)
    (c : List T.Directive) (clob : FlagMask) (isZ z32 : Bool) : Prop :=
  ∃ (t0 : Ty) (ht : ts = [t0]) (rd rs : T.Reg) (rv : Val t0),
    dsts = ht ▸ (.gpr rd, ()) ∧ c = T.gpr.mov rd rs ∧ clob = FlagMask.none ∧ isZ = true ∧
    (z32 = true → t0 = .bits 32) ∧ P (ht ▸ (rv, ())) ∧
    AbiGprHolds (T.mach.getGpr s rs) t0 rv

private theorem tryMoveZextOp?_core {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {isZ z32 : Bool}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args) (hwp : code.wp (vals args₁) P)
    (h : tryMoveZextOp? T.toIsa st code args dsts = some (c, clob, isZ, z32)) :
    MoveZextRes T s dsts P c clob isZ z32 := by
  cases code using OpCode.cases_elide with
  | other _ hne => exact isNone_ne_some ((regaW62_op_isNone _).1 hne args false dsts).2 h
  | trunc _ _ | bitcast _ _ _ => exact none_ne_some h
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with | imm _ => exact none_ne_some h | var x =>
    cases d0 with | vec _ => exact none_ne_some h | gpr rd =>
    dsimp only [tryMoveZextOp?] at h; rega_peelIf hgd at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hgd; obtain ⟨⟨⟨hmn, _⟩, hn64⟩, _⟩ := hgd
    refine opt_map_tup4_eq h fun rs hrs hc hcl hiz hz32 => ?_; clear h
    obtain ⟨vx, rfl, hmx⟩ := trel1_var_inv hargs; have habX := (findGprZFor_ok hA hrs).2 _ _ hmx
    dsimp only [OpCode.wp, vals, Arg.val] at hwp
    exact ⟨.bits n, rfl, rd, rs, vx.zeroExtend n, rfl, hc.symm, hcl.symm, hiz.symm,
      fun hz => congrArg Ty.bits (Nat.beq_eq.mp (hz32.trans hz)), hwp, hn64,
      by rw [habX.2, BitVec.zeroExtend_eq_setWidth, setWidth_widen_64 vx hmn]⟩
  | ofBool n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with | imm _ => exact none_ne_some h | var x =>
    cases d0 with | vec _ => exact none_ne_some h | gpr rd =>
    dsimp only [tryMoveZextOp?] at h; rega_peelIf hgd at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hgd; obtain ⟨⟨hn0, hn64⟩, _⟩ := hgd
    refine opt_map_tup4_eq h fun rs hrs hc hcl hiz hz32 => ?_; clear h
    obtain ⟨vb, rfl, hmx⟩ := trel1_var_inv hargs
    have habX := (findGprZFor_ok hA hrs).2 .bool vb hmx
    dsimp only [OpCode.wp, vals, Arg.val] at hwp; have h1lt : 1 < 2 ^ n :=
      Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn0)
    exact ⟨.bits n, rfl, rd, rs, BitVec.ofNat n vb.toNat, rfl, hc.symm, hcl.symm, hiz.symm,
      fun hz => congrArg Ty.bits (Nat.beq_eq.mp (hz32.trans hz)), hwp, hn64, by
        rw [habX]; cases vb <;> apply BitVec.eq_of_toNat_eq <;> simp [Nat.mod_eq_of_lt h1lt]⟩
  | copy t =>
    cases t with
    | bool =>
      rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a with | imm _ => exact none_ne_some h | var x =>
      cases d0 with | vec _ | flag _ => exact none_ne_some h | gpr rd =>
      dsimp only [tryMoveZextOp?] at h; rega_peelIf _ at h
      refine opt_map_tup4_eq h fun rs hrs hc hcl hiz hz32 => ?_; clear h
      obtain ⟨vb, rfl, hmx⟩ := trel1_var_inv hargs; dsimp only [OpCode.wp, vals, Arg.val] at hwp
      exact ⟨.bool, rfl, rd, rs, vb, rfl, hc.symm, hcl.symm, hiz.symm,
        (fun hz => by cases hz32.trans hz), hwp, (findGprZFor_ok hA hrs).2 .bool vb hmx⟩
    | _ => exact none_ne_some h

public theorem tryMoveZextOp?_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {isZ z32 : Bool} (hA : Agree T G nv st s σ)
    (hargs : TRel (ArgRel G) args₁ args) (hwp : code.wp (vals args₁) P)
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
  obtain ⟨t0, rfl, rd, rs, rv, rfl, rfl, rfl, rfl, hz32, hP, habX⟩ :=
    tryMoveZextOp?_core hA hargs hwp h
  refine T.gprSpec.mov_spec hinf fun s' hgm hfr => ?_
  have habR : AbiGprHolds (T.mach.getGpr s' rd) t0 rv := hgm.1.symm ▸ habX
  cases z32
  · refine fin rfl s' ⟨(rv, ()), hP, .cons habR.toGprHolds .nil, ?_⟩ hgm.2
      (by rw [tupDstGprs_one]; exact movZext_widenFr hfr)
    intro _ t0' ht rd' hdr'
    cases (List.cons.inj ht).1; cases hdr'; exact habR
  · obtain rfl := hz32 rfl
    exact fin32 rfl rfl rfl s' rv hP habR.2 hgm.2 (movZext_widenFr hfr)

end Lemmas

public theorem sext_and_eq_zero_iff {m n : Nat} (hmn : m ≤ n) (vu : BitVec m) (c : BitVec n)
    (hc : (c.truncate m).zeroExtend n = c) :
    (vu &&& c.truncate m = 0#m) ↔ (vu.signExtend n &&& c = 0#n) := by
  change (vu &&& c.setWidth m = 0#m) ↔ (vu.signExtend n &&& c = 0#n)
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff]
    by_cases hjm : j < m
    · have hb := congrArg (fun x => x.getLsbD j) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        hjm, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
      rcases hb with hb | hb
      · left; simp only [BitVec.getLsbD_signExtend, hj, hjm, decide_true, Bool.true_and, ↓reduceIte]
        exact hb
      · exact Or.inr hb
    · right; rw [← hc]; simp [BitVec.getLsbD_setWidth, hjm]
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hb := congrArg (fun x => x.getLsbD j) h; have hjn : j < n := Nat.lt_of_lt_of_le hj hmn
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero, hj, hjn, decide_true, Bool.true_and, ↓reduceIte] at hb ⊢; exact hb

public theorem zext_and_eq_zero_iff {m n : Nat} (hmn : m ≤ n) (vu : BitVec m) (ov : BitVec n) :
    (vu &&& ov.truncate m = 0#m) ↔ (vu.zeroExtend n &&& ov = 0#n) := by
  change (vu &&& ov.setWidth m = 0#m) ↔ (vu.setWidth n &&& ov = 0#n)
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj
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
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hb := congrArg (fun x => x.getLsbD j) h; have hjn : j < n := Nat.lt_of_lt_of_le hj hmn
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
      hj, hjn, decide_true, Bool.true_and] at hb ⊢; exact hb

public theorem rmwOp_eval_truncate {m n : Nat} (hmn : m ≤ n) (op : RmwOp)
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
    change (a.zeroExtend n - b).truncate m = a - b.truncate m
    rw [BitVec.sub_eq_add_neg, add_tr, ha, hneg, ← BitVec.sub_eq_add_neg]
  | and =>
    change ((a.zeroExtend n &&& b).truncate m) = a &&& b.truncate m
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      hj, Nat.lt_of_lt_of_le hj hmn, decide_true, Bool.true_and]
  | or =>
    change ((a.zeroExtend n ||| b).truncate m) = a ||| b.truncate m
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      hj, Nat.lt_of_lt_of_le hj hmn, decide_true, Bool.true_and]
  | xor =>
    change ((a.zeroExtend n ^^^ b).truncate m) = a ^^^ b.truncate m
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
      hj, Nat.lt_of_lt_of_le hj hmn, decide_true, Bool.true_and]

end Rega
end LeanQbe.T
