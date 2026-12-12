module

public import LeanQbe.T.RegaLemmas3a
public import LeanQbe.T.RegaLemmas2
import LeanQbe.T.RegaLemmasZero
import LeanQbe.T.RegaProofKit

/-!
# `RegaLemmas` Bitmask & Carry-Add Proofs (`RegaLemmasBitMask`)

Soundness of `trySelectBitMask` (`and $1; neg/sub $1 [; or $1]`) and `tryAddCarry`
(`adcq`/`sbbq` `$0`/`$-1`).
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

private theorem bitMask_val_eq {sw w : Nat} (hsw : isStdBitWidth sw = true)
    (hw : isStdBitWidth w = true) (vx : BitVec w) (v64 : BitVec 64)
    (hvx : v64.setWidth w = vx) (neg caIsNeg1 orOne : Bool) :
    let bit := (if neg then CmpOp.ne else CmpOp.eq).evalBits (vx &&& (1#64).setWidth w) 0#w
    let ca : BitVec sw := if caIsNeg1 then ~~~0#sw else if orOne then 1#sw else 0#sw
    let cb : BitVec sw := if caIsNeg1 then (if orOne then 1#sw else 0#sw) else ~~~0#sw
    let want : BitVec sw := if bit then ca else cb
    let wAnd : Nat := if Nat.beq sw 8 then 8 else 32
    let wOp : Nat := if Nat.beq sw 16 then 32 else sw
    let step1 : BitVec wOp := (v64.setWidth wAnd &&& 1#wAnd).setWidth wOp
    let step2 : BitVec wOp := if caIsNeg1 == neg then -step1 else step1 - 1#wOp
    let step3 : BitVec wOp := if orOne then step2 ||| 1#wOp else step2
    step3.setWidth sw = want := by
  have hsw4 : sw = 8 ∨ sw = 16 ∨ sw = 32 ∨ sw = 64 := by
    simp only [isStdBitWidth, Bool.or_eq_true, Nat.beq_eq] at hsw; omega
  have hw4 : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by
    simp only [isStdBitWidth, Bool.or_eq_true, Nat.beq_eq] at hw; omega
  have hbit0 : (vx &&& (1#64).setWidth w = 0#w) ↔ (v64.getLsbD 0 = false) := by
    subst hvx
    rcases hw4 with rfl | rfl | rfl | rfl <;>
      (constructor <;> intro h
       · have h0 := congrArg (fun bv => bv.getLsbD 0) h; simpa using h0
       · apply BitVec.eq_of_getLsbD_eq; intro i hi
         cases i with
         | zero => simpa using h
         | succ i' => simp [hi])
  dsimp only
  have hbit_eq : ((if neg then CmpOp.ne else CmpOp.eq).evalBits (vx &&& (1#64).setWidth w) 0#w) =
      (if neg then v64.getLsbD 0 else !v64.getLsbD 0) := by
    cases neg <;>
      (dsimp only [CmpOp.evalBits]
       simp only [↓reduceIte, Bool.false_eq_true, ne_eq, hbit0]) <;>
      cases v64.getLsbD 0 <;> decide
  rw [hbit_eq]
  have hlsb : ∀ (m : Nat), 0 < m →
      (v64.setWidth m &&& 1#m) = if v64.getLsbD 0 then 1#m else 0#m := by
    intro m hm
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero =>
      cases h0 : v64.getLsbD 0 <;>
        simp [-BitVec.getLsbD_eq_getElem, h0]
    | succ i' =>
      cases v64.getLsbD 0 <;> simp [hi]
  rcases hsw4 with rfl | rfl | rfl | rfl <;>
    (rw [hlsb _ (by decide)];
     cases v64.getLsbD 0 <;> cases neg <;> cases caIsNeg1 <;> cases orOne <;> decide)

private theorem flagMask_disj_or (r m1 m2 : FlagMask)
    (hdm : FlagMask.disjoint r (m1 ||| m2) = true) :
    FlagMask.disjoint r m1 = true ∧ FlagMask.disjoint r m2 = true := by
  simp only [FlagMask.disjoint, beq_iff_eq] at hdm ⊢
  constructor <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     have h0 := congrArg (fun bv => bv.getLsbD i) hdm
     simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h0 ⊢
     cases hr : r.getLsbD i <;> cases h1 : m1.getLsbD i <;> cases h2 : m2.getLsbD i <;>
       simp_all)

private theorem frame_comp_or {sa sb sc : T.mach.MData} {gC} {m1 m2 : FlagMask}
    (h1 : T.mach.Frame T.gpr.condReads sa sb gC [] m1)
    (h2 : T.mach.Frame T.gpr.condReads sb sc gC [] m2) :
    T.mach.Frame T.gpr.condReads sa sc gC [] (m1 ||| m2) :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr),
   fun v hv => (h2.2.1 v hv).trans (h1.2.1 v hv),
   fun cc hcc => (h2.2.2 cc (flagMask_disj_or _ _ _ hcc).2).trans
     (h1.2.2 cc (flagMask_disj_or _ _ _ hcc).1)⟩

private theorem singleBitIdx?_ok {limit : Nat} {mask : BitVec 64} {lsb : Nat}
    (h : singleBitIdx? limit mask = some lsb) : lsb < limit ∧ mask = 1#64 <<< lsb := by
  dsimp only [singleBitIdx?] at h
  obtain ⟨hp, l1, l2, hl, _⟩ := List.find?_eq_some_iff_append.mp h
  have hmem : lsb ∈ List.range limit := by rw [hl]; simp
  exact ⟨List.mem_range.mp hmem, beq_iff_eq.mp hp⟩

private theorem sbfx1_bitMask_eq {sw w lsb srcLsb : Nat} (hsw : sw = 32 ∨ sw = 64)
    (hw : w ≤ 64) (hlsb_w : lsb < w) (_hsrc_sw : srcLsb < sw)
    (vx : BitVec w) (neg : Bool) (vsrc : BitVec sw)
    (hbit : vsrc.getLsbD srcLsb = vx.getLsbD lsb) :
    let bit := (if neg then CmpOp.ne else CmpOp.eq).evalBits
      (vx &&& ((1#64 <<< lsb).setWidth w)) 0#w
    let ca : BitVec sw := if neg then ~~~0#sw else 0#sw
    let cb : BitVec sw := if neg then 0#sw else ~~~0#sw
    ((vsrc >>> srcLsb).setWidth 1).signExtend sw = (if bit then ca else cb) := by
  have h1bit : ∀ (i : Nat), i < w → ((1#64 <<< lsb).setWidth w).getLsbD i = decide (i = lsb) := by
    intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_shiftLeft]
    have hi64 : i < 64 := by omega
    by_cases hlt : i < lsb
    · simp [hi64, hlt, show i ≠ lsb from by omega]
    · by_cases heq : i = lsb
      · subst heq; simp [hi64]
      · have hgt : 0 < i - lsb := by omega
        cases hd : i - lsb with
        | zero => omega
        | succ _ => simp [hi64, hlt, heq]
  have hzero_iff : (vx &&& ((1#64 <<< lsb).setWidth w) = 0#w) ↔ (vx.getLsbD lsb = false) := by
    constructor
    · intro hz
      have h0 := congrArg (fun bv => bv.getLsbD lsb) hz
      simp only [BitVec.getLsbD_and, h1bit lsb hlsb_w, decide_true, Bool.and_true,
        BitVec.getLsbD_zero] at h0
      exact h0
    · intro hfalse
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, h1bit i hi, BitVec.getLsbD_zero]
      by_cases heq : i = lsb
      · subst heq; simp [hfalse]
      · simp [heq]
  dsimp only
  have hbit_eq :
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (vx &&& ((1#64 <<< lsb).setWidth w)) 0#w) =
        (if neg then vx.getLsbD lsb else !vx.getLsbD lsb) := by
    cases neg <;>
      (dsimp only [CmpOp.evalBits]
       simp only [↓reduceIte, Bool.false_eq_true, ne_eq, hzero_iff]) <;>
      cases vx.getLsbD lsb <;> decide
  rw [hbit_eq]
  have hsw_pos : 0 < sw := by rcases hsw with rfl | rfl <;> decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hi0 : i < 1
  · have h0 : i = 0 := by omega
    subst h0
    simp only [Nat.lt_one_iff.mpr rfl, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true,
      Bool.true_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, hbit]
    cases neg <;> cases vx.getLsbD lsb <;> simp [hsw_pos]
  · simp only [hi0, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth,
      Nat.sub_self, Nat.lt_one_iff.mpr rfl, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, Nat.add_zero, hbit]
    cases neg <;> cases vx.getLsbD lsb <;> simp [hi]

private theorem match_testBitVar_eq {α : Type} {d : Option DefFact}
    {f : Bool → Nat → Nat → BitVec 64 → Option α} {y : α}
    (h : (match d with | some (.testBitVar neg w x mask) => f neg w x mask | _ => none) = some y) :
    ∃ neg w x mask, d = some (.testBitVar neg w x mask) ∧ f neg w x mask = some y := by
  cases d with
  | none => cases h
  | some df => cases df <;> first | exact ⟨_, _, _, _, rfl, h⟩ | cases h

private theorem match_truncVar_eq {α : Type} {d : Option DefFact}
    {f : Nat → Nat → Nat → Option α} {y : α}
    (h : (match d with | some (.truncVar m n u) => f m n u | _ => none) = some y) :
    ∃ m n u, d = some (.truncVar m n u) ∧ f m n u = some y := by
  cases d with
  | none => cases h
  | some df => cases df <;> first | exact ⟨_, _, _, rfl, h⟩ | cases h

private theorem match_shiftLsr_eq {α : Type} {d : Option DefFact}
    {f : Nat → Nat → Nat → Option α} {y : α}
    (h : (match d with | some (.shiftVarImm w .lsr g sh) => f w g sh | _ => none) = some y) :
    ∃ w g sh, d = some (.shiftVarImm w .lsr g sh) ∧ f w g sh = some y := by
  cases d with
  | none => cases h
  | some df =>
    cases df <;> try cases h
    rename_i sk _ _
    cases sk <;> first | exact ⟨_, _, _, rfl, h⟩ | cases h

private theorem trySelectBitMaskSbfx_tag {I : Isa} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {res : List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64)}
    (h : trySelectBitMaskSbfx I st code args dsts = some res) : opTag code = 13 := by
  delta trySelectBitMaskSbfx at h
  cases hbf : I.gpr.bitfield? <;> rw [hbf] at h
  · rega_absurd h
  · revert h; cases code <;> intro h <;> first | rfl | rega_absurd h

private theorem trySelectBitMaskSbfx_ok {G : VCtx} {nv k : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    {scrOut : List (T.Reg × BitVec 64)}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : trySelectBitMaskSbfx T.toIsa st code args dsts = some (c, clob, z32, scrOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (z32 = true → ∃ (ht : ts = [.bits 32]) (rd : T.Reg), dsts = ht ▸ (.gpr rd, ()) ∧
            T.mach.getGpr s' rd = (ht ▸ rvs).1.setWidth 64)) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s') post := by
  cases code using OpCode.cases_select with
  | other _ hne => rw [trySelectBitMaskSbfx_tag h] at hne; cases hne
  | select t =>
  delta trySelectBitMaskSbfx at h
  cases hbf : T.gpr.bitfield? with
  | none => rw [hbf] at h; cases h
  | some bfFn =>
    rw [hbf] at h
    cases t with
    | bool | float _ | pair _ _ => cases h
    | bits sw =>
      rcases args with ⟨ac, aa, ab, ⟨⟩⟩; rcases args₁ with ⟨ac₁, aa₁, ab₁, ⟨⟩⟩
      rcases dsts with ⟨pd, ⟨⟩⟩
      cases ac with | imm _ => cases h | var b =>
      cases aa with | var _ => cases h | imm ca =>
      cases ab with | var _ => cases h | imm cb =>
      cases pd with | vec _ => cases h | gpr rd =>
      rcases hargs with _ | ⟨hac, _ | ⟨haa, _ | ⟨hab, -⟩⟩⟩
      cases ac₁ with | imm _ => cases hac | var vb =>
      cases hac with | var hmb => cases haa with | imm => cases hab with | imm =>
      dsimp only at h
      obtain ⟨hsw_n, ha1⟩ := ite_none_eq h; clear h
      have hsw : sw = 32 ∨ sw = 64 := by
        simp only [Bool.not_eq_false', Bool.or_eq_true, Nat.beq_eq] at hsw_n; exact hsw_n
      have hsw_le : sw ≤ 64 := by rcases hsw with rfl | rfl <;> decide
      obtain ⟨_, ha2⟩ := ite_none_eq ha1; clear ha1
      obtain ⟨caIsNeg1, hmode, h1⟩ := Option.bind_eq_some_iff.mp ha2; clear ha2
      have hcab_eq : ca = (if caIsNeg1 then ~~~0#sw else 0#sw) ∧
          cb = (if caIsNeg1 then 0#sw else ~~~0#sw) := by
        cases hm1 : (ca == ~~~0#sw && cb == 0#sw)
        · rw [hm1] at hmode
          cases hm2 : (ca == 0#sw && cb == ~~~0#sw)
          · rw [hm2] at hmode; cases hmode
          · rw [hm2] at hmode; cases hmode
            rcases Bool.and_eq_true_iff.mp hm2 with ⟨ha1, hb1⟩
            exact ⟨beq_iff_eq.mp ha1, beq_iff_eq.mp hb1⟩
        · rw [hm1] at hmode; cases hmode
          rcases Bool.and_eq_true_iff.mp hm1 with ⟨ha1, hb1⟩
          exact ⟨beq_iff_eq.mp ha1, beq_iff_eq.mp hb1⟩
      obtain ⟨neg, w, x, mask, hdef, h1⟩ := match_testBitVar_eq h1
      obtain ⟨hwn_n, h1a⟩ := ite_not_none_eq h1; clear h1
      have hcn : caIsNeg1 = neg := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hwn_n).2
      subst hcn
      obtain ⟨lsb, hbitIdx, h2⟩ := Option.bind_eq_some_iff.mp h1a; clear h1a
      obtain ⟨hlsb_min, rfl⟩ := singleBitIdx?_ok hbitIdx
      have hlsb_w : lsb < w := Nat.lt_of_lt_of_le hlsb_min (Nat.min_le_left _ _)
      have hlsb_sw : lsb < sw := Nat.lt_of_lt_of_le hlsb_min (Nat.min_le_right _ _)
      obtain ⟨hw_le, hfun⟩ := hA.defs b _ hdef
      obtain ⟨vx, hmx, hbv⟩ := hfun _ hmb
      have hrd_sc : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
      simp only [OpCode.wp_select, vals, Arg.val] at hwp
      rw [hbv, hcab_eq.1, hcab_eq.2] at hwp
      rcases orElse_eq_some h2 with hfold0 | hdir
      · obtain ⟨h64_32, hfold1⟩ := ite_else_none_eq hfold0; clear hfold0
        have ⟨hsw64, hw32⟩ : sw = 64 ∧ w = 32 := by
          simpa [Bool.and_eq_true, Nat.beq_eq] using h64_32
        subst hsw64 hw32
        obtain ⟨m', n', u, hdx, hfold1⟩ := match_truncVar_eq hfold1
        obtain ⟨hmn64, hfold2⟩ := ite_else_none_eq hfold1; clear hfold1
        have ⟨hm64, hn32⟩ : m' = 64 ∧ n' = 32 := by
          simpa [Bool.and_eq_true, Nat.beq_eq] using hmn64
        subst hm64 hn32
        obtain ⟨w'', g, sh, hdu, hfold2⟩ := match_shiftLsr_eq hfold2
        obtain ⟨hwsh64, hfold⟩ := ite_else_none_eq hfold2; clear hfold2
        have ⟨hw64, hsh64⟩ : w'' = 64 ∧ sh + lsb < 64 := by
          simpa [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] using hwsh64
        subst hw64
        obtain ⟨rg, hrg_find, hfold⟩ := Option.bind_eq_some_iff.mp hfold
        obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hfold
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hrg_sc, hrg_g⟩ := findGprFor_ok hA hrg_find
        obtain ⟨vu, hmu, hvuEq⟩ := (hA.defs x _ hdx).2.2.2 vx hmx
        obtain ⟨vg, hmg, hvgEq⟩ := (hA.defs u _ hdu).2.2 vu hmu
        have hgg := hrg_g (.bits 64) vg hmg
        have hbitEq : vg.getLsbD (sh + lsb) = vx.getLsbD lsb := by
          rw [hvuEq, hvgEq]; dsimp only [AluShift.eval, BitVec.truncate]
          simp [hlsb_w, BitVec.getLsbD_ushiftRight, Nat.add_comm sh lsb]
        have hval := sbfx1_bitMask_eq (Or.inr rfl) (by decide) hlsb_w hsh64 vx caIsNeg1 vg hbitEq
        refine (T.gprSpec.bitfield_spec hbf hcall hrg_sc hrd_sc hgg).conseq
          fun s' ⟨hg', _, hm'⟩ _ => ?_
        dsimp only [BitfieldOp.eval] at hg'
        rw [hval] at hg'
        exact ⟨⟨(_, ()), hwp, .cons hg' .nil, fun hz => by cases hz⟩, hm', scrOk_nil _ _ _⟩
      · obtain ⟨rx, hrx_find, hdir⟩ := Option.bind_eq_some_iff.mp hdir
        obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hdir
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hrx_sc, hrx_g⟩ := findGprFor_ok hA hrx_find
        have hvx : (T.mach.getGpr s rx).setWidth w = vx := (hrx_g (.bits w) vx hmx).2
        let vsrc : BitVec sw := (T.mach.getGpr s rx).setWidth sw
        have hsrcH : GprHolds (T.mach.getGpr s rx) (.bits sw) vsrc := ⟨hsw_le, rfl⟩
        have hbitEq : vsrc.getLsbD lsb = vx.getLsbD lsb := by
          rw [← hvx]; dsimp only [vsrc]; simp [hlsb_sw, hlsb_w]
        have hval := sbfx1_bitMask_eq hsw hw_le hlsb_w hlsb_sw vx caIsNeg1 vsrc hbitEq
        refine (T.gprSpec.bitfield_spec hbf hcall hrx_sc hrd_sc hsrcH).conseq
          fun s' ⟨hg', hz32', hm'⟩ _ => ?_
        dsimp only [BitfieldOp.eval] at hg' hz32'
        rw [hval] at hg' hz32'
        refine ⟨⟨(_, ()), hwp, .cons hg' .nil, fun hz => ?_⟩, hm', scrOk_nil _ _ _⟩
        obtain ⟨hw32, hzu⟩ := Bool.and_eq_true_iff.mp hz
        obtain rfl := Nat.beq_eq.mp hw32
        exact ⟨rfl, rd, rfl, hz32' rfl hzu⟩

private theorem selectBitMask_step2 {k sw wOp : Nat} (hwOp : wOp = if Nat.beq sw 16 then 32 else sw)
    {opScr : List (T.Reg × BitVec 64) → {sig ts : List Ty} → OpCode sig ts →
      Tup (PArg T.Reg T.VReg T.Cond) sig → Tup (PDst T.Reg T.VReg T.Cond) ts → VariantHint →
      Option (List T.Directive × FlagMask × List (T.Reg × BitVec 64))}
    {rd : T.Reg} {c2 : List T.Directive} {cl2 : FlagMask}
    {scr1 scr2 : List (T.Reg × BitVec 64)} {s1 : T.mach.MData} {wantNeg : Bool}
    (hop : T.gpr.opScr? = some opScr) (hrd_sc : rd ∉ T.frame.scratch)
    (hscr1 : ScrOk T.mach T.frame.scratch scr1 s1)
    {v1 : BitVec wOp} (hs1_rd : GprHolds (T.mach.getGpr s1 rd) (.bits wOp) v1)
    (h2 : (if wantNeg then
        opScr scr1 (.neg (.bits wOp)) (.gpr rd, ()) (.gpr rd, ()) .default
      else
        opScr scr1 (.sub (.bits wOp)) (.gpr rd, .imm 1#wOp, ()) (.gpr rd, ()) .default) =
      some (c2, cl2, scr2)) :
    let v2 : BitVec wOp := if wantNeg then -v1 else v1 - 1#wOp
    T.mach.FallsTo T.gpr.condReads host k c2 (rd :: T.frame.scratch) [] cl2 s1
      (fun s2 => GprHolds (T.mach.getGpr s2 rd) (.bits wOp) v2 ∧
        (sw = 32 → (if wantNeg then
            T.gpr.zeroExtOp (.neg (.bits 32)) (.gpr rd, ()) (.gpr rd, ())
          else
            T.gpr.zeroExtOp (.sub (.bits 32)) (.gpr rd, .imm 1#32, ()) (.gpr rd, ())) = true →
          T.mach.getGpr s2 rd = (v2.setWidth 64)) ∧
        T.mach.mem s2 = T.mach.mem s1 ∧ ScrOk T.mach T.frame.scratch scr2 s2) post := by
  cases wantNeg with
  | true =>
    dsimp only at h2 ⊢
    have hwp2 : (OpCode.neg (.bits wOp)).wp (v1, ()) (fun r => r = (-v1, ())) := rfl
    have hf2 := T.gprSpec.opScr_spec (h := host) (k := k) (post := post) hop h2
      (by simpa [tupArgGprs] using hrd_sc) (by simpa [tupDstGprs] using hrd_sc)
      hscr1 (.cons hs1_rd .nil) hwp2
    simp only [tupDstGprs, tupFlatMap, PDst.gprs, List.append_nil] at hf2
    refine hf2.conseq fun s2 ⟨⟨⟨rv2, ⟨⟩⟩, hp2, htr2, hz2, _⟩, hm2, hsc2⟩ _ => ?_
    cases htr2 with | cons hdh _ =>
    cases hp2
    exact ⟨hdh, fun h32 hze => by
      subst h32; have hw32 : wOp = 32 := hwOp; subst hw32
      exact (hz2 (ht := rfl) rfl hze).2, hm2, hsc2⟩
  | false =>
    dsimp only at h2 ⊢
    have hwp2 : (OpCode.sub (.bits wOp)).wp (v1, 1#wOp, ()) (fun r => r = (v1 - 1#wOp, ())) := rfl
    have hf2 := T.gprSpec.opScr_spec (h := host) (k := k) (post := post) hop h2
      (by simpa [tupArgGprs] using hrd_sc) (by simpa [tupDstGprs] using hrd_sc)
      hscr1 (.cons hs1_rd (.cons rfl .nil)) hwp2
    simp only [tupDstGprs, tupFlatMap, PDst.gprs, List.append_nil] at hf2
    refine hf2.conseq fun s2 ⟨⟨⟨rv2, ⟨⟩⟩, hp2, htr2, hz2, _⟩, hm2, hsc2⟩ _ => ?_
    cases htr2 with | cons hdh _ =>
    cases hp2
    exact ⟨hdh, fun h32 hze => by
      subst h32; have hw32 : wOp = 32 := hwOp; subst hw32
      exact (hz2 (ht := rfl) rfl hze).2, hm2, hsc2⟩

private theorem selectBitMask_body_ok {G : VCtx} {nv k sw b : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {vb caIsNeg1 orOne neg : Bool} {w x : Nat} {mask : BitVec 64}
    {ca cb : BitVec sw} {rd rx : T.Reg}
    {P : Tup Val [.bits sw] → Prop} {c c1 c2 : List T.Directive} {clob cl1 cl2 : FlagMask}
    {z32 : Bool} {scrOut scr1 scr2 : List (T.Reg × BitVec 64)}
    {opScr : List (T.Reg × BitVec 64) → {sig ts : List Ty} → OpCode sig ts →
      Tup (PArg T.Reg T.VReg T.Cond) sig → Tup (PDst T.Reg T.VReg T.Cond) ts → VariantHint →
      Option (List T.Directive × FlagMask × List (T.Reg × BitVec 64))}
    (hA : Agree T G nv st s σ) (hop : T.gpr.opScr? = some opScr)
    (hmb : ⟨.bool, vb, b⟩ ∈ G) (hrd_sc : rd ∉ T.frame.scratch)
    (hP_sel : P (if vb then ca else cb, ()))
    (hsw : isStdBitWidth sw = true)
    (hmode : (if ca == ~~~0#sw && cb == 0#sw then some (true, false)
      else if ca == 0#sw && cb == ~~~0#sw then some (false, false)
      else if ca == ~~~0#sw && cb == 1#sw then some (true, true)
      else if ca == 1#sw && cb == ~~~0#sw then some (false, true)
      else none) = some (caIsNeg1, orOne))
    (hdef : st.defs.find? b = some (.testBitVar neg w x mask))
    (hwm_n : (isStdBitWidth w && mask == 1#64) = true)
    (hrx_find : findGprFor T.toIsa true st.regs (.var x) = some rx)
    (hz64_n : (Nat.beq sw 64 &&
      !T.gpr.zeroExtOp (.and (.bits 32)) (.gpr rx, .imm 1#32, ()) (.gpr rd, ())) = false)
    (h1 : opScr st.scrConsts (.and (.bits (if Nat.beq sw 8 then 8 else 32)))
      (.gpr rx, .imm 1#(if Nat.beq sw 8 then 8 else 32), ()) (.gpr rd, ()) .default =
      some (c1, cl1, scr1))
    (h2 : (if caIsNeg1 == neg then
        opScr scr1 (.neg (.bits (if Nat.beq sw 16 then 32 else sw))) (.gpr rd, ()) (.gpr rd, ())
          .default
      else
        opScr scr1 (.sub (.bits (if Nat.beq sw 16 then 32 else sw)))
          (.gpr rd, .imm 1#(if Nat.beq sw 16 then 32 else sw), ()) (.gpr rd, ()) .default) =
      some (c2, cl2, scr2))
    (htail : (if orOne then
        (opScr scr2 (.or (.bits (if Nat.beq sw 16 then 32 else sw)))
          (.gpr rd, .imm 1#(if Nat.beq sw 16 then 32 else sw), ()) (.gpr rd, ()) .default).map
          fun (c3, cl3, scr3) =>
            let z32 := Nat.beq sw 32 &&
              T.gpr.zeroExtOp (.or (.bits 32)) (.gpr rd, .imm 1#32, ()) (.gpr rd, ())
            (c1 ++ c2 ++ c3, cl1 ||| cl2 ||| cl3, z32, scr3)
      else
        let z32 := Nat.beq sw 32 &&
          (if caIsNeg1 == neg then
             T.gpr.zeroExtOp (.neg (.bits 32)) (.gpr rd, ()) (.gpr rd, ())
           else
             T.gpr.zeroExtOp (.sub (.bits 32)) (.gpr rd, .imm 1#32, ()) (.gpr rd, ()))
        some (c1 ++ c2, cl1 ||| cl2, z32, scr2)) = some (c, clob, z32, scrOut)) :
    T.mach.FallsTo T.gpr.condReads host k c
      (tupDstGprs (V := T.VReg) (C := T.Cond) (ts := [.bits sw]) (.gpr rd, ()) ++ T.frame.scratch)
      [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') (.gpr rd, ()) rvs ∧
          (z32 = true → ∃ (ht : [Ty.bits sw] = [.bits 32]) (rd' : T.Reg),
            @Eq (Tup (PDst T.Reg T.VReg T.Cond) [.bits sw]) (.gpr rd, ()) (ht ▸ (.gpr rd', ())) ∧
            T.mach.getGpr s' rd' = (ht ▸ rvs).1.setWidth 64)) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s') post := by
  have hsw4 : sw = 8 ∨ sw = 16 ∨ sw = 32 ∨ sw = 64 := by
    simp only [isStdBitWidth, Bool.or_eq_true, Nat.beq_eq] at hsw; omega
  have hsw_le : sw ≤ 64 := by rcases hsw4 with rfl | rfl | rfl | rfl <;> decide
  have hcab_eq : ca = (if caIsNeg1 then ~~~0#sw else if orOne then 1#sw else 0#sw) ∧
      cb = (if caIsNeg1 then (if orOne then 1#sw else 0#sw) else ~~~0#sw) := by
    cases hm1 : (ca == ~~~0#sw && cb == 0#sw)
    · rw [hm1] at hmode
      cases hm2 : (ca == 0#sw && cb == ~~~0#sw)
      · rw [hm2] at hmode
        cases hm3 : (ca == ~~~0#sw && cb == 1#sw)
        · rw [hm3] at hmode
          cases hm4 : (ca == 1#sw && cb == ~~~0#sw)
          · rw [hm4] at hmode; cases hmode
          · rw [hm4] at hmode; cases hmode
            rcases Bool.and_eq_true_iff.mp hm4 with ⟨h1, h2⟩
            exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
        · rw [hm3] at hmode; cases hmode
          rcases Bool.and_eq_true_iff.mp hm3 with ⟨h1, h2⟩
          exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
      · rw [hm2] at hmode; cases hmode
        rcases Bool.and_eq_true_iff.mp hm2 with ⟨h1, h2⟩
        exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
    · rw [hm1] at hmode; cases hmode
      rcases Bool.and_eq_true_iff.mp hm1 with ⟨h1, h2⟩
      exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
  have ⟨hw_std, hmask1⟩ : isStdBitWidth w = true ∧ mask = 1#64 := by
    rcases Bool.and_eq_true_iff.mp hwm_n with ⟨h1, h2⟩
    exact ⟨h1, beq_iff_eq.mp h2⟩
  subst hmask1
  obtain ⟨hrx_sc, hrx_g⟩ := findGprFor_ok hA hrx_find
  obtain ⟨_, hfun⟩ := hA.defs b _ hdef
  obtain ⟨vx, hmx, hbv⟩ := hfun _ hmb
  have hvx : (T.mach.getGpr s rx).setWidth w = vx := (hrx_g (.bits w) vx hmx).2
  have hz64 : sw = 64 →
      T.gpr.zeroExtOp (.and (.bits 32)) (.gpr rx, .imm 1#32, ()) (.gpr rd, ()) = true := by
    intro h64; subst h64
    rcases Bool.and_eq_false_iff.mp hz64_n with h1 | h2
    · cases h1
    · exact Eq.mp (Bool.not_eq_false' _) h2
  let wAnd : Nat := if Nat.beq sw 8 then 8 else 32
  let wOp : Nat := if Nat.beq sw 16 then 32 else sw
  have hwAnd_le : wAnd ≤ 64 := by dsimp only [wAnd]; cases Nat.beq sw 8 <;> decide
  have hwOp_le : wOp ≤ 64 := by
    dsimp only [wOp]; rcases hsw4 with rfl | rfl | rfl | rfl <;> decide
  have hwle_sw : sw ≤ wOp := by
    dsimp only [wOp]; rcases hsw4 with rfl | rfl | rfl | rfl <;> decide
  have hwant_eq := bitMask_val_eq hsw hw_std vx (T.mach.getGpr s rx) hvx neg caIsNeg1 orOne
  dsimp only at hwant_eq
  rw [← hcab_eq.1, ← hcab_eq.2, ← hbv] at hwant_eq; clear hcab_eq hbv
  have hstep1_wp : (OpCode.and (.bits wAnd)).wp
      ((T.mach.getGpr s rx).setWidth wAnd, 1#wAnd, ())
      (fun r => r = ((T.mach.getGpr s rx).setWidth wAnd &&& 1#wAnd, ())) := rfl
  have hstep1 := T.gprSpec.opScr_spec (h := host) (k := k) (post := post) hop h1
    (by simpa [tupArgGprs] using hrx_sc) (by simpa [tupDstGprs] using hrd_sc) hA.scrConsts_ok
    (.cons ⟨hwAnd_le, rfl⟩ (.cons rfl .nil)) hstep1_wp
  simp only [tupDstGprs, tupFlatMap, PDst.gprs, List.append_nil] at hstep1
  clear h1 hstep1_wp
  intro hc hkont
  have hstep1_run : c1.IsInfixAt (T.mach.prog host) k →
      (∀ s1, GprHolds (T.mach.getGpr s1 rd) (.bits wOp)
          (((T.mach.getGpr s rx).setWidth wAnd &&& 1#wAnd).setWidth wOp) →
        T.mach.mem s1 = T.mach.mem s → ScrOk T.mach T.frame.scratch scr1 s1 →
        T.mach.Frame T.gpr.condReads s s1 (rd :: T.frame.scratch) [] cl1 →
        T.mach.Run host (k + c1.length) s1 post) →
      T.mach.Run host k s post := fun hc1 k1 =>
    hstep1 hc1 fun s1 ⟨⟨⟨rv1, ⟨⟩⟩, hp1, htr1, hz1, _⟩, hm1, hsc1⟩ hfr1 => by
      cases htr1 with | cons hdh1 _ =>
      cases hp1
      refine k1 s1 ⟨hwOp_le, ?_⟩ hm1 hsc1 hfr1
      rcases hsw4 with rfl | rfl | rfl | rfl
      · exact hdh1.2
      · exact hdh1.2
      · exact hdh1.2
      · have hab1 := (hz1 (ht := rfl) rfl (hz64 rfl)).2
        dsimp only [wOp, wAnd] at hab1 ⊢; simpa using hab1
  cases orOne with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htail
    rcases htail with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hc1, hc2⟩ := List.IsInfixAt.append hc
    refine hstep1_run hc1 fun s1 hs1_rd hm1 hscr1 hfr1 => ?_
    refine selectBitMask_step2 (wOp := wOp) rfl hop hrd_sc hscr1 hs1_rd h2 hc2
      fun s2 ⟨hdh2, hz2, hm2, hsc2⟩ hfr2 => ?_
    have hres2 : (T.mach.getGpr s2 rd).setWidth sw = if vb then ca else cb := by
      rw [← BitVec.setWidth_setWidth_of_le (T.mach.getGpr s2 rd) hwle_sw, hdh2.2]; exact hwant_eq
    rw [show k + c1.length + c2.length = k + (c1 ++ c2).length by
      simp [List.length_append, Nat.add_assoc]]
    refine hkont s2 ⟨⟨(if vb then ca else cb, ()), hP_sel, .cons ⟨hsw_le, hres2⟩ .nil,
      fun hz => ?_⟩, hm2.trans hm1, hsc2⟩ (by simpa [tupDstGprs] using frame_comp_or hfr1 hfr2)
    obtain ⟨hsw32, hze⟩ := Bool.and_eq_true _ _ |>.mp hz
    obtain rfl : sw = 32 := Nat.beq_eq.mp hsw32
    exact ⟨rfl, rd, rfl, by rw [hz2 rfl hze, ← hwant_eq]; rfl⟩
  | true =>
    simp only [↓reduceIte] at htail
    obtain ⟨⟨c3, cl3, scr3⟩, h3, hmk⟩ := Option.map_eq_some_iff.mp htail; clear htail
    simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hc12, hc3⟩ := List.IsInfixAt.append hc
    obtain ⟨hc1, hc2⟩ := List.IsInfixAt.append hc12
    refine hstep1_run hc1 fun s1 hs1_rd hm1 hscr1 hfr1 => ?_
    refine selectBitMask_step2 (wOp := wOp) rfl hop hrd_sc hscr1 hs1_rd h2 hc2
      fun s2 ⟨hdh2, _, hm2, hsc2⟩ hfr2 => ?_
    let v2 : BitVec wOp :=
      if caIsNeg1 == neg then
        -((T.mach.getGpr s rx).setWidth wAnd &&& 1#wAnd).setWidth wOp
      else
        ((T.mach.getGpr s rx).setWidth wAnd &&& 1#wAnd).setWidth wOp - 1#wOp
    have hwp3 : (OpCode.or (.bits wOp)).wp (v2, 1#wOp, ()) (fun r => r = (v2 ||| 1#wOp, ())) := rfl
    have hf3 := T.gprSpec.opScr_spec (h := host) (k := k + c1.length + c2.length) (post := post)
      hop h3 (by simpa [tupArgGprs] using hrd_sc) (by simpa [tupDstGprs] using hrd_sc)
      hsc2 (.cons hdh2 (.cons rfl .nil)) hwp3
    simp only [tupDstGprs, tupFlatMap, PDst.gprs, List.append_nil] at hf3
    refine hf3 (by simpa [List.length_append, Nat.add_assoc] using hc3)
      fun s3 ⟨⟨⟨rv3, ⟨⟩⟩, hp3, htr3, hz3, _⟩, hm3, hsc3⟩ hfr3 => ?_
    cases htr3 with | cons hdh3 _ =>
    cases hp3
    have hres3 : (T.mach.getGpr s3 rd).setWidth sw = if vb then ca else cb := by
      rw [← BitVec.setWidth_setWidth_of_le (T.mach.getGpr s3 rd) hwle_sw, hdh3.2]; exact hwant_eq
    rw [show k + c1.length + c2.length + c3.length = k + (c1 ++ c2 ++ c3).length by
      simp [List.length_append, Nat.add_assoc]]
    refine hkont s3 ⟨⟨(if vb then ca else cb, ()), hP_sel, .cons ⟨hsw_le, hres3⟩ .nil,
      fun hz => ?_⟩, hm3.trans (hm2.trans hm1), hsc3⟩
      (by simpa [tupDstGprs] using frame_comp_or (frame_comp_or hfr1 hfr2) hfr3)
    obtain ⟨hsw32, hze⟩ := Bool.and_eq_true _ _ |>.mp hz
    obtain rfl : sw = 32 := Nat.beq_eq.mp hsw32
    exact ⟨rfl, rd, rfl, by rw [(hz3 (ht := rfl) rfl hze).2, ← hwant_eq]; rfl⟩

private theorem trySelectBitMask_tag {I : Isa} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {res : List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64)}
    (h : trySelectBitMask I st code args dsts = some res) : opTag code = 13 := by
  delta trySelectBitMask at h
  rcases orElse_eq_some h with hsbfx | hrest
  · exact trySelectBitMaskSbfx_tag hsbfx
  · obtain ⟨_, h0⟩ := ite_none_eq hrest
    cases hop : I.gpr.opScr? <;> rw [hop] at h0
    · rega_absurd h0
    · revert h0; cases code <;> intro h0 <;>
        first | rfl | rega_absurd h0

public theorem trySelectBitMask_ok {G : VCtx} {nv k : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    {scrOut : List (T.Reg × BitVec 64)}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : trySelectBitMask T.toIsa st code args dsts = some (c, clob, z32, scrOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (z32 = true → ∃ (ht : ts = [.bits 32]) (rd : T.Reg), dsts = ht ▸ (.gpr rd, ()) ∧
            T.mach.getGpr s' rd = (ht ▸ rvs).1.setWidth 64)) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s') post := by
  cases code using OpCode.cases_select with
  | other _ hne => rw [trySelectBitMask_tag h] at hne; cases hne
  | select t =>
  delta trySelectBitMask at h
  rcases orElse_eq_some h with hsbfx | hrest
  · exact trySelectBitMaskSbfx_ok hA hargs hdg hwp hsbfx
  obtain ⟨_, h0⟩ := ite_none_eq hrest; clear hrest
  cases hop : T.gpr.opScr? with
  | none => rw [hop] at h0; cases h0
  | some opScr =>
    rw [hop] at h0
    cases t with
    | bits sw =>
      rcases args with ⟨ac, aa, ab, ⟨⟩⟩; rcases args₁ with ⟨ac₁, aa₁, ab₁, ⟨⟩⟩
      rcases dsts with ⟨pd, ⟨⟩⟩
      cases ac with | imm _ => cases h0 | var b =>
      cases aa with | var _ => cases h0 | imm ca =>
      cases ab with | var _ => cases h0 | imm cb =>
      cases pd with | vec _ => cases h0 | gpr rd =>
      rcases hargs with _ | ⟨hac, _ | ⟨haa, _ | ⟨hab, -⟩⟩⟩
      cases ac₁ with | imm _ => cases hac | var vb =>
      cases hac with | var hmb => cases haa with | imm => cases hab with | imm =>
      dsimp only at h0
      obtain ⟨hsw, ha1⟩ := ite_not_none_eq h0; clear h0
      obtain ⟨_, ha2⟩ := ite_none_eq ha1; clear ha1
      obtain ⟨⟨caIsNeg1, orOne⟩, hmode, ha3⟩ := Option.bind_eq_some_iff.mp ha2; clear ha2
      obtain ⟨neg, w, x, mask, hdef, ha3⟩ := match_testBitVar_eq ha3
      obtain ⟨hwm_n, ha4⟩ := ite_not_none_eq ha3; clear ha3
      obtain ⟨rx, hrx_find, ha5⟩ := Option.bind_eq_some_iff.mp ha4; clear ha4
      obtain ⟨hz64_n, ha6⟩ := ite_none_eq ha5; clear ha5
      obtain ⟨⟨c1, cl1, scr1⟩, h1, ha7⟩ := Option.bind_eq_some_iff.mp ha6; clear ha6
      obtain ⟨⟨c2, cl2, scr2⟩, h2, htail⟩ := Option.bind_eq_some_iff.mp ha7; clear ha7
      exact selectBitMask_body_ok hA hop hmb (hdg rd (by simp [tupDstGprs])) hwp hsw hmode hdef
        hwm_n hrx_find hz64_n h1 h2 htail
    | _ => cases h0

private theorem addCarry_arith (isSub useCarry vb : Bool) (vx : BitVec 64) :
    let vu : BitVec 64 := BitVec.ofNat 64 vb.toNat
    (if isSub == useCarry then
      vx - (if useCarry then 0#64 else ~~~0#64) -
        BitVec.ofNat 64 (if useCarry then vb else !vb).toNat
    else
      vx + (if useCarry then 0#64 else ~~~0#64) +
        BitVec.ofNat 64 (if useCarry then vb else !vb).toNat) =
      (if isSub then vx - vu else vx + vu) := by
  have hnot0 : (~~~0#64 : BitVec 64) = -1#64 := rfl
  cases isSub <;> cases useCarry <;> cases vb <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      beq_self_eq_true, Bool.toNat_true, Bool.toNat_false,
      show (false == true) = false from rfl, show (true == false) = false from rfl]
  · rw [hnot0, BitVec.sub_neg, BitVec.add_sub_cancel, BitVec.add_zero]
  · rw [hnot0, BitVec.sub_neg, BitVec.sub_zero]
  · rw [BitVec.add_zero]
  · rw [BitVec.add_zero]
  · rw [hnot0, ← BitVec.sub_eq_add_neg, BitVec.sub_add_cancel, BitVec.sub_zero]
  · rw [hnot0, BitVec.add_zero, ← BitVec.sub_eq_add_neg]
  · rw [BitVec.sub_zero]
  · rw [BitVec.sub_zero]

private theorem tryAddCarry_run_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {c : List T.Directive} {clob : FlagMask}
    (hA : Agree T G nv st s σ) (P64 : Tup Val [.bits 64] → Prop) (isSub : Bool)
    (x u : Nat) (rd : T.Reg) (vx vu : BitVec 64)
    (hmx : ⟨.bits 64, vx, x⟩ ∈ G) (hmu : ⟨.bits 64, vu, u⟩ ∈ G)
    (hrd_sc : rd ∉ T.frame.scratch) (hP : P64 (if isSub then vx - vu else vx + vu, ()))
    (hh0 : (if st.regs.any (fun (sa, _) => symArgEq sa (.var u)) then none
      else match st.defs.find? u with
        | some (.ofBoolVar 64 b) =>
          (findGprFor T.toIsa true st.regs (.var x)).bind fun rx =>
            (T.gpr.condOfCmp? .ult).bind fun cUlt =>
              (T.gpr.condOfCmp? .uge).bind fun cUge =>
                let cf? : Option (Bool × T.Cond) :=
                  if st.regs.any (fun (sa, rl) => symArgEq sa (.var b) && regLocEq rl (.flag cUlt))
                  then some (true, cUlt)
                  else if st.regs.any
                      (fun (sa, rl) => symArgEq sa (.var b) && regLocEq rl (.flag cUge))
                  then some (false, T.gpr.negCond cUge)
                  else none
                cf?.bind fun (useCarry, cFlag) =>
                  let useSubb : Bool := isSub == useCarry
                  let immVal : BitVec 64 := if useCarry then 0#64 else ~~~0#64
                  if useSubb then
                    T.gpr.op (.subb 64) (.gpr rx, .imm immVal, .flag cFlag, ())
                      (.gpr rd, .flag cFlag, ()) .default
                  else
                    T.gpr.op (.addc 64) (.gpr rx, .imm immVal, .flag cFlag, ())
                      (.gpr rd, .flag cFlag, ()) .default
        | _ => none) = some (c, clob)) :
    T.mach.FallsTo T.gpr.condReads host k c (rd :: T.frame.scratch) [] clob s
      (fun s' => (∃ rvs : Tup Val [.bits 64], P64 rvs ∧
          TRel (T.mach.PDstHolds s') (as := [.bits 64]) (.gpr rd, ()) rvs) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  obtain ⟨_, hh⟩ := ite_none_eq hh0; clear hh0
  cases hdef : st.defs.find? u with
  | none => rw [hdef] at hh; cases hh
  | some df =>
    rw [hdef] at hh
    cases df <;> try (cases hh; done)
    rename_i w b
    by_cases hw64 : w = 64
    · subst hw64; dsimp only at hh
      obtain ⟨rx, hrx_f, hh1⟩ := Option.bind_eq_some_iff.mp hh; clear hh
      obtain ⟨hrx_sc, hrx_g⟩ := findGprFor_ok hA hrx_f
      obtain ⟨cUlt, _, hh2⟩ := Option.bind_eq_some_iff.mp hh1; clear hh1
      obtain ⟨cUge, _, hh3⟩ := Option.bind_eq_some_iff.mp hh2; clear hh2
      obtain ⟨⟨useCarry, cFlag⟩, hcf, hh⟩ := Option.bind_eq_some_iff.mp hh3; clear hh3
      obtain ⟨_, _, hfun⟩ := hA.defs u _ hdef
      obtain ⟨vb, hmb, hvu_eq⟩ := hfun vu hmu
      have hcf_eval : T.mach.evalCond s cFlag = (if useCarry then vb else !vb) := by
        cases hany1 :
            st.regs.any (fun (sa, rl) => symArgEq sa (.var b) && regLocEq rl (.flag cUlt))
        · rw [hany1] at hcf
          cases hany2 : st.regs.any
              (fun (sa, rl) => symArgEq sa (.var b) && regLocEq rl (.flag cUge))
          · rw [hany2] at hcf; cases hcf
          · rw [hany2] at hcf; cases hcf
            obtain ⟨⟨sa, rl⟩, hmem, hpred⟩ := List.any_eq_true.mp hany2
            rcases Bool.and_eq_true_iff.mp hpred with ⟨hsa, hrl⟩
            obtain rfl := symArgEq_eq hsa; obtain rfl := regLocEq_eq hrl
            simp [T.gprSpec.negCond_eval, (hA.regs _ hmem .bool vb hmb).symm]
        · rw [hany1] at hcf; cases hcf
          obtain ⟨⟨sa, rl⟩, hmem, hpred⟩ := List.any_eq_true.mp hany1
          rcases Bool.and_eq_true_iff.mp hpred with ⟨hsa, hrl⟩
          obtain rfl := symArgEq_eq hsa; obtain rfl := regLocEq_eq hrl
          exact (hA.regs _ hmem .bool vb hmb).symm
      have harith := addCarry_arith isSub useCarry vb vx
      dsimp only at harith; rw [← hvu_eq] at harith
      dsimp only at hh
      let vc := if useCarry then vb else !vb
      let immVal : BitVec 64 := if useCarry then 0#64 else ~~~0#64
      by_cases hsub : (isSub == useCarry) = true
      · simp only [hsub, ↓reduceIte] at hh harith
        have hwpS : (OpCode.subb 64).wp (vx, immVal, vc, ())
            (fun r => r.1 = vx - immVal - BitVec.ofNat 64 vc.toNat) := rfl
        have hft := T.gprSpec.op_spec (h := host) (k := k) (post := post) hh
          (by simpa [tupArgGprs] using hrx_sc) (by simpa [tupDstGprs] using hrd_sc)
          (.cons (hrx_g _ _ hmx) (.cons rfl (.cons hcf_eval .nil))) hwpS
        simp only [tupDstGprs, tupFlatMap, PDst.gprs, List.append_nil] at hft
        refine hft.conseq fun s' ⟨⟨⟨rv, rb, ⟨⟩⟩, hp, htr⟩, hm⟩ _ => ?_
        cases htr with | cons hdh _ =>
        have hrv : rv = if isSub then vx - vu else vx + vu := hp.trans harith
        exact ⟨⟨(rv, ()), hrv ▸ hP, .cons hdh .nil⟩, hm⟩
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hh harith
        have hwpA : (OpCode.addc 64).wp (vx, immVal, vc, ())
            (fun r => r.1 = vx + immVal + BitVec.ofNat 64 vc.toNat) := rfl
        have hft := T.gprSpec.op_spec (h := host) (k := k) (post := post) hh
          (by simpa [tupArgGprs] using hrx_sc) (by simpa [tupDstGprs] using hrd_sc)
          (.cons (hrx_g _ _ hmx) (.cons rfl (.cons hcf_eval .nil))) hwpA
        simp only [tupDstGprs, tupFlatMap, PDst.gprs, List.append_nil] at hft
        refine hft.conseq fun s' ⟨⟨⟨rv, rb, ⟨⟩⟩, hp, htr⟩, hm⟩ _ => ?_
        cases htr with | cons hdh _ =>
        have hrv : rv = if isSub then vx - vu else vx + vu := hp.trans harith
        exact ⟨⟨(rv, ()), hrv ▸ hP, .cons hdh .nil⟩, hm⟩
    · delta tryAddCarry_run_ok.match_5 at hh
      dsimp only [match_testBitVar_eq._sparseCasesOn_1,
        tryAddCarry_run_ok._sparseCasesOn_5] at hh
      rw [dite_eq_right hw64] at hh; cases hh

private theorem tryAddCarry_tag {I : Isa} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {res : List I.Directive × FlagMask}
    (h : tryAddCarry I st code args dsts = some res) : opTagIn maskAddSub (opTag code) = true := by
  delta tryAddCarry at h
  obtain ⟨_, hm⟩ := ite_none_eq h
  revert hm; cases code <;> intro hm <;>
    first | rfl | rega_absurd hm

public theorem tryAddCarry_ok {G : VCtx} {nv k : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : tryAddCarry T.toIsa st code args dsts = some (c, clob)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  cases code using OpCode.cases_addSub with
  | other _ hne => rw [tryAddCarry_tag h] at hne; cases hne
  | add t =>
    delta tryAddCarry at h; obtain ⟨_, hm⟩ := ite_none_eq h; clear h; dsimp only at hm
    cases t with
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
        rcases dsts with ⟨pd, ⟨⟩⟩
        cases a with | imm _ => cases hm | var x =>
        cases b with | imm _ => cases hm | var y =>
        cases pd with | vec _ => cases hm | gpr rd =>
        rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
        cases ha with | var hmx => cases hb with | var hmy =>
        have hP : P (_ + _, ()) := hwp
        have hrd_sc : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
        rcases orElse_eq_some hm with h1 | h2
        · simpa [tupDstGprs] using tryAddCarry_run_ok hA P false x y rd _ _ hmx hmy hrd_sc hP h1
        · simpa [tupDstGprs] using tryAddCarry_run_ok hA P false y x rd _ _ hmy hmx hrd_sc
            (by rwa [BitVec.add_comm]) h2
      · delta tryAddCarry.match_6 at hm
        dsimp only [tryAddCarry._sparseCasesOn_6, opProducesZ32._sparseCasesOn_4] at hm
        rw [dite_eq_right hn] at hm; cases hm
    | _ => cases hm
  | sub t =>
    delta tryAddCarry at h; obtain ⟨_, hm⟩ := ite_none_eq h; clear h; dsimp only at hm
    cases t with
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
        rcases dsts with ⟨pd, ⟨⟩⟩
        cases a with | imm _ => cases hm | var x =>
        cases b with | imm _ => cases hm | var y =>
        cases pd with | vec _ => cases hm | gpr rd =>
        rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
        cases ha with | var hmx => cases hb with | var hmy =>
        have hP : P (_ - _, ()) := hwp
        have hrd_sc : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
        simpa [tupDstGprs] using tryAddCarry_run_ok hA P true x y rd _ _ hmx hmy hrd_sc hP hm
      · delta tryAddCarry.match_6 at hm
        dsimp only [tryAddCarry._sparseCasesOn_6, opProducesZ32._sparseCasesOn_4] at hm
        rw [dite_eq_right hn] at hm; cases hm
    | _ => cases hm

end Lemmas

end Rega
end LeanQbe.T
