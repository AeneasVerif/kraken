module

public import LeanQbe.T.Amd64.AsmV2.PacketSound

/-!
# Generic Pattern-to-Decode Environment Invariants (`DecodeEnv`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Establishes byte-cursor framing
(`scanPreBytes`, `scanRemBytes`), spine/memory/immediate environment invariants
(`ImmEnvAt`, `EnvAt`, `FinalEnvAt`), and guard/immediate nonterminal evaluation lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

/-! ## 1. Byte-Cursor & Environment Invariants (`EnvAt`, `FinalEnvAt`) -/

@[expose] public def spineFieldNames : List String :=
  [ "MODE", "REX2", "REXB4", "LOCK", "ASZ", "SEG_OVD", "LZCNT", "TZCNT", "OSZ", "PREFIX66",
    "REP", "REX", "REXW", "REXR", "REXX", "REXB", "VEXVALID", "MAP", "VEX_PREFIX",
    "VL", "VEXDEST3", "VEXDEST210", "REXR4", "UBIT", "ZEROING", "BCRC", "VEXDEST4", "MASK" ]

@[expose] public def scanPreBytes (p : EncPacket) (st : PatScanState) : List UInt8 :=
  encodeSpine p.spine ++ st.opcodes ++
    (if st.srmBase?.isSome then srmBytes p else []) ++
    (if st.modIs3?.isSome then modrmHeadBytes p else []) ++
    (if st.seenModrmNt then modrmTailBytes p else []) ++
    (if st.immShape != .none then encodeImm p.imm else [])

@[expose] public def scanRemBytes (p : EncPacket) (st : PatScanState) : List UInt8 :=
  (if st.srmBase?.isSome || st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none then []
   else p.opcodes.drop st.opcodes.length) ++
    (if st.srmBase?.isSome then [] else srmBytes p) ++
    (if st.modIs3?.isSome then [] else modrmHeadBytes p) ++
    (if st.seenModrmNt then [] else modrmTailBytes p) ++
    (if st.immShape != .none then [] else encodeImm p.imm)

private theorem scanPre_append_rem_priv (p : EncPacket) (st : PatScanState) (extra : List UInt8)
    (hop : p.opcodes = st.opcodes ++ extra)
    (hfroz : (st.srmBase?.isSome || st.modIs3?.isSome || st.seenModrmNt ||
      st.immShape != .none) = true → extra = [])
    (hsrmE : st.srmBase?.isSome = false →
      (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) = true → srmBytes p = [])
    (hmodE : st.modIs3?.isSome = false →
      (st.seenModrmNt || st.immShape != .none) = true → modrmHeadBytes p = [])
    (htailE : st.seenModrmNt = false →
      (st.immShape != .none) = true → modrmTailBytes p = [])
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true) :
    scanPreBytes p st ++ scanRemBytes p st = encodePacket p := by
  have hdrop : (st.opcodes ++ extra).drop st.opcodes.length = extra := List.drop_left
  have hS : st.srmBase?.isSome = true ∨
      (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) = false ∨ srmBytes p = [] := by
    cases a : st.srmBase?.isSome
    · cases b : (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hsrmE a b))
    · exact Or.inl rfl
  have hM : st.modIs3?.isSome = true ∨
      (st.seenModrmNt || st.immShape != .none) = false ∨ modrmHeadBytes p = [] := by
    cases a : st.modIs3?.isSome
    · cases b : (st.seenModrmNt || st.immShape != .none)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hmodE a b))
    · exact Or.inl rfl
  have hT : st.seenModrmNt = true ∨ (st.immShape != .none) = false ∨ modrmTailBytes p = [] := by
    cases a : st.seenModrmNt
    · cases b : (st.immShape != .none)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (htailE a b))
    · exact Or.inl rfl
  delta scanPreBytes scanRemBytes
  rw [encodePacket_split, hop]
  cases hsrm : st.srmBase?.isSome <;> cases hmod : st.modIs3?.isSome <;>
    cases hnt : st.seenModrmNt <;> cases himm : (st.immShape != .none)
  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, Bool.or_self, List.append_nil,
      List.append_assoc]
  all_goals
    first
    | (have hbad := hmnt hnt; rw [hmod] at hbad; cases hbad; done)
    | (have hex : extra = [] := hfroz (by simp only [hsrm, hmod, hnt, himm, Bool.or_true,
         Bool.true_or])
       subst hex
       have hdl : (st.opcodes ++ []).drop st.opcodes.length = [] := by simp
       simp only [hsrm, hmod, hnt, himm, Bool.or_self, Bool.or_true, Bool.true_or,
         Bool.false_eq_true, Bool.true_eq_false, false_or, true_or] at hS hM hT
       rw [hdl]
       simp [hS, hM, hT, List.append_assoc])

public theorem scanPre_append_rem (p : EncPacket) (st : PatScanState) (extra : List UInt8)
    (hop : p.opcodes = st.opcodes ++ extra)
    (hfroz : (st.srmBase?.isSome || st.modIs3?.isSome || st.seenModrmNt ||
      st.immShape != .none) = true → extra = [])
    (hsrmE : st.srmBase?.isSome = false →
      (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) = true → srmBytes p = [])
    (hmodE : st.modIs3?.isSome = false →
      (st.seenModrmNt || st.immShape != .none) = true → modrmHeadBytes p = [])
    (htailE : st.seenModrmNt = false →
      (st.immShape != .none) = true → modrmTailBytes p = [])
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true) :
    scanPreBytes p st ++ scanRemBytes p st = encodePacket p :=
  scanPre_append_rem_priv p st extra hop hfroz hsrmE hmodE htailE hmnt

private theorem and_left_true {a b : Bool} (h : (a && b) = true) : a = true :=
  ((Bool.and_eq_true a b).mp h).1

private theorem and_right_true {a b : Bool} (h : (a && b) = true) : b = true :=
  ((Bool.and_eq_true a b).mp h).2

private theorem of_bnot_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases h

public theorem hmatch_opcodes {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) : p.opcodes = d.key.opcodes :=
  beq_iff_eq.mp (and_right_true (and_left_true (and_left_true (and_left_true
    (and_left_true (and_left_true h))))))

public section
attribute [scoped grind =] FieldEnv.get_set_iff FieldEnv.get_set_eq FieldEnv.get_set_ne
  FieldEnv.get_empty
end

public theorem hmatch_srm {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) : p.srm?.map Prod.fst = d.key.srmBase? :=
  beq_iff_eq.mp (and_right_true (and_left_true (and_left_true (and_left_true (and_left_true h)))))

private theorem hmatch_modOk_priv {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (p.modrm? = none ∧ d.key.modIs3? = none ∧ d.key.regFixed? = none) ∨
    (∃ reg3 r, p.modrm? = some (reg3, .reg r) ∧
      d.key.modIs3? = some true ∧ d.key.regFixed?.all (· == reg3.toNat) = true) ∨
    (∃ reg3 a, p.modrm? = some (reg3, .mem a) ∧
      d.key.modIs3? = some false ∧ d.key.regFixed?.all (· == reg3.toNat) = true) := by
  have hm := and_right_true (and_left_true (and_left_true (and_left_true h)))
  cases hpm : p.modrm? with
  | none =>
    rw [hpm] at hm
    exact Or.inl ⟨rfl, Option.isNone_iff_eq_none.mp (and_left_true hm),
      Option.isNone_iff_eq_none.mp (and_right_true hm)⟩
  | some pr =>
    rcases pr with ⟨reg3, rm⟩
    cases rm with
    | reg r =>
      rw [hpm] at hm
      exact Or.inr (Or.inl ⟨reg3, r, rfl, beq_iff_eq.mp (and_left_true hm), and_right_true hm⟩)
    | mem a =>
      rw [hpm] at hm
      exact Or.inr (Or.inr ⟨reg3, a, rfl, beq_iff_eq.mp (and_left_true hm), and_right_true hm⟩)

public theorem hmatch_modOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (p.modrm? = none ∧ d.key.modIs3? = none ∧ d.key.regFixed? = none) ∨
    (∃ reg3 r, p.modrm? = some (reg3, .reg r) ∧
      d.key.modIs3? = some true ∧ d.key.regFixed?.all (· == reg3.toNat) = true) ∨
    (∃ reg3 a, p.modrm? = some (reg3, .mem a) ∧
      d.key.modIs3? = some false ∧ d.key.regFixed?.all (· == reg3.toNat) = true) :=
  hmatch_modOk_priv h

public theorem hmatch_spineOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (match p.spine with
     | .legacy h66 hF3 rex? =>
       !d.key.isVex && !rolesUseZmm d.roles &&
       d.mapNo == expectedLegacyMap p.opcodes &&
       d.key.req66?.all (· == h66) &&
       (d.key.reqF3 == hF3) &&
       (d.key.vexPp == 0) &&
       (match rex? with
        | none => d.key.reqRexW?.all (· == false)
        | some (w, _, _, b) => d.key.reqRexW?.all (· == w) &&
            (!(d.roles.isEmpty && d.key.opcodes == [0x90] && d.key.iclass == "NOP") || !b)) &&
       !d.reqNovsr
     | .vex3 _ _ _ mmmmm w vvvv pp =>
       d.key.isVex &&
       d.mapNo == mmmmm.toNat &&
       !rolesUseYmm d.roles &&
       d.key.req66?.isNone &&
       !d.key.reqF3 &&
       d.key.reqRexW?.all (· == w) &&
       d.key.vexPp == decodeVexPp pp.toNat &&
       (!d.reqNovsr || vvvv == 0#4)
     | .vexAvx _ _ _ mmmmm w vvvv l pp =>
       d.key.isVex &&
       d.mapNo == mmmmm.toNat &&
       (rolesUseYmm d.roles == l) &&
       d.key.req66?.isNone &&
       !d.key.reqF3 &&
       d.key.reqRexW?.all (· == w) &&
       d.key.vexPp == decodeVexPp pp.toNat &&
       (!d.reqNovsr || vvvv == 0#4)
     | .evex _ r4 _ _ map w vvvv v4 pp z vl bcrc aaa =>
       !d.key.isVex && rolesUseZmm d.roles &&
       d.mapNo == map.toNat &&
       d.key.req66?.isNone &&
       !d.key.reqF3 &&
       d.key.reqRexW?.all (· == w) &&
       d.key.vexPp == decodeVexPp pp.toNat &&
       (!d.reqNovsr || (vvvv == 0#4 && !v4)) &&
       !r4 && !v4 && !z && vl == 2#2 && !bcrc && aaa == 0#3) = true :=
  and_right_true (and_left_true (and_left_true h))

private theorem hmatch_spine_legacy {p : EncPacket} {isOne isRel h66 hF3 : Bool}
    {rex? : Option (Bool × Bool × Bool × Bool)} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) (hsp : p.spine = .legacy h66 hF3 rex?) :
    d.key.isVex = false ∧ rolesUseZmm d.roles = false ∧
    d.mapNo = expectedLegacyMap p.opcodes ∧
    d.key.req66?.all (· == h66) = true ∧
    d.key.reqF3 = hF3 ∧ d.key.vexPp = 0 ∧
    (match rex? with
     | none => d.key.reqRexW?.all (· == false) = true
     | some (w, _, _, b) => d.key.reqRexW?.all (· == w) = true ∧
         (!(d.roles.isEmpty && d.key.opcodes == [0x90] && d.key.iclass == "NOP") || !b) = true) ∧
    d.reqNovsr = false := by
  have s0 := hmatch_spineOk h; rw [hsp] at s0
  have s1 := and_left_true s0
  have s2 := and_left_true s1
  have s3 := and_left_true s2
  have s4 := and_left_true s3
  have s5 := and_left_true s4
  have s6 := and_left_true s5
  refine ⟨of_bnot_true (and_left_true s6), of_bnot_true (and_right_true s6),
    beq_iff_eq.mp (and_right_true s5), and_right_true s4, beq_iff_eq.mp (and_right_true s3),
    beq_iff_eq.mp (and_right_true s2), ?_, of_bnot_true (and_right_true s0)⟩
  have hrx := and_right_true s1
  cases rex? with
  | none => exact hrx
  | some rx =>
    rcases rx with ⟨w, r, x, b⟩
    exact ⟨and_left_true hrx, and_right_true hrx⟩

private theorem hmatch_spine_vex3 {p : EncPacket} {isOne isRel r x b w : Bool}
    {mmmmm : BitVec 5} {vvvv : BitVec 4} {pp : BitVec 2} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true)
    (hsp : p.spine = .vex3 r x b mmmmm w vvvv pp) :
    d.key.isVex = true ∧ d.mapNo = mmmmm.toNat ∧ rolesUseYmm d.roles = false ∧
    d.key.req66?.isNone = true ∧ d.key.reqF3 = false ∧
    d.key.reqRexW?.all (· == w) = true ∧ d.key.vexPp = decodeVexPp pp.toNat ∧
    (!d.reqNovsr || vvvv == 0#4) = true := by
  have s0 := hmatch_spineOk h; rw [hsp] at s0
  have s1 := and_left_true s0
  have s2 := and_left_true s1
  have s3 := and_left_true s2
  have s4 := and_left_true s3
  have s5 := and_left_true s4
  have s6 := and_left_true s5
  exact ⟨and_left_true s6, beq_iff_eq.mp (and_right_true s6), of_bnot_true (and_right_true s5),
    and_right_true s4, of_bnot_true (and_right_true s3), and_right_true s2,
    beq_iff_eq.mp (and_right_true s1), and_right_true s0⟩

private theorem hmatch_spine_vexAvx {p : EncPacket} {isOne isRel r x b w l : Bool}
    {mmmmm : BitVec 5} {vvvv : BitVec 4} {pp : BitVec 2} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true)
    (hsp : p.spine = .vexAvx r x b mmmmm w vvvv l pp) :
    d.key.isVex = true ∧ d.mapNo = mmmmm.toNat ∧ rolesUseYmm d.roles = l ∧
    d.key.req66?.isNone = true ∧ d.key.reqF3 = false ∧
    d.key.reqRexW?.all (· == w) = true ∧ d.key.vexPp = decodeVexPp pp.toNat ∧
    (!d.reqNovsr || vvvv == 0#4) = true := by
  have s0 := hmatch_spineOk h; rw [hsp] at s0
  have s1 := and_left_true s0
  have s2 := and_left_true s1
  have s3 := and_left_true s2
  have s4 := and_left_true s3
  have s5 := and_left_true s4
  have s6 := and_left_true s5
  exact ⟨and_left_true s6, beq_iff_eq.mp (and_right_true s6), beq_iff_eq.mp (and_right_true s5),
    and_right_true s4, of_bnot_true (and_right_true s3), and_right_true s2,
    beq_iff_eq.mp (and_right_true s1), and_right_true s0⟩

private theorem hmatch_spine_evex {p : EncPacket}
    {isOne isRel r r4 x b w v4 z bcrc : Bool}
    {map : BitVec 3} {vvvv : BitVec 4} {pp vl : BitVec 2} {aaa : BitVec 3} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true)
    (hsp : p.spine = .evex r r4 x b map w vvvv v4 pp z vl bcrc aaa) :
    d.key.isVex = false ∧ rolesUseZmm d.roles = true ∧ d.mapNo = map.toNat ∧
    d.key.req66?.isNone = true ∧ d.key.reqF3 = false ∧
    d.key.reqRexW?.all (· == w) = true ∧ d.key.vexPp = decodeVexPp pp.toNat ∧
    (!d.reqNovsr || (vvvv == 0#4 && !v4)) = true ∧
    r4 = false ∧ v4 = false ∧ z = false ∧ vl = 2#2 ∧ bcrc = false ∧ aaa = 0#3 := by
  have s0 := hmatch_spineOk h; rw [hsp] at s0
  have s1 := and_left_true s0
  have s2 := and_left_true s1
  have s3 := and_left_true s2
  have s4 := and_left_true s3
  have s5 := and_left_true s4
  have s6 := and_left_true s5
  have s7 := and_left_true s6
  have s8 := and_left_true s7
  have s9 := and_left_true s8
  have s10 := and_left_true s9
  have s11 := and_left_true s10
  have s12 := and_left_true s11
  exact ⟨of_bnot_true (and_left_true s12), and_right_true s12, beq_iff_eq.mp (and_right_true s11),
    and_right_true s10, of_bnot_true (and_right_true s9), and_right_true s8,
    beq_iff_eq.mp (and_right_true s7), and_right_true s6, of_bnot_true (and_right_true s5),
    of_bnot_true (and_right_true s4), of_bnot_true (and_right_true s3),
    beq_iff_eq.mp (and_right_true s2), of_bnot_true (and_right_true s1),
    beq_iff_eq.mp (and_right_true s0)⟩

private theorem hmatch_dfOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (!(d.hasDf64 || d.hasForce64) ||
      ((match p.spine with | .legacy true _ _ => false | _ => true) &&
        d.key.immShape != .simmz && d.key.immShape != .uimmv)) = true :=
  and_right_true (and_left_true h)

private theorem hmatch_immOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (if isOne then
       p.imm == .none && d.key.immShape == .one
     else if isRel then
       p.modrm?.isNone && p.srm?.isNone &&
       ((match p.imm with | .u8 _ => d.key.immShape == .brdisp8 | _ => false) ||
        (match p.imm with | .u32 _ => d.key.immShape == .brdisp32 | _ => false))
     else
       let e := expectedEosz p.spine
       match p.imm, d.key.immShape with
       | .none, .none => true
       | .u8 _, .simm8 => true
       | .u8 _, .uimm8 => true
       | .u16 _, .simmz => e == 1
       | .u32 _, .simmz => e != 1
       | .u16 _, .uimmv => e == 1
       | .u32 _, .uimmv => e == 2
       | .u64 _, .uimmv => e == 3
       | _, _ => false) = true :=
  and_right_true h

public theorem hmatch_osz_zero_of_df64 {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    {ce imm66 : Bool} {env : FieldEnv}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hdf : d.hasDf64 = true ∨ d.hasForce64 = true)
    (hsp : SpineEnvInv p ce env imm66) :
    env.get "OSZ" = 0 := by
  have hdfOk := hmatch_dfOk hmatch
  have hdfT : (d.hasDf64 || d.hasForce64) = true := by
    rcases hdf with h | h <;> rw [h] <;> first | exact Bool.true_or _ | exact Bool.or_true _
  rw [hdfT] at hdfOk; simp only [Bool.not_true, Bool.false_or] at hdfOk
  have hspOk := and_left_true (and_left_true hdfOk)
  have hspin := hsp.2.2.2.2.2.2
  cases hs : p.spine with
  | legacy h66 _ _ =>
    rw [hs] at hspOk hspin
    cases h66
    · rw [hspin.2.2.2.2.1, Bool.and_false]; rfl
    · cases hspOk
  | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hs] at hspin; exact hspin.2.2.2.1

public theorem hmatch_encodeImm_nil_of_none {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (hmatch : PacketMatchesDesc p isOne isRel d = true) (hnone : d.key.immShape = .none) :
    encodeImm p.imm = [] := by
  have hi := hmatch_immOk hmatch
  rw [hnone] at hi
  cases h1 : isOne <;> cases hr : isRel <;> cases hp : p.imm <;> rw [h1, hr, hp] at hi
  all_goals first | rfl | (cases and_right_true hi; done) | cases hi

public theorem hmatch_rel_modrm_none {p : EncPacket} {d : XedFormDesc}
    (hmatch : PacketMatchesDesc p false true d = true) : p.modrm? = none := by
  have hi := hmatch_immOk hmatch
  exact Option.isNone_iff_eq_none.mp (and_left_true (and_left_true hi))

public theorem validPacket_modrm_mem {p : EncPacket} {reg3 : BitVec 3} {a : MemAddr}
    (hv : validPacket p = true) (hpm : p.modrm? = some (reg3, .mem a)) :
    validMemAddr a = true := by
  have hmod := and_right_true (and_left_true hv)
  rw [hpm] at hmod; exact hmod

public theorem validPacket_adx_no_66_f3 {p : EncPacket} {h66 hF3 : Bool}
    {rex? : Option (Bool × Bool × Bool × Bool)}
    (hv : validPacket p = true) (hsp : p.spine = .legacy h66 hF3 rex?)
    (hop : p.opcodes = [0x0F, 0x38, 0xF6]) :
    !(h66 && hF3) = true := by
  have hspOk := and_left_true (and_left_true (and_left_true hv))
  rw [hsp, hop] at hspOk
  have hnb := and_right_true hspOk
  rw [beq_self_eq_true, Bool.and_true] at hnb
  exact hnb

@[expose] public def ImmEnvAt (p : EncPacket) (isOne isRel : Bool) (env : FieldEnv) : Prop :=
  if isOne then env.get "UIMM0" = 1
  else if isRel then
    match p.imm with
    | .u8 v => env.get "DISP" = v.toNat ∧ env.get "DISP_WIDTH" = 8
    | .u32 v => env.get "DISP" = v.toNat ∧ env.get "DISP_WIDTH" = 32
    | _ => True
  else
    match p.imm with
    | .u8 v => env.get "UIMM0" = v.toNat ∧ env.get "IMM_WIDTH" = 8
    | .u16 v => env.get "UIMM0" = v.toNat ∧ env.get "IMM_WIDTH" = 16
    | .u32 v => env.get "UIMM0" = v.toNat ∧ env.get "IMM_WIDTH" = 32
    | .u64 v => env.get "UIMM0" = v.toNat ∧ env.get "IMM_WIDTH" = 64
    | .none => True

public theorem hmatch_immEnvAt_of_none {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (hmatch : PacketMatchesDesc p isOne isRel d = true) (hnone : d.key.immShape = .none)
    (env : FieldEnv) : ImmEnvAt p isOne isRel env := by
  have hi := hmatch_immOk hmatch
  rw [hnone] at hi
  cases h1 : isOne <;> cases hr : isRel <;> cases hp : p.imm <;> rw [h1, hr, hp] at hi
  all_goals first
    | (cases and_right_true hi; done)
    | (cases hi; done)
    | (dsimp only [ImmEnvAt]; rw [hp]
       first
       | exact trivial
       | (rw [ite_eq_right Bool.false_ne_true]
          try rw [ite_eq_right Bool.false_ne_true]
          exact trivial))

@[expose] public def EnvAt (p : EncPacket) (d : XedFormDesc) (isOne isRel : Bool)
    (st : PatScanState) (env : FieldEnv) : Prop :=
  SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env (st.seenImmune66 || st.seenRefining66) ∧
  ((st.hasDf64 || st.hasForce64) = true → env.get "OSZ" = 0 → env.get "EOSZ" = 3) ∧
  (match p.srm?, st.srmBase? with
   | some (_, r), some _ => env.get "SRM" = (regLo3 r).toNat
   | _, _ => True) ∧
  (match p.modrm?, st.modIs3? with
   | some (reg3, rm), some _ =>
     env.get "MOD" = rmModVal rm ∧ env.get "REG" = reg3.toNat ∧ env.get "RM" = rmRmVal rm
   | _, _ => True) ∧
  (!st.seenModrmNt = true → !isRel = true →
    env.get "DISP" = 0 ∧ env.get "DISP_WIDTH" = 0) ∧
  (match p.modrm?, st.seenModrmNt with
   | some (_, .mem a), true =>
     env.get "REXX" = (if (addrRexXB a).1 then 1 else 0) →
     env.get "REXB" = (if (addrRexXB a).2 then 1 else 0) →
     evalXedMem env =
       expectedXedMemScaled
         (if env.get "VEXVALID" == 2 then (st.evexEsize * st.evexNelem) / 8 else 1) a
   | _, _ => True) ∧
  (st.immShape != .none → ImmEnvAt p isOne isRel env) ∧
  (env.get "ELEMENT_SIZE" = st.evexEsize ∧ env.get "NELEM" = st.evexNelem)

@[expose] public def FinalEnvAt (p : EncPacket) (d : XedFormDesc) (isOne isRel : Bool)
    (env : FieldEnv) : Prop :=
  SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env
    (d.key.iclass == "ADCX" || d.key.iclass == "ADOX" ||
      (rolesHasVec d.roles && isRefining66Iclass d.key.iclass)) ∧
  ((d.hasDf64 || d.hasForce64) = true → env.get "OSZ" = 0 → env.get "EOSZ" = 3) ∧
  (match p.srm? with | some (_, r) => env.get "SRM" = (regLo3 r).toNat | none => True) ∧
  (match p.modrm? with
   | some (reg3, rm) =>
     env.get "MOD" = rmModVal rm ∧ env.get "REG" = reg3.toNat ∧ env.get "RM" = rmRmVal rm
   | none => True) ∧
  (match p.modrm? with
   | some (_, .mem a) =>
     env.get "REXX" = (if (addrRexXB a).1 then 1 else 0) →
     env.get "REXB" = (if (addrRexXB a).2 then 1 else 0) →
     evalXedMem env =
       expectedXedMemScaled
         (if rolesUseZmm d.roles then descExpectedDispScale d.key.iclass else 1) a
   | _ => True) ∧
  ImmEnvAt p isOne isRel env

public theorem evex_bcrc_ubit_of_zmm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hdisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hz : rolesUseZmm d.roles = true) :
    env.get "BCRC" = 0 ∧ env.get "UBIT" = 1 ∧ env.get "VL" = 2 := by
  have hspin := hsp.2.2.2.2.2.2
  cases hsp0 : p.spine with
  | legacy _ _ _ =>
    have hs := hmatch_spine_legacy hmatch hsp0
    rw [hz] at hs; cases hs.2.1
  | vex3 _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vex3 hmatch hsp0
    rw [hs.1, hz] at hdisj; cases hdisj
  | vexAvx _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vexAvx hmatch hsp0
    rw [hs.1, hz] at hdisj; cases hdisj
  | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_evex hmatch hsp0
    rw [hsp0] at hspin
    rcases hspin with ⟨_, _, ⟨hvl, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, hub, _, hbc, _⟩
    rw [hbc, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hub, hvl, hs.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ⟨rfl, rfl, rfl⟩

public theorem hmatch_dispScale_eq {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {stEnd : PatScanState} {env : FieldEnv} {ce imm66 : Bool}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hdisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (hsp : SpineEnvInv p ce env imm66)
    (hmF : (stEnd.modIs3? == some false) = true)
    (hsc : (if rolesUseZmm d.roles && stEnd.modIs3? == some false then
        (stEnd.evexEsize * stEnd.evexNelem) / 8 == descExpectedDispScale d.key.iclass
      else stEnd.evexEsize == 0 && stEnd.evexNelem == 0) = true) :
    (if env.get "VEXVALID" == 2 then (stEnd.evexEsize * stEnd.evexNelem) / 8 else 1) =
    (if rolesUseZmm d.roles then descExpectedDispScale d.key.iclass else 1) := by
  have hspin := hsp.2.2.2.2.2.2
  cases hsp0 : p.spine with
  | legacy _ _ _ =>
    have hs := hmatch_spine_legacy hmatch hsp0
    rw [hsp0] at hspin; rw [hspin.1, hs.2.1]; rfl
  | vex3 _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vex3 hmatch hsp0
    rw [hsp0] at hspin
    cases hz : rolesUseZmm d.roles
    · rw [hspin.1]; rfl
    · rw [hs.1, hz] at hdisj; cases hdisj
  | vexAvx _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vexAvx hmatch hsp0
    rw [hsp0] at hspin
    cases hz : rolesUseZmm d.roles
    · rw [hspin.1]; rfl
    · rw [hs.1, hz] at hdisj; cases hdisj
  | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_evex hmatch hsp0
    rw [hsp0] at hspin; rw [hs.2.1, hmF] at hsc
    rw [hspin.1, hs.2.1]; exact beq_iff_eq.mp hsc

private theorem expectedMemEnv_get_of_ne_priv (env : FieldEnv) (a : MemAddr) {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"]) :
    (expectedMemEnv env a).get k = env.get k := by
  have hne : k ≠ "SIB" ∧ k ≠ "SIBSCALE" ∧ k ≠ "SIBINDEX" ∧ k ≠ "SIBBASE" ∧
      k ≠ "DISP" ∧ k ≠ "DISP_WIDTH" :=
    ⟨fun h => hk (by subst h; decide), fun h => hk (by subst h; decide),
     fun h => hk (by subst h; decide), fun h => hk (by subst h; decide),
     fun h => hk (by subst h; decide), fun h => hk (by subst h; decide)⟩
  have hdisp : ∀ (e : FieldEnv) (d : Disp), (applyDispEnv e d).get k = e.get k := by
    intro e d
    cases d with
    | none => rfl
    | disp8 _ | disp32 _ =>
      dsimp only [applyDispEnv]
      rw [FieldEnv.get_set_ne _ hne.2.2.2.2.2, FieldEnv.get_set_ne _ hne.2.2.2.2.1]
  rcases a with ⟨base, disp⟩ | ⟨base, idx, sc, disp⟩ | ⟨idx, sc, d32⟩ | ⟨d32⟩
  · delta expectedMemEnv; dsimp only; rw [hdisp]
    cases hsp : (base == .rsp || base == .r12)
    · rw [ite_eq_right Bool.false_ne_true]
    · rw [ite_eq_left rfl, FieldEnv.get_set_ne _ hne.2.2.2.1, FieldEnv.get_set_ne _ hne.2.2.1,
          FieldEnv.get_set_ne _ hne.2.1, FieldEnv.get_set_ne _ hne.1]
  · delta expectedMemEnv; dsimp only; rw [hdisp]
    rw [FieldEnv.get_set_ne _ hne.2.2.2.1, FieldEnv.get_set_ne _ hne.2.2.1,
        FieldEnv.get_set_ne _ hne.2.1, FieldEnv.get_set_ne _ hne.1]
  · delta expectedMemEnv; dsimp only
    rw [FieldEnv.get_set_ne _ hne.2.2.2.2.2, FieldEnv.get_set_ne _ hne.2.2.2.2.1,
        FieldEnv.get_set_ne _ hne.2.2.2.1, FieldEnv.get_set_ne _ hne.2.2.1,
        FieldEnv.get_set_ne _ hne.2.1, FieldEnv.get_set_ne _ hne.1]
  · delta expectedMemEnv; dsimp only
    rw [FieldEnv.get_set_ne _ hne.2.2.2.2.2, FieldEnv.get_set_ne _ hne.2.2.2.2.1]

public theorem expectedMemEnv_get_of_ne (env : FieldEnv) (a : MemAddr) {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"]) :
    (expectedMemEnv env a).get k = env.get k :=
  expectedMemEnv_get_of_ne_priv env a hk

private theorem evalXedMem_congr {env1 env2 : FieldEnv}
    (hg : ∀ f ∈ ["ASZ", "MOD", "RM", "REXB", "REXX", "SIBSCALE", "SIBINDEX", "SIBBASE",
      "DISP", "DISP_WIDTH", "VEXVALID", "ELEMENT_SIZE", "NELEM"], env1.get f = env2.get f) :
    evalXedMem env1 = evalXedMem env2 := by
  rcases List.forall_mem_cons.mp hg with ⟨g0, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g1, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g2, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g3, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g4, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g5, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g6, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g7, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g8, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g9, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g10, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g11, hg⟩
  rcases List.forall_mem_cons.mp hg with ⟨g12, _⟩
  delta evalXedMem
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]

private theorem evalXedMem_set_of_ne (env : FieldEnv) {k : String}
    (hk : k ∉ ["ASZ", "MOD", "RM", "REXB", "REXX", "SIBSCALE", "SIBINDEX", "SIBBASE",
      "DISP", "DISP_WIDTH", "VEXVALID", "ELEMENT_SIZE", "NELEM"]) (v : Nat) :
    evalXedMem (env.set k v) = evalXedMem env :=
  evalXedMem_congr fun _ hf =>
    FieldEnv.get_set_ne env (fun he => hk (by rw [← he]; exact hf)) v

private theorem evalXedMem_set_evex_meta (env : FieldEnv) {k : String}
    (hk : k = "ELEMENT_SIZE" ∨ k = "NELEM") (v : Nat) :
    evalXedMem (env.set k v) =
      { evalXedMem env with
        dispScale :=
          if env.get "VEXVALID" == 2 then
            ((env.set k v).get "ELEMENT_SIZE" * (env.set k v).get "NELEM") / 8
          else 1 } := by
  rcases hk with rfl | rfl <;>
    (delta evalXedMem; dsimp only
     simp only [FieldEnv.get_set_iff, beq_iff_eq, String.reduceEq, ↓reduceIte]
     split <;> rfl)

private theorem spineField_not_mem (f : String) (hf : f ∈ spineFieldNames) :
    f ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"] := by
  have h : ∀ s ∈ spineFieldNames,
      s ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"] := by decide
  exact h f hf

private theorem spineEnvInv_congr_core {p : EncPacket} {ce1 ce2 imm1 imm2 : Bool}
    {env1 env2 : FieldEnv}
    (h : SpineEnvInv p ce2 env2 imm2)
    (hget : ∀ f ∈ spineFieldNames, f ≠ "OSZ" → env1.get f = env2.get f)
    (hosz : (imm1 = imm2 ∧ env1.get "OSZ" = env2.get "OSZ") ∨
      (imm1 = true ∧ env1.get "OSZ" = 0))
    (heosz1 : ce1 = true →
      (ce2 = true ∧ imm1 = imm2 ∧ env1.get "EOSZ" = env2.get "EOSZ") ∨
      env1.get "EOSZ" = (if imm1 && env1.get "REXW" == 0 then 2 else expectedEosz p.spine)) :
    SpineEnvInv p ce1 env1 imm1 := by
  rcases List.forall_mem_cons.mp hget with ⟨f0, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f1, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f2, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f3, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f4, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f5, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f6, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f7, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨_, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f9, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f10, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f11, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f12, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f13, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f14, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f15, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f16, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f17, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f18, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f19, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f20, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f21, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f22, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f23, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f24, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f25, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f26, hget⟩
  rcases List.forall_mem_cons.mp hget with ⟨f27, _⟩
  have g0 := f0 (by decide); have g1 := f1 (by decide); have g2 := f2 (by decide)
  have g3 := f3 (by decide); have g4 := f4 (by decide); have g5 := f5 (by decide)
  have g6 := f6 (by decide); have g7 := f7 (by decide); have g9 := f9 (by decide)
  have g10 := f10 (by decide); have g11 := f11 (by decide); have g12 := f12 (by decide)
  have g13 := f13 (by decide); have g14 := f14 (by decide); have g15 := f15 (by decide)
  have g16 := f16 (by decide); have g17 := f17 (by decide); have g18 := f18 (by decide)
  have g19 := f19 (by decide); have g20 := f20 (by decide); have g21 := f21 (by decide)
  have g22 := f22 (by decide); have g23 := f23 (by decide); have g24 := f24 (by decide)
  have g25 := f25 (by decide); have g26 := f26 (by decide); have g27 := f27 (by decide)
  rcases h with ⟨hm, hr2, hl, hlz, htz, heosz, hsp⟩
  refine ⟨g0.trans hm, ⟨g1.trans hr2.1, g2.trans hr2.2⟩,
    ⟨g3.trans hl.1, g4.trans hl.2.1, g5.trans hl.2.2⟩,
    g6.trans hlz, g7.trans htz, ?_, ?_⟩
  · intro hce1
    rcases heosz1 hce1 with ⟨hce2, rfl, hge⟩ | hdirect
    · rw [hge, g12]; exact heosz hce2
    · exact hdirect
  · cases hs : p.spine with
    | legacy h66 hF3 rex? =>
      rw [hs] at hsp
      rcases hsp with ⟨hvv, hmp, hvpp, ⟨hvl, hp66⟩, hosz2, hrep, hrex, hrx⟩
      have hosz1 : env1.get "OSZ" = (if !imm1 && h66 then 1 else 0) := by
        rcases hosz with ⟨rfl, hgo⟩ | ⟨rfl, hgo⟩
        · exact hgo.trans hosz2
        · exact hgo
      refine ⟨g16.trans hvv, g17.trans hmp, g18.trans hvpp, ⟨g19.trans hvl, g9.trans hp66⟩,
        hosz1, g10.trans hrep, g11.trans hrex, ?_⟩
      cases rex? with
      | none =>
        rcases hrx with ⟨hw, hr, hx, hb⟩
        exact ⟨g12.trans hw, g13.trans hr, g14.trans hx, g15.trans hb⟩
      | some rx =>
        rcases rx with ⟨w, r, x, b⟩
        rcases hrx with ⟨hw, hr, hx, hb⟩
        exact ⟨g12.trans hw, g13.trans hr, g14.trans hx, g15.trans hb⟩
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hs] at hsp
      rcases hsp with ⟨hvv, hmp, ⟨hvl, hp66⟩, hosz2, hrep, hrex, hvpp, hw, hr, hx, hb, hd3, hd210⟩
      have hosz1 : env1.get "OSZ" = 0 := by
        rcases hosz with ⟨_, hgo⟩ | ⟨_, hgo⟩
        · exact hgo.trans hosz2
        · exact hgo
      exact ⟨g16.trans hvv, g17.trans hmp, ⟨g19.trans hvl, g9.trans hp66⟩,
        hosz1, g10.trans hrep, g11.trans hrex, g18.trans hvpp,
        g12.trans hw, g13.trans hr, g14.trans hx, g15.trans hb,
        g20.trans hd3, g21.trans hd210⟩
    | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hs] at hsp
      rcases hsp with ⟨hvv, hmp, ⟨hvl, hp66⟩, hosz2, hrep, hrex, hvpp, hw, hr, hr4, hx, hb,
        hd3, hd210, hv4, hub, hz, hbc, hmsk⟩
      have hosz1 : env1.get "OSZ" = 0 := by
        rcases hosz with ⟨_, hgo⟩ | ⟨_, hgo⟩
        · exact hgo.trans hosz2
        · exact hgo
      exact ⟨g16.trans hvv, g17.trans hmp, ⟨g19.trans hvl, g9.trans hp66⟩,
        hosz1, g10.trans hrep, g11.trans hrex, g18.trans hvpp,
        g12.trans hw, g13.trans hr, g22.trans hr4, g14.trans hx, g15.trans hb,
        g20.trans hd3, g21.trans hd210, g26.trans hv4, g23.trans hub,
        g24.trans hz, g25.trans hbc, g27.trans hmsk⟩

private theorem osz_mem_spineFieldNames : "OSZ" ∈ spineFieldNames := by decide

private theorem spineEnvInv_congr {p : EncPacket} {ce imm66 : Bool} {env1 env2 : FieldEnv}
    (h : SpineEnvInv p ce env2 imm66)
    (hget : ∀ f ∈ spineFieldNames, env1.get f = env2.get f)
    (hEOSZ : ce = true → env1.get "EOSZ" = env2.get "EOSZ") :
    SpineEnvInv p ce env1 imm66 :=
  spineEnvInv_congr_core h (fun f hf _ => hget f hf)
    (Or.inl ⟨rfl, hget "OSZ" osz_mem_spineFieldNames⟩)
    (fun hce => Or.inl ⟨hce, rfl, hEOSZ hce⟩)

public theorem spineEnvInv_set {p : EncPacket} {ce imm66 : Bool} {env : FieldEnv}
    (h : SpineEnvInv p ce env imm66) {k : String} (hk : k ∉ spineFieldNames)
    (he : ce = true → k ≠ "EOSZ") (v : Nat) :
    SpineEnvInv p ce (env.set k v) imm66 :=
  spineEnvInv_congr h
    (fun _ hf => FieldEnv.get_set_ne env (fun heq => hk (by rw [← heq]; exact hf)) v)
    (fun hce => FieldEnv.get_set_ne env (Ne.symm (he hce)) v)

public theorem spineEnvInv_expectedMemEnv {p : EncPacket} {ce imm66 : Bool} {env : FieldEnv}
    (h : SpineEnvInv p ce env imm66) (a : MemAddr) :
    SpineEnvInv p ce (expectedMemEnv env a) imm66 :=
  spineEnvInv_congr h
    (fun f hf => expectedMemEnv_get_of_ne_priv env a (spineField_not_mem f hf))
    (fun _ => expectedMemEnv_get_of_ne_priv env a (by decide))

private theorem uimm_disjoint : ∀ k ∈ ["UIMM0", "IMM_WIDTH"],
    k ∉ spineFieldNames ∧ k ≠ "EOSZ" ∧
    k ∉ ["ASZ", "MOD", "RM", "REXB", "REXX", "SIBSCALE", "SIBINDEX", "SIBBASE",
      "DISP", "DISP_WIDTH", "VEXVALID", "ELEMENT_SIZE", "NELEM"] ∧
    k ≠ "SRM" ∧ k ≠ "MOD" ∧ k ≠ "REG" ∧ k ≠ "RM" ∧ k ≠ "OSZ" ∧
    k ≠ "DISP" ∧ k ≠ "DISP_WIDTH" := by
  decide

private theorem immEnvAt_congr {p : EncPacket} {isOne isRel : Bool} {env1 env2 : FieldEnv}
    (hi : ImmEnvAt p isOne isRel env2)
    (hu : env1.get "UIMM0" = env2.get "UIMM0")
    (hiw : env1.get "IMM_WIDTH" = env2.get "IMM_WIDTH")
    (hd : env1.get "DISP" = env2.get "DISP")
    (hdw : env1.get "DISP_WIDTH" = env2.get "DISP_WIDTH") :
    ImmEnvAt p isOne isRel env1 := by
  dsimp only [ImmEnvAt] at hi ⊢
  cases isOne
  · rw [ite_eq_right Bool.false_ne_true] at hi ⊢
    cases isRel
    · rw [ite_eq_right Bool.false_ne_true] at hi ⊢
      revert hi
      cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try exact trivial
      all_goals rw [hu, hiw]; exact hi
    · rw [ite_eq_left rfl] at hi ⊢
      revert hi
      cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try exact trivial
      all_goals rw [hd, hdw]; exact hi
  · rw [ite_eq_left rfl] at hi ⊢; rw [hu]; exact hi

private theorem envAt_set_uimm_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv} {ish : ImmShape}
    (hEnv : EnvAt p d isOne isRel st env) (k1 k2 : String) (v1 v2 : Nat)
    (hk1 : k1 ∈ ["UIMM0", "IMM_WIDTH"]) (hk2 : k2 ∈ ["UIMM0", "IMM_WIDTH"])
    (himm : ImmEnvAt p isOne isRel ((env.set k1 v1).set k2 v2)) :
    EnvAt p d isOne isRel { st with immShape := ish } ((env.set k1 v1).set k2 v2) := by
  obtain ⟨hsp1, he1, hxm1, hsr1, hm1, hrg1, hrm1, ho1, hd1, hdw1⟩ := uimm_disjoint k1 hk1
  obtain ⟨hsp2, he2, hxm2, hsr2, hm2, hrg2, hrm2, ho2, hd2, hdw2⟩ := uimm_disjoint k2 hk2
  refine ⟨spineEnvInv_set (spineEnvInv_set hEnv.1 hsp1 (fun _ => he1) v1) hsp2
      (fun _ => he2) v2, ?_, ?_, ?_, ?_, ?_, fun _ => himm, ?_⟩
  · intro hdf ho
    rw [FieldEnv.get_set_ne _ he2.symm, FieldEnv.get_set_ne _ he1.symm]
    rw [FieldEnv.get_set_ne _ ho2.symm, FieldEnv.get_set_ne _ ho1.symm] at ho
    exact hEnv.2.1 hdf ho
  · cases hs : p.srm? <;> cases hsb : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs, hsb] at h3
    rw [FieldEnv.get_set_ne _ hsr2.symm, FieldEnv.get_set_ne _ hsr1.symm]; exact h3
  · cases hm : p.modrm? <;> cases hmi : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm, hmi] at h4
    rw [FieldEnv.get_set_ne _ hm2.symm, FieldEnv.get_set_ne _ hm1.symm,
      FieldEnv.get_set_ne _ hrg2.symm, FieldEnv.get_set_ne _ hrg1.symm,
      FieldEnv.get_set_ne _ hrm2.symm, FieldEnv.get_set_ne _ hrm1.symm]
    exact h4
  · intro hnt hnr
    rw [FieldEnv.get_set_ne _ hd2.symm, FieldEnv.get_set_ne _ hd1.symm,
      FieldEnv.get_set_ne _ hdw2.symm, FieldEnv.get_set_ne _ hdw1.symm]
    exact hEnv.2.2.2.2.1 hnt hnr
  · dsimp only
    cases hm : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [evalXedMem_set_of_ne _ hxm2, evalXedMem_set_of_ne _ hxm1]
          rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm2 (by decide)),
            FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm1 (by decide))] at hxx hxb ⊢
          have h5 := hEnv.2.2.2.2.2.1; rw [hm, hnt] at h5; exact h5 hxx hxb
  · rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm2 (by decide)),
      FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm1 (by decide)),
      FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm2 (by decide)),
      FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm1 (by decide))]
    exact hEnv.2.2.2.2.2.2.2

private theorem envAt_set_one_priv {p : EncPacket} {d : XedFormDesc} {isRel : Bool}
    {st : PatScanState} {env : FieldEnv} (hEnv : EnvAt p d true isRel st env) :
    EnvAt p d true isRel { st with immShape := .one } (env.set "UIMM0" 1) := by
  obtain ⟨hsp, he1, hxm, hsr, hm, hrg, hrm, ho, hd, hdw⟩ := uimm_disjoint "UIMM0" (by decide)
  refine ⟨spineEnvInv_set hEnv.1 hsp (fun _ => he1) 1,
    fun hdf ho0 => by
      rw [FieldEnv.get_set_ne _ he1.symm]; rw [FieldEnv.get_set_ne _ ho.symm] at ho0
      exact hEnv.2.1 hdf ho0,
    ?_, ?_,
    fun hnt hnr => by
      rw [FieldEnv.get_set_ne _ hd.symm, FieldEnv.get_set_ne _ hdw.symm]
      exact hEnv.2.2.2.2.1 hnt hnr,
    ?_, fun _ => by dsimp only [ImmEnvAt]; exact FieldEnv.get_set_eq env "UIMM0" 1,
    by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
       exact hEnv.2.2.2.2.2.2.2⟩
  · cases hs : p.srm? <;> cases hsb : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs, hsb] at h3
    rw [FieldEnv.get_set_ne _ hsr.symm]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, hmi] at h4
    rw [FieldEnv.get_set_ne _ hm.symm, FieldEnv.get_set_ne _ hrg.symm,
      FieldEnv.get_set_ne _ hrm.symm]
    exact h4
  · cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [evalXedMem_set_of_ne _ hxm]
          rw [FieldEnv.get_set_ne _ (fun h => absurd h (by decide))] at hxx hxb ⊢
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt] at h5; exact h5 hxx hxb

private theorem envAt_set_disp_priv {p : EncPacket} {d : XedFormDesc} {isOne : Bool}
    {st : PatScanState} {env : FieldEnv} {ish : ImmShape}
    (hEnv : EnvAt p d isOne true st env) (hpmod : p.modrm? = none) (v w : Nat)
    (himm : ImmEnvAt p isOne true ((env.set "DISP" v).set "DISP_WIDTH" w)) :
    EnvAt p d isOne true { st with immShape := ish } ((env.set "DISP" v).set "DISP_WIDTH" w) := by
  dsimp only [EnvAt]
  refine ⟨spineEnvInv_set (spineEnvInv_set hEnv.1 (by decide) (fun _ => by decide) v)
      (by decide) (fun _ => by decide) w,
    fun hdf ho => by
      rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
      rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)] at ho
      exact hEnv.2.1 hdf ho,
    ?_, (by rw [hpmod]; trivial), (fun _ hbad => by cases hbad),
    (by rw [hpmod]; trivial), fun _ => himm,
    by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
         FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
       exact hEnv.2.2.2.2.2.2.2⟩
  cases hs0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
  have h3 := hEnv.2.2.1; rw [hs0, hsb0] at h3
  rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact h3

private theorem envAt_set_df64_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st st1 : PatScanState} {env : FieldEnv} {hdf : d.hasDf64 = true ∨ d.hasForce64 = true}
    (hEnv : EnvAt p d isOne isRel st env) (k : String) (hk : k ∈ ["DF64", "EOSZ"])
    (hval1 : k = "DF64" → st1 = { st with hasDf64 := true })
    (hval2 : k = "EOSZ" → st1 = { st with hasForce64 := true })
    (env1 : FieldEnv)
    (henv1 : (k = "DF64" ∧ env1 = (env.set "DF64" 1).set "EOSZ" 3) ∨
      (k = "EOSZ" ∧ env1 = env.set "EOSZ" 3)) :
    EnvAt p d isOne isRel st1 env1 := by
  let _ := hk
  have hceF : (!d.hasDf64 && !d.hasForce64) = false := by
    rcases hdf with h | h <;> rw [h] <;>
      first | exact Bool.false_and _ | exact Bool.and_false _
  have heqFlags : st1.srmBase? = st.srmBase? ∧ st1.modIs3? = st.modIs3? ∧
      st1.seenModrmNt = st.seenModrmNt ∧ st1.immShape = st.immShape ∧
      (st1.seenImmune66 || st1.seenRefining66) = (st.seenImmune66 || st.seenRefining66) ∧
      (st1.hasDf64 || st1.hasForce64) = true := by
    rcases henv1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hs := hval1 rfl; subst hs; exact ⟨rfl, rfl, rfl, rfl, rfl, Bool.true_or _⟩
    · have hs := hval2 rfl; subst hs; exact ⟨rfl, rfl, rfl, rfl, rfl, Bool.or_true _⟩
  have hsp1 : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env1
      (st1.seenImmune66 || st1.seenRefining66) := by
    rw [heqFlags.2.2.2.2.1]
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact spineEnvInv_set
        (spineEnvInv_set hEnv.1 (by decide) (fun h => by rw [hceF] at h; cases h) 1)
        (by decide) (fun h => by rw [hceF] at h; cases h) 3
    · exact spineEnvInv_set hEnv.1 (by decide) (fun h => by rw [hceF] at h; cases h) 3
  have heosz3 : env1.get "EOSZ" = 3 := by
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact FieldEnv.get_set_eq _ "EOSZ" 3
  have hget : ∀ f, f ∉ ["DF64", "EOSZ"] → env1.get f = env.get f := by
    intro f hf
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide)),
        FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide))]
    · exact FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide)) _
  have hmem1 : evalXedMem env1 = evalXedMem env := by
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [evalXedMem_set_of_ne _ (by decide), evalXedMem_set_of_ne _ (by decide)]
    · exact evalXedMem_set_of_ne _ (by decide) _
  refine ⟨hsp1, fun _ _ => heosz3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hs0 : p.srm? <;> cases hsb0 : st1.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs0, ← heqFlags.1, hsb0] at h3
    dsimp only; rw [hget "SRM" (by decide)]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi0 : st1.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, ← heqFlags.2.1, hmi0] at h4
    dsimp only; rw [hget "MOD" (by decide), hget "REG" (by decide), hget "RM" (by decide)]
    exact h4
  · intro hnt hnr
    rw [hget "DISP" (by decide), hget "DISP_WIDTH" (by decide)]
    exact hEnv.2.2.2.2.1 (by rw [← heqFlags.2.2.1]; exact hnt) hnr
  · rw [heqFlags.2.2.1]
    cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt0 : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [hget "REXX" (by decide)] at hxx
          rw [hget "REXB" (by decide)] at hxb
          rw [hget "VEXVALID" (by decide), hmem1]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5
          have hes : st1.evexEsize = st.evexEsize ∧ st1.evexNelem = st.evexNelem := by
            rcases henv1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rw [hval1 rfl]; exact ⟨rfl, rfl⟩
            · rw [hval2 rfl]; exact ⟨rfl, rfl⟩
          rw [hes.1, hes.2]
          exact h5 hxx hxb
  · intro himm
    rw [heqFlags.2.2.2.1] at himm
    exact immEnvAt_congr (hEnv.2.2.2.2.2.2.1 himm)
      (hget "UIMM0" (by decide)) (hget "IMM_WIDTH" (by decide))
      (hget "DISP" (by decide)) (hget "DISP_WIDTH" (by decide))
  · have hes : st1.evexEsize = st.evexEsize ∧ st1.evexNelem = st.evexNelem := by
      rcases henv1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [hval1 rfl]; exact ⟨rfl, rfl⟩
      · rw [hval2 rfl]; exact ⟨rfl, rfl⟩
    rw [hget "ELEMENT_SIZE" (by decide), hget "NELEM" (by decide), hes.1, hes.2]
    exact hEnv.2.2.2.2.2.2.2

public theorem envAt_set_df64 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st st1 : PatScanState} {env : FieldEnv} {hdf : d.hasDf64 = true ∨ d.hasForce64 = true}
    (hEnv : EnvAt p d isOne isRel st env) (k : String) (hk : k ∈ ["DF64", "EOSZ"])
    (hval1 : k = "DF64" → st1 = { st with hasDf64 := true })
    (hval2 : k = "EOSZ" → st1 = { st with hasForce64 := true })
    (env1 : FieldEnv)
    (henv1 : (k = "DF64" ∧ env1 = (env.set "DF64" 1).set "EOSZ" 3) ∨
      (k = "EOSZ" ∧ env1 = env.set "EOSZ" 3)) :
    EnvAt p d isOne isRel st1 env1 :=
  envAt_set_df64_priv (hdf := hdf) hEnv k hk hval1 hval2 env1 henv1

private theorem fieldEnv_get_set_noop_priv (env : FieldEnv) {k : String} {v : Nat}
    (hk : env.get k = v) (f : String) : (env.set k v).get f = env.get f := by
  rw [FieldEnv.get_set_iff]
  by_cases h : f = k
  · subst h; rw [beq_self_eq_true, ite_eq_left rfl, hk]
  · rw [beq_false_of_ne h, ite_eq_right Bool.false_ne_true]

private theorem evalXedMem_set_noop (env : FieldEnv) {k : String} {v : Nat}
    (hk : env.get k = v) : evalXedMem (env.set k v) = evalXedMem env :=
  evalXedMem_congr fun f _ => fieldEnv_get_set_noop_priv env hk f

private theorem spineEnvInv_set_noop {p : EncPacket} {ce imm66 : Bool} {env : FieldEnv}
    {k : String} {v : Nat} (hk : env.get k = v) (h : SpineEnvInv p ce env imm66) :
    SpineEnvInv p ce (env.set k v) imm66 :=
  spineEnvInv_congr h
    (fun f _ => fieldEnv_get_set_noop_priv env hk f)
    (fun _ => fieldEnv_get_set_noop_priv env hk "EOSZ")

private theorem envAt_set_noop_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv} {k : String} {v : Nat}
    (hk : env.get k = v) (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel st (env.set k v) := by
  have hg := fieldEnv_get_set_noop_priv env hk
  refine ⟨spineEnvInv_set_noop hk hEnv.1,
    fun hdf ho => by rw [hg]; rw [hg] at ho; exact hEnv.2.1 hdf ho,
    ?_, ?_, fun hnt hnr => by rw [hg, hg]; exact hEnv.2.2.2.2.1 hnt hnr, ?_, ?_,
    by rw [hg, hg]; exact hEnv.2.2.2.2.2.2.2⟩
  · cases hs0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs0, hsb0] at h3; rw [hg]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi0 : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, hmi0] at h4; rw [hg, hg, hg]; exact h4
  · cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt0 : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [hg] at hxx hxb; rw [hg "VEXVALID", evalXedMem_set_noop env hk]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5; exact h5 hxx hxb
  · intro himm
    exact immEnvAt_congr (hEnv.2.2.2.2.2.2.1 himm) (hg "UIMM0") (hg "IMM_WIDTH")
      (hg "DISP") (hg "DISP_WIDTH")

public theorem envAt_set_noop {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv} {k : String} {v : Nat}
    (hk : env.get k = v) (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel st (env.set k v) :=
  envAt_set_noop_priv hk hEnv

private theorem spineField_ne_eosz : ∀ f ∈ spineFieldNames, f ≠ "EOSZ" := by decide

private theorem envAt_set_immune66_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv}
    (hdfF : st.hasDf64 = false) (hf64F : st.hasForce64 = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel { st with seenImmune66 := true }
      ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0) := by
  let eVal := if env.get "REXW" == 1 then 3 else 2
  let env1 := (env.set "EOSZ" eVal).set "OSZ" 0
  have hget : ∀ f, f ≠ "EOSZ" → f ≠ "OSZ" → env1.get f = env.get f := fun f he ho => by
    dsimp only [env1]; rw [FieldEnv.get_set_ne _ ho, FieldEnv.get_set_ne _ he]
  have hmem1 : evalXedMem env1 = evalXedMem env := by
    dsimp only [env1]
    rw [evalXedMem_set_of_ne _ (by decide), evalXedMem_set_of_ne _ (by decide)]
  have hosz1 : env1.get "OSZ" = 0 := FieldEnv.get_set_eq _ "OSZ" 0
  have heosz1 : env1.get "EOSZ" = eVal := by
    dsimp only [env1]; rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq]
  have hsp1 : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env1 true := by
    refine spineEnvInv_congr_core hEnv.1
      (fun f hf ho => hget f (spineField_ne_eosz f hf) ho)
      (Or.inr ⟨rfl, hosz1⟩) (fun _ => Or.inr ?_)
    rw [heosz1, hget "REXW" (by decide) (by decide)]
    dsimp only [eVal, Bool.true_and]
    have hspin := hEnv.1.2.2.2.2.2.2
    cases hs : p.spine with
    | legacy h66 hF3 rex? =>
      rw [hs] at hspin
      cases rex? with
      | none => dsimp only [expectedEosz]; rw [hspin.2.2.2.2.2.2.2.1]; rfl
      | some rx =>
        rcases rx with ⟨w, r, x, b⟩
        cases w <;> (dsimp only [expectedEosz]; rw [hspin.2.2.2.2.2.2.2.1]; rfl)
    | vex3 _ _ _ _ w _ _ | vexAvx _ _ _ _ w _ _ _ | evex _ _ _ _ _ w _ _ _ _ _ _ _ =>
      rw [hs] at hspin
      cases w <;> (dsimp only [expectedEosz]; rw [hspin.2.2.2.2.2.2.2.1]; rfl)
  dsimp only [EnvAt]
  rw [Bool.true_or]
  refine ⟨hsp1, (fun hdf _ => by rw [hdfF, hf64F] at hdf; cases hdf),
    ?_, ?_, ?_, ?_, ?_,
    by rw [hget "ELEMENT_SIZE" (by decide) (by decide),
           hget "NELEM" (by decide) (by decide)]
       exact hEnv.2.2.2.2.2.2.2⟩
  · cases hs0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs0, hsb0] at h3
    rw [hget "SRM" (by decide) (by decide)]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi0 : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, hmi0] at h4
    rw [hget "MOD" (by decide) (by decide), hget "REG" (by decide) (by decide),
        hget "RM" (by decide) (by decide)]
    exact h4
  · intro hnt hnr
    rw [hget "DISP" (by decide) (by decide), hget "DISP_WIDTH" (by decide) (by decide)]
    exact hEnv.2.2.2.2.1 hnt hnr
  · cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt0 : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [hget "REXX" (by decide) (by decide)] at hxx
          rw [hget "REXB" (by decide) (by decide)] at hxb
          rw [hget "VEXVALID" (by decide) (by decide), hmem1]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5; exact h5 hxx hxb
  · intro himm
    exact immEnvAt_congr (hEnv.2.2.2.2.2.2.1 himm)
      (hget "UIMM0" (by decide) (by decide)) (hget "IMM_WIDTH" (by decide) (by decide))
      (hget "DISP" (by decide) (by decide)) (hget "DISP_WIDTH" (by decide) (by decide))

public theorem envAt_set_immune66 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv}
    (hdfF : st.hasDf64 = false) (hf64F : st.hasForce64 = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel { st with seenImmune66 := true }
      ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0) :=
  envAt_set_immune66_priv hdfF hf64F hEnv

public theorem envAt_set_refining66 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv}
    (hdfF : st.hasDf64 = false) (hf64F : st.hasForce64 = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel { st with seenRefining66 := true }
      ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0) := by
  have h1 := envAt_set_immune66_priv hdfF hf64F hEnv
  dsimp only [EnvAt] at h1 ⊢
  refine ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2⟩
  rw [Bool.or_true]; rw [Bool.true_or] at h1; exact h1.1

public theorem envAt_set_evex_meta {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st st1 : PatScanState} {env : FieldEnv} {k : String}
    (hk : k = "ELEMENT_SIZE" ∨ k = "NELEM") (v : Nat)
    (hst : (k = "ELEMENT_SIZE" ∧ st1 = { st with seenEvex := true, evexEsize := v }) ∨
           (k = "NELEM" ∧ st1 = { st with seenEvex := true, evexNelem := v }))
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel st1 (env.set k v) := by
  have hsp : k ∉ spineFieldNames := by rcases hk with rfl | rfl <;> decide
  have heosz : k ≠ "EOSZ" := by rcases hk with rfl | rfl <;> decide
  have hget : ∀ f, f ≠ k → (env.set k v).get f = env.get f :=
    fun f hf => FieldEnv.get_set_ne env hf v
  have hflags : st1.seenImmune66 = st.seenImmune66 ∧ st1.seenRefining66 = st.seenRefining66 ∧
      st1.hasDf64 = st.hasDf64 ∧ st1.hasForce64 = st.hasForce64 ∧
      st1.srmBase? = st.srmBase? ∧ st1.modIs3? = st.modIs3? ∧
      st1.seenModrmNt = st.seenModrmNt ∧ st1.immShape = st.immShape := by
    rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmeta : (env.set k v).get "ELEMENT_SIZE" = st1.evexEsize ∧
      (env.set k v).get "NELEM" = st1.evexNelem := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨FieldEnv.get_set_eq _ _ _,
        by rw [hget "NELEM" (by decide)]; exact hEnv.2.2.2.2.2.2.2.2⟩
    · exact ⟨by rw [hget "ELEMENT_SIZE" (by decide)]; exact hEnv.2.2.2.2.2.2.2.1,
        FieldEnv.get_set_eq _ _ _⟩
  dsimp only [EnvAt]
  rw [hflags.1, hflags.2.1, hflags.2.2.1, hflags.2.2.2.1, hflags.2.2.2.2.1,
    hflags.2.2.2.2.2.1, hflags.2.2.2.2.2.2.1, hflags.2.2.2.2.2.2.2]
  refine ⟨spineEnvInv_set hEnv.1 hsp (fun _ => heosz) v,
    fun hdf ho => by
      rw [hget "EOSZ" heosz.symm]
      rw [hget "OSZ" (by rcases hk with rfl | rfl <;> decide)] at ho
      exact hEnv.2.1 hdf ho,
    ?_, ?_,
    fun hnt hnr => by
      rw [hget "DISP" (by rcases hk with rfl | rfl <;> decide),
          hget "DISP_WIDTH" (by rcases hk with rfl | rfl <;> decide)]
      exact hEnv.2.2.2.2.1 hnt hnr,
    ?_,
    fun himm => immEnvAt_congr (hEnv.2.2.2.2.2.2.1 himm)
      (hget "UIMM0" (by rcases hk with rfl | rfl <;> decide))
      (hget "IMM_WIDTH" (by rcases hk with rfl | rfl <;> decide))
      (hget "DISP" (by rcases hk with rfl | rfl <;> decide))
      (hget "DISP_WIDTH" (by rcases hk with rfl | rfl <;> decide)),
    hmeta⟩
  · cases hs0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs0, hsb0] at h3
    rw [hget "SRM" (by rcases hk with rfl | rfl <;> decide)]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi0 : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, hmi0] at h4
    rw [hget "MOD" (by rcases hk with rfl | rfl <;> decide),
        hget "REG" (by rcases hk with rfl | rfl <;> decide),
        hget "RM" (by rcases hk with rfl | rfl <;> decide)]
    exact h4
  · cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt0 : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [hget "REXX" (by rcases hk with rfl | rfl <;> decide)] at hxx
          rw [hget "REXB" (by rcases hk with rfl | rfl <;> decide)] at hxb
          rw [hget "VEXVALID" (by rcases hk with rfl | rfl <;> decide),
              evalXedMem_set_evex_meta env hk v, hmeta.1, hmeta.2]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5
          rw [h5 hxx hxb]
          cases a <;> rfl

/-! ## 2. Guard Evaluation & Immediate Nonterminal Helpers -/

private theorem evalGuard_noRexB_arm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hnr : (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
      d.key.opcodes == [0x90] && d.key.iclass == "NOP") = true) :
    (env.get "REXB" == 0) = true := by
  have hspin := hsp.2.2.2.2.2.2
  cases hsp0 : p.spine with
  | legacy _ _ rex? =>
    have hs := hmatch_spine_legacy hmatch hsp0
    rw [hsp0] at hspin
    have hrx := hspin.2.2.2.2.2.2.2
    cases rex? with
    | none => rw [hrx.2.2.2]; rfl
    | some rx =>
      rcases rx with ⟨_, _, _, b0⟩
      have hrex2 := hs.2.2.2.2.2.2.1.2
      have h1 := and_left_true hnr
      have h2 := and_left_true h1
      have hcond : (d.roles.isEmpty && d.key.opcodes == [0x90] && d.key.iclass == "NOP") = true :=
        Bool.and_eq_true _ _ |>.mpr
          ⟨Bool.and_eq_true _ _ |>.mpr ⟨and_right_true h2, and_right_true h1⟩,
           and_right_true hnr⟩
      rw [hcond] at hrex2
      cases b0
      · rw [hrx.2.2.2]; rfl
      · cases hrex2
  | vex3 _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vex3 hmatch hsp0
    rw [hs.1] at hnr; cases hnr
  | vexAvx _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vexAvx hmatch hsp0
    rw [hs.1] at hnr; cases hnr
  | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_evex hmatch hsp0
    rw [hs.2.1] at hnr; simp only [Bool.not_true, Bool.and_false, Bool.false_and] at hnr; cases hnr

private theorem evalGuard_osz_arm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool} (b66 : Bool)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (himmF : imm66 = false)
    (h66 : d.key.req66? = some b66) :
    (env.get "OSZ" == (if b66 then 1 else 0)) = true := by
  have hspin := hsp.2.2.2.2.2.2
  cases hsp0 : p.spine with
  | legacy h66p _ _ =>
    have hs := hmatch_spine_legacy hmatch hsp0
    rw [hsp0] at hspin
    have ha66 := hs.2.2.2.1
    rw [h66] at ha66
    rw [hspin.2.2.2.2.1, himmF, beq_iff_eq.mp ha66]
    cases h66p <;> rfl
  | vex3 _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vex3 hmatch hsp0
    have hn := hs.2.2.2.1; rw [h66] at hn; cases hn
  | vexAvx _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vexAvx hmatch hsp0
    have hn := hs.2.2.2.1; rw [h66] at hn; cases hn
  | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_evex hmatch hsp0
    have hn := hs.2.2.2.1; rw [h66] at hn; cases hn

private theorem evalGuard_rep_arm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool} (bF3 : Bool)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hf3 : d.key.reqF3 = bF3) :
    env.get "REP" = (if bF3 then 3 else 0) := by
  have hspin := hsp.2.2.2.2.2.2
  cases hsp0 : p.spine with
  | legacy _ hF3p _ =>
    have hs := hmatch_spine_legacy hmatch hsp0
    rw [hsp0] at hspin
    rw [hspin.2.2.2.2.2.1, ← hs.2.2.2.2.1, hf3]
  | vex3 _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vex3 hmatch hsp0
    rw [hsp0] at hspin; rw [← hf3, hs.2.2.2.2.1]; exact hspin.2.2.2.2.1
  | vexAvx _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vexAvx hmatch hsp0
    rw [hsp0] at hspin; rw [← hf3, hs.2.2.2.2.1]; exact hspin.2.2.2.2.1
  | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_evex hmatch hsp0
    rw [hsp0] at hspin; rw [← hf3, hs.2.2.2.2.1]; exact hspin.2.2.2.2.1

private theorem evalGuard_rexw_arm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool} (bw : Bool)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hw : d.key.reqRexW? = some bw) :
    (env.get "REXW" == (if bw then 1 else 0)) = true := by
  have hspin := hsp.2.2.2.2.2.2
  cases hsp0 : p.spine with
  | legacy _ _ rx =>
    have hs := hmatch_spine_legacy hmatch hsp0
    rw [hsp0] at hspin
    have harw := hs.2.2.2.2.2.2.1
    have hrx := hspin.2.2.2.2.2.2.2
    cases rx with
    | none =>
      rw [hw] at harw
      rw [hrx.1, beq_iff_eq.mp harw]; rfl
    | some rx =>
      rcases rx with ⟨w, _, _, _⟩
      have harw1 := harw.1; rw [hw] at harw1
      rw [hrx.1, beq_iff_eq.mp harw1]; cases w <;> rfl
  | vex3 _ _ _ _ w _ _ =>
    have hs := hmatch_spine_vex3 hmatch hsp0
    rw [hsp0] at hspin
    have harw := hs.2.2.2.2.2.1; rw [hw] at harw
    rw [hspin.2.2.2.2.2.2.2.1, beq_iff_eq.mp harw]; cases w <;> rfl
  | vexAvx _ _ _ _ w _ _ _ =>
    have hs := hmatch_spine_vexAvx hmatch hsp0
    rw [hsp0] at hspin
    have harw := hs.2.2.2.2.2.1; rw [hw] at harw
    rw [hspin.2.2.2.2.2.2.2.1, beq_iff_eq.mp harw]; cases w <;> rfl
  | evex _ _ _ _ _ w _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_evex hmatch hsp0
    rw [hsp0] at hspin
    have harw := hs.2.2.2.2.2.1; rw [hw] at harw
    rw [hspin.2.2.2.2.2.2.2.1, beq_iff_eq.mp harw]; cases w <;> rfl

private theorem evalGuard_vex_arms {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hdisj : !(d.key.isVex && rolesUseZmm d.roles) = true) :
    (d.key.isVex = true → (env.get "VEXVALID" == 1) = true) ∧
    (rolesUseZmm d.roles = true → (env.get "VEXVALID" == 2) = true) ∧
    (∀ v, (if d.key.isVex || rolesUseZmm d.roles then d.mapNo = v else (v == d.mapNo) = true) →
      (env.get "MAP" == v) = true) ∧
    (∀ v, d.key.vexPp = v → (env.get "VEX_PREFIX" == v) = true) ∧
    (∀ v, (if rolesUseZmm d.roles then v = 2
           else if d.key.isVex then v = (if rolesUseYmm d.roles then 1 else 0)
           else False) →
      (env.get "VL" == v) = true) ∧
    (d.reqNovsr = true →
      (env.get "VEXDEST3" == 1) = true ∧ (env.get "VEXDEST210" == 7) = true ∧
      (rolesUseZmm d.roles = true → (env.get "VEXDEST4" == 0) = true)) ∧
    (rolesUseZmm d.roles = true →
      (env.get "UBIT" == 1) = true ∧ (env.get "BCRC" == 0) = true ∧
      (env.get "ZEROING" == 0) = true) := by
  have hspin := hsp.2.2.2.2.2.2
  cases hsp0 : p.spine with
  | legacy _ _ _ =>
    have hs := hmatch_spine_legacy hmatch hsp0
    rw [hsp0] at hspin
    refine ⟨(fun hv => by rw [hs.1] at hv; cases hv),
      (fun hz => by rw [hs.2.1] at hz; cases hz),
      (fun v hmap => by
        rw [hs.1, hs.2.1] at hmap
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hmap
        rw [hspin.2.1, ← hs.2.2.1, beq_iff_eq.mp hmap]; exact beq_self_eq_true _),
      (fun v hpp => by rw [hspin.2.2.1, ← hs.2.2.2.2.2.1, hpp]; exact beq_self_eq_true _),
      (fun v hvl => by rw [hs.2.1, hs.1] at hvl; cases hvl),
      (fun hnv => by rw [hs.2.2.2.2.2.2.2] at hnv; cases hnv),
      (fun hz => by rw [hs.2.1] at hz; cases hz)⟩
  | vex3 _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_vex3 hmatch hsp0
    rw [hsp0] at hspin
    have hnz : rolesUseZmm d.roles = false := by
      cases hz : rolesUseZmm d.roles
      · rfl
      · rw [hs.1, hz] at hdisj; cases hdisj
    refine ⟨(fun _ => by rw [hspin.1]; rfl),
      (fun hz => by rw [hnz] at hz; cases hz),
      (fun v hmap => by
        rw [hs.1] at hmap; simp only [Bool.true_or, ↓reduceIte] at hmap
        rw [hspin.2.1, ← hs.2.1, hmap]; exact beq_self_eq_true _),
      (fun v hpp => by
        rw [hspin.2.2.2.2.2.2.1, ← hs.2.2.2.2.2.2.1, hpp]; exact beq_self_eq_true _),
      (fun v hvl => by
        rw [hnz, hs.1, hs.2.2.1] at hvl; simp only [Bool.false_eq_true, ↓reduceIte] at hvl
        rw [hspin.2.2.1.1, hvl]; rfl),
      (fun hnv => by
        have hok := hs.2.2.2.2.2.2.2; rw [hnv] at hok
        rcases hspin with ⟨_, _, _, _, _, _, _, _, _, _, _, hd3, hd210⟩
        rw [hd3, hd210, beq_iff_eq.mp hok]
        exact ⟨rfl, rfl, fun hz => by rw [hnz] at hz; cases hz⟩),
      (fun hz => by rw [hnz] at hz; cases hz)⟩
  | vexAvx _ _ _ _ _ _ l _ =>
    have hs := hmatch_spine_vexAvx hmatch hsp0
    rw [hsp0] at hspin
    have hnz : rolesUseZmm d.roles = false := by
      cases hz : rolesUseZmm d.roles
      · rfl
      · rw [hs.1, hz] at hdisj; cases hdisj
    refine ⟨(fun _ => by rw [hspin.1]; rfl),
      (fun hz => by rw [hnz] at hz; cases hz),
      (fun v hmap => by
        rw [hs.1] at hmap; simp only [Bool.true_or, ↓reduceIte] at hmap
        rw [hspin.2.1, ← hs.2.1, hmap]; exact beq_self_eq_true _),
      (fun v hpp => by
        rw [hspin.2.2.2.2.2.2.1, ← hs.2.2.2.2.2.2.1, hpp]; exact beq_self_eq_true _),
      (fun v hvl => by
        rw [hnz, hs.1, hs.2.2.1] at hvl; simp only [Bool.false_eq_true, ↓reduceIte] at hvl
        rw [hspin.2.2.1.1, hvl]; exact beq_self_eq_true _),
      (fun hnv => by
        have hok := hs.2.2.2.2.2.2.2; rw [hnv] at hok
        rcases hspin with ⟨_, _, _, _, _, _, _, _, _, _, _, hd3, hd210⟩
        rw [hd3, hd210, beq_iff_eq.mp hok]
        exact ⟨rfl, rfl, fun hz => by rw [hnz] at hz; cases hz⟩),
      (fun hz => by rw [hnz] at hz; cases hz)⟩
  | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hs := hmatch_spine_evex hmatch hsp0
    rw [hsp0] at hspin
    refine ⟨(fun hv => by rw [hs.1] at hv; cases hv),
      (fun _ => by rw [hspin.1]; rfl),
      (fun v hmap => by
        rw [hs.2.1] at hmap; simp only [Bool.or_true, ↓reduceIte] at hmap
        rw [hspin.2.1, ← hs.2.2.1, hmap]; exact beq_self_eq_true _),
      (fun v hpp => by
        rw [hspin.2.2.2.2.2.2.1, ← hs.2.2.2.2.2.2.1, hpp]; exact beq_self_eq_true _),
      (fun v hvl => by
        rw [hs.2.1] at hvl; simp only [↓reduceIte] at hvl
        rw [hspin.2.2.1.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hvl]; rfl),
      (fun hnv => by
        have hok := hs.2.2.2.2.2.2.2.1; rw [hnv] at hok
        simp only [Bool.not_true, Bool.false_or] at hok
        rcases hspin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd3, hd210, hv4, _⟩
        rw [hd3, hd210, hv4, beq_iff_eq.mp (and_left_true hok), of_bnot_true (and_right_true hok)]
        exact ⟨rfl, rfl, fun _ => rfl⟩),
      (fun _ => by
        rcases hspin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hub, hzr, hbc, _⟩
        rw [hub, hbc, hzr, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1]
        exact ⟨rfl, rfl, rfl⟩)⟩

private theorem evalGuard_of_applyGuardState_priv {p : EncPacket} {d : XedFormDesc}
    {isOne isRel : Bool} {st st1 stEnd : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat} {env : FieldEnv}
    (hg : applyGuardState st fld op v = some st1)
    (hmono : ScanMono st1 stEnd)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env (st.seenImmune66 || st.seenRefining66))
    (hdisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (heVex : stEnd.seenVex = d.key.isVex)
    (heEvex : stEnd.seenEvex = rolesUseZmm d.roles)
    (heMap : if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
      else stEnd.reqMap?.all (· == d.mapNo) = true)
    (heVl : if rolesUseZmm d.roles then stEnd.vexVl = 2
      else if d.key.isVex && !isVexLigIclass d.key.iclass then
        stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
      else stEnd.seenVexVl = false)
    (he66 : stEnd.req66? = d.key.req66?)
    (heF3 : stEnd.reqF3 = d.key.reqF3)
    (heW : stEnd.reqRexW? = d.key.reqRexW?)
    (hePp : stEnd.vexPp = d.key.vexPp)
    (heNovsr : stEnd.reqNovsr = d.reqNovsr)
    (heNoRexB : stEnd.reqNoRexB =
      (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
        d.key.opcodes == [0x90] && d.key.iclass == "NOP")) :
    evalGuard env fld op v = true := by
  have hvxArms := evalGuard_vex_arms hmatch hsp hdisj
  rcases applyGuardState_elim hg with
    ⟨hconst, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨b66, rfl, rfl, rfl, himmF, _, rfl⟩ |
    ⟨rfl, ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩⟩ |
    ⟨bw, rfl, rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, rfl, hmap⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ |
    ⟨rfl, ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ |
    ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, rfl⟩
  · rcases hconst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only [evalGuard]
    · rw [hsp.1]; rfl
    · rw [hsp.2.1.1]; rfl
    · rw [hsp.2.2.1.1]; rfl
    · rw [hsp.2.2.2.1]; rfl
    · rw [hsp.2.2.2.2.1]; rfl
    · rw [hsp.2.1.2]; rfl
  · exact evalGuard_noRexB_arm hmatch hsp (heNoRexB ▸ hmono.noRexB rfl)
  · exact evalGuard_osz_arm b66 hmatch hsp himmF (he66 ▸ hmono.req66 rfl)
  · dsimp only [evalGuard]; rw [evalGuard_rep_arm false hmatch hsp (heF3 ▸ (hmono.rep0 rfl).2)]; rfl
  · dsimp only [evalGuard]
    rw [evalGuard_rep_arm false hmatch hsp (heF3 ▸ (hmono.repNot3 rfl).2)]; rfl
  · dsimp only [evalGuard]; rw [evalGuard_rep_arm true hmatch hsp (heF3 ▸ hmono.reqF3 rfl)]; rfl
  · exact evalGuard_rexw_arm bw hmatch hsp (heW ▸ hmono.rexW rfl)
  · exact hvxArms.1 (heVex ▸ hmono.vex rfl)
  · exact hvxArms.2.1 (heEvex ▸ hmono.evex rfl)
  · have hm1 : st1.reqMap? = some v := by
      rcases hmap with ⟨hq, rfl⟩ | ⟨_, rfl⟩
      · exact hq
      · rfl
    have hmEnd : stEnd.reqMap? = some v := (hmono.reqMap (by rw [hm1]; rfl)).trans hm1
    rw [hmEnd] at heMap; dsimp only [Option.getD, Option.all] at heMap
    exact hvxArms.2.2.1 v heMap
  · exact hvxArms.2.2.2.1 v (hePp.symm.trans (hmono.vexPp rfl).2)
  · have ⟨hvlSeen, hvlEq⟩ := hmono.vexVl rfl; dsimp only at hvlEq
    refine hvxArms.2.2.2.2.1 v ?_
    cases hz : rolesUseZmm d.roles
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at heVl ⊢
      cases hvx : d.key.isVex
      · simp only [hvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at heVl
        rw [hvlSeen] at heVl; cases heVl
      · cases hlig : isVexLigIclass d.key.iclass
        · simp only [hvx, hlig, Bool.not_false, Bool.and_self, ↓reduceIte] at heVl ⊢
          exact hvlEq.symm.trans heVl
        · simp only [hvx, hlig, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte] at heVl
          rw [hvlSeen] at heVl; cases heVl
    · simp only [hz, ↓reduceIte] at heVl ⊢
      exact hvlEq.symm.trans heVl
  · exact (hvxArms.2.2.2.2.2.1 (heNovsr ▸ hmono.novsr rfl)).1
  · exact (hvxArms.2.2.2.2.2.1 (heNovsr ▸ hmono.novsr rfl)).2.1
  · exact (hvxArms.2.2.2.2.2.1 (heNovsr ▸ hmono.novsr rfl)).2.2 (heEvex ▸ hmono.evex rfl)
  · exact (hvxArms.2.2.2.2.2.2 (heEvex ▸ hmono.evex rfl)).1
  · exact (hvxArms.2.2.2.2.2.2 (heEvex ▸ hmono.evex rfl)).2.1
  · exact (hvxArms.2.2.2.2.2.2 (heEvex ▸ hmono.evex rfl)).2.2

public theorem evalGuard_of_applyGuardState {p : EncPacket} {d : XedFormDesc}
    {isOne isRel : Bool} {st st1 stEnd : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat} {env : FieldEnv}
    (hg : applyGuardState st fld op v = some st1)
    (hmono : ScanMono st1 stEnd)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env (st.seenImmune66 || st.seenRefining66))
    (hdisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (heVex : stEnd.seenVex = d.key.isVex)
    (heEvex : stEnd.seenEvex = rolesUseZmm d.roles)
    (heMap : if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
      else stEnd.reqMap?.all (· == d.mapNo) = true)
    (heVl : if rolesUseZmm d.roles then stEnd.vexVl = 2
      else if d.key.isVex && !isVexLigIclass d.key.iclass then
        stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
      else stEnd.seenVexVl = false)
    (he66 : stEnd.req66? = d.key.req66?)
    (heF3 : stEnd.reqF3 = d.key.reqF3)
    (heW : stEnd.reqRexW? = d.key.reqRexW?)
    (hePp : stEnd.vexPp = d.key.vexPp)
    (heNovsr : stEnd.reqNovsr = d.reqNovsr)
    (heNoRexB : stEnd.reqNoRexB =
      (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
        d.key.opcodes == [0x90] && d.key.iclass == "NOP")) :
    evalGuard env fld op v = true :=
  evalGuard_of_applyGuardState_priv hg hmono hmatch hsp hdisj heVex heEvex heMap heVl he66 heF3
    heW hePp heNovsr heNoRexB

private theorem applyGuardState_preserved_priv {st st1 : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat}
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hg : applyGuardState st fld op v = some st1) :
    !((st1.seenRep0 || st1.reqNotF3) && st1.reqF3) = true ∧
    (st1.seenModrmNt = true → st1.modIs3?.isSome = true) ∧
    st1.opcodes = st.opcodes ∧
    st1.hasDf64 = st.hasDf64 ∧ st1.hasForce64 = st.hasForce64 ∧
    st1.srmBase? = st.srmBase? ∧ st1.modIs3? = st.modIs3? ∧
    st1.seenModrmNt = st.seenModrmNt ∧ st1.immShape = st.immShape ∧
    st1.seenImmune66 = st.seenImmune66 ∧ st1.seenRefining66 = st.seenRefining66 ∧
    st1.evexEsize = st.evexEsize ∧ st1.evexNelem = st.evexNelem := by
  rcases applyGuardState_elim hg with
    ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨_, ⟨_, _, hf3, rfl⟩ | ⟨_, _, hf3, rfl⟩ | ⟨_, _, hnr, rfl⟩⟩ |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
    ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, _, rfl⟩
  all_goals first
    | exact ⟨hnb, hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact ⟨by dsimp only; rw [hf3, Bool.and_false]; rfl,
        hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact ⟨by dsimp only; rw [hnr]; rfl,
        hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem applyGuardState_preserved {st st1 : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat}
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hg : applyGuardState st fld op v = some st1) :
    !((st1.seenRep0 || st1.reqNotF3) && st1.reqF3) = true ∧
    (st1.seenModrmNt = true → st1.modIs3?.isSome = true) ∧
    st1.opcodes = st.opcodes ∧
    st1.hasDf64 = st.hasDf64 ∧ st1.hasForce64 = st.hasForce64 ∧
    st1.srmBase? = st.srmBase? ∧ st1.modIs3? = st.modIs3? ∧
    st1.seenModrmNt = st.seenModrmNt ∧ st1.immShape = st.immShape ∧
    st1.seenImmune66 = st.seenImmune66 ∧ st1.seenRefining66 = st.seenRefining66 ∧
    st1.evexEsize = st.evexEsize ∧ st1.evexNelem = st.evexNelem :=
  applyGuardState_preserved_priv hnb hmnt hg

private theorem evalImm_u8 {p : EncPacket} {d : XedFormDesc} {st : PatScanState} {env : FieldEnv}
    {pre tail : List UInt8} {nm : String} {ish : ImmShape}
    (hnm : (nm = "UIMM8" ∧ ish = .uimm8) ∨ (nm = "SIMM8" ∧ ish = .simm8))
    (v : BitVec 8) (hp : p.imm = .u8 v) (hEnv : EnvAt p d false false st env) :
    ∃ env',
      evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray) pre.length env nm =
        some (env', pre.length + (encodeImm p.imm).length) ∧
      EnvAt p d false false { st with immShape := ish } env' := by
  have hu1 := readUIntLE?_1 pre (u8 v) tail
  have hd8 : (u8 v).toNat = v.toNat := by simp [u8]
  refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 8, ?_, ?_⟩
  · rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      rw [hp]
      change (readUIntLE? (ByteArray.mk (pre ++ [u8 v] ++ tail).toArray) pre.length 1).map
          (fun val => ((env.set "UIMM0" val).set "IMM_WIDTH" 8, pre.length + 1)) =
        some ((env.set "UIMM0" v.toNat).set "IMM_WIDTH" 8, pre.length + 1)
      rw [List.append_assoc]; dsimp only [List.cons_append, List.nil_append]
      rw [hu1]; dsimp only [Option.map]; rw [hd8])
  · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 8 (by decide) (by decide)
      (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
          exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                 FieldEnv.get_set_eq _ _ _⟩)

private theorem evalImm_u16 {p : EncPacket} {d : XedFormDesc} {st : PatScanState} {env : FieldEnv}
    {pre tail : List UInt8} {nm : String} {ish : ImmShape}
    (hnm : (nm = "SIMMz" ∧ ish = .simmz) ∨ (nm = "UIMMv" ∧ ish = .uimmv))
    (v : BitVec 16) (hp : p.imm = .u16 v) (he1 : env.get "EOSZ" = 1)
    (hEnv : EnvAt p d false false st env) :
    ∃ env',
      evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray) pre.length env nm =
        some (env', pre.length + (encodeImm p.imm).length) ∧
      EnvAt p d false false { st with immShape := ish } env' := by
  have hu2 := readUIntLE?_2 pre v tail
  refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 16, ?_, ?_⟩
  · rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hp]
      change (let n := if env.get "EOSZ" == 1 then 2 else 4
        (readUIntLE? (ByteArray.mk (pre ++ u16LE v ++ tail).toArray) pre.length n).map
          fun val => ((env.set "UIMM0" val).set "IMM_WIDTH" (n * 8), pre.length + n)) =
        some ((env.set "UIMM0" v.toNat).set "IMM_WIDTH" 16, pre.length + 2)
      rw [he1, show (1 == 1) = true from rfl, ite_eq_left rfl]; dsimp only; rw [hu2]; rfl
    · rw [hp]
      change (let n := if env.get "EOSZ" == 1 then 2 else if env.get "EOSZ" == 3 then 8 else 4
        (readUIntLE? (ByteArray.mk (pre ++ u16LE v ++ tail).toArray) pre.length n).map
          fun val => ((env.set "UIMM0" val).set "IMM_WIDTH" (n * 8), pre.length + n)) =
        some ((env.set "UIMM0" v.toNat).set "IMM_WIDTH" 16, pre.length + 2)
      rw [he1, show (1 == 1) = true from rfl, ite_eq_left rfl]; dsimp only; rw [hu2]; rfl
  · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 16 (by decide) (by decide)
      (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
          exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                 FieldEnv.get_set_eq _ _ _⟩)

private theorem evalImm_u32_u64 {p : EncPacket} {d : XedFormDesc} {st : PatScanState}
    {env : FieldEnv} {pre tail : List UInt8} :
    (∀ (v : BitVec 32), p.imm = .u32 v → (env.get "EOSZ" == 1) = false →
      EnvAt p d false false st env →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "SIMMz" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false false { st with immShape := .simmz } env') ∧
    (∀ (v : BitVec 32), p.imm = .u32 v → env.get "EOSZ" = 2 →
      EnvAt p d false false st env →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "UIMMv" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false false { st with immShape := .uimmv } env') ∧
    (∀ (v : BitVec 64), p.imm = .u64 v → env.get "EOSZ" = 3 →
      EnvAt p d false false st env →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "UIMMv" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false false { st with immShape := .uimmv } env') := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hp hne1b hEnv
    have hu4 := readUIntLE?_4 pre v tail
    refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 32, ?_, ?_⟩
    · rw [hp]
      change (let n := if env.get "EOSZ" == 1 then 2 else 4
        (readUIntLE? (ByteArray.mk (pre ++ u32LE v ++ tail).toArray) pre.length n).map
          fun val => ((env.set "UIMM0" val).set "IMM_WIDTH" (n * 8), pre.length + n)) =
        some ((env.set "UIMM0" v.toNat).set "IMM_WIDTH" 32, pre.length + 4)
      rw [hne1b, ite_eq_right Bool.false_ne_true]; dsimp only; rw [hu4]; rfl
    · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 32 (by decide) (by decide)
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)
  · intro v hp he2 hEnv
    have hu4 := readUIntLE?_4 pre v tail
    refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 32, ?_, ?_⟩
    · rw [hp]
      change (let n := if env.get "EOSZ" == 1 then 2 else if env.get "EOSZ" == 3 then 8 else 4
        (readUIntLE? (ByteArray.mk (pre ++ u32LE v ++ tail).toArray) pre.length n).map
          fun val => ((env.set "UIMM0" val).set "IMM_WIDTH" (n * 8), pre.length + n)) =
        some ((env.set "UIMM0" v.toNat).set "IMM_WIDTH" 32, pre.length + 4)
      rw [he2, show (2 == 1) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (2 == 3) = false from rfl, ite_eq_right Bool.false_ne_true]
      dsimp only; rw [hu4]; rfl
    · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 32 (by decide) (by decide)
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)
  · intro v hp he3 hEnv
    have hu8 := readUIntLE?_8 pre v tail
    refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 64, ?_, ?_⟩
    · rw [hp]
      change (let n := if env.get "EOSZ" == 1 then 2 else if env.get "EOSZ" == 3 then 8 else 4
        (readUIntLE? (ByteArray.mk (pre ++ u64LE v ++ tail).toArray) pre.length n).map
          fun val => ((env.set "UIMM0" val).set "IMM_WIDTH" (n * 8), pre.length + n)) =
        some ((env.set "UIMM0" v.toNat).set "IMM_WIDTH" 64, pre.length + 8)
      rw [he3, show (3 == 1) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (3 == 3) = true from rfl, ite_eq_left rfl]
      dsimp only; rw [hu8]; rfl
    · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 64 (by decide) (by decide)
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)

private theorem evalImm_brdisp {p : EncPacket} {d : XedFormDesc} {st : PatScanState}
    {env : FieldEnv} {pre tail : List UInt8} (hpmod : p.modrm? = none)
    (hEnv : EnvAt p d false true st env) :
    (∀ (v : BitVec 8), p.imm = .u8 v →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "BRDISP8" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false true { st with immShape := .brdisp8 } env') ∧
    (∀ (v : BitVec 32), p.imm = .u32 v →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "BRDISP32" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false true { st with immShape := .brdisp32 } env') := by
  refine ⟨?_, ?_⟩
  · intro v hp
    have hu1 := readUIntLE?_1 pre (u8 v) tail
    have hd8 : (u8 v).toNat = v.toNat := by simp [u8]
    refine ⟨(env.set "DISP" v.toNat).set "DISP_WIDTH" 8, ?_, ?_⟩
    · rw [hp]
      change (readUIntLE? (ByteArray.mk (pre ++ [u8 v] ++ tail).toArray) pre.length 1).map
          (fun val => ((env.set "DISP" val).set "DISP_WIDTH" 8, pre.length + 1)) =
        some ((env.set "DISP" v.toNat).set "DISP_WIDTH" 8, pre.length + 1)
      rw [List.append_assoc]; dsimp only [List.cons_append, List.nil_append]
      rw [hu1]; dsimp only [Option.map]; rw [hd8]
    · exact envAt_set_disp_priv hEnv hpmod v.toNat 8
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)
  · intro v hp
    have hu4 := readUIntLE?_4 pre v tail
    refine ⟨(env.set "DISP" v.toNat).set "DISP_WIDTH" 32, ?_, ?_⟩
    · rw [hp]
      change (readUIntLE? (ByteArray.mk (pre ++ u32LE v ++ tail).toArray) pre.length 4).map
          (fun val => ((env.set "DISP" val).set "DISP_WIDTH" 32, pre.length + 4)) =
        some ((env.set "DISP" v.toNat).set "DISP_WIDTH" 32, pre.length + 4)
      rw [hu4]; rfl
    · exact envAt_set_disp_priv hEnv hpmod v.toNat 32
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)

private theorem evalPatternNt_imm_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {nm : String} {ish : ImmShape} {env : FieldEnv}
    {pre tail : List UInt8}
    (hni : ntImmShape? nm = some ish)
    (hmono : ScanMono { st with immShape := ish } stEnd)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (heImm : stEnd.immShape = d.key.immShape)
    (hnoImm66 : (ish = .simmz ∨ ish = .uimmv) → (st.seenImmune66 || st.seenRefining66) = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ env',
      evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray) pre.length env nm =
        some (env', pre.length + (encodeImm p.imm).length) ∧
      EnvAt p d isOne isRel { st with immShape := ish } env' := by
  have ⟨hishNe, hcases⟩ := ntImmShape?_spec hni
  have himmEnd : d.key.immShape = ish := heImm.symm.trans (hmono.immEq (bne_iff_ne.mpr hishNe))
  have himmOk := hmatch_immOk hmatch
  rw [himmEnd] at himmOk
  have hdfOk := hmatch_dfOk hmatch
  have heosz : (ish = .simmz ∨ ish = .uimmv) → env.get "EOSZ" = expectedEosz p.spine := by
    intro hzu
    have hnf : (!d.hasDf64 && !d.hasForce64) = true := by
      cases hd64 : d.hasDf64 <;> cases hf64 : d.hasForce64
      · rfl
      all_goals
        rw [hd64, hf64, himmEnd] at hdfOk
        rcases hzu with rfl | rfl <;>
          (cases hsp : p.spine with
           | legacy b66 _ _ => cases b66 <;> (rw [hsp] at hdfOk; cases hdfOk)
           | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _
           | evex _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hsp] at hdfOk; cases hdfOk)
    have h6 := hEnv.1.2.2.2.2.2.1 hnf
    rw [hnoImm66 hzu, Bool.false_and, ite_eq_right Bool.false_ne_true] at h6
    exact h6
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases isOne
    · cases isRel
      · cases hp : p.imm <;> (rw [hp] at himmOk; cases himmOk)
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · have hp : p.imm = .none := beq_iff_eq.mp (and_left_true himmOk)
      refine ⟨env.set "UIMM0" 1, ?_, envAt_set_one_priv hEnv⟩
      rw [hp]; dsimp only [encodeImm, List.length_nil, Nat.add_zero]; rfl
  · cases isOne
    · cases isRel
      · cases him : p.imm with
        | u8 v =>
          rw [← him]; exact evalImm_u8 (pre := pre) (tail := tail) (Or.inr ⟨rfl, rfl⟩) v him hEnv
        | _ => rw [him] at himmOk; cases himmOk
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · cases him : p.imm with
        | u8 v =>
          rw [← him]; exact evalImm_u8 (pre := pre) (tail := tail) (Or.inl ⟨rfl, rfl⟩) v him hEnv
        | _ => rw [him] at himmOk; cases himmOk
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · have he := heosz (Or.inl rfl)
        cases him : p.imm with
        | u16 v =>
          rw [him] at himmOk; rw [← him]
          exact evalImm_u16 (pre := pre) (tail := tail) (Or.inl ⟨rfl, rfl⟩) v him
            (he.trans (beq_iff_eq.mp himmOk)) hEnv
        | u32 v =>
          rw [him] at himmOk; rw [← him]
          have hne1 : expectedEosz p.spine ≠ 1 := bne_iff_ne.mp himmOk
          exact (evalImm_u32_u64 (pre := pre) (tail := tail)).1 v him
            (beq_false_of_ne (he ▸ hne1)) hEnv
        | _ => rw [him] at himmOk; cases himmOk
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · have he := heosz (Or.inr rfl)
        cases him : p.imm with
        | u16 v =>
          rw [him] at himmOk; rw [← him]
          exact evalImm_u16 (pre := pre) (tail := tail) (Or.inr ⟨rfl, rfl⟩) v him
            (he.trans (beq_iff_eq.mp himmOk)) hEnv
        | u32 v =>
          rw [him] at himmOk; rw [← him]
          exact (evalImm_u32_u64 (pre := pre) (tail := tail)).2.1 v him
            (he.trans (beq_iff_eq.mp himmOk)) hEnv
        | u64 v =>
          rw [him] at himmOk; rw [← him]
          exact (evalImm_u32_u64 (pre := pre) (tail := tail)).2.2 v him
            (he.trans (beq_iff_eq.mp himmOk)) hEnv
        | _ => rw [him] at himmOk; cases himmOk
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · cases hp : p.imm <;> (rw [hp] at himmOk; cases himmOk)
      · have hpmod : p.modrm? = none :=
          Option.isNone_iff_eq_none.mp (and_left_true (and_left_true himmOk))
        have hr := and_right_true himmOk
        cases him : p.imm with
        | u8 v =>
          rw [← him]; exact (evalImm_brdisp (pre := pre) (tail := tail) hpmod hEnv).1 v him
        | _ => rw [him] at hr; cases hr
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · cases hp : p.imm <;> (rw [hp] at himmOk; cases himmOk)
      · have hpmod : p.modrm? = none :=
          Option.isNone_iff_eq_none.mp (and_left_true (and_left_true himmOk))
        have hr := and_right_true himmOk
        cases him : p.imm with
        | u32 v =>
          rw [← him]; exact (evalImm_brdisp (pre := pre) (tail := tail) hpmod hEnv).2 v him
        | _ => rw [him] at hr; cases hr
    · exact nomatch and_right_true himmOk

public theorem evalPatternNt_imm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {nm : String} {ish : ImmShape} {env : FieldEnv}
    {pre tail : List UInt8}
    (hni : ntImmShape? nm = some ish)
    (hmono : ScanMono { st with immShape := ish } stEnd)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (heImm : stEnd.immShape = d.key.immShape)
    (hnoImm66 : (ish = .simmz ∨ ish = .uimmv) → (st.seenImmune66 || st.seenRefining66) = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ env',
      evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray) pre.length env nm =
        some (env', pre.length + (encodeImm p.imm).length) ∧
      EnvAt p d isOne isRel { st with immShape := ish } env' :=
  evalPatternNt_imm_priv hni hmono hmatch heImm hnoImm66 hEnv

end LeanQbe.T.Amd64.AsmV2
