module

public import LeanQbe.T.Amd64.AsmV2.RuleTableData

/-!
# Generic Packet Soundness: `encodePacket` → `XedDecodes` & `XedMatchesKraken` (`PacketSound`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. Bitfield and pattern inversion helpers (`bits8ToByte?_spec`, `bits5ToNat?_spec`,
   `ntImmShape?_spec`, `applyGuardState_elim`, `scanPatToks_{bits,capture,nt}_elim`).
2. `scanPatToks_mono`: structural monotonicity across all XED pattern tokens.
3. `evalSpinePrefix_of_validPacket`: legacy, VEX2/VEX3, and EVEX spine decoding soundness.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open LeanQbe.T

/-! ## 1. Reflected Bitfield Inversion Helpers (`bits8ToByte?`, `bits5ToNat?`) -/

private theorem arith_b0 (a p n : Nat) (h1 : a * 2 * p ≤ n) (h2 : n < (a * 2 + 1) * p) :
    a * (2 * p) ≤ n ∧ n < (a + 1) * (2 * p) := by
  rw [Nat.mul_assoc] at h1; rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h2
  rw [Nat.add_mul, Nat.one_mul]
  exact ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (Nat.le_mul_of_pos_left p (by decide)) _)⟩
private theorem arith_b1 (a p n : Nat) (h1 : (a * 2 + 1) * p ≤ n) (h2 : n < (a * 2 + 1 + 1) * p) :
    a * (2 * p) ≤ n ∧ n < (a + 1) * (2 * p) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h1
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc, ← Nat.two_mul] at h2
  rw [Nat.add_mul, Nat.one_mul]; exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩
private theorem bitsToNatAux_bound :
    ∀ (bs : List XedBitVal) (acc n : Nat), bitsToNatAux acc bs = some n →
      acc * 2 ^ bs.length ≤ n ∧ n < (acc + 1) * 2 ^ bs.length
  | [], acc, n, h => by
    cases Option.some.inj h; simp only [List.length_nil, Nat.pow_zero, Nat.mul_one]
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | .b0 :: rest, acc, n, h => by
    have ih := bitsToNatAux_bound rest (acc * 2) n h
    simp only [List.length_cons, Nat.pow_succ']; exact arith_b0 acc (2 ^ rest.length) n ih.1 ih.2
  | .b1 :: rest, acc, n, h => by
    have ih := bitsToNatAux_bound rest (acc * 2 + 1) n h
    simp only [List.length_cons, Nat.pow_succ']; exact arith_b1 acc (2 ^ rest.length) n ih.1 ih.2
  | .wild :: _, _, _, h => by cases h
private theorem matchBitVals_go_bitsToNatAux :
    ∀ (bs : List XedBitVal) (acc n : Nat) (bits : List Bool),
      bitsToNatAux acc bs = some n → bits.length = bs.length →
      (matchBitVals.go acc bs bits = some n ↔ bits = bs.map fun | .b1 => true | _ => false)
  | [], _, _, [], h, _ => by cases Option.some.inj h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _, _, _ :: _, _, hl | _ :: _, _, _, [], _, hl => by cases hl
  | .b0 :: ps, acc, n, b :: bits, h, hl => by
    have ih := matchBitVals_go_bitsToNatAux ps (acc * 2) n bits h (Nat.succ.inj hl)
    cases b with
    | false => exact ⟨fun m => congrArg (false :: ·) (ih.mp m), fun e => ih.mpr (List.cons.inj e).2⟩
    | true => exact Iff.intro (fun m => nomatch m) (fun e => nomatch e)
  | .b1 :: ps, acc, n, b :: bits, h, hl => by
    have ih := matchBitVals_go_bitsToNatAux ps (acc * 2 + 1) n bits h (Nat.succ.inj hl)
    cases b with
    | true => exact ⟨fun m => congrArg (true :: ·) (ih.mp m), fun e => ih.mpr (List.cons.inj e).2⟩
    | false => exact Iff.intro (fun m => nomatch m) (fun e => nomatch e)
  | .wild :: _, _, _, _ :: _, h, _ => by cases h
private theorem bitsToNatAux_fold :
    ∀ (ps : List XedBitVal) (acc m : Nat), bitsToNatAux acc ps = some m →
      (ps.map fun | .b1 => true | _ => false).foldl
        (fun a bit => a * 2 + if bit then 1 else 0) acc = m
  | [], _, _, hm => Option.some.inj hm
  | .b0 :: xs, acc, m, hm => bitsToNatAux_fold xs (acc * 2) m hm
  | .b1 :: xs, acc, m, hm => bitsToNatAux_fold xs (acc * 2 + 1) m hm
  | .wild :: _, _, _, hm => by cases hm

private theorem fold_step_div (a : Nat) (b : Bool) : (a * 2 + if b then 1 else 0) / 2 = a := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact Nat.mul_div_cancel a (by decide)
  | true =>
    simp only [↓reduceIte]; rw [Nat.mul_comm, Nat.mul_add_div (by decide)]; exact Nat.add_zero a
private theorem fold_step_mod (a : Nat) (b : Bool) :
    ((a * 2 + if b then 1 else 0) % 2 == 1) = b := by
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_mod_left]; rfl
  | true => simp only [↓reduceIte]; rw [Nat.mul_comm, Nat.mul_add_mod]; rfl
private theorem div_2k (x k : Nat) : x / (2 * k) = (x / 2) / k :=
  (Nat.div_div_eq_div_mul x 2 k).symm
private theorem bits8_map_eq (xs : List Bool) (h : xs.length = 8) :
    let v := xs.foldl (fun a bit => a * 2 + if bit then 1 else 0) 0
    [ (v / 128) % 2 == 1, (v / 64) % 2 == 1, (v / 32) % 2 == 1, (v / 16) % 2 == 1
    , (v / 8) % 2 == 1, (v / 4) % 2 == 1, (v / 2) % 2 == 1, v % 2 == 1 ] = xs := by
  match xs, h with
  | [_, _, _, _, _, _, _, _], _ =>
    dsimp only [List.foldl]
    simp only [div_2k _ 64, div_2k _ 32, div_2k _ 16, div_2k _ 8, div_2k _ 4, div_2k _ 2,
      fold_step_div, fold_step_mod]
private theorem bits5_map_eq (xs : List Bool) (h : xs.length = 5) :
    bits5 (xs.foldl (fun a bit => a * 2 + if bit then 1 else 0) 0) = xs := by
  match xs, h with
  | [_, _, _, _, _], _ =>
    dsimp only [bits5, List.foldl]
    simp only [div_2k _ 8, div_2k _ 4, div_2k _ 2, fold_step_div, fold_step_mod]

public theorem bits8ToByte?_spec {bs : List XedBitVal} {b : UInt8} (h : bits8ToByte? bs = some b) :
    bs.length = 8 ∧ matchBitVals bs (byteBitsMSB b) = some b.toNat := by
  dsimp only [bits8ToByte?] at h
  cases hlen : (bs.length == 8) with
  | false => rw [hlen] at h; cases h
  | true =>
    rw [hlen, ite_eq_left rfl, Option.map_eq_some_iff] at h; rcases h with ⟨n, hn, rfl⟩
    have h8 : bs.length = 8 := beq_iff_eq.mp hlen
    have hb := bitsToNatAux_bound bs 0 n hn; rw [h8] at hb
    have hbn : (UInt8.ofNat n).toNat = n :=
      toNat_ofNat_lt_256 (by simpa only [Nat.zero_add, Nat.one_mul] using hb.2)
    have hlenBits : (byteBitsMSB (UInt8.ofNat n)).length = bs.length := by
      dsimp only [byteBitsMSB]; rw [h8]; rfl
    have hbits : byteBitsMSB (UInt8.ofNat n) = bs.map fun | .b1 => true | _ => false := by
      dsimp only [byteBitsMSB]; rw [hbn, ← bitsToNatAux_fold bs 0 n hn]
      exact bits8_map_eq _ (by rw [List.length_map, h8])
    exact ⟨h8, by
      delta matchBitVals; rw [hbn]
      exact (matchBitVals_go_bitsToNatAux bs 0 n (byteBitsMSB (UInt8.ofNat n)) hn hlenBits).mpr
        hbits⟩

public theorem bits5ToNat?_spec {bs : List XedBitVal} {hi : Nat} (h : bits5ToNat? bs = some hi) :
    bs.length = 5 ∧ hi < 32 ∧ matchBitVals bs (bits5 hi) = some hi := by
  dsimp only [bits5ToNat?] at h
  cases hlen : (bs.length == 5) with
  | false => rw [hlen] at h; cases h
  | true =>
    rw [hlen, ite_eq_left rfl] at h; have h5 : bs.length = 5 := beq_iff_eq.mp hlen
    have hb := bitsToNatAux_bound bs 0 hi h; rw [h5] at hb
    have hlt32 : hi < 32 := by simpa only [Nat.zero_add, Nat.one_mul] using hb.2
    have hlenBits : (bits5 hi).length = bs.length := by dsimp only [bits5]; rw [h5]; rfl
    have hbits : bits5 hi = bs.map fun | .b1 => true | _ => false := by
      rw [← bitsToNatAux_fold bs 0 hi h]; exact bits5_map_eq _ (by rw [List.length_map, h5])
    exact ⟨h5, hlt32, by
      delta matchBitVals
      exact (matchBitVals_go_bitsToNatAux bs 0 hi (bits5 hi) h hlenBits).mpr hbits⟩

/-! ## 2. `matchPatToks_append` & Packet Framing Definitions -/

public theorem matchPatToks_append (bytes : ByteArray) :
    ∀ (p1 p2 : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
      {env' : FieldEnv} {off' : Nat},
      matchPatToks bytes p1 env off buf = some (env', off') →
      matchPatToks bytes (p1 ++ p2) env off buf = matchPatToks bytes p2 env' off' [] := by
  intro p1; induction p1 with
  | nil =>
    intro p2 env off buf env' off' h; dsimp only [matchPatToks] at h
    cases he : buf.isEmpty with
    | false => rw [he] at h; cases h
    | true =>
      rw [he, ite_eq_left rfl] at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      rw [List.isEmpty_iff.mp he]; rfl
  | cons tok rest ih =>
    intro p2 env off buf env' off' h; cases tok with
    | bits bs =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases ht : takeBits bytes off buf bs.length with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h; rcases res with ⟨bits, off1, buf1⟩; dsimp only at h ⊢
        cases hm : matchBitVals bs bits with
        | none => rw [hm] at h; cases h | some _ => rw [hm] at h; exact ih p2 env off1 buf1 h
    | capture fld bs =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases ht : takeBits bytes off buf bs.length with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h; rcases res with ⟨bits, off1, buf1⟩; dsimp only at h ⊢
        cases hm : matchBitVals bs bits with
        | none => rw [hm] at h; cases h
        | some v => rw [hm] at h; exact ih p2 (env.set fld v) off1 buf1 h
    | guard fld op v =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases hge : evalGuard env fld op v with
      | false => rw [hge] at h; cases h
      | true => rw [hge, ite_eq_left rfl] at h; rw [ite_eq_left rfl]; exact ih p2 env off buf h
    | nt nm =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases hne : buf.isEmpty with
      | false => rw [hne] at h; cases h
      | true =>
        rw [hne] at h; rw [show (!true) = false from rfl, ite_eq_right Bool.false_ne_true] at h ⊢
        cases he : evalPatternNt bytes off env nm with
        | none => rw [he] at h; cases h
        | some res => rw [he] at h; rcases res with ⟨env1, off1⟩; exact ih p2 env1 off1 [] h

@[expose] public def srmBytes (p : EncPacket) : List UInt8 :=
  match p.srm? with | none => [] | some (base, r) => [UInt8.ofNat (base.toNat + (regLo3 r).toNat)]
@[expose] public def modrmHeadBytes (p : EncPacket) : List UInt8 :=
  match p.modrm? with | none => [] | some (reg3, rm) => [rmModRMByte reg3 rm]
@[expose] public def modrmTailBytes (p : EncPacket) : List UInt8 :=
  match p.modrm? with | none => [] | some (_, rm) => rmTailBytes rm

public theorem encodePacket_split (p : EncPacket) :
    encodePacket p =
      encodeSpine p.spine ++ p.opcodes ++ srmBytes p ++
        modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm := by
  delta encodePacket srmBytes modrmHeadBytes modrmTailBytes
  cases p.srm? with
  | none =>
    cases p.modrm? with
    | none => simp only [List.append_nil, List.append_assoc]
    | some pr =>
      rcases pr with ⟨_, _⟩; dsimp only; rw [encodeRm_eq]
      simp only [List.singleton_append, List.append_nil, List.append_assoc]
  | some sr =>
    rcases sr with ⟨_, _⟩; cases p.modrm? with
    | none => simp only [List.append_nil, List.append_assoc]
    | some pr =>
      rcases pr with ⟨_, _⟩; dsimp only; rw [encodeRm_eq]
      simp only [List.cons_append, List.nil_append, List.append_assoc]

@[expose] public def validPacket (p : EncPacket) : Bool :=
  let spineOk := match p.spine with
    | .legacy h66 hF3 _ =>
      let headOk := match p.opcodes, p.srm? with
        | b0 :: brest, _ =>
          isOpcodeHeadByte b0 &&
          (if b0 == 0x0F && brest.isEmpty then
            match p.srm? with
            | some (base, r) =>
              let b1 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
              b1 != 0x38 && b1 != 0x3A
            | none => false
          else true)
        | [], some (base, r) =>
          let b0 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
          isOpcodeHeadByte b0 && b0 != 0x0F
        | [], none => false
      headOk && !(h66 && hF3 && p.opcodes == [0x0F, 0x38, 0xF6])
    | .vex3 .. => !p.opcodes.isEmpty
    | .vexAvx .. => !p.opcodes.isEmpty
    | .evex _ _ _ _ map .. => !p.opcodes.isEmpty && map.toNat < 4
  spineOk &&
  p.srm?.all (fun (base, _) => base.toNat % 8 == 0 && base.toNat / 8 < 32) &&
  p.modrm?.all (fun (_, rm) => validRm rm) &&
  (1 ≤ (encodePacket p).length && (encodePacket p).length ≤ 15)

@[expose] public def expectedEosz (sp : Spine) : Nat :=
  match sp with
  | .legacy h66 _ rex? =>
    match rex? with
    | some (true, _, _, _) => 3
    | _ => if h66 then 1 else 2
  | .vex3 _ _ _ _ w _ _ => if w then 3 else 2
  | .vexAvx _ _ _ _ w _ _ _ => if w then 3 else 2
  | .evex _ _ _ _ _ w _ _ _ _ _ _ _ => if w then 3 else 2

@[expose] public def PacketMatchesDesc (p : EncPacket) (isOne isRel : Bool) (d : XedFormDesc) :
    Bool :=
  let immOk :=
    if isOne then
      p.imm == .none && d.key.immShape == .one
    else if isRel then
      p.modrm?.isNone && p.srm?.isNone &&
      ((match p.imm with | .u8 _ => d.key.immShape == .brdisp8 | _ => false) ||
       (match p.imm with | .u32 _ => d.key.immShape == .brdisp32 | _ => false))
    else
      let e := expectedEosz p.spine
      match p.imm, d.key.immShape with
      | .none, .none => true | .u8 _, .simm8 => true | .u8 _, .uimm8 => true
      | .u16 _, .simmz => e == 1 | .u32 _, .simmz => e != 1
      | .u16 _, .uimmv => e == 1 | .u32 _, .uimmv => e == 2 | .u64 _, .uimmv => e == 3
      | _, _ => false
  let modOk := match p.modrm? with
    | none => d.key.modIs3?.isNone && d.key.regFixed?.isNone
    | some (reg3, .reg _) => d.key.modIs3? == some true && d.key.regFixed?.all (· == reg3.toNat)
    | some (reg3, .mem _) => d.key.modIs3? == some false && d.key.regFixed?.all (· == reg3.toNat)
  let spineOk := match p.spine with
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
      d.key.isVex && d.mapNo == mmmmm.toNat && !rolesUseYmm d.roles &&
      d.key.req66?.isNone && !d.key.reqF3 && d.key.reqRexW?.all (· == w) &&
      d.key.vexPp == decodeVexPp pp.toNat && (!d.reqNovsr || vvvv == 0#4)
    | .vexAvx _ _ _ mmmmm w vvvv l pp =>
      d.key.isVex && d.mapNo == mmmmm.toNat && (rolesUseYmm d.roles == l) &&
      d.key.req66?.isNone && !d.key.reqF3 && d.key.reqRexW?.all (· == w) &&
      d.key.vexPp == decodeVexPp pp.toNat && (!d.reqNovsr || vvvv == 0#4)
    | .evex _ r4 _ _ map w vvvv v4 pp z vl bcrc aaa =>
      !d.key.isVex && rolesUseZmm d.roles && d.mapNo == map.toNat &&
      d.key.req66?.isNone && !d.key.reqF3 && d.key.reqRexW?.all (· == w) &&
      d.key.vexPp == decodeVexPp pp.toNat && (!d.reqNovsr || (vvvv == 0#4 && !v4)) &&
      !r4 && !v4 && !z && vl == 2#2 && !bcrc && aaa == 0#3
  let dfOk := !(d.hasDf64 || d.hasForce64) ||
    ((match p.spine with | .legacy true _ _ => false | _ => true) &&
      d.key.immShape != .simmz && d.key.immShape != .uimmv)
  (p.iclass == d.key.iclass) && (p.opcodes == d.key.opcodes) &&
  (p.srm?.map Prod.fst == d.key.srmBase?) && modOk && spineOk && dfOk && immOk

/-! ## 3. `O(N)` Structural Matcher Eliminators & `scanPatToks_mono` -/

public structure ScanMono (st stEnd : PatScanState) : Prop where
  opPrefix : ∃ extra, stEnd.opcodes = st.opcodes ++ extra
  opFrozen : (st.srmBase?.isSome || st.modIs3?.isSome || st.seenModrmNt ||
    st.immShape != .none) → stEnd.opcodes = st.opcodes
  srmEq : st.srmBase?.isSome → stEnd.srmBase? = st.srmBase?
  srmFrozen : (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) →
    stEnd.srmBase? = st.srmBase?
  modEq : st.modIs3?.isSome → stEnd.modIs3? = st.modIs3? ∧ stEnd.regFixed? = st.regFixed?
  modFrozen : (st.srmBase?.isSome || st.seenModrmNt || st.immShape != .none) →
    stEnd.modIs3? = st.modIs3? ∧ stEnd.regFixed? = st.regFixed?
  modrmNt : st.seenModrmNt → stEnd.seenModrmNt = true
  modrmNtFrozen : st.immShape != .none → stEnd.seenModrmNt = st.seenModrmNt
  immEq : st.immShape != .none → stEnd.immShape = st.immShape
  df64 : st.hasDf64 → stEnd.hasDf64 = true
  force64 : st.hasForce64 → stEnd.hasForce64 = true
  vex : st.seenVex → stEnd.seenVex = true
  evex : st.seenEvex → stEnd.seenEvex = true
  req66 : st.req66?.isSome → stEnd.req66? = st.req66?
  rep0 : st.seenRep0 → stEnd.seenRep0 = true ∧ stEnd.reqF3 = false
  repNot3 : st.reqNotF3 → stEnd.reqNotF3 = true ∧ stEnd.reqF3 = false
  reqF3 : st.reqF3 → stEnd.reqF3 = true
  rexW : st.reqRexW?.isSome → stEnd.reqRexW? = st.reqRexW?
  reqMap : st.reqMap?.isSome → stEnd.reqMap? = st.reqMap?
  vexPp : st.seenVexPp → stEnd.seenVexPp = true ∧ stEnd.vexPp = st.vexPp
  vexVl : st.seenVexVl → stEnd.seenVexVl = true ∧ stEnd.vexVl = st.vexVl
  novsr : st.reqNovsr → stEnd.reqNovsr = true
  noRexB : st.reqNoRexB → stEnd.reqNoRexB = true
  immune66 : st.seenImmune66 → stEnd.seenImmune66 = true
  refining66 : st.seenRefining66 → stEnd.seenRefining66 = true

section
private theorem dite_ndrec_elim {α : Type} {M : α → Type} {x y : α} [Decidable (x = y)]
    {body : M y} {e : ¬x = y → M x} {P : ∀ a, M a → Prop} (ht : P y body) (he : ∀ h, P x (e h)) :
    P x (dite (x = y) (Eq.ndrec_symm (motive := M) body) e) := by
  by_cases h : x = y
  · subst h; rw [dite_eq_left rfl]; exact ht
  · rw [dite_eq_right h]; exact he h
private theorem elim_bool_ite_some {α : Type} {b : Bool} {t e : Option α} {y : α} {P : Prop}
    (h : (if b then t else e) = some y) (ht : b = true → t = some y → P)
    (he : b = false → e = some y → P) : P := by
  cases hb : b
  · rw [hb, ite_eq_right Bool.false_ne_true] at h; exact he hb h
  · rw [hb, ite_eq_left rfl] at h; exact ht hb h
private theorem elim_ite_none_some {α : Type} {b : Bool} {e : Option α} {y : α}
    (h : (if b = true then none else e) = some y) : b = false ∧ e = some y :=
  elim_bool_ite_some h (fun _ h => nomatch h) (fun hb he => ⟨hb, he⟩)
private theorem sp_op_eq_elim {M : XedGuardOp → Type} {op : XedGuardOp} {t : M .eq}
    {e : Nat.hasNotBit 1 op.ctorIdx → M op} {P : ∀ o, M o → Prop} (ht : P .eq t)
    (he : ∀ h, P op (e h)) : P op (applyGuardState._sparseCasesOn_3 (motive := M) op t e) := by
  cases op with | eq => exact ht | neq => exact he (by unfold Nat.hasNotBit; decide)
private theorem sp_op_neq_elim {M : XedGuardOp → Type} {op : XedGuardOp} {t : M .neq}
    {e : Nat.hasNotBit 2 op.ctorIdx → M op} {P : ∀ o, M o → Prop} (ht : P .neq t)
    (he : ∀ h, P op (e h)) : P op (scanPatToks._sparseCasesOn_17 (motive := M) op t e) := by
  cases op with | eq => exact he (by unfold Nat.hasNotBit; decide) | neq => exact ht
private theorem sp_cons_elim {γ : Type} {M : List γ → Type} {xs : List γ}
    {t : ∀ hd tl, M (hd :: tl)} {e : Nat.hasNotBit 2 xs.ctorIdx → M xs} {P : ∀ l, M l → Prop}
    (ht : ∀ hd tl, P (hd :: tl) (t hd tl)) (he : ∀ h, P xs (e h)) :
    P xs (scanPatToks._sparseCasesOn_1 (motive := M) xs t e) := by
  cases xs with
  | nil => exact he (by dsimp only [List.ctorIdx]; unfold Nat.hasNotBit; decide)
  | cons hd tl => exact ht hd tl
private theorem sp_nil_elim {γ : Type} {M : List γ → Type} {xs : List γ} {t : M []}
    {e : Nat.hasNotBit 1 xs.ctorIdx → M xs} {P : ∀ l, M l → Prop} (ht : P [] t)
    (he : ∀ h, P xs (e h)) : P xs (scanPatToks._sparseCasesOn_5 (motive := M) xs t e) := by
  cases xs with
  | nil => exact ht
  | cons _ _ => exact he (by dsimp only [List.ctorIdx]; unfold Nat.hasNotBit; decide)
private theorem sp_cap_elim {M : XedPatTok → Type} {tok : XedPatTok}
    {t : ∀ f bs, M (.capture f bs)} {e : Nat.hasNotBit 2 tok.ctorIdx → M tok}
    {P : ∀ t, M t → Prop} (ht : ∀ f bs, P (.capture f bs) (t f bs)) (he : ∀ h, P tok (e h)) :
    P tok (scanPatToks._sparseCasesOn_2 (motive := M) tok t e) := by
  cases tok with
  | capture f bs => exact ht f bs
  | bits _ => exact he (by change Nat.hasNotBit 2 0; unfold Nat.hasNotBit; decide)
  | guard _ _ _ => exact he (by change Nat.hasNotBit 2 2; unfold Nat.hasNotBit; decide)
  | nt _ => exact he (by change Nat.hasNotBit 2 3; unfold Nat.hasNotBit; decide)
private theorem sp_guard_elim {M : XedPatTok → Type} {tok : XedPatTok}
    {t : ∀ f o v, M (.guard f o v)} {e : Nat.hasNotBit 4 tok.ctorIdx → M tok}
    {P : ∀ t, M t → Prop} (ht : ∀ f o v, P (.guard f o v) (t f o v)) (he : ∀ h, P tok (e h)) :
    P tok (scanPatToks._sparseCasesOn_7 (motive := M) tok t e) := by
  cases tok with
  | guard f o v => exact ht f o v
  | bits _ => exact he (by change Nat.hasNotBit 4 0; unfold Nat.hasNotBit; decide)
  | capture _ _ => exact he (by change Nat.hasNotBit 4 1; unfold Nat.hasNotBit; decide)
  | nt _ => exact he (by change Nat.hasNotBit 4 3; unfold Nat.hasNotBit; decide)
private theorem sp_guard_cap_elim {M : XedPatTok → Type} {tok : XedPatTok}
    {tg : ∀ f o v, M (.guard f o v)} {tc : ∀ f bs, M (.capture f bs)}
    {e : Nat.hasNotBit 6 tok.ctorIdx → M tok} {P : ∀ t, M t → Prop}
    (hg : ∀ f o v, P (.guard f o v) (tg f o v)) (hc : ∀ f bs, P (.capture f bs) (tc f bs))
    (he : ∀ h, P tok (e h)) : P tok (scanPatToks._sparseCasesOn_16 (motive := M) tok tg tc e) := by
  cases tok with
  | guard f o v => exact hg f o v | capture f bs => exact hc f bs
  | bits _ => exact he (by change Nat.hasNotBit 6 0; unfold Nat.hasNotBit; decide)
  | nt _ => exact he (by change Nat.hasNotBit 6 3; unfold Nat.hasNotBit; decide)
private theorem sp_bv_wild_b0_elim {M : XedBitVal → Type} {b : XedBitVal}
    {tw : M .wild} {tb0 : M .b0} {e : Nat.hasNotBit 5 b.ctorIdx → M b} {P : ∀ b, M b → Prop}
    (hw : P .wild tw) (hb0 : P .b0 tb0) (he : ∀ h, P b (e h)) :
    P b (scanPatToks._sparseCasesOn_3 (motive := M) b tw tb0 e) := by
  cases b with
  | b0 => exact hb0 | wild => exact hw | b1 => exact he (by unfold Nat.hasNotBit; decide)
private theorem sp_bv_wild_elim {M : XedBitVal → Type} {b : XedBitVal}
    {tw : M .wild} {e : Nat.hasNotBit 4 b.ctorIdx → M b} {P : ∀ b, M b → Prop}
    (hw : P .wild tw) (he : ∀ h, P b (e h)) :
    P b (scanPatToks._sparseCasesOn_4 (motive := M) b tw e) := by
  cases b with | wild => exact hw | b0 | b1 => exact he (by unfold Nat.hasNotBit; decide)
private theorem sp_bv_b0_elim {M : XedBitVal → Type} {b : XedBitVal}
    {tb0 : M .b0} {e : Nat.hasNotBit 1 b.ctorIdx → M b} {P : ∀ b, M b → Prop}
    (hb0 : P .b0 tb0) (he : ∀ h, P b (e h)) :
    P b (scanPatToks._sparseCasesOn_6 (motive := M) b tb0 e) := by
  cases b with | b0 => exact hb0 | b1 | wild => exact he (by unfold Nat.hasNotBit; decide)
private theorem sp_bv_b1_wild_elim {M : XedBitVal → Type} {b : XedBitVal}
    {tb1 : M .b1} {tw : M .wild} {e : Nat.hasNotBit 6 b.ctorIdx → M b} {P : ∀ b, M b → Prop}
    (hb1 : P .b1 tb1) (hw : P .wild tw) (he : ∀ h, P b (e h)) :
    P b (scanPatToks._sparseCasesOn_14 (motive := M) b tb1 tw e) := by
  cases b with
  | b1 => exact hb1 | wild => exact hw | b0 => exact he (by unfold Nat.hasNotBit; decide)
private theorem sp_bv_b1_elim {M : XedBitVal → Type} {b : XedBitVal}
    {tb1 : M .b1} {e : Nat.hasNotBit 2 b.ctorIdx → M b} {P : ∀ b, M b → Prop}
    (hb1 : P .b1 tb1) (he : ∀ h, P b (e h)) :
    P b (scanPatToks._sparseCasesOn_15 (motive := M) b tb1 e) := by
  cases b with | b1 => exact hb1 | b0 | wild => exact he (by unfold Nat.hasNotBit; decide)
end

private def NtImmSpecProp (nm : String) (ish : ImmShape) : Prop :=
  ish ≠ .none ∧
  ((nm = "ONE" ∧ ish = .one) ∨ (nm = "SIMM8" ∧ ish = .simm8) ∨
   (nm = "UIMM8" ∧ ish = .uimm8) ∨ (nm = "SIMMz" ∧ ish = .simmz) ∨
   (nm = "UIMMv" ∧ ish = .uimmv) ∨ (nm = "BRDISP8" ∧ ish = .brdisp8) ∨
   (nm = "BRDISP32" ∧ ish = .brdisp32))

public theorem ntImmShape?_spec {nm : String} {ish : ImmShape}
    (h : ntImmShape? nm = some ish) :
    ish ≠ .none ∧
    ((nm = "ONE" ∧ ish = .one) ∨ (nm = "SIMM8" ∧ ish = .simm8) ∨
     (nm = "UIMM8" ∧ ish = .uimm8) ∨ (nm = "SIMMz" ∧ ish = .simmz) ∨
     (nm = "UIMMv" ∧ ish = .uimmv) ∨ (nm = "BRDISP8" ∧ ish = .brdisp8) ∨
     (nm = "BRDISP32" ∧ ish = .brdisp32)) := by
  change NtImmSpecProp nm ish; revert h
  let Q s (r : Option ImmShape) := r = some ish → NtImmSpecProp s ish
  change Q nm (ntImmShape? nm); unfold ntImmShape? ntImmShape?.match_1
  refine dite_ndrec_elim (P := Q) (fun h => Option.some.inj h ▸ ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩)
    fun _ => dite_ndrec_elim (P := Q)
      (fun h => Option.some.inj h ▸ ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) fun _ =>
    dite_ndrec_elim (P := Q)
      (fun h => Option.some.inj h ▸ ⟨by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩) fun _ =>
    dite_ndrec_elim (P := Q)
      (fun h => Option.some.inj h ▸ ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
    fun _ => dite_ndrec_elim (P := Q) (fun h => Option.some.inj h ▸
      ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩) fun _ =>
    dite_ndrec_elim (P := Q) (fun h => Option.some.inj h ▸
      ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩) fun _ =>
    dite_ndrec_elim (P := Q) (fun h => Option.some.inj h ▸
      ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩)
    fun _ h => nomatch h

private def ApplyGuardElimProp (st st1 : PatScanState) (fld : String)
    (op : XedGuardOp) (v : Nat) : Prop :=
  (((fld = "MODE" ∧ v = 2) ∨ (fld = "REX2" ∧ v = 0) ∨ (fld = "LOCK" ∧ v = 0) ∨
    (fld = "LZCNT" ∧ v = 1) ∨ (fld = "TZCNT" ∧ v = 1) ∨ (fld = "REXB4" ∧ v = 0)) ∧
    op = .eq ∧ st1 = st) ∨
  (fld = "REXB" ∧ op = .eq ∧ v = 0 ∧ st1 = { st with reqNoRexB := true }) ∨
  (∃ b66 : Bool, fld = "OSZ" ∧ op = .eq ∧ v = (if b66 then 1 else 0) ∧
    (st.seenImmune66 || st.seenRefining66) = false ∧
    (st.req66? == some (!b66)) = false ∧ st1 = { st with req66? := some b66 }) ∨
  (fld = "REP" ∧
    ((op = .eq ∧ v = 0 ∧ st.reqF3 = false ∧ st1 = { st with seenRep0 := true }) ∨
     (op = .neq ∧ v = 3 ∧ st.reqF3 = false ∧ st1 = { st with reqNotF3 := true }) ∨
     (op = .eq ∧ v = 3 ∧ (st.seenRep0 || st.reqNotF3) = false ∧
       st1 = { st with reqF3 := true }))) ∨
  (∃ bw : Bool, fld = "REXW" ∧ op = .eq ∧ v = (if bw then 1 else 0) ∧
    (st.reqRexW? == some (!bw)) = false ∧ st1 = { st with reqRexW? := some bw }) ∨
  (fld = "VEXVALID" ∧ op = .eq ∧
    ((v = 1 ∧ st1 = { st with seenVex := true }) ∨
     (v = 2 ∧ st1 = { st with seenEvex := true }))) ∨
  (fld = "MAP" ∧ op = .eq ∧
    ((st.reqMap? = some v ∧ st1 = st) ∨
     (st.reqMap? = none ∧ st1 = { st with reqMap? := some v }))) ∨
  (fld = "VEX_PREFIX" ∧ op = .eq ∧ (st.seenVexPp = true → st.vexPp = v) ∧
    st1 = { st with seenVexPp := true, vexPp := v }) ∨
  (fld = "VL" ∧ op = .eq ∧ (st.seenVexVl = true → st.vexVl = v) ∧
    st1 = { st with seenVexVl := true, vexVl := v }) ∨
  (op = .eq ∧
    ((((fld = "VEXDEST3" ∧ v = 1) ∨ (fld = "VEXDEST210" ∧ v = 7)) ∧
       st1 = { st with reqNovsr := true }) ∨
     (fld = "VEXDEST4" ∧ v = 0 ∧ st1 = { st with seenEvex := true, reqNovsr := true }))) ∨
  (((fld = "UBIT" ∧ v = 1) ∨ (fld = "BCRC" ∧ v = 0) ∨ (fld = "ZEROING" ∧ v = 0)) ∧
    op = .eq ∧ st1 = { st with seenEvex := true })

private theorem ag_eq1_step {α : Type} {P : String → XedGuardOp → Nat → α → Prop}
    {fld s : String} {op : XedGuardOp} {v n : Nat} {a : α} {aDef : String → XedGuardOp → Nat → α}
    {e : ¬fld = s → α} (ha : P s .eq n a) (hDef : ∀ x o m, P x o m (aDef x o m))
    (he : ∀ h, P fld op v (e h)) :
    P fld op v (dite (fld = s) (Eq.ndrec_symm (motive := fun _ => α)
      (applyGuardState._sparseCasesOn_3 (motive := fun _ => α) op
        (dite (v = n) (Eq.ndrec_symm (motive := fun _ => α) a) fun _ => aDef s .eq v)
        fun _ => aDef s op v)) e) :=
  dite_ndrec_elim (P := fun f r => P f op v r)
    (sp_op_eq_elim (P := fun o r => P s o v r)
      (dite_ndrec_elim (P := fun m r => P s .eq m r) ha fun _ => hDef ..) fun _ => hDef ..) he

private theorem ag_eq2_step {α : Type} {P : String → XedGuardOp → Nat → α → Prop}
    {fld s : String} {op : XedGuardOp} {v n1 n2 : Nat} {a1 a2 : α}
    {aDef : String → XedGuardOp → Nat → α} {e : ¬fld = s → α}
    (h1 : P s .eq n1 a1) (h2 : P s .eq n2 a2) (hDef : ∀ x o m, P x o m (aDef x o m))
    (he : ∀ h, P fld op v (e h)) :
    P fld op v (dite (fld = s) (Eq.ndrec_symm (motive := fun _ => α)
      (applyGuardState._sparseCasesOn_3 (motive := fun _ => α) op
        (dite (v = n1) (Eq.ndrec_symm (motive := fun _ => α) a1) fun _ =>
          dite (v = n2) (Eq.ndrec_symm (motive := fun _ => α) a2) fun _ => aDef s .eq v)
        fun _ => aDef s op v)) e) :=
  dite_ndrec_elim (P := fun f r => P f op v r)
    (sp_op_eq_elim (P := fun o r => P s o v r)
      (dite_ndrec_elim (P := fun m r => P s .eq m r) h1 fun _ =>
        dite_ndrec_elim (P := fun m r => P s .eq m r) h2 fun _ => hDef ..) fun _ => hDef ..) he

private theorem ag_eqv_step {α : Type} {P : String → XedGuardOp → Nat → α → Prop}
    {fld s : String} {op : XedGuardOp} {v : Nat} {a : α}
    {aDef : String → XedGuardOp → Nat → α} {e : ¬fld = s → α}
    (ha : P s .eq v a) (hDef : ∀ x o m, P x o m (aDef x o m))
    (he : ∀ h, P fld op v (e h)) :
    P fld op v (dite (fld = s) (Eq.ndrec_symm (motive := fun _ => α)
      (applyGuardState._sparseCasesOn_3 (motive := fun _ => α) op a fun _ => aDef s op v)) e) :=
  dite_ndrec_elim (P := fun f r => P f op v r)
    (sp_op_eq_elim (P := fun o r => P s o v r) ha fun _ => hDef ..) he

private theorem ag_nop {st st1 : PatScanState} {f : String} {n : Nat}
    (hf : (f = "MODE" ∧ n = 2) ∨ (f = "REX2" ∧ n = 0) ∨ (f = "LOCK" ∧ n = 0) ∨
      (f = "LZCNT" ∧ n = 1) ∨ (f = "TZCNT" ∧ n = 1) ∨ (f = "REXB4" ∧ n = 0))
    (h : some st = some st1) : ApplyGuardElimProp st st1 f .eq n :=
  Or.inl ⟨hf, rfl, (Option.some.inj h).symm⟩
private theorem ag_osz {st st1 : PatScanState} (b66 : Bool)
    (hg : (if (st.seenImmune66 || st.seenRefining66 || (st.req66? == some (!b66))) = true
      then none else some { st with req66? := some b66 }) = some st1) :
    ApplyGuardElimProp st st1 "OSZ" .eq (if b66 then 1 else 0) :=
  let ⟨hf, hs⟩ := elim_ite_none_some hg; let ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hf
  Or.inr (Or.inr (Or.inl ⟨b66, rfl, rfl, rfl, h1, h2, (Option.some.inj hs).symm⟩))
private theorem ag_rexw {st st1 : PatScanState} (bw : Bool)
    (hg : (if (st.reqRexW? == some (!bw)) = true
      then none else some { st with reqRexW? := some bw }) = some st1) :
    ApplyGuardElimProp st st1 "REXW" .eq (if bw then 1 else 0) :=
  let ⟨hf, hs⟩ := elim_ite_none_some hg
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bw, rfl, rfl, rfl, hf, (Option.some.inj hs).symm⟩))))
private theorem ag_novsr {st st1 : PatScanState} {f : String} {n : Nat}
    (hf : (((f = "VEXDEST3" ∧ n = 1) ∨ (f = "VEXDEST210" ∧ n = 7)) ∧
      st1 = { st with reqNovsr := true }) ∨
      (f = "VEXDEST4" ∧ n = 0 ∧ st1 = { st with seenEvex := true, reqNovsr := true })) :
    ApplyGuardElimProp st st1 f .eq n :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hf⟩)))))))))
private theorem ag_evex {st st1 : PatScanState} {f : String} {n : Nat}
    (hf : (f = "UBIT" ∧ n = 1) ∨ (f = "BCRC" ∧ n = 0) ∨ (f = "ZEROING" ∧ n = 0))
    (hs : some { st with seenEvex := true } = some st1) : ApplyGuardElimProp st st1 f .eq n :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨hf, rfl, (Option.some.inj hs).symm⟩)))))))))

public theorem applyGuardState_elim {st st1 : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat} (hg : applyGuardState st fld op v = some st1) :
    (((fld = "MODE" ∧ v = 2) ∨ (fld = "REX2" ∧ v = 0) ∨ (fld = "LOCK" ∧ v = 0) ∨
      (fld = "LZCNT" ∧ v = 1) ∨ (fld = "TZCNT" ∧ v = 1) ∨ (fld = "REXB4" ∧ v = 0)) ∧
      op = .eq ∧ st1 = st) ∨
    (fld = "REXB" ∧ op = .eq ∧ v = 0 ∧ st1 = { st with reqNoRexB := true }) ∨
    (∃ b66 : Bool, fld = "OSZ" ∧ op = .eq ∧ v = (if b66 then 1 else 0) ∧
      (st.seenImmune66 || st.seenRefining66) = false ∧
      (st.req66? == some (!b66)) = false ∧ st1 = { st with req66? := some b66 }) ∨
    (fld = "REP" ∧
      ((op = .eq ∧ v = 0 ∧ st.reqF3 = false ∧ st1 = { st with seenRep0 := true }) ∨
       (op = .neq ∧ v = 3 ∧ st.reqF3 = false ∧ st1 = { st with reqNotF3 := true }) ∨
       (op = .eq ∧ v = 3 ∧ (st.seenRep0 || st.reqNotF3) = false ∧
         st1 = { st with reqF3 := true }))) ∨
    (∃ bw : Bool, fld = "REXW" ∧ op = .eq ∧ v = (if bw then 1 else 0) ∧
      (st.reqRexW? == some (!bw)) = false ∧ st1 = { st with reqRexW? := some bw }) ∨
    (fld = "VEXVALID" ∧ op = .eq ∧
      ((v = 1 ∧ st1 = { st with seenVex := true }) ∨
       (v = 2 ∧ st1 = { st with seenEvex := true }))) ∨
    (fld = "MAP" ∧ op = .eq ∧
      ((st.reqMap? = some v ∧ st1 = st) ∨
       (st.reqMap? = none ∧ st1 = { st with reqMap? := some v }))) ∨
    (fld = "VEX_PREFIX" ∧ op = .eq ∧ (st.seenVexPp = true → st.vexPp = v) ∧
      st1 = { st with seenVexPp := true, vexPp := v }) ∨
    (fld = "VL" ∧ op = .eq ∧ (st.seenVexVl = true → st.vexVl = v) ∧
      st1 = { st with seenVexVl := true, vexVl := v }) ∨
    (op = .eq ∧
      ((((fld = "VEXDEST3" ∧ v = 1) ∨ (fld = "VEXDEST210" ∧ v = 7)) ∧
         st1 = { st with reqNovsr := true }) ∨
       (fld = "VEXDEST4" ∧ v = 0 ∧ st1 = { st with seenEvex := true, reqNovsr := true }))) ∨
    (((fld = "UBIT" ∧ v = 1) ∨ (fld = "BCRC" ∧ v = 0) ∨ (fld = "ZEROING" ∧ v = 0)) ∧
      op = .eq ∧ st1 = { st with seenEvex := true }) := by
  change ApplyGuardElimProp st st1 fld op v; revert hg
  let Q := fun f o n (r : Option PatScanState) => r = some st1 → ApplyGuardElimProp st st1 f o n
  change Q fld op v (applyGuardState st fld op v)
  unfold applyGuardState applyGuardState.match_3; dsimp only
  have hd : ∀ x o n, Q x o n none := fun _ _ _ h => nomatch h
  refine ag_eq1_step (P := Q) (ag_nop (Or.inl ⟨rfl, rfl⟩)) hd fun _ =>
    ag_eq1_step (P := Q) (ag_nop (Or.inr (Or.inl ⟨rfl, rfl⟩))) hd fun _ =>
    ag_eq1_step (P := Q) (ag_nop (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hd fun _ =>
    ag_eq1_step (P := Q) (ag_nop (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hd fun _ =>
    ag_eq1_step (P := Q) (ag_nop (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) hd
      fun _ =>
    ag_eq1_step (P := Q) (ag_nop (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))) hd
      fun _ =>
    ag_eq1_step (P := Q) (fun h => Or.inr (Or.inl ⟨rfl, rfl, rfl, (Option.some.inj h).symm⟩)) hd
      fun _ => ag_eq2_step (P := Q) (ag_osz true) (ag_osz false) hd fun _ => ?_
  refine dite_ndrec_elim (P := fun f r => Q f op v r)
    (by cases op
        · exact dite_ndrec_elim (P := fun n r => Q _ _ n r)
            (fun h => let ⟨f, s⟩ := elim_ite_none_some h
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl
                ⟨rfl, rfl, f, (Option.some.inj s).symm⟩⟩))))
            fun _ => dite_ndrec_elim (P := fun n r => Q _ _ n r)
              (fun h => let ⟨f, s⟩ := elim_ite_none_some h
                Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr
                  ⟨rfl, rfl, f, (Option.some.inj s).symm⟩)⟩)))) fun _ => hd "REP" .eq v
        · exact dite_ndrec_elim (P := fun n r => Q _ _ n r)
            (fun h => let ⟨f, s⟩ := elim_ite_none_some h
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl
                ⟨rfl, rfl, f, (Option.some.inj s).symm⟩)⟩)))) fun _ => hd "REP" .neq v) fun _ => ?_
  refine ag_eq2_step (P := Q) (ag_rexw false) (ag_rexw true) hd fun _ =>
    ag_eq2_step (P := Q)
      (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
        Or.inl ⟨rfl, (Option.some.inj h).symm⟩⟩))))))
      (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
        Or.inr ⟨rfl, (Option.some.inj h).symm⟩⟩)))))) hd fun _ =>
    ag_eqv_step (P := Q) ?_ hd fun _ => ag_eqv_step (P := Q) ?_ hd fun _ =>
    ag_eqv_step (P := Q) ?_ hd fun _ =>
    ag_eq1_step (P := Q) (fun h => ag_novsr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, (Option.some.inj h).symm⟩))
      hd fun _ =>
    ag_eq1_step (P := Q) (fun h => ag_novsr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, (Option.some.inj h).symm⟩))
      hd fun _ =>
    ag_eq1_step (P := Q) (fun h => ag_novsr (Or.inr ⟨rfl, rfl, (Option.some.inj h).symm⟩))
      hd fun _ =>
    ag_eq1_step (P := Q) (ag_evex (Or.inl ⟨rfl, rfl⟩)) hd fun _ =>
    ag_eq1_step (P := Q) (ag_evex (Or.inr (Or.inl ⟨rfl, rfl⟩))) hd fun _ =>
    ag_eq1_step (P := Q) (ag_evex (Or.inr (Or.inr ⟨rfl, rfl⟩))) hd fun _ => hd fld op v
  · intro h; cases hq : st.reqMap? with
    | none =>
      rw [hq] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, Or.inr ⟨hq, (Option.some.inj h).symm⟩⟩))))))
    | some m0 =>
      rw [hq] at h; exact elim_bool_ite_some h
        (fun he hs => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, Or.inl ⟨(beq_iff_eq.mp he) ▸ hq, (Option.some.inj hs).symm⟩⟩)))))))
        (fun _ h => nomatch h)
  · intro h; have ⟨hf, hs⟩ := elim_ite_none_some h
    have hp : st.seenVexPp = true → st.vexPp = v := fun hseen => by
      rw [hseen, Bool.true_and, bne_eq_false_iff_eq] at hf; exact hf
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, hp, (Option.some.inj hs).symm⟩)))))))
  · intro h; have ⟨hf, hs⟩ := elim_ite_none_some h
    have hvl : st.seenVexVl = true → st.vexVl = v := fun hseen => by
      have h2 := (Bool.or_eq_false_iff.mp hf).2
      rw [hseen, Bool.true_and, bne_eq_false_iff_eq] at h2; exact h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, hvl, (Option.some.inj hs).symm⟩))))))))

private theorem sm_simple {st st1 stEnd : PatScanState} (ih : ScanMono st1 stEnd)
    (h1 : st1.opcodes = st.opcodes) (h2 : st1.srmBase? = st.srmBase?)
    (h3 : st1.modIs3? = st.modIs3?) (h4 : st1.regFixed? = st.regFixed?)
    (h5 : st1.seenModrmNt = st.seenModrmNt) (h6 : st1.immShape = st.immShape)
    (h7 : st.hasDf64 = true → st1.hasDf64 = true)
    (h8 : st.hasForce64 = true → st1.hasForce64 = true)
    (h9 : st.seenVex = true → st1.seenVex = true) (h10 : st.seenEvex = true → st1.seenEvex = true)
    (h11 : st.req66?.isSome = true → st1.req66? = st.req66?)
    (h12 : st.seenRep0 = true → st1.seenRep0 = true)
    (h13 : st.reqNotF3 = true → st1.reqNotF3 = true) (h14 : st.reqF3 = true → st1.reqF3 = true)
    (h15 : st.reqRexW?.isSome = true → st1.reqRexW? = st.reqRexW?)
    (h16 : st.reqMap?.isSome = true → st1.reqMap? = st.reqMap?)
    (h17 : st.seenVexPp = true → st1.seenVexPp = true ∧ st1.vexPp = st.vexPp)
    (h18 : st.seenVexVl = true → st1.seenVexVl = true ∧ st1.vexVl = st.vexVl)
    (h19 : st.reqNovsr = true → st1.reqNovsr = true)
    (h20 : st.reqNoRexB = true → st1.reqNoRexB = true)
    (h21 : st.seenImmune66 = true → st1.seenImmune66 = true)
    (h22 : st.seenRefining66 = true → st1.seenRefining66 = true) : ScanMono st stEnd :=
  ⟨h1 ▸ ih.opPrefix, fun h => h1 ▸ ih.opFrozen (h2 ▸ h3 ▸ h5 ▸ h6 ▸ h),
   fun h => h2 ▸ ih.srmEq (h2 ▸ h), fun h => h2 ▸ ih.srmFrozen (h3 ▸ h5 ▸ h6 ▸ h),
   fun h => h3 ▸ h4 ▸ ih.modEq (h3 ▸ h), fun h => h3 ▸ h4 ▸ ih.modFrozen (h2 ▸ h5 ▸ h6 ▸ h),
   fun h => ih.modrmNt (h5 ▸ h), fun h => h5 ▸ ih.modrmNtFrozen (h6 ▸ h),
   fun h => h6 ▸ ih.immEq (h6 ▸ h), fun h => ih.df64 (h7 h), fun h => ih.force64 (h8 h),
   fun h => ih.vex (h9 h), fun h => ih.evex (h10 h),
   fun h => let e := h11 h; e ▸ ih.req66 (e.symm ▸ h), fun h => ih.rep0 (h12 h),
   fun h => ih.repNot3 (h13 h), fun h => ih.reqF3 (h14 h),
   fun h => let e := h15 h; e ▸ ih.rexW (e.symm ▸ h),
   fun h => let e := h16 h; e ▸ ih.reqMap (e.symm ▸ h),
   fun h => let ⟨s, v⟩ := h17 h; let ⟨a, b⟩ := ih.vexPp s; ⟨a, b.trans v⟩,
   fun h => let ⟨s, v⟩ := h18 h; let ⟨a, b⟩ := ih.vexVl s; ⟨a, b.trans v⟩,
   fun h => ih.novsr (h19 h), fun h => ih.noRexB (h20 h),
   fun h => ih.immune66 (h21 h), fun h => ih.refining66 (h22 h)⟩
private theorem opt_bool_eq_of_ne_not {o : Option Bool} {b : Bool}
    (hsome : o.isSome = true) (hne : (o == some (!b)) = false) : some b = o := by
  cases o with | none => cases hsome | some x => cases x <;> cases b <;> first | rfl | cases hne

private theorem applyGuardState_step_mono {st st1 stEnd : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat}
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hg : applyGuardState st fld op v = some st1)
    (hrec : !((st1.seenRep0 || st1.reqNotF3) && st1.reqF3) = true →
      (st1.seenModrmNt = true → st1.modIs3?.isSome = true) → ScanMono st1 stEnd) :
    ScanMono st stEnd := by
  rcases applyGuardState_elim hg with
    ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨b66, _, _, _, _, hq66, rfl⟩ |
    ⟨_, ⟨_, _, hf3, rfl⟩ | ⟨_, _, hf3, rfl⟩ | ⟨_, _, hnr, rfl⟩⟩ |
    ⟨bw, _, _, _, hqw, rfl⟩ | ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
    ⟨_, _, ⟨_, rfl⟩ | ⟨hqm, rfl⟩⟩ | ⟨_, _, hpp, rfl⟩ | ⟨_, _, hvl, rfl⟩ |
    ⟨_, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, _, rfl⟩
  case inl => exact hrec hnb hmnt
  case inr.inr.inr.inr.inr.inr.inl.inl => exact hrec hnb hmnt
  case inr.inr.inr.inl.inl =>
    exact sm_simple (hrec (by rw [hf3, Bool.and_false]; rfl) hmnt) rfl rfl rfl rfl rfl rfl
      id id id id (fun _ => rfl) (fun _ => rfl) id id (fun _ => rfl) (fun _ => rfl)
      (fun h => ⟨h, rfl⟩) (fun h => ⟨h, rfl⟩) id id id id
  case inr.inr.inr.inl.inr.inl =>
    exact sm_simple (hrec (by rw [hf3, Bool.and_false]; rfl) hmnt) rfl rfl rfl rfl rfl rfl
      id id id id (fun _ => rfl) id (fun _ => rfl) id (fun _ => rfl) (fun _ => rfl)
      (fun h => ⟨h, rfl⟩) (fun h => ⟨h, rfl⟩) id id id id
  case inr.inr.inr.inl.inr.inr =>
    exact sm_simple (hrec (by dsimp only; rw [hnr]; rfl) hmnt) rfl rfl rfl rfl rfl rfl
      id id id id (fun _ => rfl) id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun h => ⟨h, rfl⟩) (fun h => ⟨h, rfl⟩) id id id id
  all_goals
    refine sm_simple (hrec hnb hmnt) rfl rfl rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ ?_ id id id ?_ ?_ ?_ ?_ ?_ ?_ id id <;>
    try first | exact id | exact fun _ => rfl | exact fun h => ⟨h, rfl⟩
  · exact (opt_bool_eq_of_ne_not · hq66)
  · exact (opt_bool_eq_of_ne_not · hqw)
  · exact fun h => by rw [hqm] at h; cases h
  · exact fun h => ⟨rfl, (hpp h).symm⟩
  · exact fun h => ⟨rfl, (hvl h).symm⟩

private theorem of_bnot_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases h
private theorem of_bnot_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> first | rfl | cases h
private theorem bnot_of_false {b : Bool} (h : b = false) : (!b) = true := h ▸ rfl
private noncomputable def scanBrecGo (xs : List XedPatTok) :
    (PatScanState → Option PatScanState) ×'
      List.below (motive := fun _ => PatScanState → Option PatScanState) xs :=
  List.brecOn.go (motive := fun _ => PatScanState → Option PatScanState) xs scanPatToks._f
private theorem scanPatToks_brec_eq (xs : List XedPatTok) :
    List.rec (motive := fun l =>
        (PatScanState → Option PatScanState) ×'
          List.below (motive := fun _ => PatScanState → Option PatScanState) l)
      ⟨scanPatToks._f [] .unit, .unit⟩
      (fun head tail ih => ⟨scanPatToks._f (head :: tail) ih, ih⟩) xs = scanBrecGo xs := by
  delta scanBrecGo List.brecOn.go; rfl
private theorem scanPatToks_go_fst {xs : List XedPatTok} {s stEnd : PatScanState}
    (h : (List.brecOn.go (motive := fun _ => PatScanState → Option PatScanState)
      xs scanPatToks._f).1 s = some stEnd) : scanPatToks s xs = some stEnd := by
  delta scanPatToks List.brecOn; exact h
private theorem scan_step_eq (st : PatScanState) (t : XedPatTok) (rest : List XedPatTok) :
    scanPatToks st (t :: rest) = scanPatToks._f (t :: rest) (scanBrecGo rest) st := by
  conv => lhs; delta scanPatToks List.brecOn List.brecOn.go
  dsimp only; rw [scanPatToks_brec_eq]
private abbrev BrecFn (r : List XedPatTok) : Type :=
  (PatScanState → Option PatScanState) ×'
    List.below (motive := fun _ => PatScanState → Option PatScanState) r → Option PatScanState

private theorem sp_guard_eq_step {M : List XedPatTok → Type}
    {P : ∀ l, M l → Prop} {s : String} {n : Nat} {f : String} {o : XedGuardOp} {v : Nat}
    {r : List XedPatTok} {body : M (.guard s .eq n :: r)} {aDef : ∀ x, M x}
    (hb : P _ body) (hDef : ∀ x, P x (aDef x)) :
    P (.guard f o v :: r)
      (dite (f = s) (Eq.ndrec_symm (motive := fun f => M (.guard f o v :: r))
        (applyGuardState._sparseCasesOn_3 (motive := fun o => M (.guard s o v :: r)) o
          (dite (v = n) (Eq.ndrec_symm (motive := fun v => M (.guard s .eq v :: r)) body)
            fun _ => aDef _) fun _ => aDef _)) fun _ => aDef _) :=
  dite_ndrec_elim (P := fun f res => P (.guard f o v :: r) res)
    (sp_op_eq_elim (P := fun o res => P (.guard s o v :: r) res)
      (dite_ndrec_elim (P := fun v res => P (.guard s .eq v :: r) res) hb fun _ => hDef _)
      fun _ => hDef _) fun _ => hDef _

private theorem sp_cons_guard_eq {M : List XedPatTok → Type} {P : ∀ l, M l → Prop}
    {s : String} {n : Nat} {xs : List XedPatTok}
    {body : ∀ tl, M (.guard s .eq n :: tl)} {aDef : ∀ x, M x}
    (hb : ∀ tl, P _ (body tl)) (hDef : ∀ x, P x (aDef x)) :
    P xs (scanPatToks._sparseCasesOn_1 (motive := M) xs
      (fun hd tl => scanPatToks._sparseCasesOn_7 (motive := fun t => M (t :: tl)) hd
        (fun f o v => dite (f = s) (Eq.ndrec_symm (motive := fun f => M (.guard f o v :: tl))
          (applyGuardState._sparseCasesOn_3 (motive := fun o => M (.guard s o v :: tl)) o
            (dite (v = n) (Eq.ndrec_symm (motive := fun v => M (.guard s .eq v :: tl)) (body tl))
              fun _ => aDef _) fun _ => aDef _)) fun _ => aDef _)
        fun _ => aDef _) fun _ => aDef _) :=
  sp_cons_elim (fun _ tl => sp_guard_elim (P := fun t r => P (t :: tl) r)
    (fun _ _ _ => sp_guard_eq_step (hb tl) hDef) fun _ => hDef _) fun _ => hDef _

private theorem sp_cons_guard_neq {M : List XedPatTok → Type} {P : ∀ l, M l → Prop}
    {s : String} {n : Nat} {xs : List XedPatTok}
    {body : ∀ tl, M (.guard s .neq n :: tl)} {aDef : ∀ x, M x}
    (hb : ∀ tl, P _ (body tl)) (hDef : ∀ x, P x (aDef x)) :
    P xs (scanPatToks._sparseCasesOn_1 (motive := M) xs
      (fun hd tl => scanPatToks._sparseCasesOn_7 (motive := fun t => M (t :: tl)) hd
        (fun f o v => dite (f = s) (Eq.ndrec_symm (motive := fun f => M (.guard f o v :: tl))
          (scanPatToks._sparseCasesOn_17 (motive := fun o => M (.guard s o v :: tl)) o
            (dite (v = n) (Eq.ndrec_symm (motive := fun v => M (.guard s .neq v :: tl)) (body tl))
              fun _ => aDef _) fun _ => aDef _)) fun _ => aDef _)
        fun _ => aDef _) fun _ => aDef _) :=
  sp_cons_elim (fun _ tl => sp_guard_elim (P := fun t r => P (t :: tl) r)
    (fun _ o v => dite_ndrec_elim (P := fun f r => P (.guard f o v :: tl) r)
      (sp_op_neq_elim (P := fun o r => P (.guard s o v :: tl) r)
        (dite_ndrec_elim (P := fun v r => P (.guard s .neq v :: tl) r) (hb tl) fun _ => hDef _)
        fun _ => hDef _) fun _ => hDef _) fun _ => hDef _) fun _ => hDef _

private theorem scanPatToks_match1_elim {M : List XedPatTok → Type}
    (P : ∀ r, M r → Prop) (rest : List XedPatTok)
    (a1 : ∀ r, M (.capture "SRM" [.wild, .wild, .wild] :: r))
    (a2 : ∀ r, M (.capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: r))
    (a3 : ∀ x, M x) (h1 : ∀ r, P _ (a1 r)) (h2 : ∀ r, P _ (a2 r)) (h3 : ∀ x, P x (a3 x)) :
    P rest (scanPatToks.match_1 M rest a1 a2 a3) := by
  unfold scanPatToks.match_1
  refine sp_cons_elim (fun _ tl => sp_cap_elim (P := fun t r => P (t :: tl) r) (fun f bs =>
    dite_ndrec_elim (P := fun f r => P (.capture f bs :: tl) r)
      (sp_cons_elim (P := fun l r => P (.capture "SRM" l :: tl) r) (fun _ t1 =>
        sp_bv_wild_b0_elim (P := fun b r => P (.capture "SRM" (b :: t1) :: tl) r)
          (sp_cons_elim (P := fun l r => P (.capture "SRM" (.wild :: l) :: tl) r) (fun _ t2 =>
            sp_bv_wild_elim (P := fun b r => P (.capture "SRM" (.wild :: b :: t2) :: tl) r)
              (sp_cons_elim (P := fun l r => P (.capture "SRM" (.wild :: .wild :: l) :: tl) r)
                (fun _ t3 => sp_bv_wild_elim
                  (P := fun b r => P (.capture "SRM" (.wild :: .wild :: b :: t3) :: tl) r)
                  (sp_nil_elim
                    (P := fun l r => P (.capture "SRM" (.wild :: .wild :: .wild :: l) :: tl) r)
                    (h1 tl) fun _ => h3 _) fun _ => h3 _) fun _ => h3 _) fun _ => h3 _)
            fun _ => h3 _)
          (sp_cons_elim (P := fun l r => P (.capture "SRM" (.b0 :: l) :: tl) r) (fun _ t2 =>
            sp_bv_b0_elim (P := fun b r => P (.capture "SRM" (.b0 :: b :: t2) :: tl) r)
              (sp_cons_elim (P := fun l r => P (.capture "SRM" (.b0 :: .b0 :: l) :: tl) r)
                (fun _ t3 => sp_bv_b0_elim
                  (P := fun b r => P (.capture "SRM" (.b0 :: .b0 :: b :: t3) :: tl) r)
                  (sp_nil_elim
                    (P := fun l r => P (.capture "SRM" (.b0 :: .b0 :: .b0 :: l) :: tl) r)
                    (sp_cons_guard_eq (M := fun l => M (.capture "SRM" [.b0, .b0, .b0] :: l))
                      (P := fun l r => P (.capture "SRM" [.b0, .b0, .b0] :: l) r)
                      (aDef := fun l => a3 (.capture "SRM" [.b0, .b0, .b0] :: l))
                      h2 fun _ => h3 _) fun _ => h3 _) fun _ => h3 _) fun _ => h3 _)
              fun _ => h3 _) fun _ => h3 _) fun _ => h3 _) fun _ => h3 _) fun _ => h3 _)
      fun _ => h3 _) fun _ => h3 _

private def BitsElimProp (st stEnd : PatScanState) (bs : List XedBitVal)
    (rest : List XedPatTok) : Prop :=
  (∃ b, bits8ToByte? bs = some b ∧
    !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt) = true ∧
    scanPatToks { st with opcodes := st.opcodes ++ [b] } rest = some stEnd) ∨
  (∃ hi rest2, bits8ToByte? bs = none ∧ bits5ToNat? bs = some hi ∧
    rest = .capture "SRM" [.wild, .wild, .wild] :: rest2 ∧
    !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none) = true ∧
    scanPatToks { st with srmBase? := some (UInt8.ofNat (hi * 8)) } rest2 = some stEnd) ∨
  (∃ hi rest2, bits8ToByte? bs = none ∧ bits5ToNat? bs = some hi ∧
    rest = .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2 ∧
    !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt) = true ∧
    scanPatToks { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] }
      rest2 = some stEnd)

public theorem scanPatToks_bits_elim {st stEnd : PatScanState}
    {bs : List XedBitVal} {rest : List XedPatTok}
    (h : scanPatToks st (.bits bs :: rest) = some stEnd) :
    (∃ b, bits8ToByte? bs = some b ∧
      !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt) = true ∧
      scanPatToks { st with opcodes := st.opcodes ++ [b] } rest = some stEnd) ∨
    (∃ hi rest2, bits8ToByte? bs = none ∧ bits5ToNat? bs = some hi ∧
      rest = .capture "SRM" [.wild, .wild, .wild] :: rest2 ∧
      !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none) = true ∧
      scanPatToks { st with srmBase? := some (UInt8.ofNat (hi * 8)) } rest2 = some stEnd) ∨
    (∃ hi rest2, bits8ToByte? bs = none ∧ bits5ToNat? bs = some hi ∧
      rest = .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2 ∧
      !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt) = true ∧
      scanPatToks { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] }
        rest2 = some stEnd) := by
  change BitsElimProp st stEnd bs rest; rw [scan_step_eq] at h
  unfold scanPatToks._f scanPatToks.match_14 at h; dsimp only at h
  cases hb : bits8ToByte? bs with
  | some b =>
    rw [hb] at h; unfold scanPatToks.match_10 at h; dsimp only at h
    have ⟨hf, hs⟩ := elim_ite_none_some h
    exact Or.inl ⟨b, hb, bnot_of_false hf, scanPatToks_go_fst hs⟩
  | none =>
    rw [hb] at h; unfold scanPatToks.match_10 at h; dsimp only at h; revert h
    refine scanPatToks_match1_elim (M := BrecFn)
      (fun r f => f (scanBrecGo r) = some stEnd → BitsElimProp st stEnd bs r)
      rest _ _ (fun _ _ => none) ?_ ?_ (fun _ h => nomatch h)
    · intro r2 h; cases h5 : bits5ToNat? bs with
      | none => rw [h5] at h; cases h
      | some hi =>
        rw [h5] at h; dsimp only [scanBrecGo] at h; have ⟨hf, hs⟩ := elim_ite_none_some h
        exact Or.inr (Or.inl ⟨hi, r2, hb, h5, rfl, bnot_of_false hf, scanPatToks_go_fst hs⟩)
    · intro r2 h; cases h5 : bits5ToNat? bs with
      | none => rw [h5] at h; cases h
      | some hi =>
        rw [h5] at h; dsimp only [scanBrecGo] at h; have ⟨hf, hs⟩ := elim_ite_none_some h
        exact Or.inr (Or.inr ⟨hi, r2, hb, h5, rfl, bnot_of_false hf, scanPatToks_go_fst hs⟩)

private def CaptureElimProp (st stEnd : PatScanState) (fld : String)
    (bs : List XedBitVal) (rest : List XedPatTok) : Prop :=
  (∃ mid rp rest2 rf,
    (mid = [] ∨ mid = [.guard "BCRC" .eq 0, .guard "UBIT" .eq 1]) ∧
    fld = "MOD" ∧ bs = [.b1, .b1] ∧
    rest = .guard "MOD" .eq 3 :: mid ++
      [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]] ++ rest2 ∧
    !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
    parseRegPat? rp = some rf ∧
    scanPatToks { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some true, regFixed? := rf } rest2 = some stEnd) ∨
  (∃ mid rp rest2 rf,
    (mid = [] ∨ mid = [.guard "UBIT" .eq 1]) ∧
    fld = "MOD" ∧ bs = [.wild, .wild] ∧
    rest = .guard "MOD" .neq 3 :: mid ++
      [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]] ++ rest2 ∧
    !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
    parseRegPat? rp = some rf ∧
    scanPatToks { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some false, regFixed? := rf } rest2 = some stEnd)

private theorem elim_wild3 {M : List XedBitVal → Type} {P : ∀ l, M l → Prop}
    {xs : List XedBitVal} {aOk : M [.wild, .wild, .wild]} {aDef : ∀ x, M x}
    (hOk : P _ aOk) (hDef : ∀ x, P x (aDef x)) :
    P xs (scanPatToks._sparseCasesOn_1 (motive := M) xs (fun h0 t1 =>
      scanPatToks._sparseCasesOn_4 (motive := fun b => M (b :: t1)) h0
        (scanPatToks._sparseCasesOn_1 (motive := fun l => M (.wild :: l)) t1 (fun h1 t2 =>
          scanPatToks._sparseCasesOn_4 (motive := fun b => M (.wild :: b :: t2)) h1
            (scanPatToks._sparseCasesOn_1 (motive := fun l => M (.wild :: .wild :: l)) t2
              (fun h2 t3 => scanPatToks._sparseCasesOn_4
                (motive := fun b => M (.wild :: .wild :: b :: t3)) h2
                (scanPatToks._sparseCasesOn_5 (motive := fun l => M (.wild :: .wild :: .wild :: l))
                  t3 aOk fun _ => aDef _) fun _ => aDef _) fun _ => aDef _)
            fun _ => aDef _) fun _ => aDef _) fun _ => aDef _) fun _ => aDef _) :=
  sp_cons_elim (fun _ t1 => sp_bv_wild_elim (P := fun b r => P (b :: t1) r)
    (sp_cons_elim (P := fun l r => P (.wild :: l) r) (fun _ t2 =>
      sp_bv_wild_elim (P := fun b r => P (.wild :: b :: t2) r)
        (sp_cons_elim (P := fun l r => P (.wild :: .wild :: l) r) (fun _ t3 =>
          sp_bv_wild_elim (P := fun b r => P (.wild :: .wild :: b :: t3) r)
            (sp_nil_elim (P := fun l r => P (.wild :: .wild :: .wild :: l) r)
              hOk fun _ => hDef _) fun _ => hDef _) fun _ => hDef _) fun _ => hDef _)
      fun _ => hDef _) fun _ => hDef _) fun _ => hDef _
private theorem elim_reg_rm_pat {M : List XedPatTok → Type}
    (P : ∀ l, M l → Prop) (fReg : String) (rp : List XedBitVal) (tl : List XedPatTok)
    (aOk : ∀ r, M (.capture "REG" rp :: .capture "RM" [.wild, .wild, .wild] :: r))
    (aDef : ∀ x, M x) (hOk : ∀ r, P _ (aOk r)) (hDef : ∀ x, P x (aDef x)) :
    P (.capture fReg rp :: tl)
      (dite (fReg = "REG") (Eq.ndrec_symm (motive := fun f => M (.capture f rp :: tl))
        (scanPatToks._sparseCasesOn_1 (motive := fun l => M (.capture "REG" rp :: l)) tl
          (fun head tail =>
            scanPatToks._sparseCasesOn_2 (motive := fun t => M (.capture "REG" rp :: t :: tail))
              head (fun fld bs => dite (fld = "RM")
                (Eq.ndrec_symm (motive := fun f => M (.capture "REG" rp :: .capture f bs :: tail))
                  (scanPatToks._sparseCasesOn_1
                    (motive := fun l => M (.capture "REG" rp :: .capture "RM" l :: tail)) bs
                    (fun h0 t1 => scanPatToks._sparseCasesOn_4
                      (motive := fun b => M (.capture "REG" rp :: .capture "RM" (b :: t1) :: tail))
                      h0 (scanPatToks._sparseCasesOn_1
                        (motive := fun l =>
                          M (.capture "REG" rp :: .capture "RM" (.wild :: l) :: tail)) t1
                        (fun h1 t2 => scanPatToks._sparseCasesOn_4
                          (motive := fun b =>
                            M (.capture "REG" rp :: .capture "RM" (.wild :: b :: t2) :: tail)) h1
                          (scanPatToks._sparseCasesOn_1
                            (motive := fun l =>
                              M (.capture "REG" rp :: .capture "RM" (.wild :: .wild :: l) :: tail))
                            t2 (fun h2 t3 => scanPatToks._sparseCasesOn_4
                              (motive := fun b => M (.capture "REG" rp :: .capture "RM"
                                (.wild :: .wild :: b :: t3) :: tail)) h2
                              (scanPatToks._sparseCasesOn_5
                                (motive := fun l => M (.capture "REG" rp :: .capture "RM"
                                  (.wild :: .wild :: .wild :: l) :: tail)) t3
                                (aOk tail) fun _ => aDef _) fun _ => aDef _)
                            fun _ => aDef _) fun _ => aDef _)
                        fun _ => aDef _) fun _ => aDef _) fun _ => aDef _))
                fun _ => aDef _) fun _ => aDef _) fun _ => aDef _)) fun _ => aDef _) :=
  dite_ndrec_elim (P := fun f r => P (.capture f rp :: tl) r)
    (sp_cons_elim (P := fun l r => P (.capture "REG" rp :: l) r) (fun _ r2 =>
      sp_cap_elim (P := fun t r => P (.capture "REG" rp :: t :: r2) r) (fun _ bs =>
        dite_ndrec_elim (P := fun f r => P (.capture "REG" rp :: .capture f bs :: r2) r)
          (elim_wild3 (M := fun l => M (.capture "REG" rp :: .capture "RM" l :: r2))
            (P := fun l r => P (.capture "REG" rp :: .capture "RM" l :: r2) r)
            (hOk r2) fun _ => hDef _) fun _ => hDef _) fun _ => hDef _) fun _ => hDef _)
    fun _ => hDef _
private theorem scan_cap_leaf {st stEnd : PatScanState} {ev is3 : Bool}
    {rp : List XedBitVal} {rest2 : List XedPatTok}
    (h : (if (st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true then none
      else (parseRegPat? rp).bind fun rf =>
        (List.brecOn.go (motive := fun _ => PatScanState → Option PatScanState)
          rest2 scanPatToks._f).1
          { st with
            seenEvex := if ev then true else st.seenEvex
            modIs3? := some is3, regFixed? := rf }) = some stEnd) :
    !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
    ∃ rf, parseRegPat? rp = some rf ∧
      scanPatToks { st with
        seenEvex := st.seenEvex || ev
        modIs3? := some is3, regFixed? := rf } rest2 = some stEnd := by
  have ⟨hf, hb⟩ := elim_ite_none_some h
  rcases Option.bind_eq_some_iff.mp hb with ⟨rf, hpr, hrec⟩
  have hev : (if ev then true else st.seenEvex) = (st.seenEvex || ev) := by
    cases ev <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true]
  exact ⟨bnot_of_false hf, rf, hpr, hev ▸ scanPatToks_go_fst hrec⟩

private theorem scanPatToks_capture_elim_cons {M : List XedPatTok → Type}
    {P : ∀ l, M l → Prop} {xs : List XedPatTok}
    {body : ∀ fReg rp tl, M (.capture fReg rp :: tl)} {aDef : ∀ x, M x}
    (hb : ∀ fReg rp tl, P _ (body fReg rp tl)) (hDef : ∀ x, P x (aDef x)) :
    P xs (scanPatToks._sparseCasesOn_1 (motive := M) xs
      (fun hd tl => scanPatToks._sparseCasesOn_2 (motive := fun t => M (t :: tl)) hd
        (fun fReg rp => body fReg rp tl) fun _ => aDef _) fun _ => aDef _) :=
  sp_cons_elim (fun _ tl => sp_cap_elim (P := fun t r => P (t :: tl) r)
    (fun fReg rp => hb fReg rp tl) fun _ => hDef _) fun _ => hDef _
public theorem scanPatToks_capture_elim {st stEnd : PatScanState} {fld : String}
    {bs : List XedBitVal} {rest : List XedPatTok}
    (h : scanPatToks st (.capture fld bs :: rest) = some stEnd) :
    (∃ mid rp rest2 rf,
      (mid = [] ∨ mid = [.guard "BCRC" .eq 0, .guard "UBIT" .eq 1]) ∧
      fld = "MOD" ∧ bs = [.b1, .b1] ∧
      rest = .guard "MOD" .eq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]] ++ rest2 ∧
      !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
      parseRegPat? rp = some rf ∧
      scanPatToks { st with
        seenEvex := st.seenEvex || !mid.isEmpty
        modIs3? := some true, regFixed? := rf } rest2 = some stEnd) ∨
    (∃ mid rp rest2 rf,
      (mid = [] ∨ mid = [.guard "UBIT" .eq 1]) ∧
      fld = "MOD" ∧ bs = [.wild, .wild] ∧
      rest = .guard "MOD" .neq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]] ++ rest2 ∧
      !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
      parseRegPat? rp = some rf ∧
      scanPatToks { st with
        seenEvex := st.seenEvex || !mid.isEmpty
        modIs3? := some false, regFixed? := rf } rest2 = some stEnd) := by
  change CaptureElimProp st stEnd fld bs rest; rw [scan_step_eq] at h; revert h
  let Q := fun f l r (fn : BrecFn r) =>
    fn (scanBrecGo r) = some stEnd → CaptureElimProp st stEnd f l r
  change Q fld bs rest (fun b => scanPatToks._f (.capture fld bs :: rest) b st)
  unfold scanPatToks._f scanPatToks.match_14; dsimp only
  have hN : ∀ {f l r}, Q f l r (fun _ => none) := fun h => nomatch h
  refine dite_ndrec_elim (M := fun _ => BrecFn rest) (P := fun f => Q f bs rest)
    (sp_cons_elim (M := fun _ => BrecFn rest) (P := fun l => Q "MOD" l rest)
      (fun _ t1 => sp_bv_b1_wild_elim (M := fun _ => BrecFn rest)
        (P := fun b => Q "MOD" (b :: t1) rest) ?_ ?_ fun _ => hN) fun _ => hN) fun _ => hN
  · refine sp_cons_elim (M := fun _ => BrecFn rest) (P := fun l => Q "MOD" (.b1 :: l) rest)
      (fun _ t2 => sp_bv_b1_elim (M := fun _ => BrecFn rest)
        (P := fun b => Q "MOD" (.b1 :: b :: t2) rest)
        (sp_nil_elim (M := fun _ => BrecFn rest) (P := fun l => Q "MOD" (.b1 :: .b1 :: l) rest)
          ?_ fun _ => hN) fun _ => hN) fun _ => hN
    refine sp_cons_guard_eq (M := BrecFn) (P := Q "MOD" [.b1, .b1]) (aDef := fun _ _ => none)
      (fun _ => sp_cons_elim (M := fun r => BrecFn (.guard "MOD" .eq 3 :: r))
        (P := fun r => Q "MOD" [.b1, .b1] (.guard "MOD" .eq 3 :: r)) (fun _ r2 =>
        sp_guard_cap_elim (M := fun t => BrecFn (.guard "MOD" .eq 3 :: t :: r2))
          (P := fun t => Q "MOD" [.b1, .b1] (.guard "MOD" .eq 3 :: t :: r2))
          (fun _ _ _ => ?_) (fun fReg rp => ?_) fun _ => hN) fun _ => hN) fun _ => hN
    · let pfx : List XedPatTok := [.guard "MOD" .eq 3, .guard "BCRC" .eq 0, .guard "UBIT" .eq 1]
      refine sp_guard_eq_step (M := fun r => BrecFn (.guard "MOD" .eq 3 :: r))
        (P := fun r => Q "MOD" [.b1, .b1] (.guard "MOD" .eq 3 :: r)) (aDef := fun _ _ => none)
        (sp_cons_guard_eq (M := fun r => BrecFn (.guard "MOD" .eq 3 :: .guard "BCRC" .eq 0 :: r))
          (P := fun r => Q "MOD" [.b1, .b1] (.guard "MOD" .eq 3 :: .guard "BCRC" .eq 0 :: r))
          (aDef := fun _ _ => none) (fun _ => scanPatToks_capture_elim_cons
            (M := fun r => BrecFn (pfx ++ r)) (P := fun r => Q "MOD" [.b1, .b1] (pfx ++ r))
            (aDef := fun _ _ => none) (fun fReg rp r4 =>
            elim_reg_rm_pat (M := fun l => BrecFn (pfx ++ l))
              (P := fun l => Q "MOD" [.b1, .b1] (pfx ++ l)) fReg rp r4 _ (fun _ _ => none)
              (fun rest2 h => by
                dsimp only [scanBrecGo] at h
                have ⟨hok, rf, hpr, hrec⟩ := scan_cap_leaf (ev := true) (is3 := true) h
                exact Or.inl ⟨[.guard "BCRC" .eq 0, .guard "UBIT" .eq 1], rp, rest2, rf,
                  Or.inr rfl, rfl, rfl, rfl, hok, hpr, hrec⟩) fun _ => hN) fun _ => hN)
          fun _ => hN) fun _ => hN
    · exact elim_reg_rm_pat (M := fun l => BrecFn (.guard "MOD" .eq 3 :: l))
        (P := fun l => Q "MOD" [.b1, .b1] (.guard "MOD" .eq 3 :: l)) fReg rp r2 _ (fun _ _ => none)
        (fun rest2 h => by
          dsimp only [scanBrecGo] at h
          have ⟨hok, rf, hpr, hrec⟩ := scan_cap_leaf (ev := false) (is3 := true) h
          exact Or.inl ⟨[], rp, rest2, rf, Or.inl rfl, rfl, rfl, rfl, hok, hpr, hrec⟩) fun _ => hN
  · refine sp_cons_elim (M := fun _ => BrecFn rest) (P := fun l => Q "MOD" (.wild :: l) rest)
      (fun _ t2 => sp_bv_wild_elim (M := fun _ => BrecFn rest)
        (P := fun b => Q "MOD" (.wild :: b :: t2) rest)
        (sp_nil_elim (M := fun _ => BrecFn rest) (P := fun l => Q "MOD" (.wild :: .wild :: l) rest)
          ?_ fun _ => hN) fun _ => hN) fun _ => hN
    refine sp_cons_guard_neq (M := BrecFn) (P := Q "MOD" [.wild, .wild]) (aDef := fun _ _ => none)
      (fun _ => sp_cons_elim (M := fun r => BrecFn (.guard "MOD" .neq 3 :: r))
        (P := fun r => Q "MOD" [.wild, .wild] (.guard "MOD" .neq 3 :: r)) (fun _ r2 =>
        sp_guard_cap_elim (M := fun t => BrecFn (.guard "MOD" .neq 3 :: t :: r2))
          (P := fun t => Q "MOD" [.wild, .wild] (.guard "MOD" .neq 3 :: t :: r2))
          (fun _ _ _ => ?_) (fun fReg rp => ?_) fun _ => hN) fun _ => hN) fun _ => hN
    · let pfx : List XedPatTok := [.guard "MOD" .neq 3, .guard "UBIT" .eq 1]
      refine sp_guard_eq_step (M := fun r => BrecFn (.guard "MOD" .neq 3 :: r))
        (P := fun r => Q "MOD" [.wild, .wild] (.guard "MOD" .neq 3 :: r)) (aDef := fun _ _ => none)
        (scanPatToks_capture_elim_cons (M := fun r => BrecFn (pfx ++ r))
          (P := fun r => Q "MOD" [.wild, .wild] (pfx ++ r)) (aDef := fun _ _ => none)
          (fun fReg rp r3 => elim_reg_rm_pat (M := fun l => BrecFn (pfx ++ l))
            (P := fun l => Q "MOD" [.wild, .wild] (pfx ++ l)) fReg rp r3 _ (fun _ _ => none)
            (fun rest2 h => by
              dsimp only [scanBrecGo] at h
              have ⟨hok, rf, hpr, hrec⟩ := scan_cap_leaf (ev := true) (is3 := false) h
              exact Or.inr ⟨[.guard "UBIT" .eq 1], rp, rest2, rf,
                Or.inr rfl, rfl, rfl, rfl, hok, hpr, hrec⟩) fun _ => hN) fun _ => hN) fun _ => hN
    · exact elim_reg_rm_pat (M := fun l => BrecFn (.guard "MOD" .neq 3 :: l))
        (P := fun l => Q "MOD" [.wild, .wild] (.guard "MOD" .neq 3 :: l))
        fReg rp r2 _ (fun _ _ => none) (fun rest2 h => by
          dsimp only [scanBrecGo] at h
          have ⟨hok, rf, hpr, hrec⟩ := scan_cap_leaf (ev := false) (is3 := false) h
          exact Or.inr ⟨[], rp, rest2, rf, Or.inl rfl, rfl, rfl, rfl, hok, hpr, hrec⟩) fun _ => hN

private noncomputable def applyNtState (st : PatScanState) (nm : String) : Option PatScanState :=
  if nm == "MODRM" then
    if st.modIs3? != some false || st.seenModrmNt || st.immShape != .none then none
    else some { st with seenModrmNt := true }
  else if nm == "DF64" then some { st with hasDf64 := true }
  else if nm == "FORCE64" then some { st with hasForce64 := true }
  else if nm == "IMMUNE66" then some { st with seenImmune66 := true }
  else if nm == "REFINING66" || nm == "IGNORE66" then some { st with seenRefining66 := true }
  else if nm == "IMMUNE66_LOOP64" then if !st.hasDf64 then none else some st
  else if nm == "BRANCH_HINT" || nm == "CET_NO_TRACK" || nm == "REMOVE_SEGMENT" then some st
  else if nm == "ESIZE_32_BITS" then some { st with seenEvex := true, evexEsize := 32 }
  else if nm == "ESIZE_64_BITS" then some { st with seenEvex := true, evexEsize := 64 }
  else if nm == "NELEM_FULL" || nm == "NELEM_FULLMEM" then
    some { st with seenEvex := true, evexNelem := if st.evexEsize == 64 then 8 else 16 }
  else if nm == "NELEM_ONE" then some { st with seenEvex := true, evexNelem := 1 }
  else if nm == "NELEM_TUPLE4" then some { st with seenEvex := true, evexNelem := 4 }
  else match ntImmShape? nm with
    | some ish => if st.immShape != .none then none else some { st with immShape := ish }
    | none => none

private theorem opt_bind_ite {α β : Type} (c : Bool) (a b : Option α) (f : α → Option β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by cases c <;> rfl
private theorem scanPatToks_nt_bind (st : PatScanState) (nm : String) (rest : List XedPatTok) :
    scanPatToks st (.nt nm :: rest) =
      (applyNtState st nm).bind (fun st' => scanPatToks st' rest) := by
  rw [scan_step_eq]; unfold scanPatToks._f scanPatToks.match_14
  dsimp only [applyNtState, scanBrecGo]; repeat rw [opt_bind_ite]
  cases ntImmShape? nm with
  | none => dsimp only [Option.bind]; delta scanPatToks List.brecOn; rfl
  | some _ =>
    dsimp only; rw [opt_bind_ite]; dsimp only [Option.bind]; delta scanPatToks List.brecOn; rfl
private def NtElimProp (st stEnd : PatScanState) (nm : String) (rest : List XedPatTok) : Prop :=
  (nm = "MODRM" ∧ st.modIs3? = some false ∧ st.seenModrmNt = false ∧ st.immShape = .none ∧
    scanPatToks { st with seenModrmNt := true } rest = some stEnd) ∨
  (nm = "DF64" ∧ scanPatToks { st with hasDf64 := true } rest = some stEnd) ∨
  (nm = "FORCE64" ∧ scanPatToks { st with hasForce64 := true } rest = some stEnd) ∨
  (nm = "IMMUNE66" ∧ scanPatToks { st with seenImmune66 := true } rest = some stEnd) ∨
  ((nm = "REFINING66" ∨ nm = "IGNORE66") ∧
    scanPatToks { st with seenRefining66 := true } rest = some stEnd) ∨
  (nm = "IMMUNE66_LOOP64" ∧ st.hasDf64 = true ∧ scanPatToks st rest = some stEnd) ∨
  ((nm = "BRANCH_HINT" ∨ nm = "CET_NO_TRACK" ∨ nm = "REMOVE_SEGMENT") ∧
    scanPatToks st rest = some stEnd) ∨
  (∃ sz, ((nm = "ESIZE_32_BITS" ∧ sz = 32) ∨ (nm = "ESIZE_64_BITS" ∧ sz = 64)) ∧
    scanPatToks { st with seenEvex := true, evexEsize := sz } rest = some stEnd) ∨
  ((nm = "NELEM_FULL" ∨ nm = "NELEM_FULLMEM") ∧
    scanPatToks { st with seenEvex := true, evexNelem := if st.evexEsize == 64 then 8 else 16 }
      rest = some stEnd) ∨
  (∃ ne, ((nm = "NELEM_ONE" ∧ ne = 1) ∨ (nm = "NELEM_TUPLE4" ∧ ne = 4)) ∧
    scanPatToks { st with seenEvex := true, evexNelem := ne } rest = some stEnd) ∨
  (∃ ish, ntImmShape? nm = some ish ∧ st.immShape = .none ∧
    scanPatToks { st with immShape := ish } rest = some stEnd)
private theorem beq_or_two {a b c : String} (h : ((a == b) || (a == c)) = true) :
    a = b ∨ a = c := ((Bool.or_eq_true _ _).mp h).imp beq_iff_eq.mp beq_iff_eq.mp
private theorem nt_arm_esize {st stEnd : PatScanState} {nm : String} {rest : List XedPatTok}
    {sz : Nat} (h1 : (nm = "ESIZE_32_BITS" ∧ sz = 32) ∨ (nm = "ESIZE_64_BITS" ∧ sz = 64))
    (hs : scanPatToks { st with seenEvex := true, evexEsize := sz } rest = some stEnd) :
    NtElimProp st stEnd nm rest :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sz, h1, hs⟩)))))))
private theorem nt_arm_nelem {st stEnd : PatScanState} {nm : String} {rest : List XedPatTok}
    {ne : Nat} (h1 : (nm = "NELEM_ONE" ∧ ne = 1) ∨ (nm = "NELEM_TUPLE4" ∧ ne = 4))
    (hs : scanPatToks { st with seenEvex := true, evexNelem := ne } rest = some stEnd) :
    NtElimProp st stEnd nm rest :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨ne, h1, hs⟩)))))))))

public theorem scanPatToks_nt_elim {st stEnd : PatScanState} {nm : String}
    {rest : List XedPatTok} (h : scanPatToks st (.nt nm :: rest) = some stEnd) :
    (nm = "MODRM" ∧ st.modIs3? = some false ∧ st.seenModrmNt = false ∧ st.immShape = .none ∧
      scanPatToks { st with seenModrmNt := true } rest = some stEnd) ∨
    (nm = "DF64" ∧ scanPatToks { st with hasDf64 := true } rest = some stEnd) ∨
    (nm = "FORCE64" ∧ scanPatToks { st with hasForce64 := true } rest = some stEnd) ∨
    (nm = "IMMUNE66" ∧ scanPatToks { st with seenImmune66 := true } rest = some stEnd) ∨
    ((nm = "REFINING66" ∨ nm = "IGNORE66") ∧
      scanPatToks { st with seenRefining66 := true } rest = some stEnd) ∨
    (nm = "IMMUNE66_LOOP64" ∧ st.hasDf64 = true ∧ scanPatToks st rest = some stEnd) ∨
    ((nm = "BRANCH_HINT" ∨ nm = "CET_NO_TRACK" ∨ nm = "REMOVE_SEGMENT") ∧
      scanPatToks st rest = some stEnd) ∨
    (∃ sz, ((nm = "ESIZE_32_BITS" ∧ sz = 32) ∨ (nm = "ESIZE_64_BITS" ∧ sz = 64)) ∧
      scanPatToks { st with seenEvex := true, evexEsize := sz } rest = some stEnd) ∨
    ((nm = "NELEM_FULL" ∨ nm = "NELEM_FULLMEM") ∧
      scanPatToks { st with seenEvex := true, evexNelem := if st.evexEsize == 64 then 8 else 16 }
        rest = some stEnd) ∨
    (∃ ne, ((nm = "NELEM_ONE" ∧ ne = 1) ∨ (nm = "NELEM_TUPLE4" ∧ ne = 4)) ∧
      scanPatToks { st with seenEvex := true, evexNelem := ne } rest = some stEnd) ∨
    (∃ ish, ntImmShape? nm = some ish ∧ st.immShape = .none ∧
      scanPatToks { st with immShape := ish } rest = some stEnd) := by
  change NtElimProp st stEnd nm rest; rw [scanPatToks_nt_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨st1, ha, hs⟩
  dsimp only [applyNtState] at ha
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      Or.inr (Or.inl ⟨beq_iff_eq.mp hc, Option.some.inj ha ▸ hs⟩)) (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp hc, Option.some.inj ha ▸ hs⟩))) (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp hc, Option.some.inj ha ▸ hs⟩)))) (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_or_two hc, Option.some.inj ha ▸ hs⟩)))))
      (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha => let ⟨hdf, hs1⟩ := elim_ite_none_some ha
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨beq_iff_eq.mp hc, of_bnot_false hdf, Option.some.inj hs1 ▸ hs⟩)))))) (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨((Bool.or_eq_true _ _).mp hc).elim (fun h12 => (beq_or_two h12).imp id Or.inl)
          (fun h3 => Or.inr (Or.inr (beq_iff_eq.mp h3))), Option.some.inj ha ▸ hs⟩)))))))
      (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      nt_arm_esize (Or.inl ⟨beq_iff_eq.mp hc, rfl⟩) (Option.some.inj ha ▸ hs)) (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      nt_arm_esize (Or.inr ⟨beq_iff_eq.mp hc, rfl⟩) (Option.some.inj ha ▸ hs)) (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨beq_or_two hc, Option.some.inj ha ▸ hs⟩))))))))) (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      nt_arm_nelem (Or.inl ⟨beq_iff_eq.mp hc, rfl⟩) (Option.some.inj ha ▸ hs)) (fun _ ha =>
    elim_bool_ite_some ha (fun hc ha =>
      nt_arm_nelem (Or.inr ⟨beq_iff_eq.mp hc, rfl⟩) (Option.some.inj ha ▸ hs))
      (fun _ ha => ?_))))))))))))
  · have ⟨hok, hs1⟩ := elim_ite_none_some ha; cases Option.some.inj hs1
    have ⟨h1, himm⟩ := Bool.or_eq_false_iff.mp hok; have ⟨hmod, hnt⟩ := Bool.or_eq_false_iff.mp h1
    exact Or.inl ⟨beq_iff_eq.mp hc, bne_eq_false_iff_eq.mp hmod, hnt,
      bne_eq_false_iff_eq.mp himm, hs⟩
  · cases hni : ntImmShape? nm with
    | none => rw [hni] at ha; cases ha
    | some ish =>
      rw [hni] at ha; dsimp only at ha
      have ⟨himm, hs1⟩ := elim_ite_none_some ha; cases Option.some.inj hs1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ish, hni, bne_eq_false_iff_eq.mp himm, hs⟩)))))))))

private theorem scanMono_push_op {st stEnd : PatScanState} {b : UInt8}
    (hok : !(st.srmBase?.isSome || st.modIs3?.isSome ||
      st.immShape != .none || st.seenModrmNt) = true)
    (ih : ScanMono { st with opcodes := st.opcodes ++ [b] } stEnd) : ScanMono st stEnd := by
  rcases ih.opPrefix with ⟨ex, hex⟩
  exact { ih with
    opPrefix := ⟨b :: ex, by rw [hex, List.append_assoc]; rfl⟩
    opFrozen := fun hbad => by
      have ⟨h123, h4⟩ := Bool.or_eq_false_iff.mp (of_bnot_true hok)
      have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp h123; have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
      rw [h1, h2, h4, h3] at hbad; cases hbad }
private theorem scanMono_set_mod {st stEnd : PatScanState} {is3 ev : Bool} {rf : Option Nat}
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hok : !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true)
    (ih : ScanMono { st with
      seenEvex := st.seenEvex || ev, modIs3? := some is3, regFixed? := rf } stEnd) :
    ScanMono st stEnd := by
  have hopEq := ih.opFrozen
    (by dsimp only [Option.isSome]; rw [Bool.or_true, Bool.true_or, Bool.true_or])
  have hsrmEq := ih.srmFrozen (by dsimp only [Option.isSome]; rfl)
  have ⟨hf1, hf3⟩ := Bool.or_eq_false_iff.mp (of_bnot_true hok)
  have ⟨hf1a, hf1b⟩ := Bool.or_eq_false_iff.mp hf1
  exact { ih with
    evex := fun hev => ih.evex (by dsimp only; rw [hev, Bool.true_or])
    opPrefix := ⟨[], by rw [List.append_nil]; exact hopEq⟩
    opFrozen := fun _ => hopEq, srmEq := fun _ => hsrmEq, srmFrozen := fun _ => hsrmEq
    modEq := fun hmod => by rw [hf1a] at hmod; cases hmod
    modFrozen := fun hbad => by
      exfalso; rcases (Bool.or_eq_true _ _).mp hbad with h12 | h3
      · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
        · rw [hf1b] at h1; cases h1
        · have hm := hmnt h2; rw [hf1a] at hm; cases hm
      · rw [hf3] at h3; cases h3
    modrmNtFrozen := fun him => by rw [hf3] at him; cases him }
private theorem scanPatToks_mono_aux (n : Nat) :
    ∀ {st : PatScanState} {toks : List XedPatTok} {stEnd : PatScanState},
      toks.length ≤ n → !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd → ScanMono st stEnd := by
  induction n with
  | zero =>
    intro st toks stEnd hlen hnb _ h; cases toks with
    | cons _ _ => cases hlen
    | nil =>
      change some st = some stEnd at h; cases Option.some.inj h
      refine ⟨⟨[], (List.append_nil _).symm⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, id, fun _ => rfl, fun _ => rfl, id, id, id, id,
        fun _ => rfl, fun h0 => ⟨h0, ?_⟩, fun h0 => ⟨h0, ?_⟩, id, fun _ => rfl, fun _ => rfl,
        fun h0 => ⟨h0, rfl⟩, fun h0 => ⟨h0, rfl⟩, id, id, id, id⟩
      · rw [h0, Bool.true_or, Bool.true_and, Bool.not_eq_true'] at hnb; exact hnb
      · rw [h0, Bool.or_true, Bool.true_and, Bool.not_eq_true'] at hnb; exact hnb
  | succ n ih =>
    intro st toks stEnd hlen hnb hmnt h; cases toks with
    | nil => exact ih (toks := []) (Nat.zero_le n) hnb hmnt h
    | cons tok rest =>
      have hrest_le : rest.length ≤ n := Nat.le_of_succ_le_succ hlen
      cases tok with
      | guard fld op v =>
        change ((applyGuardState st fld op v).bind fun st' => scanPatToks st' rest) =
          some stEnd at h
        rcases Option.bind_eq_some_iff.mp h with ⟨_, hg, hrec⟩
        exact applyGuardState_step_mono hnb hmnt hg (fun h1 h2 => ih hrest_le h1 h2 hrec)
      | bits bs =>
        rcases scanPatToks_bits_elim h with
          ⟨_, _, hok, hrec⟩ | ⟨hi, rest2, _, _, hrest, hok, hrec⟩ |
          ⟨_, rest2, _, _, hrest, hok, hrec⟩
        · exact scanMono_push_op hok (ih hrest_le hnb hmnt hrec)
        · have hle2 : rest2.length ≤ n :=
            Nat.le_trans (by rw [hrest]; exact Nat.le_succ _) hrest_le
          have ih' := ih (st := { st with srmBase? := some (UInt8.ofNat (hi * 8)) })
            hle2 hnb hmnt hrec
          have hopEq := ih'.opFrozen (by dsimp only [Option.isSome]; rfl)
          have hmodEq := ih'.modFrozen (by dsimp only [Option.isSome]; rfl)
          have ⟨hf1, hf3⟩ := Bool.or_eq_false_iff.mp (of_bnot_true hok)
          have ⟨hf1a, hf1b⟩ := Bool.or_eq_false_iff.mp hf1
          exact { ih' with
            opPrefix := ⟨[], by rw [List.append_nil]; exact hopEq⟩, opFrozen := fun _ => hopEq
            srmEq := fun hsrm => by rw [hf1a] at hsrm; cases hsrm
            srmFrozen := fun hbad => by
              exfalso; rcases (Bool.or_eq_true _ _).mp hbad with h12 | h3
              · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
                · rw [hf1b] at h1; cases h1
                · have hm := hmnt h2; rw [hf1b] at hm; cases hm
              · rw [hf3] at h3; cases h3
            modEq := fun _ => hmodEq, modFrozen := fun _ => hmodEq
            modrmNtFrozen := fun him => by rw [hf3] at him; cases him }
        · have hle2 : rest2.length ≤ n :=
            Nat.le_trans (by rw [hrest]; exact Nat.le_succ_of_le (Nat.le_succ _)) hrest_le
          exact scanMono_push_op hok (ih hle2 hnb hmnt hrec)
      | capture fld bs =>
        rcases scanPatToks_capture_elim h with
          ⟨_, _, rest2, _, _, _, _, hrest, hok, _, hrec⟩ |
          ⟨_, _, rest2, _, _, _, _, hrest, hok, _, hrec⟩ <;>
        · have hle2 : rest2.length ≤ n := by
            rw [hrest] at hrest_le; simp only [List.length_cons, List.length_append] at hrest_le
            exact Nat.le_trans (Nat.le_add_left _ _) hrest_le
          exact scanMono_set_mod hmnt hok (ih hle2 hnb (fun _ => rfl) hrec)
      | nt nm =>
        rcases scanPatToks_nt_elim h with
          ⟨_, hmodF, hntF, himmF, hrec⟩ | ⟨_, hrec⟩ | ⟨_, hrec⟩ | ⟨_, hrec⟩ |
          ⟨_, hrec⟩ | ⟨_, _, hrec⟩ | ⟨_, hrec⟩ | ⟨_, _, hrec⟩ |
          ⟨_, hrec⟩ | ⟨_, _, hrec⟩ | ⟨ish, hni, himm, hrec⟩
        · have ih' := ih (st := { st with seenModrmNt := true }) hrest_le hnb
            (fun _ => by rw [hmodF]; rfl) hrec
          have hopEq := ih'.opFrozen (by dsimp only; rw [Bool.or_true, Bool.true_or])
          have hsrmEq := ih'.srmFrozen (by dsimp only; rw [Bool.or_true, Bool.true_or])
          have hmodEq := ih'.modEq (by dsimp only; rw [hmodF]; rfl)
          exact { ih' with
            opPrefix := ⟨[], by rw [List.append_nil]; exact hopEq⟩, opFrozen := fun _ => hopEq
            srmEq := fun _ => hsrmEq, srmFrozen := fun _ => hsrmEq
            modEq := fun _ => hmodEq, modFrozen := fun _ => hmodEq
            modrmNt := fun hnt => by rw [hntF] at hnt; cases hnt
            modrmNtFrozen := fun him => by rw [himmF] at him; cases him }
        case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
          have hishT : (ish != .none) = true := bne_iff_ne.mpr (ntImmShape?_spec hni).1
          have ih' := ih (st := { st with immShape := ish }) hrest_le hnb hmnt hrec
          have hopEq := ih'.opFrozen (by dsimp only; rw [hishT, Bool.or_true])
          have hsrmEq := ih'.srmFrozen (by dsimp only; rw [hishT, Bool.or_true])
          have hmodEq := ih'.modFrozen (by dsimp only; rw [hishT, Bool.or_true])
          have hntEq := ih'.modrmNtFrozen hishT
          exact { ih' with
            opPrefix := ⟨[], by rw [List.append_nil]; exact hopEq⟩, opFrozen := fun _ => hopEq
            srmEq := fun _ => hsrmEq, srmFrozen := fun _ => hsrmEq
            modEq := fun _ => hmodEq, modFrozen := fun _ => hmodEq
            modrmNtFrozen := fun _ => hntEq
            immEq := fun hbad => by rw [himm] at hbad; cases hbad }
        all_goals first
          | exact ih hrest_le hnb hmnt hrec
          | (refine sm_simple ((ih hrest_le · · hrec) hnb hmnt) rfl rfl rfl rfl rfl rfl
                ?_ ?_ id ?_ (fun _ => rfl) id id id (fun _ => rfl) (fun _ => rfl)
                (fun h => ⟨h, rfl⟩) (fun h => ⟨h, rfl⟩) id id ?_ ?_ <;>
              first | exact id | exact fun _ => rfl)

public theorem scanPatToks_mono :
    ∀ {st : PatScanState} {toks : List XedPatTok} {stEnd : PatScanState},
      !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd → ScanMono st stEnd :=
  fun hnb hmnt h => scanPatToks_mono_aux _ (Nat.le_refl _) hnb hmnt h

/-! ## 4. Reflected Spine Prefix Decoding (`evalSpinePrefix_of_validPacket`) -/

@[expose] public def SpineEnvInv (p : EncPacket) (checkEosz : Bool) (env : FieldEnv)
    (imm66 : Bool := false) : Prop :=
  env.get "MODE" = 2 ∧ (env.get "REX2" = 0 ∧ env.get "REXB4" = 0) ∧
  (env.get "LOCK" = 0 ∧ env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0) ∧
  env.get "LZCNT" = 1 ∧ env.get "TZCNT" = 1 ∧
  (checkEosz → env.get "EOSZ" =
    (if imm66 && env.get "REXW" == 0 then 2 else expectedEosz p.spine)) ∧
  match p.spine with
  | .legacy h66 hF3 rex? =>
    env.get "VEXVALID" = 0 ∧ env.get "MAP" = expectedLegacyMap p.opcodes ∧
    env.get "VEX_PREFIX" = 0 ∧
    (env.get "VL" = 0 ∧ env.get "PREFIX66" = (if h66 then 1 else 0)) ∧
    env.get "OSZ" = (if !imm66 && h66 then 1 else 0) ∧
    env.get "REP" = (if hF3 then 3 else 0) ∧
    env.get "REX" = (if rex?.isSome then 1 else 0) ∧
    match rex? with
    | none =>
      env.get "REXW" = 0 ∧ env.get "REXR" = 0 ∧ env.get "REXX" = 0 ∧ env.get "REXB" = 0
    | some (w, r, x, b) =>
      env.get "REXW" = (if w then 1 else 0) ∧
      env.get "REXR" = (if r then 1 else 0) ∧
      env.get "REXX" = (if x then 1 else 0) ∧
      env.get "REXB" = (if b then 1 else 0)
  | .vex3 r x b mmmmm w vvvv pp =>
    env.get "VEXVALID" = 1 ∧ env.get "MAP" = mmmmm.toNat ∧
    (env.get "VL" = 0 ∧ env.get "PREFIX66" = 0) ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧ env.get "REX" = 0 ∧
    env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
    env.get "REXW" = (if w then 1 else 0) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8
  | .vexAvx r x b mmmmm w vvvv l pp =>
    env.get "VEXVALID" = 1 ∧ env.get "MAP" = mmmmm.toNat ∧
    (env.get "VL" = (if l then 1 else 0) ∧ env.get "PREFIX66" = 0) ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧ env.get "REX" = 0 ∧
    env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
    env.get "REXW" = (if w then 1 else 0) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8
  | .evex r r4 x b map w vvvv v4 pp z vl bcrc aaa =>
    env.get "VEXVALID" = 2 ∧ env.get "MAP" = map.toNat ∧
    (env.get "VL" = vl.toNat ∧ env.get "PREFIX66" = 0) ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧ env.get "REX" = 0 ∧
    env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
    env.get "REXW" = (if w then 1 else 0) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXR4" = (if r4 then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8 ∧
    env.get "VEXDEST4" = (if v4 then 1 else 0) ∧
    env.get "UBIT" = 1 ∧
    env.get "ZEROING" = (if z then 1 else 0) ∧
    env.get "BCRC" = (if bcrc then 1 else 0) ∧
    env.get "MASK" = aaa.toNat

private theorem expectedLegacyMap_cons_ne {b0 : UInt8} (hne : b0 ≠ 0x0F) (brest : List UInt8) :
    expectedLegacyMap (b0 :: brest) = 0 := by
  dsimp only [expectedLegacyMap]; unfold expectedLegacyMap.match_1 scanPatToks._sparseCasesOn_1
  dsimp only; exact dite_eq_right hne

private theorem expectedLegacyMap_0F_ne {b1 : UInt8} (h38 : b1 ≠ 0x38) (h3A : b1 ≠ 0x3A)
    (tl : List UInt8) : expectedLegacyMap (0x0F :: b1 :: tl) = 1 := by
  dsimp only [expectedLegacyMap]; unfold expectedLegacyMap.match_1 scanPatToks._sparseCasesOn_1
  dsimp only; rw [dite_eq_right h38, dite_eq_right h3A, dite_eq_left rfl]

private theorem and_left_of_true {a b : Bool} (h : (a && b) = true) : a = true :=
  ((Bool.and_eq_true a b).mp h).1

private theorem validPacket_legacy_headOk {p : EncPacket} {h66 hF3 : Bool}
    {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy h66 hF3 rex?) (hval : validPacket p = true) :
    (match p.opcodes, p.srm? with
      | b0 :: brest, _ =>
        isOpcodeHeadByte b0 &&
        (if b0 == 0x0F && brest.isEmpty then
          match p.srm? with
          | some (base, r) =>
            let b1 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
            b1 != 0x38 && b1 != 0x3A
          | none => false
        else true)
      | [], some (base, r) =>
        let b0 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
        isOpcodeHeadByte b0 && b0 != 0x0F
      | [], none => false) = true := by
  have h1 := and_left_of_true (and_left_of_true (and_left_of_true hval))
  rw [hsp] at h1; exact and_left_of_true h1

private theorem peekLegacyMap_of_validPacket {p : EncPacket} {tail : List UInt8}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy h66 hF3 rex?) (hval : validPacket p = true) :
    peekLegacyMap (ByteArray.mk (encodePacket p ++ tail).toArray)
      (encodeSpine p.spine).length = some (expectedLegacyMap p.opcodes) := by
  let tl := srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++ (encodeImm p.imm ++ tail)))
  have henc : encodePacket p ++ tail = encodeSpine p.spine ++ (p.opcodes ++ tl) := by
    rw [encodePacket_split]; simp only [List.append_assoc, tl]
  rw [henc]; have hhead := validPacket_legacy_headOk hsp hval
  cases hop : p.opcodes with
  | nil =>
    rw [hop] at hhead; cases hsrm : p.srm? with
    | none => rw [hsrm] at hhead; cases hhead
    | some sr =>
      rw [hsrm] at hhead; rcases sr with ⟨base, r⟩; dsimp only at hhead
      have hrb0 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++ ([] ++ tl)).toArray)
          (encodeSpine p.spine).length = some (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) := by
        rw [readByteAt?_append_0]; dsimp only [tl, srmBytes]; rw [hsrm]; rfl
      have hne0f : ((UInt8.ofNat (base.toNat + (regLo3 r).toNat)) == 0x0F) = false :=
        beq_false_of_ne (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hhead).2)
      dsimp only [peekLegacyMap, expectedLegacyMap]; rw [hrb0]; dsimp only; rw [hne0f]; rfl
  | cons b0 brest =>
    have hrb0 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++ ((b0 :: brest) ++ tl)).toArray)
        (encodeSpine p.spine).length = some b0 := by rw [readByteAt?_append_0]; rfl
    by_cases h0f : b0 = 0x0F
    · subst h0f; cases brest with
      | nil =>
        rw [hop] at hhead; have hhead2 := ((Bool.and_eq_true _ _).mp hhead).2
        rw [ite_eq_left (by decide)] at hhead2; cases hsrm : p.srm? with
        | none => rw [hsrm] at hhead2; cases hhead2
        | some sr =>
          rw [hsrm] at hhead2; rcases sr with ⟨base, r⟩; dsimp only at hhead2
          have hp2 := Bool.and_eq_true _ _ |>.mp hhead2
          have hrb1 : readByteAt?
              (ByteArray.mk (encodeSpine p.spine ++ ((0x0F :: []) ++ tl)).toArray)
              ((encodeSpine p.spine).length + 1) =
              some (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) := by
            rw [readByteAt?_append_at]; dsimp only [tl, srmBytes]; rw [hsrm]; rfl
          delta peekLegacyMap; rw [hrb0]; dsimp only
          rw [show ((0x0F : UInt8) == 0x0F) = true from rfl, ite_eq_left rfl, hrb1]; dsimp only
          rw [beq_false_of_ne (bne_iff_ne.mp hp2.1), beq_false_of_ne (bne_iff_ne.mp hp2.2)]; rfl
      | cons b1 brest2 =>
        have hrb1 : readByteAt? (ByteArray.mk
            (encodeSpine p.spine ++ ((0x0F :: b1 :: brest2) ++ tl)).toArray)
            ((encodeSpine p.spine).length + 1) = some b1 := by rw [readByteAt?_append_at]; rfl
        delta peekLegacyMap; rw [hrb0]; dsimp only
        rw [show ((0x0F : UInt8) == 0x0F) = true from rfl, ite_eq_left rfl, hrb1]; dsimp only
        by_cases h38 : b1 = 0x38
        · subst h38; rfl
        · by_cases h3A : b1 = 0x3A
          · subst h3A; rw [beq_false_of_ne h38]; rfl
          · rw [beq_false_of_ne h38, beq_false_of_ne h3A, ite_eq_right Bool.false_ne_true,
              ite_eq_right Bool.false_ne_true, expectedLegacyMap_0F_ne h38 h3A]
    · rw [expectedLegacyMap_cons_ne h0f]
      delta peekLegacyMap; rw [hrb0]; dsimp only; rw [beq_false_of_ne h0f]; rfl

private noncomputable def applyZip (e : FieldEnv) : List String → List Nat → FieldEnv
  | k :: ks, v :: vs => applyZip (e.set k v) ks vs | _, _ => e
private theorem applyZip_get_of_not_any (e : FieldEnv) (k : String)
    (ks : List String) (vs : List Nat) (h : (ks.any (k == ·)) = false) :
    (applyZip e ks vs).get k = e.get k := by
  induction ks generalizing e vs with
  | nil => rfl
  | cons _ ks ih =>
    cases vs with | nil => rfl | cons _ vs =>
      have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      dsimp only at h1; dsimp only [applyZip]; rw [ih _ vs h2, FieldEnv.get_set_iff, h1]; rfl
private theorem applyZip_get_at (e : FieldEnv) (k : String) (v : Nat)
    (i : Nat) (ks : List String) (vs : List Nat) (hk : ks[i]? = some k) (hv : vs[i]? = some v)
    (hnot : ((ks.drop (i + 1)).any (k == ·)) = false) : (applyZip e ks vs).get k = v := by
  induction i generalizing e ks vs with
  | zero =>
    cases ks with | nil => cases hk | cons _ ks =>
      cases vs with | nil => cases hv | cons _ vs =>
        cases Option.some.inj hk; cases Option.some.inj hv; dsimp only [applyZip]
        rw [applyZip_get_of_not_any _ k ks vs hnot, FieldEnv.get_set_iff, beq_self_eq_true]; rfl
  | succ i ih =>
    cases ks with | nil => cases hk | cons _ ks =>
      cases vs with | nil => cases hv | cons _ vs => exact ih _ ks vs hk hv hnot
private noncomputable def zipNodup : List String → Bool
  | [] => true | k :: ks => !(ks.any (k == ·)) && zipNodup ks
private theorem zipNodup_drop_not_any (ks : List String) (hnd : zipNodup ks = true)
    (i : Nat) (k : String) (hk : ks[i]? = some k) : ((ks.drop (i + 1)).any (k == ·)) = false := by
  induction i generalizing ks with
  | zero =>
    cases ks with | nil => cases hk | cons _ ks =>
      cases Option.some.inj hk; exact Bool.not_eq_true' _ ▸ ((Bool.and_eq_true _ _).mp hnd).1
  | succ i ih =>
    cases ks with | nil => cases hk | cons _ ks => exact ih ks ((Bool.and_eq_true _ _).mp hnd).2 hk
private theorem applyZip_get_nodup {ks : List String} {vs : List Nat}
    (hnd : zipNodup ks = true) (k : String) (v : Nat) (i : Nat)
    (hk : ks[i]? = some k) (hv : vs[i]? = some v) : (applyZip FieldEnv.empty ks vs).get k = v :=
  applyZip_get_at FieldEnv.empty k v i ks vs hk hv (zipNodup_drop_not_any ks hnd i k hk)
private theorem applyZip_get_all_zero {ks : List String} (vs : List Nat) (qs : List String)
    (h : qs.all (fun k => !(ks.any (k == ·))) = true) :
    ∀ k ∈ qs, (applyZip FieldEnv.empty ks vs).get k = 0 := fun k hk =>
  applyZip_get_of_not_any FieldEnv.empty k ks vs (Bool.not_eq_true' _ ▸ List.all_eq_true.mp h k hk)
private theorem env_get_eq_set_zero {e1 e2 : FieldEnv} {k : String}
    (he : ∀ q, e1.get q = e2.get q) (hz : e2.get k = 0) :
    ∀ q, e1.get q = (e2.set k 0).get q := fun q => by
  rw [FieldEnv.get_set_iff]; cases hq : (q == k) with
  | false => exact he q | true => rw [beq_iff_eq.mp hq, he, hz]; rfl
private theorem env_get_eq_set_zeros {e1 e2 : FieldEnv} (zs : List String)
    (he : ∀ q, e1.get q = e2.get q) (hz : ∀ k ∈ zs, e2.get k = 0) :
    ∀ q, e1.get q = (applyZip e2 zs (zs.map fun _ => 0)).get q := by
  induction zs generalizing e2 with
  | nil => exact he
  | cons k ks ih =>
    dsimp only [List.map, applyZip]
    exact ih (env_get_eq_set_zero he (hz k (List.Mem.head _))) fun k' hk' => by
      rw [FieldEnv.get_set_iff]; cases (k' == k) with
      | false => exact hz k' (List.Mem.tail _ hk') | true => rfl
private theorem env_get_eq_set_cong {e1 e2 : FieldEnv} (he : ∀ q, e1.get q = e2.get q)
    (k : String) (v : Nat) : ∀ q, (e1.set k v).get q = (e2.set k v).get q := fun q => by
  rw [FieldEnv.get_set_iff, FieldEnv.get_set_iff]
  cases (q == k) with | false => exact he q | true => rfl
private theorem env_get_eq_setLong64 {e1 e2 : FieldEnv} (he : ∀ q, e1.get q = e2.get q) :
    ∀ q, (setLong64Sizes e1).get q = (setLong64Sizes e2).get q := by
  unfold setLong64Sizes; rw [he "ASZ", he "REXW", he "OSZ"]
  exact env_get_eq_set_cong (env_get_eq_set_cong (env_get_eq_set_cong he _ _) _ _) _ _
private theorem applyZip_setLong64 (ks : List String) (vs : List Nat) (eosz : Nat)
    (hl : ks.length = vs.length) (hasz : (applyZip FieldEnv.empty ks vs).get "ASZ" = 0)
    (heosz : (if (applyZip FieldEnv.empty ks vs).get "REXW" == 1 then 3
      else if (applyZip FieldEnv.empty ks vs).get "OSZ" == 1 then 1 else 2) = eosz) :
    setLong64Sizes (applyZip FieldEnv.empty ks vs) =
      applyZip FieldEnv.empty (ks ++ ["EASZ", "EOSZ", "SMODE"]) (vs ++ [3, eosz, 2]) := by
  have happ : ∀ (e : FieldEnv) (k1 k2 : List String) (v1 v2 : List Nat), k1.length = v1.length →
      applyZip e (k1 ++ k2) (v1 ++ v2) = applyZip (applyZip e k1 v1) k2 v2 := by
    intro e k1 k2 v1 v2 hlen; induction k1 generalizing e v1 with
    | nil => cases v1 with | nil => rfl | cons _ _ => cases hlen
    | cons _ _ ih =>
      cases v1 with | nil => cases hlen | cons _ _ => exact ih _ _ (Nat.succ.inj hlen)
  rw [happ FieldEnv.empty ks _ vs _ hl]; unfold setLong64Sizes; dsimp only [applyZip]
  rw [hasz, heosz]; rfl
private theorem applyZip_setLong64_noOsz (ks : List String) (vs : List Nat) (w : Bool) (ir : Nat)
    (hl : ks.length = vs.length) (hnd : zipNodup ks = true)
    (hasz : (ks.any ("ASZ" == ·)) = false) (hosz : (ks.any ("OSZ" == ·)) = false)
    (hkr : ks[ir]? = some "REXW") (hvr : vs[ir]? = some (if w then 1 else 0)) :
    setLong64Sizes (applyZip FieldEnv.empty ks vs) =
      applyZip FieldEnv.empty (ks ++ ["EASZ", "EOSZ", "SMODE"])
        (vs ++ [3, if w then 3 else 2, 2]) :=
  applyZip_setLong64 ks vs _ hl (applyZip_get_of_not_any _ "ASZ" ks vs hasz) (by
    rw [applyZip_get_nodup hnd "REXW" _ ir hkr hvr, applyZip_get_of_not_any _ "OSZ" ks vs hosz]
    cases w <;> rfl)
private abbrev SpineWrap (env : FieldEnv) (eosz : Nat) (body : Prop) : Prop :=
  (env.get "MODE" = 2 ∧ (env.get "REX2" = 0 ∧ env.get "REXB4" = 0) ∧
   (env.get "LOCK" = 0 ∧ env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0) ∧
   env.get "LZCNT" = 1 ∧ env.get "TZCNT" = 1 ∧ (true = true → env.get "EOSZ" = eosz) ∧ body) ∧
  env.get "DISP" = 0 ∧ env.get "DISP_WIDTH" = 0
private theorem spineWrap_of_zip {ks : List String} {vs : List Nat} {env : FieldEnv} {eosz : Nat}
    {body : Prop} (heq : ∀ q, env.get q = (applyZip FieldEnv.empty ks vs).get q)
    (hnd : zipNodup ks = true) (h0 : ks[0]? = some "MODE") (h1 : ks[1]? = some "LZCNT")
    (h2 : ks[2]? = some "TZCNT") (v0 : vs[0]? = some 2) (v1 : vs[1]? = some 1)
    (v2 : vs[2]? = some 1) (ie : Nat) (hke : ks[ie]? = some "EOSZ") (hve : vs[ie]? = some eosz)
    (hz : (["REX2", "REXB4", "LOCK", "ASZ", "SEG_OVD", "DISP", "DISP_WIDTH"].all
      fun k => !(ks.any (k == ·))) = true) (hb : body) : SpineWrap env eosz body := by
  have hz' := applyZip_get_all_zero vs _ hz
  exact ⟨⟨(heq _).trans (applyZip_get_nodup hnd _ _ 0 h0 v0),
    ⟨(heq _).trans (hz' "REX2" (by decide)), (heq _).trans (hz' "REXB4" (by decide))⟩,
    ⟨(heq _).trans (hz' "LOCK" (by decide)), (heq _).trans (hz' "ASZ" (by decide)),
     (heq _).trans (hz' "SEG_OVD" (by decide))⟩,
    (heq _).trans (applyZip_get_nodup hnd _ _ 1 h1 v1),
    (heq _).trans (applyZip_get_nodup hnd _ _ 2 h2 v2),
    fun _ => (heq _).trans (applyZip_get_nodup hnd _ _ ie hke hve), hb⟩,
    (heq _).trans (hz' "DISP" (by decide)), (heq _).trans (hz' "DISP_WIDTH" (by decide))⟩
private noncomputable def legBaseKs : List String :=
  ["MODE", "LZCNT", "TZCNT", "OSZ", "PREFIX66", "REP",
   "REX", "REXW", "REXR", "REXX", "REXB", "VEXVALID", "MAP"]
private noncomputable def legAllKs : List String := legBaseKs ++ ["EASZ", "EOSZ", "SMODE"]
private noncomputable abbrev baseEnv : FieldEnv :=
  ((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1
private noncomputable abbrev b2n (b : Bool) : Nat := if b then 1 else 0
private theorem expectedLegacyEnv_fields (h66 hF3 : Bool)
    (rex? : Option (Bool × Bool × Bool × Bool)) (mp : Nat) :
    let env := expectedLegacyEnv h66 hF3 rex? mp
    SpineWrap env (if false && env.get "REXW" == 0 then 2 else expectedEosz (.legacy h66 hF3 rex?))
      (env.get "VEXVALID" = 0 ∧ env.get "MAP" = mp ∧ env.get "VEX_PREFIX" = 0 ∧
       (env.get "VL" = 0 ∧ env.get "PREFIX66" = b2n h66) ∧
       env.get "OSZ" = (if !false && h66 then 1 else 0) ∧
       env.get "REP" = (if hF3 then 3 else 0) ∧ env.get "REX" = b2n rex?.isSome ∧
       match rex? with
       | none =>
         env.get "REXW" = 0 ∧ env.get "REXR" = 0 ∧ env.get "REXX" = 0 ∧ env.get "REXB" = 0
       | some (w, r, x, b) =>
         env.get "REXW" = b2n w ∧ env.get "REXR" = b2n r ∧
         env.get "REXX" = b2n x ∧ env.get "REXB" = b2n b) := by
  let v66 := b2n h66; let vF3 := if hF3 then 3 else 0; let vRex := b2n rex?.isSome
  let vW := match rex? with | none => 0 | some (w, _, _, _) => b2n w
  let vR := match rex? with | none => 0 | some (_, r, _, _) => b2n r
  let vX := match rex? with | none => 0 | some (_, _, x, _) => b2n x
  let vB := match rex? with | none => 0 | some (_, _, _, b) => b2n b
  let bVs : List Nat := [2, 1, 1, v66, v66, vF3, vRex, vW, vR, vX, vB, 0, mp]
  let aVs : List Nat := bVs ++ [3, expectedEosz (.legacy h66 hF3 rex?), 2]
  have hndB : zipNodup legBaseKs = true := by decide
  have hndA : zipNodup legAllKs = true := by decide
  have heq : ∀ q, (expectedLegacyEnv h66 hF3 rex? mp).get q =
      (applyZip FieldEnv.empty legAllKs aVs).get q := by
    let e66 := if h66 then (baseEnv.set "OSZ" 1).set "PREFIX66" 1 else baseEnv
    let eF3 := if hF3 then e66.set "REP" 3 else e66
    let e1 := (baseEnv.set "OSZ" v66).set "PREFIX66" v66; let e2 := e1.set "REP" vF3
    have h1 : ∀ q, e66.get q = e1.get q := by
      cases h66
      · exact env_get_eq_set_zeros ["OSZ", "PREFIX66"] (fun _ => rfl)
          (applyZip_get_all_zero [2, 1, 1] _ (ks := ["MODE", "LZCNT", "TZCNT"]) (by decide))
      · exact fun _ => rfl
    have h2 : ∀ q, eF3.get q = e2.get q := by
      cases hF3
      · exact env_get_eq_set_zero h1 (applyZip_get_of_not_any FieldEnv.empty "REP"
          ["MODE", "LZCNT", "TZCNT", "OSZ", "PREFIX66"] [2, 1, 1, v66, v66] (by decide))
      · exact env_get_eq_set_cong h1 "REP" 3
    have h3 : ∀ q, (match rex? with
        | none => eF3
        | some (w, r, x, b) =>
          ((((eF3.set "REX" 1).set "REXW" (b2n w)).set "REXR" (b2n r)).set
            "REXX" (b2n x)).set "REXB" (b2n b)).get q =
        (((((e2.set "REX" vRex).set "REXW" vW).set "REXR" vR).set "REXX" vX).set "REXB" vB).get
          q := by
      cases rex? with
      | none =>
        exact env_get_eq_set_zeros ["REX", "REXW", "REXR", "REXX", "REXB"] h2
          (applyZip_get_all_zero [2, 1, 1, v66, v66, vF3] _
            (ks := ["MODE", "LZCNT", "TZCNT", "OSZ", "PREFIX66", "REP"]) (by decide))
      | some rx =>
        rcases rx with ⟨_, _, _, _⟩
        exact env_get_eq_set_cong (env_get_eq_set_cong (env_get_eq_set_cong
          (env_get_eq_set_cong (env_get_eq_set_cong h2 _ _) _ _) _ _) _ _) _ _
    have h4 := env_get_eq_setLong64
      (env_get_eq_set_cong (env_get_eq_set_cong h3 "VEXVALID" 0) "MAP" mp)
    have hZip := applyZip_setLong64 legBaseKs bVs (expectedEosz (.legacy h66 hF3 rex?)) rfl
      (applyZip_get_of_not_any FieldEnv.empty "ASZ" legBaseKs bVs (by decide))
      (by rw [applyZip_get_nodup hndB "REXW" vW 7 rfl rfl,
              applyZip_get_nodup hndB "OSZ" v66 3 rfl rfl]
          cases rex? with
          | none => cases h66 <;> rfl
          | some rx => rcases rx with ⟨w, _, _, _⟩; cases w <;> cases h66 <;> rfl)
    exact fun q => (h4 q).trans (congrArg (·.get q) hZip)
  have ga := fun k v i hk hv => (heq k).trans (applyZip_get_nodup hndA k v i hk hv)
  have hz := applyZip_get_all_zero aVs ["VEX_PREFIX", "VL"] (ks := legAllKs) (by decide)
  refine spineWrap_of_zip heq hndA rfl rfl rfl rfl rfl rfl 14 rfl rfl (by decide) ?_
  refine ⟨ga "VEXVALID" 0 11 rfl rfl, ga "MAP" mp 12 rfl rfl, (heq _).trans (hz _ (by decide)),
    ⟨(heq _).trans (hz _ (by decide)), ga "PREFIX66" v66 4 rfl rfl⟩,
    ga "OSZ" v66 3 rfl rfl, ga "REP" vF3 5 rfl rfl, ga "REX" vRex 6 rfl rfl, ?_⟩
  cases rex? with
  | none =>
    exact ⟨ga "REXW" 0 7 rfl rfl, ga "REXR" 0 8 rfl rfl, ga "REXX" 0 9 rfl rfl,
      ga "REXB" 0 10 rfl rfl⟩
  | some rx =>
    rcases rx with ⟨_, _, _, _⟩
    exact ⟨ga "REXW" _ 7 rfl rfl, ga "REXR" _ 8 rfl rfl, ga "REXX" _ 9 rfl rfl,
      ga "REXB" _ 10 rfl rfl⟩
private noncomputable def vex3BaseKs : List String :=
  ["MODE", "LZCNT", "TZCNT", "VEXVALID", "MAP", "REXR", "REXX", "REXB",
   "REXW", "VEXDEST3", "VEXDEST210", "VL", "VEX_PREFIX"]
private noncomputable def vex3AllKs : List String := vex3BaseKs ++ ["EASZ", "EOSZ", "SMODE"]
private theorem vex_p1_decide : ∀ (r x b : Bool) (m : Fin 32),
    let p1 := UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + m.val)
    p1.toNat % 32 = m.val ∧ 1 - (p1.toNat / 128) % 2 = b2n r ∧
    1 - (p1.toNat / 64) % 2 = b2n x ∧ 1 - (p1.toNat / 32) % 2 = b2n b := by decide
private theorem vex_p2_decide : ∀ (w l : Bool) (v : Fin 16) (p : Fin 4),
    let p2 := UInt8.ofNat ((if w then 128 else 0) + (15 - v.val) * 8 + (if l then 4 else 0) + p.val)
    (if (p2.toNat / 128) % 2 == 1 then 3 else 2) = (if w then 3 else 2) ∧
    (p2.toNat / 128) % 2 = b2n w ∧ (((p2.toNat / 8) % 16) / 8) % 2 = ((15 - v.val) / 8) % 2 ∧
    ((p2.toNat / 8) % 16) % 8 = (15 - v.val) % 8 ∧
    (p2.toNat / 4) % 2 = b2n l ∧ p2.toNat % 4 = p.val := by decide
private theorem decodeVex3_inv (r x b : Bool) (mmmmm : BitVec 5)
    (w : Bool) (vvvv : BitVec 4) (l : Bool) (pp : BitVec 2) :
    let env := decodeVex3 baseEnv
      (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
        (if b then 0 else 1) * 32 + mmmmm.toNat))
      (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 +
        (if l then 4 else 0) + pp.toNat))
    SpineWrap env (if w then 3 else 2)
      (env.get "VEXVALID" = 1 ∧ env.get "MAP" = mmmmm.toNat ∧
       (env.get "VL" = b2n l ∧ env.get "PREFIX66" = 0) ∧ env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧
       env.get "REX" = 0 ∧ env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧ env.get "REXW" = b2n w ∧
       env.get "REXR" = b2n r ∧ env.get "REXX" = b2n x ∧ env.get "REXB" = b2n b ∧
       env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
       env.get "VEXDEST210" = (15 - vvvv.toNat) % 8) := by
  have hp1 := vex_p1_decide r x b ⟨mmmmm.toNat, mmmmm.isLt⟩
  have hp2 := vex_p2_decide w l ⟨vvvv.toNat, vvvv.isLt⟩ ⟨pp.toNat, pp.isLt⟩
  dsimp only [b2n] at hp1 hp2 ⊢
  generalize UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
    (if b then 0 else 1) * 32 + mmmmm.toNat) = p1 at hp1 ⊢
  generalize UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 +
    (if l then 4 else 0) + pp.toNat) = p2 at hp2 ⊢
  rcases hp1 with ⟨hrm, hrr, hrx, hrb⟩; rcases hp2 with ⟨_, hrw, hv3, hv210, hvl, hpp⟩
  let bVs : List Nat := [2, 1, 1, 1, mmmmm.toNat, b2n r, b2n x, b2n b, b2n w,
    ((15 - vvvv.toNat) / 8) % 2, (15 - vvvv.toNat) % 8, b2n l, decodeVexPp pp.toNat]
  let aVs := bVs ++ [3, if w then 3 else 2, 2]
  have hndB : zipNodup vex3BaseKs = true := by decide
  have hndA : zipNodup vex3AllKs = true := by decide
  have hEnv : decodeVex3 baseEnv p1 p2 = applyZip FieldEnv.empty vex3AllKs aVs := by
    have hBase : decodeVex3 baseEnv p1 p2 =
        setLong64Sizes (applyZip FieldEnv.empty vex3BaseKs bVs) := by
      unfold decodeVex3; dsimp only [baseEnv, applyZip, vex3BaseKs, bVs, b2n]
      rw [hrm, hrr, hrx, hrb, hrw, hv3, hv210, hvl, hpp]
    rw [hBase]; exact applyZip_setLong64_noOsz vex3BaseKs bVs w 8 rfl hndB
      (by decide) (by decide) rfl rfl
  rw [hEnv]; have hz := applyZip_get_all_zero aVs ["PREFIX66", "OSZ", "REP", "REX"]
    (ks := vex3AllKs) (by decide)
  have ga := fun k v i hk hv => applyZip_get_nodup hndA (vs := aVs) k v i hk hv
  exact spineWrap_of_zip (fun _ => rfl) hndA rfl rfl rfl rfl rfl rfl 14 rfl rfl (by decide)
    ⟨ga "VEXVALID" 1 3 rfl rfl, ga "MAP" _ 4 rfl rfl, ⟨ga "VL" _ 11 rfl rfl, hz _ (by decide)⟩,
     hz _ (by decide), hz _ (by decide), hz _ (by decide), ga "VEX_PREFIX" _ 12 rfl rfl,
     ga "REXW" _ 8 rfl rfl, ga "REXR" _ 5 rfl rfl, ga "REXX" _ 6 rfl rfl, ga "REXB" _ 7 rfl rfl,
     ga "VEXDEST3" _ 9 rfl rfl, ga "VEXDEST210" _ 10 rfl rfl⟩
private noncomputable def evexBaseKs : List String :=
  ["MODE", "LZCNT", "TZCNT", "VEXVALID", "MAP", "REXR", "REXR4", "REXX", "REXB",
   "REXW", "VEXDEST3", "VEXDEST210", "UBIT", "VEX_PREFIX", "ZEROING", "VL", "BCRC",
   "VEXDEST4", "MASK"]
private noncomputable def evexAllKs : List String := evexBaseKs ++ ["EASZ", "EOSZ", "SMODE"]
private theorem evex_p0_decide : ∀ (r r4 x b : Bool) (m : Fin 4),
    let p0 := UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + m.val)
    p0.toNat % 8 = m.val ∧ 1 - (p0.toNat / 128) % 2 = b2n r ∧
    1 - (p0.toNat / 16) % 2 = b2n r4 ∧ 1 - (p0.toNat / 64) % 2 = b2n x ∧
    1 - (p0.toNat / 32) % 2 = b2n b := by decide
private theorem evex_p1_decide : ∀ (w : Bool) (v : Fin 16) (p : Fin 4),
    let p1 := UInt8.ofNat ((if w then 128 else 0) + (15 - v.val) * 8 + 4 + p.val)
    (if (p1.toNat / 128) % 2 == 1 then 3 else 2) = (if w then 3 else 2) ∧
    (p1.toNat / 128) % 2 = b2n w ∧ (((p1.toNat / 8) % 16) / 8) % 2 = ((15 - v.val) / 8) % 2 ∧
    ((p1.toNat / 8) % 16) % 8 = (15 - v.val) % 8 ∧
    (p1.toNat / 4) % 2 = 1 ∧ p1.toNat % 4 = p.val := by decide
private theorem evex_p2_decide : ∀ (z v4 bcrc : Bool) (vl : Fin 4) (aaa : Fin 8),
    let p2 := UInt8.ofNat ((if z then 128 else 0) + vl.val * 32 + (if bcrc then 16 else 0) +
      (if v4 then 0 else 1) * 8 + aaa.val)
    1 - (p2.toNat / 8) % 2 = b2n v4 ∧ (p2.toNat / 128) % 2 = b2n z ∧
    (p2.toNat / 32) % 4 = vl.val ∧ (p2.toNat / 16) % 2 = b2n bcrc ∧
    p2.toNat % 8 = aaa.val := by decide
private theorem decodeEvex_inv (r r4 x b : Bool) (map : BitVec 3) (w : Bool)
    (vvvv : BitVec 4) (v4 : Bool) (pp : BitVec 2)
    (z : Bool) (vl : BitVec 2) (bcrc : Bool) (aaa : BitVec 3) (hmap : map.toNat < 4) :
    let env := decodeEvex baseEnv
      (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
        (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat))
      (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 + 4 + pp.toNat))
      (UInt8.ofNat ((if z then 128 else 0) + vl.toNat * 32 +
        (if bcrc then 16 else 0) + (if v4 then 0 else 1) * 8 + aaa.toNat))
    SpineWrap env (if w then 3 else 2)
      (env.get "VEXVALID" = 2 ∧ env.get "MAP" = map.toNat ∧
       (env.get "VL" = vl.toNat ∧ env.get "PREFIX66" = 0) ∧ env.get "OSZ" = 0 ∧
       env.get "REP" = 0 ∧ env.get "REX" = 0 ∧ env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
       env.get "REXW" = b2n w ∧ env.get "REXR" = b2n r ∧ env.get "REXR4" = b2n r4 ∧
       env.get "REXX" = b2n x ∧ env.get "REXB" = b2n b ∧
       env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
       env.get "VEXDEST210" = (15 - vvvv.toNat) % 8 ∧ env.get "VEXDEST4" = b2n v4 ∧
       env.get "UBIT" = 1 ∧ env.get "ZEROING" = b2n z ∧ env.get "BCRC" = b2n bcrc ∧
       env.get "MASK" = aaa.toNat) := by
  have hp0 := evex_p0_decide r r4 x b ⟨map.toNat, hmap⟩
  have hp1 := evex_p1_decide w ⟨vvvv.toNat, vvvv.isLt⟩ ⟨pp.toNat, pp.isLt⟩
  have hp2 := evex_p2_decide z v4 bcrc ⟨vl.toNat, vl.isLt⟩ ⟨aaa.toNat, aaa.isLt⟩
  dsimp only [b2n] at hp0 hp1 hp2 ⊢
  generalize UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
    (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat) = p0 at hp0 ⊢
  generalize UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 + 4 + pp.toNat) = p1
    at hp1 ⊢
  generalize UInt8.ofNat ((if z then 128 else 0) + vl.toNat * 32 +
    (if bcrc then 16 else 0) + (if v4 then 0 else 1) * 8 + aaa.toNat) = p2 at hp2 ⊢
  rcases hp0 with ⟨hmp, hrr, hrr4, hrx, hrb⟩; rcases hp1 with ⟨_, hrw, hv3, hv210, hub, hpp⟩
  rcases hp2 with ⟨hv4, hz, hvl, hbc, hmsk⟩
  let bVs : List Nat := [2, 1, 1, 2, map.toNat, b2n r, b2n r4, b2n x, b2n b, b2n w,
    ((15 - vvvv.toNat) / 8) % 2, (15 - vvvv.toNat) % 8, 1, decodeVexPp pp.toNat,
    b2n z, vl.toNat, b2n bcrc, b2n v4, aaa.toNat]
  let aVs := bVs ++ [3, if w then 3 else 2, 2]
  have hndB : zipNodup evexBaseKs = true := by decide
  have hndA : zipNodup evexAllKs = true := by decide
  have hEnv : decodeEvex baseEnv p0 p1 p2 = applyZip FieldEnv.empty evexAllKs aVs := by
    have hBase : decodeEvex baseEnv p0 p1 p2 =
        setLong64Sizes (applyZip FieldEnv.empty evexBaseKs bVs) := by
      unfold decodeEvex; dsimp only [baseEnv, applyZip, evexBaseKs, bVs, b2n]
      rw [hmp, hrr, hrr4, hrx, hrb, hrw, hv3, hv210, hub, hpp, hz, hvl, hbc, hv4, hmsk]
    rw [hBase]; exact applyZip_setLong64_noOsz evexBaseKs bVs w 9 rfl hndB
      (by decide) (by decide) rfl rfl
  rw [hEnv]; have hzs := applyZip_get_all_zero aVs ["PREFIX66", "OSZ", "REP", "REX"]
    (ks := evexAllKs) (by decide)
  have ga := fun k v i hk hv => applyZip_get_nodup hndA (vs := aVs) k v i hk hv
  exact spineWrap_of_zip (fun _ => rfl) hndA rfl rfl rfl rfl rfl rfl 20 rfl rfl (by decide)
    ⟨ga "VEXVALID" 2 3 rfl rfl, ga "MAP" _ 4 rfl rfl, ⟨ga "VL" _ 15 rfl rfl, hzs _ (by decide)⟩,
     hzs _ (by decide), hzs _ (by decide), hzs _ (by decide), ga "VEX_PREFIX" _ 13 rfl rfl,
     ga "REXW" _ 9 rfl rfl, ga "REXR" _ 5 rfl rfl, ga "REXR4" _ 6 rfl rfl, ga "REXX" _ 7 rfl rfl,
     ga "REXB" _ 8 rfl rfl, ga "VEXDEST3" _ 10 rfl rfl, ga "VEXDEST210" _ 11 rfl rfl,
     ga "VEXDEST4" _ 17 rfl rfl, ga "UBIT" 1 12 rfl rfl, ga "ZEROING" _ 14 rfl rfl,
     ga "BCRC" _ 16 rfl rfl, ga "MASK" _ 18 rfl rfl⟩

public theorem evalSpinePrefix_of_validPacket (p : EncPacket) (tail : List UInt8)
    (hval : validPacket p = true) :
    ∃ (sp : XedSpace) (mp : Nat) (env₁ : FieldEnv),
      evalSpinePrefix (ByteArray.mk (encodePacket p ++ tail).toArray) =
        some (sp, mp, env₁, (encodeSpine p.spine).length) ∧
      sp = (match p.spine with
            | .legacy .. => .legacy | .vex3 .. => .vex | .vexAvx .. => .vex
            | .evex .. => .evex) ∧
      mp = (match p.spine with
            | .legacy .. => expectedLegacyMap p.opcodes
            | .vex3 _ _ _ mmmmm _ _ _ => mmmmm.toNat
            | .vexAvx _ _ _ mmmmm _ _ _ _ => mmmmm.toNat
            | .evex _ _ _ _ map _ _ _ _ _ _ _ _ => map.toNat) ∧
      SpineEnvInv p true env₁ ∧
      env₁.get "DISP" = 0 ∧ env₁.get "DISP_WIDTH" = 0 := by
  let tl := srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail
  let body := p.opcodes ++ tl
  have henc : encodePacket p ++ tail = encodeSpine p.spine ++ body := by
    rw [encodePacket_split]; simp only [List.append_assoc, body, tl]
  cases hsp : p.spine with
  | legacy h66 hF3 rex? =>
    have hpm := peekLegacyMap_of_validPacket (tail := tail) hsp hval
    have hhead := validPacket_legacy_headOk hsp hval
    have ⟨b0, brest, hbody, hopb0⟩ :
        ∃ b0 brest, body = b0 :: brest ∧ isOpcodeHeadByte b0 = true := by
      cases hop : p.opcodes with
      | nil =>
        rw [hop] at hhead; cases hsrm : p.srm? with
        | none => rw [hsrm] at hhead; cases hhead
        | some sr =>
          rw [hsrm] at hhead; rcases sr with ⟨base, r⟩; dsimp only at hhead
          exact ⟨UInt8.ofNat (base.toNat + (regLo3 r).toNat),
            modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail,
            by dsimp only [body, tl, srmBytes]; rw [hop, hsrm]
               simp only [List.nil_append, List.cons_append],
            and_left_of_true hhead⟩
      | cons a as =>
        rw [hop] at hhead
        exact ⟨a, as ++ tl, by dsimp only [body]; rw [hop]; rfl, and_left_of_true hhead⟩
    rw [henc, hsp, hbody] at hpm ⊢
    refine ⟨.legacy, expectedLegacyMap p.opcodes,
      expectedLegacyEnv h66 hF3 rex? (expectedLegacyMap p.opcodes),
      evalSpinePrefix_legacy h66 hF3 rex? b0 brest hopb0 hpm, rfl, rfl, ?_⟩
    dsimp only [SpineEnvInv]; rw [hsp]
    exact expectedLegacyEnv_fields h66 hF3 rex? (expectedLegacyMap p.opcodes)
  | vex3 r x b mmmmm w vvvv pp =>
    rw [henc, hsp]; have hev := evalSpinePrefix_vex3 r x b mmmmm w vvvv pp body
    dsimp only at hev; have hmap := (vex_p1_decide r x b ⟨mmmmm.toNat, mmmmm.isLt⟩).1
    dsimp only at hmap; rw [hmap] at hev; refine ⟨.vex, mmmmm.toNat, _, hev, rfl, rfl, ?_⟩
    dsimp only [SpineEnvInv, expectedEosz, Bool.false_and, ↓reduceIte]; rw [hsp]
    exact decodeVex3_inv r x b mmmmm w vvvv false pp
  | vexAvx r x b mmmmm w vvvv l pp =>
    rw [henc, hsp]; have hev := evalSpinePrefix_vexAvx r x b mmmmm w vvvv l pp body
    dsimp only at hev; refine ⟨.vex, mmmmm.toNat, _, hev, rfl, rfl, ?_⟩
    dsimp only [SpineEnvInv, expectedEosz, Bool.false_and, ↓reduceIte]; rw [hsp]
    exact decodeVex3_inv r x b mmmmm w vvvv l pp
  | evex r r4 x b map w vvvv v4 pp z vl bcrc aaa =>
    have hmapLt : map.toNat < 4 := by
      have h1 := and_left_of_true (and_left_of_true (and_left_of_true hval))
      rw [hsp] at h1; exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
    rw [henc, hsp]
    have hev := evalSpinePrefix_evex r r4 x b map w vvvv v4 pp z vl bcrc aaa hmapLt body
    dsimp only at hev; refine ⟨.evex, map.toNat, _, hev, rfl, rfl, ?_⟩
    dsimp only [SpineEnvInv, expectedEosz, Bool.false_and, ↓reduceIte]; rw [hsp]
    exact decodeEvex_inv r r4 x b map w vvvv v4 pp z vl bcrc aaa hmapLt

end LeanQbe.T.Amd64.AsmV2
