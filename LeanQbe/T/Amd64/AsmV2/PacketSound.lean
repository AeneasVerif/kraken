module

public import LeanQbe.T.Amd64.AsmV2.RuleTableData
import LeanQbe.T.Logic.PeelTactics
meta import LeanQbe.T.Logic.PeelTactics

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
  simp only [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at h1 h2 ⊢
  omega

private theorem arith_b1 (a p n : Nat) (h1 : (a * 2 + 1) * p ≤ n) (h2 : n < (a * 2 + 1 + 1) * p) :
    a * (2 * p) ≤ n ∧ n < (a + 1) * (2 * p) := by
  simp only [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at h1 h2 ⊢
  omega

private theorem bitsToNatAux_bound :
    ∀ (bs : List XedBitVal) (acc n : Nat),
      bitsToNatAux acc bs = some n →
      acc * 2 ^ bs.length ≤ n ∧ n < (acc + 1) * 2 ^ bs.length
  | [], acc, n, h => by
    dsimp only [bitsToNatAux] at h; injection h with h; subst h; simp
  | .b0 :: rest, acc, n, h => by
    dsimp only [bitsToNatAux] at h
    have ih := bitsToNatAux_bound rest (acc * 2) n h
    simp only [List.length_cons, Nat.pow_succ']
    exact arith_b0 acc (2 ^ rest.length) n ih.1 ih.2
  | .b1 :: rest, acc, n, h => by
    dsimp only [bitsToNatAux] at h
    have ih := bitsToNatAux_bound rest (acc * 2 + 1) n h
    simp only [List.length_cons, Nat.pow_succ']
    exact arith_b1 acc (2 ^ rest.length) n ih.1 ih.2
  | .wild :: _, _, _, h => by dsimp only [bitsToNatAux] at h; cases h

private theorem matchBitVals_go_bitsToNatAux :
    ∀ (bs : List XedBitVal) (acc n : Nat) (bits : List Bool),
      bitsToNatAux acc bs = some n →
      bits.length = bs.length →
      (matchBitVals.go acc bs bits = some n ↔
        bits = bs.map fun | .b1 => true | _ => false)
  | [], acc, n, [], h, _ => by
    dsimp only [bitsToNatAux] at h; injection h with h; subst h
    dsimp only [matchBitVals.go, List.map]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _, _, _ :: _, _, hl => by cases hl
  | _ :: _, _, _, [], _, hl => by cases hl
  | .b0 :: ps, acc, n, b :: bits, h, hl => by
    dsimp only [bitsToNatAux] at h
    have ih := matchBitVals_go_bitsToNatAux ps (acc * 2) n bits h (Nat.succ.inj hl)
    cases b with
    | false =>
      dsimp only [matchBitVals.go, List.map]
      exact ⟨fun hm => congrArg (false :: ·) (ih.mp hm), fun he => ih.mpr (List.cons.inj he).2⟩
    | true =>
      dsimp only [matchBitVals.go, List.map]
      exact Iff.intro (fun hm => nomatch hm) (fun he => nomatch he)
  | .b1 :: ps, acc, n, b :: bits, h, hl => by
    dsimp only [bitsToNatAux] at h
    have ih := matchBitVals_go_bitsToNatAux ps (acc * 2 + 1) n bits h (Nat.succ.inj hl)
    cases b with
    | true =>
      dsimp only [matchBitVals.go, List.map]
      exact ⟨fun hm => congrArg (true :: ·) (ih.mp hm), fun he => ih.mpr (List.cons.inj he).2⟩
    | false =>
      dsimp only [matchBitVals.go, List.map]
      exact Iff.intro (fun hm => nomatch hm) (fun he => nomatch he)
  | .wild :: _, _, _, _ :: _, h, _ => by dsimp only [bitsToNatAux] at h; cases h

private theorem bitsToNatAux_fold :
    ∀ (ps : List XedBitVal) (acc m : Nat),
      bitsToNatAux acc ps = some m →
      (ps.map fun | .b1 => true | _ => false).foldl
        (fun a bit => a * 2 + if bit then 1 else 0) acc = m
  | [], acc, m, hm => Option.some.inj hm
  | .b0 :: xs, acc, m, hm => by
    dsimp only [bitsToNatAux] at hm; exact bitsToNatAux_fold xs (acc * 2) m hm
  | .b1 :: xs, acc, m, hm => by
    dsimp only [bitsToNatAux] at hm; exact bitsToNatAux_fold xs (acc * 2 + 1) m hm
  | .wild :: _, _, _, hm => by dsimp only [bitsToNatAux] at hm; cases hm

private theorem byteBits_fold8 :
    ∀ b7 b6 b5 b4 b3 b2 b1 b0 : Bool,
      let v := [b7, b6, b5, b4, b3, b2, b1, b0].foldl
        (fun a bit => a * 2 + if bit then 1 else 0) 0
      [ (v / 128) % 2 == 1, (v / 64) % 2 == 1, (v / 32) % 2 == 1, (v / 16) % 2 == 1
      , (v / 8) % 2 == 1, (v / 4) % 2 == 1, (v / 2) % 2 == 1, v % 2 == 1 ] =
        [b7, b6, b5, b4, b3, b2, b1, b0] := by
  decide

private theorem bits5_fold5 :
    ∀ b4 b3 b2 b1 b0 : Bool,
      bits5 ([b4, b3, b2, b1, b0].foldl (fun a bit => a * 2 + if bit then 1 else 0) 0) =
        [b4, b3, b2, b1, b0] := by
  decide

private theorem bits8ToByte?_spec_priv {bs : List XedBitVal} {b : UInt8}
    (h : bits8ToByte? bs = some b) :
    bs.length = 8 ∧ matchBitVals bs (byteBitsMSB b) = some b.toNat := by
  dsimp only [bits8ToByte?] at h
  cases hlen : (bs.length == 8) with
  | false => rw [hlen] at h; cases h
  | true =>
    rw [hlen, ite_eq_left rfl, Option.map_eq_some_iff] at h
    rcases h with ⟨n, hn, rfl⟩
    have hb := bitsToNatAux_bound bs 0 n hn
    have h8 : bs.length = 8 := beq_iff_eq.mp hlen
    rw [h8] at hb
    have hlt256 : n < 256 := by simpa using hb.2
    have hbn : (UInt8.ofNat n).toNat = n := toNat_ofNat_lt_256 hlt256
    have hlenBits : (byteBitsMSB (UInt8.ofNat n)).length = bs.length := by
      dsimp only [byteBitsMSB]; rw [h8]; rfl
    have h1 := (matchBitVals_go_bitsToNatAux bs 0 n (byteBitsMSB (UInt8.ofNat n)) hn hlenBits).mpr
    have hbits : byteBitsMSB (UInt8.ofNat n) = bs.map fun | .b1 => true | _ => false := by
      have hfm := bitsToNatAux_fold bs 0 n hn
      dsimp only [byteBitsMSB]; rw [hbn, ← hfm]
      rcases bs with
        _ | ⟨p7, _ | ⟨p6, _ | ⟨p5, _ | ⟨p4, _ | ⟨p3, _ | ⟨p2, _ | ⟨p1, _ | ⟨p0, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (cases h8; done)
      exact byteBits_fold8 _ _ _ _ _ _ _ _
    exact ⟨h8, by delta matchBitVals; rw [hbn]; exact h1 hbits⟩

public theorem bits8ToByte?_spec {bs : List XedBitVal} {b : UInt8} (h : bits8ToByte? bs = some b) :
    bs.length = 8 ∧ matchBitVals bs (byteBitsMSB b) = some b.toNat :=
  bits8ToByte?_spec_priv h

private theorem bits5ToNat?_spec_priv {bs : List XedBitVal} {hi : Nat}
    (h : bits5ToNat? bs = some hi) :
    bs.length = 5 ∧ hi < 32 ∧ matchBitVals bs (bits5 hi) = some hi := by
  dsimp only [bits5ToNat?] at h
  cases hlen : (bs.length == 5) with
  | false => rw [hlen] at h; cases h
  | true =>
    rw [hlen, ite_eq_left rfl] at h
    have hb := bitsToNatAux_bound bs 0 hi h
    have h5 : bs.length = 5 := beq_iff_eq.mp hlen
    rw [h5] at hb
    have hlt32 : hi < 32 := by simpa using hb.2
    have hlenBits : (bits5 hi).length = bs.length := by dsimp only [bits5]; rw [h5]; rfl
    have h1 := (matchBitVals_go_bitsToNatAux bs 0 hi (bits5 hi) h hlenBits).mpr
    have hbits : bits5 hi = bs.map fun | .b1 => true | _ => false := by
      have hfm := bitsToNatAux_fold bs 0 hi h
      rw [← hfm]
      rcases bs with _ | ⟨p4, _ | ⟨p3, _ | ⟨p2, _ | ⟨p1, _ | ⟨p0, _ | _⟩⟩⟩⟩⟩
      all_goals try (cases h5; done)
      exact bits5_fold5 _ _ _ _ _
    exact ⟨h5, hlt32, by delta matchBitVals; exact h1 hbits⟩

public theorem bits5ToNat?_spec {bs : List XedBitVal} {hi : Nat} (h : bits5ToNat? bs = some hi) :
    bs.length = 5 ∧ hi < 32 ∧ matchBitVals bs (bits5 hi) = some hi :=
  bits5ToNat?_spec_priv h

/-! ## 2. `matchPatToks_append` & Packet Framing Definitions -/

private theorem matchPatToks_append_priv (bytes : ByteArray) :
    ∀ (p1 p2 : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
      {env' : FieldEnv} {off' : Nat},
      matchPatToks bytes p1 env off buf = some (env', off') →
      matchPatToks bytes (p1 ++ p2) env off buf = matchPatToks bytes p2 env' off' []
  | [], p2, env, off, buf, env', off', h => by
    dsimp only [matchPatToks] at h
    cases he : buf.isEmpty with
    | false => rw [he] at h; cases h
    | true =>
      rw [he, ite_eq_left rfl] at h
      injection h with h
      have h1 : env = env' := congrArg Prod.fst h
      have h2 : off = off' := congrArg Prod.snd h
      rw [List.isEmpty_iff.mp he, h1, h2]; rfl
  | tok :: rest, p2, env, off, buf, env', off', h => by
    cases tok with
    | bits bs =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases ht : takeBits bytes off buf bs.length with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h; rcases res with ⟨bits, off1, buf1⟩; dsimp only at h ⊢
        cases hm : matchBitVals bs bits with
        | none => rw [hm] at h; cases h
        | some _ =>
          rw [hm] at h; dsimp only at h ⊢
          exact matchPatToks_append_priv bytes rest p2 env off1 buf1 h
    | capture fld bs =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases ht : takeBits bytes off buf bs.length with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h; rcases res with ⟨bits, off1, buf1⟩; dsimp only at h ⊢
        cases hm : matchBitVals bs bits with
        | none => rw [hm] at h; cases h
        | some v =>
          rw [hm] at h; dsimp only at h ⊢
          exact matchPatToks_append_priv bytes rest p2 (env.set fld v) off1 buf1 h
    | guard fld op v =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases hge : evalGuard env fld op v with
      | false => rw [hge] at h; cases h
      | true =>
        rw [hge] at h; rw [ite_eq_left rfl] at h ⊢
        exact matchPatToks_append_priv bytes rest p2 env off buf h
    | nt nm =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases hne : buf.isEmpty with
      | false => rw [hne] at h; cases h
      | true =>
        rw [hne] at h
        rw [show (!true) = false from rfl, ite_eq_right Bool.false_ne_true] at h ⊢
        cases he : evalPatternNt bytes off env nm with
        | none => rw [he] at h; cases h
        | some res =>
          rw [he] at h; rcases res with ⟨env1, off1⟩; dsimp only at h ⊢
          exact matchPatToks_append_priv bytes rest p2 env1 off1 [] h

public theorem matchPatToks_append (bytes : ByteArray) :
    ∀ (p1 p2 : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
      {env' : FieldEnv} {off' : Nat},
      matchPatToks bytes p1 env off buf = some (env', off') →
      matchPatToks bytes (p1 ++ p2) env off buf = matchPatToks bytes p2 env' off' [] :=
  matchPatToks_append_priv bytes

@[expose] public def srmBytes (p : EncPacket) : List UInt8 :=
  match p.srm? with
  | none => []
  | some (base, r) => [UInt8.ofNat (base.toNat + (regLo3 r).toNat)]

@[expose] public def modrmHeadBytes (p : EncPacket) : List UInt8 :=
  match p.modrm? with
  | none => []
  | some (reg3, rm) => [rmModRMByte reg3 rm]

@[expose] public def modrmTailBytes (p : EncPacket) : List UInt8 :=
  match p.modrm? with
  | none => []
  | some (_, rm) => rmTailBytes rm

private theorem encodePacket_split_priv (p : EncPacket) :
    encodePacket p =
      encodeSpine p.spine ++ p.opcodes ++ srmBytes p ++
        modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm := by
  delta encodePacket srmBytes modrmHeadBytes modrmTailBytes
  cases p.srm? with
  | none =>
    cases p.modrm? with
    | none => dsimp only; simp only [List.append_nil, List.append_assoc]
    | some pr =>
      rcases pr with ⟨reg3, rm⟩
      dsimp only; rw [encodeRm_eq]
      simp only [List.singleton_append, List.append_nil, List.append_assoc]
  | some sr =>
    rcases sr with ⟨base, r⟩
    cases p.modrm? with
    | none => dsimp only; simp only [List.append_nil, List.append_assoc]
    | some pr =>
      rcases pr with ⟨reg3, rm⟩
      dsimp only; rw [encodeRm_eq]
      simp only [List.cons_append, List.nil_append, List.append_assoc]

public theorem encodePacket_split (p : EncPacket) :
    encodePacket p =
      encodeSpine p.spine ++ p.opcodes ++ srmBytes p ++
        modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm :=
  encodePacket_split_priv p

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
      | .none, .none => true
      | .u8 _, .simm8 => true
      | .u8 _, .uimm8 => true
      | .u16 _, .simmz => e == 1
      | .u32 _, .simmz => e != 1
      | .u16 _, .uimmv => e == 1
      | .u32 _, .uimmv => e == 2
      | .u64 _, .uimmv => e == 3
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
      !r4 && !v4 && !z && vl == 2#2 && !bcrc && aaa == 0#3
  let dfOk := !(d.hasDf64 || d.hasForce64) ||
    ((match p.spine with | .legacy true _ _ => false | _ => true) &&
      d.key.immShape != .simmz && d.key.immShape != .uimmv)
  (p.iclass == d.key.iclass) &&
  (p.opcodes == d.key.opcodes) &&
  (p.srm?.map Prod.fst == d.key.srmBase?) &&
  modOk &&
  spineOk &&
  dfOk &&
  immOk

/-! ## 3. Unified Guard/Token/Nonterminal Inversion & `scanPatToks_mono` -/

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

private def NtImmSpecProp (nm : String) (ish : ImmShape) : Prop :=
  ish ≠ .none ∧
  ((nm = "ONE" ∧ ish = .one) ∨ (nm = "SIMM8" ∧ ish = .simm8) ∨
   (nm = "UIMM8" ∧ ish = .uimm8) ∨ (nm = "SIMMz" ∧ ish = .simmz) ∨
   (nm = "UIMMv" ∧ ish = .uimmv) ∨ (nm = "BRDISP8" ∧ ish = .brdisp8) ∨
   (nm = "BRDISP32" ∧ ish = .brdisp32))

private theorem elim_bool_ite_some {α : Type} {b : Bool} {t e : Option α} {y : α} {P : Prop}
    (h : (if b then t else e) = some y)
    (ht : b = true → t = some y → P)
    (he : b = false → e = some y → P) : P := by
  cases hb : b
  · rw [hb, ite_eq_right Bool.false_ne_true] at h; exact he hb h
  · rw [hb, ite_eq_left rfl] at h; exact ht hb h

private theorem ntImmShape?_spec_priv {nm : String} {ish : ImmShape}
    (h : ntImmShape? nm = some ish) : NtImmSpecProp nm ish := by
  dsimp only [ntImmShape?] at h
  unfold ntImmShape?.match_1 at h
  peel_det h <;> (subst_vars; dsimp only at h; try (cases h; done))
  · injection h with h; subst h; exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
  · injection h with h; subst h; exact ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · injection h with h; subst h; exact ⟨by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · injection h with h; subst h; exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  · injection h with h; subst h
    exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  · injection h with h; subst h
    exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
  · injection h with h; subst h
    exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩

public theorem ntImmShape?_spec {nm : String} {ish : ImmShape}
    (h : ntImmShape? nm = some ish) :
    ish ≠ .none ∧
    ((nm = "ONE" ∧ ish = .one) ∨ (nm = "SIMM8" ∧ ish = .simm8) ∨
     (nm = "UIMM8" ∧ ish = .uimm8) ∨ (nm = "SIMMz" ∧ ish = .simmz) ∨
     (nm = "UIMMv" ∧ ish = .uimmv) ∨ (nm = "BRDISP8" ∧ ish = .brdisp8) ∨
     (nm = "BRDISP32" ∧ ish = .brdisp32)) :=
  ntImmShape?_spec_priv h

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

private theorem bool_eq_false_of_not {b : Bool} (h : ¬b = true) : b = false :=
  Bool.eq_false_iff.mpr h

private theorem applyGuardState_elim_priv {st st1 : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat} (hg : applyGuardState st fld op v = some st1) :
    ApplyGuardElimProp st st1 fld op v := by
  cases op
  · dsimp only [applyGuardState] at hg
    unfold applyGuardState.match_3 applyGuardState._sparseCasesOn_3 applyGuardState.match_1 at hg
    peel_det hg <;> (subst_vars; dsimp only at hg; try (cases hg; done))
    · injection hg with hg; exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl, hg.symm⟩
    · injection hg with hg; exact Or.inl ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, hg.symm⟩
    · injection hg with hg; exact Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, hg.symm⟩
    · injection hg with hg
      exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl, hg.symm⟩
    · injection hg with hg
      exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), rfl, hg.symm⟩
    · injection hg with hg
      exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), rfl, hg.symm⟩
    · injection hg with hg; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hg.symm⟩)
    · injection hg with hg
      have hf := Bool.or_eq_false_iff.mp (bool_eq_false_of_not ‹_›)
      exact Or.inr (Or.inr (Or.inl ⟨true, rfl, rfl, rfl, hf.1, hf.2, hg.symm⟩))
    · injection hg with hg
      have hf := Bool.or_eq_false_iff.mp (bool_eq_false_of_not ‹_›)
      exact Or.inr (Or.inr (Or.inl ⟨false, rfl, rfl, rfl, hf.1, hf.2, hg.symm⟩))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, Or.inl ⟨rfl, rfl, bool_eq_false_of_not ‹_›, hg.symm⟩⟩)))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, bool_eq_false_of_not ‹_›, hg.symm⟩)⟩)))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨false, rfl, rfl, rfl, bool_eq_false_of_not ‹_›, hg.symm⟩))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨true, rfl, rfl, rfl, bool_eq_false_of_not ‹_›, hg.symm⟩))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, hg.symm⟩⟩)))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, hg.symm⟩⟩)))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, Or.inr ⟨‹_›, hg.symm⟩⟩))))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, Or.inl ⟨(beq_iff_eq.mp ‹_›) ▸ ‹st.reqMap? = _›, hg.symm⟩⟩))))))
    · injection hg with hg
      have hp : st.seenVexPp = true → st.vexPp = v := fun hs => by
        have hf := bool_eq_false_of_not ‹_›
        rw [hs, Bool.true_and, bne_eq_false_iff_eq] at hf; exact hf
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, hp, hg.symm⟩)))))))
    · injection hg with hg
      have hvl : st.seenVexVl = true → st.vexVl = v := fun hs => by
        have hf := (Bool.or_eq_false_iff.mp (bool_eq_false_of_not ‹_›)).2
        rw [hs, Bool.true_and, bne_eq_false_iff_eq] at hf; exact hf
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, hvl, hg.symm⟩))))))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hg.symm⟩⟩)))))))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, Or.inl ⟨Or.inr ⟨rfl, rfl⟩, hg.symm⟩⟩)))))))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, Or.inr ⟨rfl, rfl, hg.symm⟩⟩)))))))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨Or.inl ⟨rfl, rfl⟩, rfl, hg.symm⟩)))))))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, hg.symm⟩)))))))))
    · injection hg with hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, hg.symm⟩)))))))))
  · dsimp only [applyGuardState] at hg
    unfold applyGuardState.match_3 applyGuardState._sparseCasesOn_3 applyGuardState.match_1 at hg
    peel_det hg <;> (subst_vars; try dsimp only at hg; try (cases hg; done))
    injection hg with hg
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, bool_eq_false_of_not ‹_›, hg.symm⟩)⟩)))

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
      op = .eq ∧ st1 = { st with seenEvex := true }) :=
  applyGuardState_elim_priv hg

private theorem applyGuardState_step_mono {st st1 stEnd : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat}
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hg : applyGuardState st fld op v = some st1)
    (hrec : !((st1.seenRep0 || st1.reqNotF3) && st1.reqF3) = true →
      (st1.seenModrmNt = true → st1.modIs3?.isSome = true) → ScanMono st1 stEnd) :
    ScanMono st stEnd := by
  rcases applyGuardState_elim_priv hg with
    ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨b66, _, _, _, _, hq66, rfl⟩ |
    ⟨_, ⟨_, _, hf3, rfl⟩ | ⟨_, _, hf3, rfl⟩ | ⟨_, _, hnr, rfl⟩⟩ |
    ⟨bw, _, _, _, hqw, rfl⟩ | ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
    ⟨_, _, ⟨_, rfl⟩ | ⟨hqm, rfl⟩⟩ | ⟨_, _, hpp, rfl⟩ | ⟨_, _, hvl, rfl⟩ |
    ⟨_, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, _, rfl⟩
  · exact hrec hnb hmnt
  · have ih := hrec hnb hmnt; exact { ih with noRexB := fun _ => ih.noRexB rfl }
  · have ih := hrec hnb hmnt
    refine { ih with req66 := fun hsome => ?_ }
    have heq := ih.req66 rfl
    cases hq : st.req66? with
    | none => rw [hq] at hsome; cases hsome
    | some b =>
      rw [hq] at hq66
      have hbeq : b = b66 := by cases b <;> cases b66 <;> first | rfl | cases hq66
      subst hbeq; exact heq
  · have ih := hrec (by rw [hf3, Bool.and_false]; rfl) hmnt
    exact { ih with rep0 := fun _ => ih.rep0 rfl }
  · have ih := hrec (by rw [hf3, Bool.and_false]; rfl) hmnt
    exact { ih with repNot3 := fun _ => ih.repNot3 rfl }
  · have ih := hrec (by dsimp only; rw [hnr]; rfl) hmnt
    exact { ih with reqF3 := fun _ => ih.reqF3 rfl }
  · have ih := hrec hnb hmnt
    refine { ih with rexW := fun hsome => ?_ }
    have heq := ih.rexW rfl
    cases hq : st.reqRexW? with
    | none => rw [hq] at hsome; cases hsome
    | some b =>
      rw [hq] at hqw
      have hbeq : b = bw := by cases b <;> cases bw <;> first | rfl | cases hqw
      subst hbeq; exact heq
  · have ih := hrec hnb hmnt; exact { ih with vex := fun _ => ih.vex rfl }
  · have ih := hrec hnb hmnt; exact { ih with evex := fun _ => ih.evex rfl }
  · exact hrec hnb hmnt
  · have ih := hrec hnb hmnt
    exact { ih with reqMap := fun hsome => by rw [hqm] at hsome; cases hsome }
  · have ih := hrec hnb hmnt
    exact { ih with vexPp := fun hs =>
      let ⟨h1, h2⟩ := ih.vexPp rfl; ⟨h1, h2.trans (hpp hs).symm⟩ }
  · have ih := hrec hnb hmnt
    exact { ih with vexVl := fun hs =>
      let ⟨h1, h2⟩ := ih.vexVl rfl; ⟨h1, h2.trans (hvl hs).symm⟩ }
  · have ih := hrec hnb hmnt; exact { ih with novsr := fun _ => ih.novsr rfl }
  · have ih := hrec hnb hmnt
    exact { ih with evex := fun _ => ih.evex rfl, novsr := fun _ => ih.novsr rfl }
  · have ih := hrec hnb hmnt; exact { ih with evex := fun _ => ih.evex rfl }

private theorem bool_false_of_not_true {b : Bool} (h : ¬b = true) : !b = true := by
  cases b <;> first | rfl | exact False.elim (h rfl)

private theorem of_bnot_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases h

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

private noncomputable def scanBrecGo (xs : List XedPatTok) :
    (PatScanState → Option PatScanState) ×'
      List.below (motive := fun _ => PatScanState → Option PatScanState) xs :=
  List.brecOn.go (motive := fun _ => PatScanState → Option PatScanState) xs scanPatToks._f

private theorem scanBrecGo_unfold :
    @scanBrecGo = fun xs =>
      List.brecOn.go (motive := fun _ => PatScanState → Option PatScanState) xs scanPatToks._f :=
  rfl

private theorem scanPatToks_brec_eq (xs : List XedPatTok) :
    List.rec (motive := fun l =>
        (PatScanState → Option PatScanState) ×'
          List.below (motive := fun _ => PatScanState → Option PatScanState) l)
      ⟨scanPatToks._f [] .unit, .unit⟩
      (fun head tail ih => ⟨scanPatToks._f (head :: tail) ih, ih⟩) xs =
    scanBrecGo xs := by
  delta scanBrecGo List.brecOn.go; rfl

private theorem scanPatToks_go_fst {xs : List XedPatTok} {s stEnd : PatScanState}
    (h : (List.brecOn.go (motive := fun _ => PatScanState → Option PatScanState)
      xs scanPatToks._f).1 s = some stEnd) :
    scanPatToks s xs = some stEnd := by
  delta scanPatToks List.brecOn; exact h

private theorem scan_step_eq (st : PatScanState) (t : XedPatTok) (rest : List XedPatTok) :
    scanPatToks st (t :: rest) = scanPatToks._f (t :: rest) (scanBrecGo rest) st := by
  conv => lhs; delta scanPatToks List.brecOn List.brecOn.go
  dsimp only
  rw [scanPatToks_brec_eq]

private theorem scanPatToks_bits_elim_priv {st stEnd : PatScanState}
    {bs : List XedBitVal} {rest : List XedPatTok}
    (h : scanPatToks st (.bits bs :: rest) = some stEnd) :
    BitsElimProp st stEnd bs rest := by
  rw [scan_step_eq] at h
  unfold scanPatToks._f scanPatToks.match_14 at h; dsimp only at h
  cases hb : bits8ToByte? bs with
  | some b =>
    rw [hb] at h; unfold scanPatToks.match_10 at h; dsimp only at h
    peel_det h
    rw [scanBrecGo_unfold] at h
    exact Or.inl ⟨b, hb, bool_false_of_not_true ‹_›, scanPatToks_go_fst h⟩
  | none =>
    rw [hb] at h; unfold scanPatToks.match_10 scanPatToks.match_1 at h; dsimp only at h
    rcases rest with _ | ⟨t1, rest1⟩; · cases h
    unfold scanPatToks._sparseCasesOn_1 at h; dsimp only at h
    cases t1 <;> try (cases h; done)
    next f1 bs1 =>
      unfold scanPatToks._sparseCasesOn_2 at h; dsimp only at h
      peel_det h <;> (subst_vars; dsimp only at h; try (cases h; done))
      rcases bs1 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩
      · cases h
      · cases x0 <;> cases h
      · cases x0 <;> cases x1 <;> cases h
      · cases x0 <;> cases x1 <;> cases x2 <;> try (cases h; done)
        · unfold scanPatToks._sparseCasesOn_3 scanPatToks._sparseCasesOn_5
            scanPatToks._sparseCasesOn_6 at h; dsimp only at h
          rcases rest1 with _ | ⟨t2, rest2⟩; · cases h
          dsimp only at h
          cases t2 <;> try (cases h; done)
          next f2 op2 v2 =>
            unfold scanPatToks._sparseCasesOn_7 at h; dsimp only at h
            cases op2
            · try unfold applyGuardState._sparseCasesOn_3 at h
              dsimp only at h
              peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
              peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
              rw [scanBrecGo_unfold] at h
              exact Or.inr (Or.inr ⟨_, _, hb, ‹_›, rfl, bool_false_of_not_true ‹_›,
                scanPatToks_go_fst h⟩)
            · try unfold applyGuardState._sparseCasesOn_3 at h
              peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
        · unfold scanPatToks._sparseCasesOn_3 scanPatToks._sparseCasesOn_4
            scanPatToks._sparseCasesOn_5 at h; dsimp only at h
          peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
          rw [scanBrecGo_unfold] at h
          exact Or.inr (Or.inl ⟨_, _, hb, ‹_›, rfl, bool_false_of_not_true ‹_›,
            scanPatToks_go_fst h⟩)
      · cases x0 <;> cases x1 <;> cases x2 <;> cases h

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
        rest2 = some stEnd) :=
  scanPatToks_bits_elim_priv h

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

private theorem elim_capture_tail {st stEnd : PatScanState} {is3 ev : Bool}
    {fReg : String} {rp : List XedBitVal} {tail : List XedPatTok}
    (h : scanPatToks st
      (.capture "MOD" (if is3 then [.b1, .b1] else [.wild, .wild]) ::
       .guard "MOD" (if is3 then .eq else .neq) 3 ::
       (if ev then (if is3 then [.guard "BCRC" .eq 0, .guard "UBIT" .eq 1]
                    else [.guard "UBIT" .eq 1])
        else []) ++
       (.capture fReg rp :: tail)) = some stEnd) :
    ∃ rest2 rf,
      fReg = "REG" ∧
      tail = .capture "RM" [.wild, .wild, .wild] :: rest2 ∧
      !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
      parseRegPat? rp = some rf ∧
      scanPatToks { st with
        seenEvex := st.seenEvex || ev
        modIs3? := some is3, regFixed? := rf } rest2 = some stEnd := by
  cases is3 <;> cases ev <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at h
    rw [scan_step_eq] at h
    unfold scanPatToks._f scanPatToks.match_14 at h
    try unfold scanPatToks._sparseCasesOn_1 at h
    try unfold scanPatToks._sparseCasesOn_2 at h
    try unfold scanPatToks._sparseCasesOn_4 at h
    try unfold scanPatToks._sparseCasesOn_5 at h
    try unfold scanPatToks._sparseCasesOn_7 at h
    try unfold scanPatToks._sparseCasesOn_14 at h
    try unfold scanPatToks._sparseCasesOn_15 at h
    try unfold scanPatToks._sparseCasesOn_16 at h
    try unfold scanPatToks._sparseCasesOn_17 at h
    try unfold applyGuardState._sparseCasesOn_3 at h
    dsimp only at h
    peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
    rcases tail with _ | ⟨tRm, rest2⟩; · dsimp only at h; cases h
    cases tRm <;> try (dsimp only at h; cases h; done)
    next fRm bsRm =>
      dsimp only at h
      peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
      rcases bsRm with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩
      · dsimp only at h; cases h
      · cases y0 <;> (dsimp only at h; cases h)
      · cases y0 <;> cases y1 <;> (dsimp only at h; cases h)
      · cases y0 <;> cases y1 <;> cases y2 <;> try (dsimp only at h; cases h; done)
        dsimp only at h
        peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
        rw [scanBrecGo_unfold] at h
        exact ⟨rest2, _, rfl, rfl, bool_false_of_not_true ‹_›, rfl,
          by simpa only [Bool.or_false, Bool.or_true] using scanPatToks_go_fst h⟩
      · cases y0 <;> cases y1 <;> cases y2 <;> (dsimp only at h; cases h))

private theorem scanPatToks_capture_elim_priv {st stEnd : PatScanState} {fld : String}
    {bs : List XedBitVal} {rest : List XedPatTok}
    (h : scanPatToks st (.capture fld bs :: rest) = some stEnd) :
    CaptureElimProp st stEnd fld bs rest := by
  have h0 := h
  rw [scan_step_eq] at h
  unfold scanPatToks._f scanPatToks.match_14 at h
  try unfold scanPatToks._sparseCasesOn_1 at h
  try unfold scanPatToks._sparseCasesOn_2 at h
  try unfold scanPatToks._sparseCasesOn_4 at h
  try unfold scanPatToks._sparseCasesOn_5 at h
  try unfold scanPatToks._sparseCasesOn_7 at h
  try unfold scanPatToks._sparseCasesOn_14 at h
  try unfold scanPatToks._sparseCasesOn_15 at h
  try unfold scanPatToks._sparseCasesOn_16 at h
  try unfold scanPatToks._sparseCasesOn_17 at h
  try unfold applyGuardState._sparseCasesOn_3 at h
  dsimp only at h
  peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
  rcases bs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩
  · dsimp only at h; cases h
  · cases x0 <;> (dsimp only at h; cases h)
  · cases x0 <;> cases x1 <;> try (dsimp only at h; cases h; done)
    · dsimp only at h
      rcases rest with _ | ⟨t1, r1⟩; · dsimp only at h; cases h
      cases t1 <;> try (dsimp only at h; cases h; done)
      next f1 op1 v1 =>
        dsimp only at h
        peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
        cases op1 <;> try (dsimp only at h; cases h; done)
        dsimp only at h
        peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
        rcases r1 with _ | ⟨t2, r2⟩; · dsimp only at h; cases h
        cases t2 <;> try (dsimp only at h; cases h; done)
        · next fReg rp =>
          obtain ⟨rest2, rf, rfl, rfl, hok, hp, hrec⟩ :=
            elim_capture_tail (is3 := true) (ev := false) h0
          exact Or.inl ⟨[], rp, rest2, rf, Or.inl rfl, rfl, rfl, rfl, hok, hp, hrec⟩
        · next f2 op2 v2 =>
          dsimp only at h
          peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
          cases op2 <;> try (dsimp only at h; cases h; done)
          dsimp only at h
          peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
          rcases r2 with _ | ⟨t3, r3⟩; · dsimp only at h; cases h
          cases t3 <;> try (dsimp only at h; cases h; done)
          next f3 op3 v3 =>
            dsimp only at h
            peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
            cases op3 <;> try (dsimp only at h; cases h; done)
            dsimp only at h
            peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
            rcases r3 with _ | ⟨t4, r4⟩; · dsimp only at h; cases h
            cases t4 <;> try (dsimp only at h; cases h; done)
            next fReg rp =>
              obtain ⟨rest2, rf, rfl, rfl, hok, hp, hrec⟩ :=
                elim_capture_tail (is3 := true) (ev := true) h0
              exact Or.inl ⟨[.guard "BCRC" .eq 0, .guard "UBIT" .eq 1],
                rp, rest2, rf, Or.inr rfl, rfl, rfl, rfl, hok, hp, hrec⟩
    · dsimp only at h
      rcases rest with _ | ⟨t1, r1⟩; · dsimp only at h; cases h
      cases t1 <;> try (dsimp only at h; cases h; done)
      next f1 op1 v1 =>
        dsimp only at h
        peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
        cases op1 <;> try (dsimp only at h; cases h; done)
        dsimp only at h
        peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
        rcases r1 with _ | ⟨t2, r2⟩; · dsimp only at h; cases h
        cases t2 <;> try (dsimp only at h; cases h; done)
        · next fReg rp =>
          obtain ⟨rest2, rf, rfl, rfl, hok, hp, hrec⟩ :=
            elim_capture_tail (is3 := false) (ev := false) h0
          exact Or.inr ⟨[], rp, rest2, rf, Or.inl rfl, rfl, rfl, rfl, hok, hp, hrec⟩
        · next f2 op2 v2 =>
          dsimp only at h
          peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
          cases op2 <;> try (dsimp only at h; cases h; done)
          dsimp only at h
          peel_det h <;> (subst_vars; try dsimp only at h; try (cases h; done))
          rcases r2 with _ | ⟨t3, r3⟩; · dsimp only at h; cases h
          cases t3 <;> try (dsimp only at h; cases h; done)
          next fReg rp =>
            obtain ⟨rest2, rf, rfl, rfl, hok, hp, hrec⟩ :=
              elim_capture_tail (is3 := false) (ev := true) h0
            exact Or.inr ⟨[.guard "UBIT" .eq 1], rp, rest2, rf,
              Or.inr rfl, rfl, rfl, rfl, hok, hp, hrec⟩
  · cases x0 <;> cases x1 <;> (dsimp only at h; cases h)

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
        modIs3? := some false, regFixed? := rf } rest2 = some stEnd) :=
  scanPatToks_capture_elim_priv h

private def applyNtState (st : PatScanState) (nm : String) : Option PatScanState :=
  if nm == "MODRM" then
    if st.modIs3? != some false || st.seenModrmNt || st.immShape != .none then none
    else some { st with seenModrmNt := true }
  else if nm == "DF64" then
    some { st with hasDf64 := true }
  else if nm == "FORCE64" then
    some { st with hasForce64 := true }
  else if nm == "IMMUNE66" then
    some { st with seenImmune66 := true }
  else if nm == "REFINING66" || nm == "IGNORE66" then
    some { st with seenRefining66 := true }
  else if nm == "IMMUNE66_LOOP64" then
    if !st.hasDf64 then none else some st
  else if nm == "BRANCH_HINT" || nm == "CET_NO_TRACK" || nm == "REMOVE_SEGMENT" then
    some st
  else if nm == "ESIZE_32_BITS" then
    some { st with seenEvex := true, evexEsize := 32 }
  else if nm == "ESIZE_64_BITS" then
    some { st with seenEvex := true, evexEsize := 64 }
  else if nm == "NELEM_FULL" || nm == "NELEM_FULLMEM" then
    some { st with seenEvex := true, evexNelem := if st.evexEsize == 64 then 8 else 16 }
  else if nm == "NELEM_ONE" then
    some { st with seenEvex := true, evexNelem := 1 }
  else if nm == "NELEM_TUPLE4" then
    some { st with seenEvex := true, evexNelem := 4 }
  else
    match ntImmShape? nm with
    | some ish => if st.immShape != .none then none else some { st with immShape := ish }
    | none => none

private theorem opt_bind_ite {α β : Type} (c : Bool) (a b : Option α) (f : α → Option β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  cases c <;> rfl

private theorem scanPatToks_nt_bind (st : PatScanState) (nm : String) (rest : List XedPatTok) :
    scanPatToks st (.nt nm :: rest) =
      (applyNtState st nm).bind (fun st' => scanPatToks st' rest) := by
  change (if nm == "MODRM" then
      if st.modIs3? != some false || st.seenModrmNt || st.immShape != .none then none
      else scanPatToks { st with seenModrmNt := true } rest
    else if nm == "DF64" then
      scanPatToks { st with hasDf64 := true } rest
    else if nm == "FORCE64" then
      scanPatToks { st with hasForce64 := true } rest
    else if nm == "IMMUNE66" then
      scanPatToks { st with seenImmune66 := true } rest
    else if nm == "REFINING66" || nm == "IGNORE66" then
      scanPatToks { st with seenRefining66 := true } rest
    else if nm == "IMMUNE66_LOOP64" then
      if !st.hasDf64 then none else scanPatToks st rest
    else if nm == "BRANCH_HINT" || nm == "CET_NO_TRACK" || nm == "REMOVE_SEGMENT" then
      scanPatToks st rest
    else if nm == "ESIZE_32_BITS" then
      scanPatToks { st with seenEvex := true, evexEsize := 32 } rest
    else if nm == "ESIZE_64_BITS" then
      scanPatToks { st with seenEvex := true, evexEsize := 64 } rest
    else if nm == "NELEM_FULL" || nm == "NELEM_FULLMEM" then
      scanPatToks { st with seenEvex := true, evexNelem := if st.evexEsize == 64 then 8 else 16 }
        rest
    else if nm == "NELEM_ONE" then
      scanPatToks { st with seenEvex := true, evexNelem := 1 } rest
    else if nm == "NELEM_TUPLE4" then
      scanPatToks { st with seenEvex := true, evexNelem := 4 } rest
    else
      match ntImmShape? nm with
      | some ish =>
        if st.immShape != .none then none else scanPatToks { st with immShape := ish } rest
      | none => none) = (applyNtState st nm).bind (fun st' => scanPatToks st' rest)
  dsimp only [applyNtState]
  repeat rw [opt_bind_ite]
  cases ntImmShape? nm with
  | none => rfl
  | some ish => dsimp only; rw [opt_bind_ite]; rfl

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

private theorem scanPatToks_nt_elim_priv {st stEnd : PatScanState} {nm : String}
    {rest : List XedPatTok} (h : scanPatToks st (.nt nm :: rest) = some stEnd) :
    NtElimProp st stEnd nm rest := by
  rw [scanPatToks_nt_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨st1, ha, hs⟩
  dsimp only [applyNtState] at ha
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · refine elim_bool_ite_some ha (fun _ ha => nomatch ha) (fun hok ha => ?_)
    injection ha with ha; subst ha
    have h1 := Bool.or_eq_false_iff.mp hok
    have h2 := Bool.or_eq_false_iff.mp h1.1
    exact Or.inl ⟨beq_iff_eq.mp hc, bne_eq_false_iff_eq.mp h2.1, h2.2,
      bne_eq_false_iff_eq.mp h1.2, hs⟩
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha; exact Or.inr (Or.inl ⟨beq_iff_eq.mp hc, hs⟩)
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha; exact Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp hc, hs⟩))
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp hc, hs⟩)))
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha
    have hor : nm = "REFINING66" ∨ nm = "IGNORE66" := by
      rcases (Bool.or_eq_true _ _).mp hc with h1 | h2
      · exact Or.inl (beq_iff_eq.mp h1)
      · exact Or.inr (beq_iff_eq.mp h2)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hor, hs⟩))))
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · refine elim_bool_ite_some ha (fun _ ha => nomatch ha) (fun hdf ha => ?_)
    injection ha with ha; subst ha
    have hdfT : st.hasDf64 = true := by
      cases h0 : st.hasDf64 <;> rw [h0] at hdf <;> first | rfl | cases hdf
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp hc, hdfT, hs⟩)))))
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha
    have hor : nm = "BRANCH_HINT" ∨ nm = "CET_NO_TRACK" ∨ nm = "REMOVE_SEGMENT" := by
      rcases (Bool.or_eq_true _ _).mp hc with h12 | h3
      · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
        · exact Or.inl (beq_iff_eq.mp h1)
        · exact Or.inr (Or.inl (beq_iff_eq.mp h2))
      · exact Or.inr (Or.inr (beq_iff_eq.mp h3))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hor, hs⟩))))))
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨32, Or.inl ⟨beq_iff_eq.mp hc, rfl⟩, hs⟩)))))))
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨64, Or.inr ⟨beq_iff_eq.mp hc, rfl⟩, hs⟩)))))))
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha
    have hor : nm = "NELEM_FULL" ∨ nm = "NELEM_FULLMEM" := by
      rcases (Bool.or_eq_true _ _).mp hc with h1 | h2
      · exact Or.inl (beq_iff_eq.mp h1)
      · exact Or.inr (beq_iff_eq.mp h2)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hor, hs⟩))))))))
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨1, Or.inl ⟨beq_iff_eq.mp hc, rfl⟩, hs⟩)))))))))
  refine elim_bool_ite_some ha (fun hc ha => ?_) (fun _ ha => ?_)
  · injection ha with ha; subst ha
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨4, Or.inr ⟨beq_iff_eq.mp hc, rfl⟩, hs⟩)))))))))
  · cases hni : ntImmShape? nm with
    | none => rw [hni] at ha; cases ha
    | some ish =>
      rw [hni] at ha; dsimp only at ha
      refine elim_bool_ite_some ha (fun _ ha => nomatch ha) (fun himm ha => ?_)
      injection ha with ha; subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ish, hni, bne_eq_false_iff_eq.mp himm, hs⟩)))))))))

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
      scanPatToks { st with immShape := ish } rest = some stEnd) :=
  scanPatToks_nt_elim_priv h

private theorem scanPatToks_mono_priv :
    ∀ {st : PatScanState} {toks : List XedPatTok} {stEnd : PatScanState},
      !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd →
      ScanMono st stEnd
  | st, [], stEnd, hnb, _, h => by
    change some st = some stEnd at h; injection h with h; subst h
    refine ⟨⟨[], (List.append_nil _).symm⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, id, fun _ => rfl, fun _ => rfl, id, id, id, id,
      fun _ => rfl, fun h0 => ⟨h0, ?_⟩, fun h0 => ⟨h0, ?_⟩, id, fun _ => rfl, fun _ => rfl,
      fun h0 => ⟨h0, rfl⟩, fun h0 => ⟨h0, rfl⟩, id, id, id, id⟩
    · rw [h0, Bool.true_or, Bool.true_and, Bool.not_eq_true'] at hnb; exact hnb
    · rw [h0, Bool.or_true, Bool.true_and, Bool.not_eq_true'] at hnb; exact hnb
  | st, tok :: rest, stEnd, hnb, hmnt, h => by
    cases tok with
    | guard fld op v =>
      change ((applyGuardState st fld op v).bind fun st' => scanPatToks st' rest) = some stEnd at h
      cases hg : applyGuardState st fld op v with
      | none => rw [hg] at h; cases h
      | some st1 =>
        rw [hg] at h; dsimp only [Option.bind] at h
        exact applyGuardState_step_mono hnb hmnt hg
          (fun hnb1 hmnt1 => scanPatToks_mono_priv hnb1 hmnt1 h)
    | bits bs =>
      rcases scanPatToks_bits_elim_priv h with
        ⟨b, _, hok, hrec⟩ | ⟨hi, rest2, _, _, _, hok, hrec⟩ | ⟨hi, rest2, _, _, _, hok, hrec⟩
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        rcases ih.opPrefix with ⟨ex, hex⟩
        exact { ih with
          opPrefix := ⟨b :: ex, by rw [hex, List.append_assoc]; rfl⟩
          opFrozen := fun hbad => by
            exfalso
            have hf := of_bnot_true hok
            cases a1 : st.srmBase?.isSome <;> cases a2 : st.modIs3?.isSome <;>
              cases a3 : st.seenModrmNt <;> cases a4 : (st.immShape != .none) <;>
              rw [a1, a2, a3, a4] at hf hbad <;> cases hf <;> cases hbad }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        have hopEq := ih.opFrozen (by dsimp only [Option.isSome]; rfl)
        have hmodEq := ih.modFrozen (by dsimp only [Option.isSome]; rfl)
        have hf12 := Bool.or_eq_false_iff.mp (of_bnot_true hok)
        have hf1 := Bool.or_eq_false_iff.mp hf12.1
        exact { ih with
          opPrefix := ⟨[], by rw [List.append_nil]; exact hopEq⟩
          opFrozen := fun _ => hopEq
          srmEq := fun hsrm => by rw [hf1.1] at hsrm; cases hsrm
          srmFrozen := fun hbad => by
            exfalso
            rcases (Bool.or_eq_true _ _).mp hbad with h12 | h3
            · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
              · rw [hf1.2] at h1; cases h1
              · have hm := hmnt h2; rw [hf1.2] at hm; cases hm
            · rw [hf12.2] at h3; cases h3
          modEq := fun _ => hmodEq
          modFrozen := fun _ => hmodEq
          modrmNtFrozen := fun him => by rw [hf12.2] at him; cases him }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        rcases ih.opPrefix with ⟨ex, hex⟩
        exact { ih with
          opPrefix := ⟨UInt8.ofNat (hi * 8) :: ex, by rw [hex, List.append_assoc]; rfl⟩
          opFrozen := fun hbad => by
            exfalso
            have hf := of_bnot_true hok
            cases a1 : st.srmBase?.isSome <;> cases a2 : st.modIs3?.isSome <;>
              cases a3 : st.seenModrmNt <;> cases a4 : (st.immShape != .none) <;>
              rw [a1, a2, a3, a4] at hf hbad <;> cases hf <;> cases hbad }
    | capture fld bs =>
      rcases scanPatToks_capture_elim_priv h with
        ⟨mid, rp, rest2, rf, hmid, _, _, hrest, hok, _, hrec⟩ |
        ⟨mid, rp, rest2, rf, hmid, _, _, hrest, hok, _, hrec⟩
      · have ih : ScanMono { st with
            seenEvex := st.seenEvex || !mid.isEmpty
            modIs3? := some true, regFixed? := rf } stEnd := by
          rcases hmid with rfl | rfl <;>
            (subst hrest; exact scanPatToks_mono_priv hnb (fun _ => rfl) hrec)
        have hopEq := ih.opFrozen
          (by dsimp only [Option.isSome]; rw [Bool.or_true, Bool.true_or, Bool.true_or])
        have hsrmEq := ih.srmFrozen (by dsimp only [Option.isSome]; rfl)
        have hf12 := Bool.or_eq_false_iff.mp (of_bnot_true hok)
        have hf1 := Bool.or_eq_false_iff.mp hf12.1
        exact { ih with
          evex := fun hev => ih.evex (by dsimp only; rw [hev, Bool.true_or])
          opPrefix := ⟨[], by rw [List.append_nil]; exact hopEq⟩
          opFrozen := fun _ => hopEq
          srmEq := fun _ => hsrmEq
          srmFrozen := fun _ => hsrmEq
          modEq := fun hmod => by rw [hf1.1] at hmod; cases hmod
          modFrozen := fun hbad => by
            exfalso
            rcases (Bool.or_eq_true _ _).mp hbad with h12 | h3
            · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
              · rw [hf1.2] at h1; cases h1
              · have hm := hmnt h2; rw [hf1.1] at hm; cases hm
            · rw [hf12.2] at h3; cases h3
          modrmNtFrozen := fun him => by rw [hf12.2] at him; cases him }
      · have ih : ScanMono { st with
            seenEvex := st.seenEvex || !mid.isEmpty
            modIs3? := some false, regFixed? := rf } stEnd := by
          rcases hmid with rfl | rfl <;>
            (subst hrest; exact scanPatToks_mono_priv hnb (fun _ => rfl) hrec)
        have hopEq := ih.opFrozen
          (by dsimp only [Option.isSome]; rw [Bool.or_true, Bool.true_or, Bool.true_or])
        have hsrmEq := ih.srmFrozen (by dsimp only [Option.isSome]; rfl)
        have hf12 := Bool.or_eq_false_iff.mp (of_bnot_true hok)
        have hf1 := Bool.or_eq_false_iff.mp hf12.1
        exact { ih with
          evex := fun hev => ih.evex (by dsimp only; rw [hev, Bool.true_or])
          opPrefix := ⟨[], by rw [List.append_nil]; exact hopEq⟩
          opFrozen := fun _ => hopEq
          srmEq := fun _ => hsrmEq
          srmFrozen := fun _ => hsrmEq
          modEq := fun hmod => by rw [hf1.1] at hmod; cases hmod
          modFrozen := fun hbad => by
            exfalso
            rcases (Bool.or_eq_true _ _).mp hbad with h12 | h3
            · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
              · rw [hf1.2] at h1; cases h1
              · have hm := hmnt h2; rw [hf1.1] at hm; cases hm
            · rw [hf12.2] at h3; cases h3
          modrmNtFrozen := fun him => by rw [hf12.2] at him; cases him }
    | nt nm =>
      rcases scanPatToks_nt_elim_priv h with
        ⟨_, hmodF, hntF, himmF, hrec⟩ | ⟨_, hrec⟩ | ⟨_, hrec⟩ | ⟨_, hrec⟩ |
        ⟨_, hrec⟩ | ⟨_, _, hrec⟩ | ⟨_, hrec⟩ | ⟨sz, _, hrec⟩ |
        ⟨_, hrec⟩ | ⟨ne, _, hrec⟩ | ⟨ish, hni, himm, hrec⟩
      · have ih := scanPatToks_mono_priv (st := { st with seenModrmNt := true })
          hnb (fun _ => by rw [hmodF]; rfl) hrec
        have hopEq := ih.opFrozen (by dsimp only; rw [Bool.or_true, Bool.true_or])
        have hsrmEq := ih.srmFrozen (by dsimp only; rw [Bool.or_true, Bool.true_or])
        have hmodEq := ih.modEq (by dsimp only; rw [hmodF]; rfl)
        exact { ih with
          opPrefix := ⟨[], by rw [List.append_nil]; exact hopEq⟩
          opFrozen := fun _ => hopEq
          srmEq := fun _ => hsrmEq
          srmFrozen := fun _ => hsrmEq
          modEq := fun _ => hmodEq
          modFrozen := fun _ => hmodEq
          modrmNt := fun hnt => by rw [hntF] at hnt; cases hnt
          modrmNtFrozen := fun him => by rw [himmF] at him; cases him }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        exact { ih with df64 := fun _ => ih.df64 rfl }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        exact { ih with force64 := fun _ => ih.force64 rfl }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        exact { ih with immune66 := fun _ => ih.immune66 rfl }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        exact { ih with refining66 := fun _ => ih.refining66 rfl }
      · exact scanPatToks_mono_priv hnb hmnt hrec
      · exact scanPatToks_mono_priv hnb hmnt hrec
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        exact { ih with evex := fun _ => ih.evex rfl }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        exact { ih with evex := fun _ => ih.evex rfl }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        exact { ih with evex := fun _ => ih.evex rfl }
      · have hishT : (ish != .none) = true := bne_iff_ne.mpr (ntImmShape?_spec_priv hni).1
        have ih := scanPatToks_mono_priv (st := { st with immShape := ish }) hnb hmnt hrec
        have hopEq := ih.opFrozen (by dsimp only; rw [hishT, Bool.or_true])
        have hsrmEq := ih.srmFrozen (by dsimp only; rw [hishT, Bool.or_true])
        have hmodEq := ih.modFrozen (by dsimp only; rw [hishT, Bool.or_true])
        have hntEq := ih.modrmNtFrozen hishT
        exact { ih with
          opPrefix := ⟨[], by rw [List.append_nil]; exact hopEq⟩
          opFrozen := fun _ => hopEq
          srmEq := fun _ => hsrmEq
          srmFrozen := fun _ => hsrmEq
          modEq := fun _ => hmodEq
          modFrozen := fun _ => hmodEq
          modrmNtFrozen := fun _ => hntEq
          immEq := fun hbad => by rw [himm] at hbad; cases hbad }

public theorem scanPatToks_mono :
    ∀ {st : PatScanState} {toks : List XedPatTok} {stEnd : PatScanState},
      !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd →
      ScanMono st stEnd :=
  @scanPatToks_mono_priv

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
  dsimp only [expectedLegacyMap]
  unfold expectedLegacyMap.match_1 scanPatToks._sparseCasesOn_1
  dsimp only
  exact dite_eq_right hne

private theorem expectedLegacyMap_0F_ne {b1 : UInt8} (h38 : b1 ≠ 0x38) (h3A : b1 ≠ 0x3A)
    (tl : List UInt8) :
    expectedLegacyMap (0x0F :: b1 :: tl) = 1 := by
  dsimp only [expectedLegacyMap]
  unfold expectedLegacyMap.match_1 scanPatToks._sparseCasesOn_1
  dsimp only
  rw [dite_eq_right h38, dite_eq_right h3A, dite_eq_left rfl]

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
  rw [hsp] at h1
  exact and_left_of_true h1

private theorem peekLegacyMap_of_validPacket {p : EncPacket} {tail : List UInt8}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy h66 hF3 rex?) (hval : validPacket p = true) :
    peekLegacyMap (ByteArray.mk (encodePacket p ++ tail).toArray)
      (encodeSpine p.spine).length = some (expectedLegacyMap p.opcodes) := by
  have henc : encodePacket p ++ tail =
      encodeSpine p.spine ++
        (p.opcodes ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
          (encodeImm p.imm ++ tail))))) := by
    rw [encodePacket_split]; simp only [List.append_assoc]
  rw [henc]
  have hhead := validPacket_legacy_headOk hsp hval
  cases hop : p.opcodes with
  | nil =>
    rw [hop] at hhead
    cases hsrm : p.srm? with
    | none => rw [hsrm] at hhead; cases hhead
    | some sr =>
      rw [hsrm] at hhead; rcases sr with ⟨base, r⟩; dsimp only at hhead
      have hrb0 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++
          ([] ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
            (encodeImm p.imm ++ tail)))))).toArray) (encodeSpine p.spine).length =
          some (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) := by
        rw [readByteAt?_append_0]; dsimp only [srmBytes]; rw [hsrm]; rfl
      have hne0f : ((UInt8.ofNat (base.toNat + (regLo3 r).toNat)) == 0x0F) = false :=
        beq_false_of_ne (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hhead).2)
      dsimp only [peekLegacyMap, expectedLegacyMap]
      rw [hrb0]; dsimp only; rw [hne0f]; rfl
  | cons b0 brest =>
    have hrb0 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++
        ((b0 :: brest) ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
          (encodeImm p.imm ++ tail)))))).toArray) (encodeSpine p.spine).length = some b0 := by
      rw [readByteAt?_append_0]; rfl
    by_cases h0f : b0 = 0x0F
    · subst h0f
      cases brest with
      | nil =>
        rw [hop] at hhead
        have hhead2 := ((Bool.and_eq_true _ _).mp hhead).2
        rw [ite_eq_left (by decide)] at hhead2
        cases hsrm : p.srm? with
        | none => rw [hsrm] at hhead2; cases hhead2
        | some sr =>
          rw [hsrm] at hhead2; rcases sr with ⟨base, r⟩; dsimp only at hhead2
          have hp2 := Bool.and_eq_true _ _ |>.mp hhead2
          have hrb1 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++
              ((0x0F :: []) ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
                (encodeImm p.imm ++ tail)))))).toArray) ((encodeSpine p.spine).length + 1) =
              some (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) := by
            rw [readByteAt?_append_at]; dsimp only [srmBytes]; rw [hsrm]; rfl
          delta peekLegacyMap; rw [hrb0]; dsimp only
          rw [show ((0x0F : UInt8) == 0x0F) = true from rfl, ite_eq_left rfl, hrb1]; dsimp only
          rw [beq_false_of_ne (bne_iff_ne.mp hp2.1), beq_false_of_ne (bne_iff_ne.mp hp2.2)]; rfl
      | cons b1 brest2 =>
        have hrb1 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++
            ((0x0F :: b1 :: brest2) ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
              (encodeImm p.imm ++ tail)))))).toArray) ((encodeSpine p.spine).length + 1) =
            some b1 := by
          rw [readByteAt?_append_at]; rfl
        delta peekLegacyMap; rw [hrb0]; dsimp only
        rw [show ((0x0F : UInt8) == 0x0F) = true from rfl, ite_eq_left rfl, hrb1]; dsimp only
        by_cases h38 : b1 = 0x38
        · subst h38; rfl
        · by_cases h3A : b1 = 0x3A
          · subst h3A; rw [beq_false_of_ne h38]; rfl
          · rw [beq_false_of_ne h38, beq_false_of_ne h3A,
              ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
              expectedLegacyMap_0F_ne h38 h3A]
    · rw [expectedLegacyMap_cons_ne h0f]
      delta peekLegacyMap; rw [hrb0]; dsimp only; rw [beq_false_of_ne h0f]; rfl

private theorem setLong64Sizes_get (e : FieldEnv) (k : String) :
    (setLong64Sizes e).get k =
      if k == "SMODE" then 2
      else if k == "EOSZ" then
        (if e.get "REXW" == 1 then 3 else if e.get "OSZ" == 1 then 1 else 2)
      else if k == "EASZ" then (if e.get "ASZ" == 1 then 2 else 3)
      else e.get k := by
  unfold setLong64Sizes
  simp only [FieldEnv.get_set_iff]

private theorem expectedLegacyEnv_get (h66 hF3 : Bool)
    (rex? : Option (Bool × Bool × Bool × Bool)) (mp : Nat) (k : String) :
    (expectedLegacyEnv h66 hF3 rex? mp).get k =
      if k == "SMODE" then 2
      else if k == "EOSZ" then expectedEosz (.legacy h66 hF3 rex?)
      else if k == "EASZ" then 3
      else if k == "MAP" then mp
      else if k == "VEXVALID" then 0
      else match rex? with
        | none =>
          if hF3 && (k == "REP") then 3
          else if h66 && (k == "PREFIX66") then 1
          else if h66 && (k == "OSZ") then 1
          else if k == "TZCNT" then 1
          else if k == "LZCNT" then 1
          else if k == "MODE" then 2
          else 0
        | some (w, r, x, b) =>
          if k == "REXB" then (if b then 1 else 0)
          else if k == "REXX" then (if x then 1 else 0)
          else if k == "REXR" then (if r then 1 else 0)
          else if k == "REXW" then (if w then 1 else 0)
          else if k == "REX" then 1
          else if hF3 && (k == "REP") then 3
          else if h66 && (k == "PREFIX66") then 1
          else if h66 && (k == "OSZ") then 1
          else if k == "TZCNT" then 1
          else if k == "LZCNT" then 1
          else if k == "MODE" then 2
          else 0 := by
  unfold expectedLegacyEnv
  rw [setLong64Sizes_get]
  cases rex? with
  | none =>
    cases h66 <;> cases hF3 <;> (
      dsimp only [expectedEosz]
      simp only [FieldEnv.get_set_iff, FieldEnv.get_empty, Bool.false_eq_true, Bool.true_and,
        Bool.false_and, beq_iff_eq, String.reduceEq, ↓reduceIte]
      rfl)
  | some rx =>
    rcases rx with ⟨w, r, x, b⟩
    cases w <;> cases h66 <;> cases hF3 <;> (
      dsimp only [expectedEosz]
      simp only [FieldEnv.get_set_iff, FieldEnv.get_empty, Bool.false_eq_true, Bool.true_and,
        Bool.false_and, beq_iff_eq, String.reduceEq, ↓reduceIte]
      rfl)

private theorem expectedLegacyEnv_fields (h66 hF3 : Bool)
    (rex? : Option (Bool × Bool × Bool × Bool)) (mp : Nat) :
    let env := expectedLegacyEnv h66 hF3 rex? mp
    (env.get "MODE" = 2 ∧ (env.get "REX2" = 0 ∧ env.get "REXB4" = 0) ∧
     (env.get "LOCK" = 0 ∧ env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0) ∧
     env.get "LZCNT" = 1 ∧ env.get "TZCNT" = 1 ∧
     (true = true → env.get "EOSZ" =
       (if false && env.get "REXW" == 0 then 2 else expectedEosz (.legacy h66 hF3 rex?))) ∧
     env.get "VEXVALID" = 0 ∧ env.get "MAP" = mp ∧ env.get "VEX_PREFIX" = 0 ∧
     (env.get "VL" = 0 ∧ env.get "PREFIX66" = (if h66 then 1 else 0)) ∧
     env.get "OSZ" = (if !false && h66 then 1 else 0) ∧
     env.get "REP" = (if hF3 then 3 else 0) ∧
     env.get "REX" = (if rex?.isSome then 1 else 0) ∧
     match rex? with
     | none =>
       env.get "REXW" = 0 ∧ env.get "REXR" = 0 ∧ env.get "REXX" = 0 ∧ env.get "REXB" = 0
     | some (w, r, x, b) =>
       env.get "REXW" = (if w then 1 else 0) ∧
       env.get "REXR" = (if r then 1 else 0) ∧
       env.get "REXX" = (if x then 1 else 0) ∧
       env.get "REXB" = (if b then 1 else 0)) ∧
    env.get "DISP" = 0 ∧ env.get "DISP_WIDTH" = 0 := by
  intro env
  cases rex? with
  | none =>
    cases h66 <;> cases hF3 <;> (
      refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, fun _ => ?_, ?_, ?_, ?_,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals
        rw [expectedLegacyEnv_get]
        simp only [Option.isSome, Bool.and_eq_true, beq_iff_eq, String.reduceEq,
          and_false, and_true, false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte])
  | some rx =>
    rcases rx with ⟨w, r, x, b⟩
    cases h66 <;> cases hF3 <;> (
      refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, fun _ => ?_, ?_, ?_, ?_,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals
        rw [expectedLegacyEnv_get]
        simp only [Option.isSome, Bool.and_eq_true, beq_iff_eq, String.reduceEq,
          and_false, and_true, false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte])

private theorem decodeVex3_get (p1 p2 : UInt8) (k : String) :
    (decodeVex3 (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) p1 p2).get k =
      if k == "SMODE" then 2
      else if k == "EOSZ" then (if (p2.toNat / 128) % 2 == 1 then 3 else 2)
      else if k == "EASZ" then 3
      else if k == "VEX_PREFIX" then decodeVexPp (p2.toNat % 4)
      else if k == "VL" then (p2.toNat / 4) % 2
      else if k == "VEXDEST210" then ((p2.toNat / 8) % 16) % 8
      else if k == "VEXDEST3" then (((p2.toNat / 8) % 16) / 8) % 2
      else if k == "REXW" then (p2.toNat / 128) % 2
      else if k == "REXB" then 1 - (p1.toNat / 32) % 2
      else if k == "REXX" then 1 - (p1.toNat / 64) % 2
      else if k == "REXR" then 1 - (p1.toNat / 128) % 2
      else if k == "MAP" then p1.toNat % 32
      else if k == "VEXVALID" then 1
      else if k == "TZCNT" then 1
      else if k == "LZCNT" then 1
      else if k == "MODE" then 2
      else 0 := by
  unfold decodeVex3
  rw [setLong64Sizes_get]
  simp only [FieldEnv.get_set_iff, FieldEnv.get_empty, beq_iff_eq, String.reduceEq, ↓reduceIte]
  cases ((p2.toNat / 128) % 2 == 1) <;> rfl

private theorem vex_p1_decide :
    ∀ (r x b : Bool) (m : Fin 32),
      let p1 := UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
        (if b then 0 else 1) * 32 + m.val)
      p1.toNat % 32 = m.val ∧
      1 - (p1.toNat / 128) % 2 = (if r then 1 else 0) ∧
      1 - (p1.toNat / 64) % 2 = (if x then 1 else 0) ∧
      1 - (p1.toNat / 32) % 2 = (if b then 1 else 0) := by
  decide

private theorem vex_p2_decide :
    ∀ (w l : Bool) (v : Fin 16) (p : Fin 4),
      let p2 := UInt8.ofNat ((if w then 128 else 0) + (15 - v.val) * 8 +
        (if l then 4 else 0) + p.val)
      (if (p2.toNat / 128) % 2 == 1 then 3 else 2) = (if w then 3 else 2) ∧
      (p2.toNat / 128) % 2 = (if w then 1 else 0) ∧
      (((p2.toNat / 8) % 16) / 8) % 2 = ((15 - v.val) / 8) % 2 ∧
      ((p2.toNat / 8) % 16) % 8 = (15 - v.val) % 8 ∧
      (p2.toNat / 4) % 2 = (if l then 1 else 0) ∧
      p2.toNat % 4 = p.val := by
  decide

private theorem decodeVex3_inv (r x b : Bool) (mmmmm : BitVec 5)
    (w : Bool) (vvvv : BitVec 4) (l : Bool) (pp : BitVec 2) :
    let env := decodeVex3
      (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1)
      (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
        (if b then 0 else 1) * 32 + mmmmm.toNat))
      (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 +
        (if l then 4 else 0) + pp.toNat))
    (env.get "MODE" = 2 ∧ (env.get "REX2" = 0 ∧ env.get "REXB4" = 0) ∧
     (env.get "LOCK" = 0 ∧ env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0) ∧
     env.get "LZCNT" = 1 ∧ env.get "TZCNT" = 1 ∧
     (true = true → env.get "EOSZ" = (if w then 3 else 2)) ∧
     (env.get "VEXVALID" = 1 ∧ env.get "MAP" = mmmmm.toNat ∧
      (env.get "VL" = (if l then 1 else 0) ∧ env.get "PREFIX66" = 0) ∧
      env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧ env.get "REX" = 0 ∧
      env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
      env.get "REXW" = (if w then 1 else 0) ∧
      env.get "REXR" = (if r then 1 else 0) ∧
      env.get "REXX" = (if x then 1 else 0) ∧
      env.get "REXB" = (if b then 1 else 0) ∧
      env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
      env.get "VEXDEST210" = (15 - vvvv.toNat) % 8)) ∧
    env.get "DISP" = 0 ∧ env.get "DISP_WIDTH" = 0 := by
  have hp1 := vex_p1_decide r x b ⟨mmmmm.toNat, mmmmm.isLt⟩
  have hp2 := vex_p2_decide w l ⟨vvvv.toNat, vvvv.isLt⟩ ⟨pp.toNat, pp.isLt⟩
  dsimp only at hp1 hp2 ⊢
  generalize UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
    (if b then 0 else 1) * 32 + mmmmm.toNat) = p1 at hp1 ⊢
  generalize UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 +
    (if l then 4 else 0) + pp.toNat) = p2 at hp2 ⊢
  rcases hp1 with ⟨hrm, hrr, hrx, hrb⟩
  rcases hp2 with ⟨heosz, hrw, hv3, hv210, hvl, hpp⟩
  have heosz' : (if p2.toNat / 128 % 2 = 1 then 3 else 2) = (if w then 3 else 2) := by
    simpa only [beq_iff_eq] using heosz
  have hpp' : decodeVexPp (p2.toNat % 4) = decodeVexPp pp.toNat := congrArg decodeVexPp hpp
  refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, fun _ => ?_,
    ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
  all_goals
    rw [decodeVex3_get]
    simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
    try assumption

private theorem decodeEvex_get (p0 p1 p2 : UInt8) (k : String) :
    (decodeEvex (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) p0 p1 p2).get k =
      if k == "SMODE" then 2
      else if k == "EOSZ" then (if (p1.toNat / 128) % 2 == 1 then 3 else 2)
      else if k == "EASZ" then 3
      else if k == "MASK" then p2.toNat % 8
      else if k == "VEXDEST4" then 1 - (p2.toNat / 8) % 2
      else if k == "BCRC" then (p2.toNat / 16) % 2
      else if k == "VL" then (p2.toNat / 32) % 4
      else if k == "ZEROING" then (p2.toNat / 128) % 2
      else if k == "VEX_PREFIX" then decodeVexPp (p1.toNat % 4)
      else if k == "UBIT" then (p1.toNat / 4) % 2
      else if k == "VEXDEST210" then ((p1.toNat / 8) % 16) % 8
      else if k == "VEXDEST3" then (((p1.toNat / 8) % 16) / 8) % 2
      else if k == "REXW" then (p1.toNat / 128) % 2
      else if k == "REXB" then 1 - (p0.toNat / 32) % 2
      else if k == "REXX" then 1 - (p0.toNat / 64) % 2
      else if k == "REXR4" then 1 - (p0.toNat / 16) % 2
      else if k == "REXR" then 1 - (p0.toNat / 128) % 2
      else if k == "MAP" then p0.toNat % 8
      else if k == "VEXVALID" then 2
      else if k == "TZCNT" then 1
      else if k == "LZCNT" then 1
      else if k == "MODE" then 2
      else 0 := by
  unfold decodeEvex
  rw [setLong64Sizes_get]
  simp only [FieldEnv.get_set_iff, FieldEnv.get_empty, beq_iff_eq, String.reduceEq, ↓reduceIte]
  cases ((p1.toNat / 128) % 2 == 1) <;> rfl

private theorem evex_p0_decide :
    ∀ (r r4 x b : Bool) (m : Fin 4),
      let p0 := UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
        (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + m.val)
      p0.toNat % 8 = m.val ∧
      1 - (p0.toNat / 128) % 2 = (if r then 1 else 0) ∧
      1 - (p0.toNat / 16) % 2 = (if r4 then 1 else 0) ∧
      1 - (p0.toNat / 64) % 2 = (if x then 1 else 0) ∧
      1 - (p0.toNat / 32) % 2 = (if b then 1 else 0) := by
  decide

private theorem evex_p1_decide :
    ∀ (w : Bool) (v : Fin 16) (p : Fin 4),
      let p1 := UInt8.ofNat ((if w then 128 else 0) + (15 - v.val) * 8 + 4 + p.val)
      (if (p1.toNat / 128) % 2 == 1 then 3 else 2) = (if w then 3 else 2) ∧
      (p1.toNat / 128) % 2 = (if w then 1 else 0) ∧
      (((p1.toNat / 8) % 16) / 8) % 2 = ((15 - v.val) / 8) % 2 ∧
      ((p1.toNat / 8) % 16) % 8 = (15 - v.val) % 8 ∧
      (p1.toNat / 4) % 2 = 1 ∧
      p1.toNat % 4 = p.val := by
  decide

private theorem evex_p2_decide :
    ∀ (z v4 bcrc : Bool) (vl : Fin 4) (aaa : Fin 8),
      let p2 := UInt8.ofNat ((if z then 128 else 0) + vl.val * 32 +
        (if bcrc then 16 else 0) + (if v4 then 0 else 1) * 8 + aaa.val)
      1 - (p2.toNat / 8) % 2 = (if v4 then 1 else 0) ∧
      (p2.toNat / 128) % 2 = (if z then 1 else 0) ∧
      (p2.toNat / 32) % 4 = vl.val ∧
      (p2.toNat / 16) % 2 = (if bcrc then 1 else 0) ∧
      p2.toNat % 8 = aaa.val := by
  decide

private theorem decodeEvex_inv (r r4 x b : Bool) (map : BitVec 3) (w : Bool)
    (vvvv : BitVec 4) (v4 : Bool) (pp : BitVec 2)
    (z : Bool) (vl : BitVec 2) (bcrc : Bool) (aaa : BitVec 3) (hmap : map.toNat < 4) :
    let env := decodeEvex
      (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1)
      (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
        (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat))
      (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 + 4 + pp.toNat))
      (UInt8.ofNat ((if z then 128 else 0) + vl.toNat * 32 +
        (if bcrc then 16 else 0) + (if v4 then 0 else 1) * 8 + aaa.toNat))
    (env.get "MODE" = 2 ∧ (env.get "REX2" = 0 ∧ env.get "REXB4" = 0) ∧
     (env.get "LOCK" = 0 ∧ env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0) ∧
     env.get "LZCNT" = 1 ∧ env.get "TZCNT" = 1 ∧
     (true = true → env.get "EOSZ" = (if w then 3 else 2)) ∧
     (env.get "VEXVALID" = 2 ∧ env.get "MAP" = map.toNat ∧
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
      env.get "MASK" = aaa.toNat)) ∧
    env.get "DISP" = 0 ∧ env.get "DISP_WIDTH" = 0 := by
  have hp0 := evex_p0_decide r r4 x b ⟨map.toNat, hmap⟩
  have hp1 := evex_p1_decide w ⟨vvvv.toNat, vvvv.isLt⟩ ⟨pp.toNat, pp.isLt⟩
  have hp2 := evex_p2_decide z v4 bcrc ⟨vl.toNat, vl.isLt⟩ ⟨aaa.toNat, aaa.isLt⟩
  dsimp only at hp0 hp1 hp2 ⊢
  generalize UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
    (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat) = p0 at hp0 ⊢
  generalize UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 + 4 + pp.toNat) = p1
    at hp1 ⊢
  generalize UInt8.ofNat ((if z then 128 else 0) + vl.toNat * 32 +
    (if bcrc then 16 else 0) + (if v4 then 0 else 1) * 8 + aaa.toNat) = p2 at hp2 ⊢
  rcases hp0 with ⟨hmp, hrr, hrr4, hrx, hrb⟩
  rcases hp1 with ⟨heosz, hrw, hv3, hv210, hub, hpp⟩
  rcases hp2 with ⟨hv4, hz, hvl, hbc, hmsk⟩
  have heosz' : (if p1.toNat / 128 % 2 = 1 then 3 else 2) = (if w then 3 else 2) := by
    simpa only [beq_iff_eq] using heosz
  have hpp' : decodeVexPp (p1.toNat % 4) = decodeVexPp pp.toNat := congrArg decodeVexPp hpp
  refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, fun _ => ?_,
    ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
  all_goals
    rw [decodeEvex_get]
    simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
    try assumption

private theorem evalSpinePrefix_of_validPacket_priv (p : EncPacket) (tail : List UInt8)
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
  have henc : encodePacket p ++ tail =
      encodeSpine p.spine ++
        (p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++
          encodeImm p.imm ++ tail) := by
    rw [encodePacket_split]; simp only [List.append_assoc]
  cases hsp : p.spine with
  | legacy h66 hF3 rex? =>
    have hpm := peekLegacyMap_of_validPacket (tail := tail) hsp hval
    have hhead := validPacket_legacy_headOk hsp hval
    have ⟨b0, brest, hbody, hopb0⟩ : ∃ b0 brest,
        p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail =
          b0 :: brest ∧ isOpcodeHeadByte b0 = true := by
      cases hop : p.opcodes with
      | nil =>
        rw [hop] at hhead
        cases hsrm : p.srm? with
        | none => rw [hsrm] at hhead; cases hhead
        | some sr =>
          rw [hsrm] at hhead; rcases sr with ⟨base, r⟩; dsimp only at hhead
          exact ⟨UInt8.ofNat (base.toNat + (regLo3 r).toNat),
            modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail,
            by dsimp only [srmBytes]; rw [hsrm]; simp only [List.nil_append, List.cons_append],
            and_left_of_true hhead⟩
      | cons a as =>
        rw [hop] at hhead
        exact ⟨a,
          as ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail,
          by simp only [List.cons_append, List.append_assoc], and_left_of_true hhead⟩
    rw [henc, hsp, hbody] at hpm ⊢
    have hev := evalSpinePrefix_legacy h66 hF3 rex? b0 brest hopb0 hpm
    refine ⟨.legacy, expectedLegacyMap p.opcodes,
      expectedLegacyEnv h66 hF3 rex? (expectedLegacyMap p.opcodes), hev, rfl, rfl, ?_⟩
    dsimp only [SpineEnvInv]; rw [hsp]
    exact expectedLegacyEnv_fields h66 hF3 rex? (expectedLegacyMap p.opcodes)
  | vex3 r x b mmmmm w vvvv pp =>
    rw [henc, hsp]
    have hev := evalSpinePrefix_vex3 r x b mmmmm w vvvv pp
      (p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail)
    dsimp only at hev
    have hmap := (vex_p1_decide r x b ⟨mmmmm.toNat, mmmmm.isLt⟩).1
    dsimp only at hmap; rw [hmap] at hev
    refine ⟨.vex, mmmmm.toNat, _, hev, rfl, rfl, ?_⟩
    dsimp only [SpineEnvInv, expectedEosz, Bool.false_and, ↓reduceIte]; rw [hsp]
    exact decodeVex3_inv r x b mmmmm w vvvv false pp
  | vexAvx r x b mmmmm w vvvv l pp =>
    rw [henc, hsp]
    have hev := evalSpinePrefix_vexAvx r x b mmmmm w vvvv l pp
      (p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail)
    dsimp only at hev
    refine ⟨.vex, mmmmm.toNat, _, hev, rfl, rfl, ?_⟩
    dsimp only [SpineEnvInv, expectedEosz, Bool.false_and, ↓reduceIte]; rw [hsp]
    exact decodeVex3_inv r x b mmmmm w vvvv l pp
  | evex r r4 x b map w vvvv v4 pp z vl bcrc aaa =>
    have hmapLt : map.toNat < 4 := by
      have h1 := and_left_of_true (and_left_of_true (and_left_of_true hval))
      rw [hsp] at h1
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
    rw [henc, hsp]
    have hev := evalSpinePrefix_evex r r4 x b map w vvvv v4 pp z vl bcrc aaa hmapLt
      (p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail)
    dsimp only at hev
    refine ⟨.evex, map.toNat, _, hev, rfl, rfl, ?_⟩
    dsimp only [SpineEnvInv, expectedEosz, Bool.false_and, ↓reduceIte]; rw [hsp]
    exact decodeEvex_inv r r4 x b map w vvvv v4 pp z vl bcrc aaa hmapLt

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
      env₁.get "DISP" = 0 ∧ env₁.get "DISP_WIDTH" = 0 :=
  evalSpinePrefix_of_validPacket_priv p tail hval

end LeanQbe.T.Amd64.AsmV2
