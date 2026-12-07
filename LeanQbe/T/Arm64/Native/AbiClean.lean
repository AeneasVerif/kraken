module

public import Kraken.AArch64.Syntax
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

public abbrev Arm64Dir : Type := _root_.Directive

/-- Rejects writes to AArch64 platform register `x18`/`w18` (`RegOrZr`). -/
@[expose] public def regZrClean {w} : RegOrZr w → Bool | .low (.reg .X18) _ => false | _ => true
/-- Rejects writes to AArch64 platform register `x18`/`w18` (`RegOrSp`). -/
@[expose] public def regSpClean {w} : RegOrSp w → Bool | .low (.reg .X18) _ => false | _ => true
/-- Rejects pre-indexed and post-indexed address writeback to `x18`. -/
@[expose] public def addrClean : AddrExpr → Bool | ⟨.X18, .imm ⟨_, some _⟩⟩ => false | _ => true

/-- Rejects writes to AAPCS64 callee-saved SIMD/FP registers `v8..v15` (`d8..d15`). -/
@[expose] public def vregClean : VReg → Bool
  | .V8 | .V9 | .V10 | .V11 | .V12 | .V13 | .V14 | .V15 => false
  | _ => true

/-- Checks every `NeonOp` writes neither AAPCS64 callee-saved `v8..v15` nor platform reg `x18`. -/
@[expose] public def neonOpClean : NeonOp → Bool
  | .VLDR _ vt src => vregClean vt && addrClean src
  | .VSTR _ _ dst => addrClean dst
  | .VLDUR _ vt _ => vregClean vt
  | .VSTUR .. => true
  | .VADD _ vd _ _ | .VSUB _ vd _ _ | .VBIT2 _ vd _ _ | .VMVN vd _
  | .SHL_I _ vd _ _ | .USHR_I _ vd _ _ | .FMOV_D_X vd _ | .INS_D1_X vd _
  | .ZIP1_2D vd _ _ | .EXT_16B vd _ _ _ | .BSL_16B vd _ _ => vregClean vd
  | .FMOV_X_D xd _ | .UMOV_X_D1 xd _ => regZrClean xd
  | .UMOV_W_S xd _ _ => regZrClean xd

/-- Explicit check on every `Kraken.AArch64.Operation` constructor (no catch-all):
verifies no write to `x18`/`w18` (including `Pre`/`Post` writeback); Kraken AArch64 omits
FP/SIMD regs `d8–d15` and `FPCR`/system instructions by construction. -/
@[expose] public def opClean {w : RegWidth} : Operation w → Bool
  | .LDR d s => regZrClean d && (match s with | .addr a => addrClean a | .lit _ => true)
  | .LDRSW d s => regZrClean d && (match s with | .addr a => addrClean a | .lit _ => true)
  | .LDP d1 d2 s => regZrClean d1 && regZrClean d2 && addrClean s
  | .LDPSW d1 d2 s => regZrClean d1 && regZrClean d2 && addrClean s
  | .LDRB d s | .LDRH d s => regZrClean d && addrClean s
  | .LDURB d _ | .LDURH d _ => regZrClean d
  | .LDRSB d s | .LDRSH d s => regZrClean d && addrClean s
  | .STR _ a | .STP _ _ a | .STRB _ a | .STRH _ a => addrClean a
  | .ADD_e d .. | .SUB_e d .. | .AND_i d .. | .ORR_i d .. | .EOR_i d .. => regSpClean d
  | .LDURSW d _ | .SMULH d .. | .UMULH d .. | .SMADDL d .. | .UMADDL d .. | .SMSUBL d ..
  | .UMSUBL d .. | .REV32 d _ | .ADR d _ | .ADRP d _ => regZrClean d
  | .LDUR d _ | .LDURSB d _ | .LDURSH d _ | .ADD_s d .. | .ADDS_e d .. | .ADDS_s d ..
  | .SUB_s d .. | .SUBS_e d .. | .SUBS_s d .. | .ADC d .. | .ADCS d .. | .SBC d .. | .SBCS d ..
  | .SDIV d .. | .UDIV d .. | .MADD d .. | .MSUB d .. | .AND_s d .. | .ANDS_i d .. | .ANDS_s d ..
  | .ORR_s d .. | .ORN_s d .. | .EOR_s d .. | .EON_s d .. | .BIC_s d .. | .BICS_s d ..
  | .BFM d .. | .SBFM d .. | .UBFM d .. | .CLZ d _ | .CLS d _ | .RBIT d _ | .REV d _ | .REV16 d _
  | .EXTR d .. | .MOVZ d .. | .MOVK d .. | .MOVN d .. | .LSLV d .. | .LSRV d .. | .ASRV d ..
  | .RORV d .. | .CSEL d .. | .CSINC d .. | .CSINV d .. | .CSNEG d .. => regZrClean d
  | .STUR .. | .STURB .. | .STURH .. | .CCMP_reg .. | .CCMP_imm .. | .CCMN_reg .. | .CCMN_imm ..
  | .B .. | .B_cond .. | .BL .. | .BLR .. | .BR .. | .RET .. | .CBZ .. | .CBNZ .. | .TBZ ..
  | .TBNZ .. | .NOP | .PRFM .. => true
  | .NEON op => neonOpClean op

/-- Rejects raw `.byteArray` / `.word` directives (which could encode `d8–d15` / `FPCR` /
unmodeled system ops) and checks every instruction constructor via `opClean`. -/
@[expose] public def dirClean : Arm64Dir → Bool
  | .instr i => opClean i.operation | .label _ => true | .byteArray _ | .word _ _ => false

/-- Decidable, kernel-evaluable ABI cleanliness predicate for AArch64 Kraken programs. -/
@[expose] public def abiClean : List Arm64Dir → Bool
  | [] => true | d :: ds => dirClean d && abiClean ds

public theorem abiClean_nil : abiClean [] = true := rfl
#assert_std3 abiClean_nil

public theorem abiClean_cons (d : Arm64Dir) (ds : List Arm64Dir) :
    abiClean (d :: ds) = (dirClean d && abiClean ds) := rfl
#assert_std3 abiClean_cons

public theorem abiClean_append (xs ys : List Arm64Dir) :
    abiClean (xs ++ ys) = (abiClean xs && abiClean ys) := by
  induction xs with
  | nil => simp [abiClean]
  | cons d ds ih => simp [abiClean, ih, Bool.and_assoc]
#assert_std3 abiClean_append

/-- `abiClean` distributes over `List.flatten` for `O(K)` chunked composition. -/
public theorem abiClean_flatten :
    ∀ {chunks : List (List Arm64Dir)},
      (∀ ds ∈ chunks, abiClean ds = true) →
      abiClean chunks.flatten = true
  | [], _ => rfl
  | ds :: rest, h => by
    simp only [List.flatten_cons, abiClean_append, Bool.and_eq_true]
    exact ⟨h ds List.mem_cons_self,
      abiClean_flatten fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
#assert_std3 abiClean_flatten

public theorem abiClean_iff_forall (prog : List Arm64Dir) :
    abiClean prog = true ↔ ∀ d ∈ prog, dirClean d = true := by
  induction prog with
  | nil => simp [abiClean]
  | cons d ds ih =>
    constructor
    · intro h x hx
      simp only [abiClean, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact ih.1 h.2 x hx
    · intro h
      simp only [abiClean, Bool.and_eq_true]
      exact ⟨h d (by simp), ih.2 fun x hx => h x (by simp [hx])⟩
#assert_std3 abiClean_iff_forall

public theorem dirClean_of_mem {prog : List Arm64Dir} {d : Arm64Dir}
    (h : abiClean prog = true) (hmem : d ∈ prog) : dirClean d = true :=
  (abiClean_iff_forall prog).1 h d hmem
#assert_std3 dirClean_of_mem

public theorem opClean_of_mem {prog : List Arm64Dir} {i : Instr}
    (h : abiClean prog = true) (hmem : .instr i ∈ prog) :
    opClean i.operation = true :=
  dirClean_of_mem h hmem
#assert_std3 opClean_of_mem

public theorem abiClean_no_movz_x18 {prog : List Arm64Dir} {w : RegWidth}
    (h : abiClean prog = true) (imm : ConstExpr) (shift : MovShift w) :
    .instr ⟨w, .MOVZ (.low (.reg .X18) w) imm shift⟩ ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_movz_x18

public theorem abiClean_no_str_pre_x18 {prog : List Arm64Dir} {w : RegWidth}
    (h : abiClean prog = true) (src : RegOrZr w) (imm : ConstExpr) :
    .instr ⟨w, .STR src ⟨.X18, .imm ⟨imm, some .Pre⟩⟩⟩ ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_str_pre_x18

public theorem abiClean_no_ldr_post_x18 {prog : List Arm64Dir} {w : RegWidth}
    (h : abiClean prog = true) (dst : RegOrZr w) (imm : ConstExpr) :
    .instr ⟨w, .LDR dst (.addr ⟨.X18, .imm ⟨imm, some .Post⟩⟩)⟩ ∉ prog := by
  intro hm
  have hc := dirClean_of_mem h hm
  dsimp only [dirClean, opClean, addrClean] at hc
  rw [Bool.and_false] at hc
  exact Bool.false_ne_true hc
#assert_std3 abiClean_no_ldr_post_x18

public theorem abiClean_no_byteArray {prog : List Arm64Dir}
    (h : abiClean prog = true) (arr : ByteArray) :
    .byteArray arr ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_byteArray

public theorem abiClean_no_word {prog : List Arm64Dir}
    (h : abiClean prog = true) (bytes : Nat) (e : ConstExpr) :
    .word bytes e ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_word

end LeanQbe.T.Arm64.Native
