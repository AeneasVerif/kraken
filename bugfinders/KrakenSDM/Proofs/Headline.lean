module

public import KrakenSDM.Proofs.Coverage
public import KrakenSDM.Proofs.InstrEqns
-- The ledger's theorems, which the challenge states alongside the headline.
public import KrakenSDM.Proofs.Scope

open Kraken.X64

/-!
# The headline

`kraken_matches_sdm`: every instruction not in `Instr.excluded` has `MatchesSDM` and `Placeable`.
The proof splits on whether the encoder has an encoding of the instruction under some valuation of
its constants:

- if not, both hold vacuously (`matches_of_no_encoding`);
- if so, the instruction is in scope and encodable, hence in `Instr.proved`
  (`proved_of_encodable`), and `proved_matches` applies.

`proved_of_encodable` is what makes `Instr.proved` a proof detail: it checks, constructor by
constructor, that every shape the encoder accepts is one of the shapes proved.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## Everything encodable is proved

Each step below matches the closed forms of `Instr.inScope`, `Instr.isEncodable` and
`Instr.proved` for one constructor, which they reduce to by `rfl` once its operands are split far
enough; none of the three matches is unfolded. -/

/-- An instruction whose `isEncodable` reduces to `false` is not in scope and encodable. -/
theorem not_encodable {i : Instr} {val : Val} (he : i.isEncodable val = false)
    (h : (i.inScope && i.isEncodable val) = true) : False := by
  rw [he, Bool.and_false] at h; exact Bool.false_ne_true h

/-- The first conjunct (`inScope`). -/
theorem scope_of {s e : Bool} (h : (s && e) = true) : s = true := (Bool.and_eq_true_iff.mp h).1

theorem vshift_of (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : AvxShiftCount) (val : Val)
    (h : (c.inScope && dst.inScope && src.inScope && vshiftOk val w dst src c) = true) :
    vshiftProved w dst src c = true := by
  rcases dst with d | md <;> rcases src with s | ms <;> rcases c with (x | m) | v <;>
    simp_all [vshiftOk, vshiftProved, AvxRegOrMem.inScope, AvxShiftCount.inScope]

theorem vsh_of (n : Width) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : AvxShiftCount) (val : Val)
    (h : ((shiftLane n && c.inScope && dst.inScope && src.inScope) && vshiftOk val w dst src c) = true) :
    (shiftLane n && vshiftProved w dst src c) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1.1.1, vshift_of w dst src c val (by simp [h.1.1.1.2, h.1.1.2, h.1.2, h.2])⟩

theorem sseShift_of (w : AvxWidth) (dst : AvxDst w) (c : AvxShiftCount) (val : Val)
    (h : (c.inScope && dst.inScope && sseShiftOk val w dst c) = true) : sseShiftProved w dst c = true := by
  rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases c with ((s | s | s) | m) | v <;>
    simp_all [sseShiftOk, sseShiftProved, AvxRegOrMem.inScope, AvxShiftCount.inScope]

theorem psShift_of (n : Width) (w : AvxWidth) (dst : AvxDst w) (c : AvxShiftCount) (val : Val)
    (h : ((shiftLane n && c.inScope && dst.inScope) && sseShiftOk val w dst c) = true) :
    (shiftLane n && sseShiftProved w dst c) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1.1, sseShift_of w dst c val (by simp [h.1.1.2, h.1.2, h.2])⟩

/-- `movsx`, `movzx` into a register: `inScope` is `s`, and `Instr.proved` is `a && s` for an `a`
that holds. -/
theorem movx_of {a s e : Bool} (ha : a = true) (h : (s && e) = true) : (a && s) = true := by simp_all

/-- `isEncodable` starts with a condition `a` on the width: `a` and `inScope`. -/
theorem width_of {a s o : Bool} (h : (s && (a && o)) = true) : (a && s) = true := by simp_all

/-- As `width_of`, with `isEncodable` `a && o && r`. -/
theorem width₃_of {a s o r : Bool} (h : (s && ((a && o) && r)) = true) : (a && s) = true := by simp_all

/-- As `width_of`, with `isEncodable` `a && o && r && c`, and `Instr.proved` just `a`. -/
theorem width₄_of {a s o r c : Bool} (h : (s && (((a && o) && r) && c)) = true) : a = true := by simp_all

/-- The two-operand ALU operations, `cmp`, `test` and `mov`, from a register or memory: in scope
and encodable means a shape `aluShape` admits. -/
theorem aluShape_rm {w} (dst : Dst w) (s : RegOrMem w) (val : Val)
    (h : (dst.inScope && s.inScope && (!(isMem dst && isMem s) && dst.ok val && s.ok val &&
      rexOk w (dst.needsRex || s.needsRex) (dst.isHigh || s.isHigh))) = true) :
    aluShape dst (.regOrMem s) = true := by
  rcases dst with d | m <;> rcases s with s | n <;> simp_all [aluShape, isMem, RegOrMem.inScope]

/-- As `aluShape_rm`, for `mov`, whose encodability also admits the `moffs` forms (`moffsOk`). -/
theorem aluShape_mov {w} (dst : Dst w) (s : RegOrMem w) (b : Bool)
    (h : (dst.inScope && s.inScope && (!(isMem dst && isMem s) && b)) = true) :
    aluShape dst (.regOrMem s) = true := by
  rcases dst with d | m <;> rcases s with s | n <;> simp_all [aluShape, isMem, RegOrMem.inScope]

/-- As `aluShape_rm`, with an immediate. -/
theorem aluShape_imm {w} (dst : Dst w) (c : ConstExpr) (b : Bool) (h : (dst.inScope && true && b) = true) :
    aluShape dst (.imm c) = true := by
  rcases dst with d | m <;> simp_all [aluShape, RegOrMem.inScope]

/-- Two- and three-operand `imul`. -/
theorem imulShape_of (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) (val : Val)
    (h : (src1.inScope && (match src2 with | .regOrMem s => s.inScope | .imm _ => true) &&
      imulOk val w dst src1 src2) = true) :
    (w != .W8 && imulShape dst src1 src2) = true := by
  rcases dst with _ | (_ | _) <;> rcases src1 with _ | _ <;> rcases src2 with (_ | _) | _ <;>
    simp_all [imulOk, imulShape, RegOrMem.inScope]

theorem vexMov_of (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (val : Val)
    (h : (dst.inScope && src.inScope && vexMovOk val w dst src) = true) : vexMovProved w dst src = true := by
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp_all [vexMovOk, vexMovProved, AvxRegOrMem.inScope]

theorem evexMov_of (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (val : Val)
    (h : (dst.inScope && src.inScope && evexMovOk val w dst src) = true) : evexMovProved w dst src = true := by
  rcases dst with _ | md <;> rcases src with _ | ms <;> simp_all [evexMovOk, evexMovProved, AvxRegOrMem.inScope]

theorem tern_of (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (c : ConstExpr) (val : Val)
    (h : (dst.inScope && a.inScope && b.inScope && vpternlogdOk val w dst a b c) = true) :
    ternProved w dst a b = true := by
  rcases dst with _ | _ <;> rcases a with _ | _ <;> rcases b with _ | _ <;>
    simp_all [vpternlogdOk, ternProved, AvxRegOrMem.inScope]

theorem prord_of (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : ConstExpr) (val : Val)
    (h : (dst.inScope && src.inScope && vprordOk val w dst src c) = true) : prordProved w dst src = true := by
  rcases dst with _ | _ <;> rcases src with _ | _ <;> simp_all [vprordOk, prordProved, AvxRegOrMem.inScope]

theorem ins_of (w : AvxWidth) (dst : AvxDst .W512) (a : AvxRegOrMem .W512) (b : AvxRegOrMem .W256) (c : ConstExpr)
    (val : Val) (h : (dst.inScope && a.inScope && b.inScope && vinserti64x4Ok val w dst a b c) = true) :
    insProved w dst a b = true := by
  cases w <;> rcases dst with _ | _ <;> rcases a with _ | _ <;> rcases b with _ | _ <;>
    simp_all [vinserti64x4Ok, insProved, AvxRegOrMem.inScope]

theorem vpaddd_of (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (val : Val)
    (h : (dst.inScope && a.inScope && b.inScope && vpadddOk val w dst a b) = true) :
    vpadddProved w dst a b = true := by
  rcases dst with _ | _ <;> rcases a with _ | _ <;> rcases b with _ | _ <;>
    simp_all [vpadddOk, vpadddProved, AvxRegOrMem.inScope]

/-- `vperm`: as `vpaddd`, at the vector lengths it has (`permWidth`). -/
theorem vperm_of (n : Width) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (val : Val)
    (h : (permWidth n w && dst.inScope && a.inScope && b.inScope && vpadddOk val w dst a b) = true) :
    (permWidth n w && vpadddProved w dst a b) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hp, hd⟩, ha⟩, hb⟩, hok⟩ := h
  exact ⟨hp, vpaddd_of w dst a b val (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨hd, ha⟩, hb⟩, hok⟩)⟩

theorem vex3_of (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (val : Val)
    (h : (dst.inScope && a.inScope && b.inScope && vex3Ok val w dst a b) = true) :
    vex3Proved w dst a b = true := by
  cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases a with (_ | _ | _) | _ <;> rcases b with (_ | _ | _) | _ <;>
    simp_all [vex3Ok, vex3Proved, AvxRegOrMem.inScope]

theorem vperm2i128_of (dst : AvxDst .W256) (a b : AvxRegOrMem .W256) (c : ConstExpr) (val : Val)
    (h : (dst.inScope && a.inScope && b.inScope && vperm2i128Ok val dst a b c) = true) :
    vperm2i128Proved dst a b = true := by
  rcases dst with (_ | _ | _) | _ <;> rcases a with (_ | _ | _) | _ <;> rcases b with (_ | _ | _) | _ <;>
    simp_all [vperm2i128Ok, vperm2i128Proved, AvxRegOrMem.inScope]

theorem vpsrld_of (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : ConstExpr) (val : Val)
    (h : (dst.inScope && src.inScope && vpsrldOk val w dst src c) = true) : vpsrldProved w dst src c = true := by
  rcases dst with _ | _ <;> rcases src with _ | _ <;> simp_all [vpsrldOk, vpsrldProved, AvxRegOrMem.inScope]

theorem vmovIn_of (n : Width) (d : AvxReg .W128) (src : RegOrMem n) (val : Val)
    (h : (src.inScope && vmovGprOk val .W128 n d src) = true) : vmovInProved n d src = true := by
  cases d <;> rcases src with (⟨r⟩ | _ | _ | _ | _) | m <;> (try cases n) <;>
    simp_all (config := {decide := true}) [vmovGprOk, vmovInProved, RegOrMem.inScope]

theorem vmovOut_of (n : Width) (dst : Dst n) (s : AvxReg .W128) (val : Val)
    (h : (dst.inScope && vmovGprOk val .W128 n s dst) = true) : vmovOutProved n dst s = true := by
  cases s <;> rcases dst with (⟨r⟩ | _ | _ | _ | _) | m <;> (try cases n) <;>
    simp_all (config := {decide := true}) [vmovGprOk, vmovOutProved, RegOrMem.inScope]

theorem sseMovIn_of (n : Width) (d : AvxReg .W128) (src : RegOrMem n) (val : Val)
    (h : (src.inScope && sseMovGprOk val .W128 n d src) = true) : sseMovInProved n d src = true := by
  cases d <;> rcases src with (⟨r⟩ | _ | _ | _ | _) | m <;> (try cases n) <;>
    simp_all (config := {decide := true}) [sseMovGprOk, sseMovInProved, RegOrMem.inScope]

theorem sseMovOut_of (n : Width) (dst : Dst n) (s : AvxReg .W128) (val : Val)
    (h : (dst.inScope && sseMovGprOk val .W128 n s dst) = true) : sseMovOutProved n dst s = true := by
  cases s <;> rcases dst with (⟨r⟩ | _ | _ | _ | _) | m <;> (try cases n) <;>
    simp_all (config := {decide := true}) [sseMovGprOk, sseMovOutProved, RegOrMem.inScope]

/-- `xmmShape`, at the one vector length the legacy SSE instructions have. -/
def xmmShapeAt : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → Bool
  | .W128, dst, src => xmmShape dst src
  | _, _, _ => false

/-- `xmmMovShape`, at the one vector length the legacy SSE instructions have. -/
def xmmMovShapeAt : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → Bool
  | .W128, dst, src => xmmMovShape dst src
  | _, _, _ => false

/-- `paddd`, `addps`, `subps`, `pshufb` and the SHA instructions (`psOk`). -/
theorem psOk_of {i : Instr} {val : Val} (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (hok : (i.inScope && i.isEncodable val) = (dst.inScope && src.inScope && psOk val w dst src))
    (h : (i.inScope && i.isEncodable val) = true) : xmmShapeAt w dst src = true := by
  rw [hok] at h
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp_all [psOk, xmmShapeAt, xmmShape, AvxRegOrMem.inScope]

/-- `palignr`, `pblendw` and `pshufd` (`sseImmOk`). -/
theorem sseImm_of {i : Instr} {val : Val} (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : ConstExpr)
    (hok : (i.inScope && i.isEncodable val) =
      match w with | .W128 => (dst.inScope && src.inScope && sseImmOk val dst src c) | _ => false)
    (h : (i.inScope && i.isEncodable val) = true) : xmmShapeAt w dst src = true := by
  rw [hok] at h
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp_all [sseImmOk, xmmShapeAt, xmmShape, AvxRegOrMem.inScope]

/-- The legacy SSE moves (`movOk`). -/
theorem movOk_of {i : Instr} {val : Val} (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (hok : (i.inScope && i.isEncodable val) = (dst.inScope && src.inScope && movOk val w dst src))
    (h : (i.inScope && i.isEncodable val) = true) : xmmMovShapeAt w dst src = true := by
  rw [hok] at h
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp_all [movOk, sseMovOk, xmmMovShapeAt, xmmMovShape, xmmShape, AvxRegOrMem.inScope]

/-- `ofShape h w dst src`: `h`, a fact about the shape of an SSE operation's operands
(`xmmShapeAt`, `xmmMovShapeAt`), as the `Instr.proved` fact; both reduce to the same Boolean once
the operands are split. The converse of `shapeOf`. -/
macro "ofShape " h:term:max w:ident dst:ident src:ident : term =>
  `(by rcases $w:ident with _ | _ | _ <;> rcases $dst:ident with (d | d | d) | m <;>
      rcases $src:ident with (s | s | s) | m' <;> exact $h)

/-- Every instruction the encoder accepts, except those in `Instr.excluded`, is in `Instr.proved`.
So `Instr.proved` claims no less than the encoder's scope: this is the theorem form of the
differential test's `OVERCLAIMED` check. -/
theorem proved_of_encodable (i : Instr) (val : Val) (hx : i.excluded = false)
    (h : (i.inScope && i.isEncodable val) = true) : i.proved = true := by
  rcases i with ⟨aw, w, op⟩ | ⟨aw, w, op⟩
  · cases aw
    case W32 =>
      cases op
      case movs rep | stos rep => cases rep; rfl; exact absurd hx.symm Bool.false_ne_true
      case inc d | dec d | neg d | not d => exact scope_of h
      case mov _ _ => exact scope_of h
      case movsx _ _ _ | movzx _ _ _ => exact scope_of h
      case movbe => exact scope_of h
      case lea _ _ => exact scope_of h
      case cmovcc _ _ src => exact scope_of h
      case setcc _ dst => exact scope_of h
      case mul src | imul1 src | adcx _ src | adox _ src => exact scope_of h
      case div src | idiv src => exact scope_of h
      case push s => exact scope_of h
      case pop d => exact scope_of h
      case jmp t | call t => exact scope_of h
      case add d s | adc d s | sub d s | sbb d s | and d s | or d s | xor d s | cmp d s | test d s =>
        exact scope_of h
      case imul dst src1 src2 =>
        rw [Bool.and_eq_true, inScope_imul32, isEncodable_imul32] at h
        show (memInScope32 (memOf? src1 src2) && (w != .W8 && imulShape dst src1 src2)) = true
        rw [h.1, Bool.true_and]
        have h1 := inScope_of_memOf32 src1 src2 h.1
        exact imulShape_of w dst src1 src2 val (by rw [h.2, Bool.and_true]; exact h1)
      case shl | shr | sar | rol | ror | rcl | rcr | shld | shrd => exact scope_of h
      case mulx => exact scope_of h
      case tzcnt _ src | lzcnt _ src | popcnt _ src | bsr _ src | bsf _ src => exact scope_of h
      case bt | bts | btr | btc => exact scope_of h
      case rorx | shlx | shrx | sarx => exact scope_of h
      case andn | pdep | pext => exact scope_of h
      case bextr | bzhi => exact scope_of h
      case blsi | blsmsk | blsr => exact scope_of h
      case jrcxz => rfl
      case loop => rfl
      all_goals exact absurd h Bool.false_ne_true
    all_goals first | exact absurd h Bool.false_ne_true | skip
    cases op
    case add dst src | adc dst src | sub dst src | sbb dst src | and dst src | or dst src | xor dst src
      | cmp dst src | test dst src =>
      rcases src with s | c
      · exact aluShape_rm dst s val h
      · exact aluShape_imm dst c _ h
    case mov dst src =>
      rcases src with s | c
      · exact aluShape_mov dst s _ h
      · exact aluShape_imm dst c _ h
    case push src =>
      cases w <;> rcases src with (r | m) | c
      all_goals first | rfl | exact (not_encodable rfl h).elim | exact scope_of h
    case pop dst =>
      cases w <;> rcases dst with r | m
      all_goals first | rfl | exact (not_encodable rfl h).elim | exact scope_of h
    case bswap =>
      cases w
      all_goals first | rfl | exact (not_encodable rfl h).elim
    case setcc dst =>
      cases w <;> rcases dst with r | m
      all_goals first | rfl | exact (not_encodable rfl h).elim | exact scope_of h
    case inc | dec | neg | not | mul | imul1 => exact scope_of h
    case div | idiv => exact scope_of h
    case adcx | adox | mulx => exact width_of h
    case shlx | shrx | sarx => exact width_of h
    case rorx => exact width₃_of h
    case andn | pdep | pext => exact width_of h
    case bextr | bzhi => exact width_of h
    case blsi | blsmsk | blsr => exact width_of h
    case cmovcc | lea => exact width₃_of h
    case shld | shrd => exact width₄_of h
    case imul dst src1 src2 => exact imulShape_of w dst src1 src2 val (by rwa [isEncodable_imul] at h)
    case jmp t | call t =>
      rcases t with c | r | m
      all_goals first | rfl | exact scope_of h
    case movbe => exact scope_of h
    case movsx w' dst src | movzx w' dst src =>
      rcases dst with d | m
      · show (w != .W8 && src.inScope) = true
        cases w
        case W8 => cases w' <;> exact (not_encodable rfl h).elim
        all_goals exact movx_of rfl h
      · exact (not_encodable rfl h).elim
    case jcc | jrcxz | loop | ret | cld | std | nop | movs | stos | shl | shr | sar | rol | ror | rcl | rcr => rfl
    case cbw | cwd => exact scope_of h
    case tzcnt | lzcnt | popcnt | bsr | bsf => exact width₃_of h
    case bt dst src | bts dst src | btr dst src | btc dst src =>
      rcases src with (s | m) | c
      · show (w != .W8 && dst.inScope) = true
        have h : ((dst.inScope && (RegOrMem.reg s).inScope) &&
            (w != .W8 && dst.ok val && rexOk w (s.needsRex || dst.needsRex) (s.isHigh || dst.isHigh))) = true := h
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.2.1.1, h.1.1⟩
      · exact (not_encodable rfl h).elim
      · show (w != .W8 && dst.inScope) = true
        have h : ((dst.inScope && true) &&
            (w != .W8 && dst.ok val && rexOk w dst.needsRex dst.isHigh && imm8Ok val c)) = true := h
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.2.1.1.1, h.1.1⟩
    case xchg dst _ =>
      rcases dst with r | m
      · rfl
      · exact absurd h Bool.false_ne_true
    all_goals exact absurd h Bool.false_ne_true
  · cases aw
    case W32 =>
      cases op
      case movdqa | movups | movaps | movdqu | pshufb | palignr | pblendw | pshufd => exact scope_of h
      case vmovdqu | vmovups | vmovdqu32 | vmovdqa32 => exact scope_of h
      case addps | subps | sha256msg1 | sha256msg2 | sha256rnds2 => exact scope_of h
      case vpternlog n _ _ _ _ =>
        cases n
        case W32 | W64 => exact scope_of h
        all_goals exact absurd h Bool.false_ne_true
      case vpshufb | vshufps => exact scope_of h
      case padd | pand | pandn | por | pxor => exact scope_of h
      case vpadd => exact scope_of h
      case vpand | vpandn | vpor | vpxor => exact scope_of h
      case vpror n _ _ _ =>
        cases n <;> first | exact absurd h Bool.false_ne_true | exact (Bool.false_ne_true hx.symm).elim | exact scope_of h
      case vpermi2 => exact scope_of h
      case vperm => exact scope_of h
      case vperm2i128 => cases w <;> first | exact absurd h Bool.false_ne_true | exact scope_of h
      case punpckl | punpckh | vpunpckl | vpunpckh => exact scope_of h
      case vpsrl | vpsll => exact scope_of h
      case psll | psrl => exact scope_of h
      case vmovIn | vmovOut => exact scope_of h
      case vinserti64x4 => exact scope_of h
      case vmovaps | vmovdqa => exact scope_of h
      case pclmulqdq | vpclmulqdq => exact scope_of h
      case movToAvx | movFromAvx | pcmpeq | vpcmpeq => exact scope_of h
      all_goals exact absurd h Bool.false_ne_true
    case W64 =>
      cases op
      case vpand dst a b | vpandn dst a b | vpor dst a b | vpxor dst a b => cases w <;> exact vex3_of _ dst a b val h
      case padd _ dst src | pand dst src | pandn dst src | por dst src | pxor dst src =>
        have hs := psOk_of w dst src (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl) h
        exact ofShape hs w dst src
      case addps dst src | subps dst src | pshufb dst src =>
        have hs := psOk_of w dst src (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl) h
        exact ofShape hs w dst src
      -- The SHA operands are 128-bit at every operation width; only `.W128` is encodable.
      case sha256msg1 dst src | sha256msg2 dst src | sha256rnds2 dst src =>
        cases w
        case W128 =>
          have hs := psOk_of .W128 dst src (by rcases dst with (d | d | d) | md <;> rfl) h
          exact (by rcases dst with (d | d | d) | m <;> rcases src with (s | s | s) | m' <;> exact hs)
        all_goals exact (not_encodable (by rcases dst with (d | d | d) | md <;> rfl) h).elim
      case palignr dst src c | pblendw dst src c | pshufd dst src c | pclmulqdq dst src c =>
        have hs := sseImm_of w dst src c (by cases w <;> first | rfl | exact Bool.and_false _) h
        exact ofShape hs w dst src
      case movdqa dst src | movaps dst src | movups dst src | movdqu dst src =>
        have hs := movOk_of w dst src (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl) h
        exact ofShape hs w dst src
      case vpclmulqdq dst a b c => cases w <;> exact tern_of _ dst a b c val h
      case vmovdqu dst src => cases w <;> exact evexMov_of _ dst src val h
      case vmovaps dst src | vmovdqa dst src => cases w <;> exact evexMov_of _ dst src val h
      case vmovups dst src | vmovdqu32 dst src | vmovdqa32 dst src => cases w <;> exact evexMov_of _ dst src val h
      case vpternlog n dst a b c =>
        cases n
        case W32 | W64 => cases w <;> exact tern_of _ dst a b c val h
        all_goals exact absurd h Bool.false_ne_true
      case vpror n dst src c =>
        cases n <;> try exact absurd h Bool.false_ne_true
        all_goals first | exact (Bool.false_ne_true hx.symm).elim | (cases w <;> exact prord_of _ dst src c val h)
      case psll n dst c | psrl n dst c => cases w <;> exact psShift_of n _ dst c val h
      case vpadd _ dst a b => cases w <;> exact vpaddd_of _ dst a b val h
      case vpshufb dst a b => cases w <;> exact vpaddd_of _ dst a b val h
      case vpermi2 n dst a b => cases n <;> cases w <;> exact vpaddd_of _ dst a b val h
      case vperm n dst a b => cases w <;> exact vperm_of n _ dst a b val h
      case vperm2i128 dst a b c => cases w <;> first | exact absurd h Bool.false_ne_true | exact vperm2i128_of dst a b c val h
      case punpckl n dst src | punpckh n dst src =>
        have hs := psOk_of w dst src (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl) h
        exact ofShape hs w dst src
      case vpunpckl n dst a b | vpunpckh n dst a b => cases w <;> exact vpaddd_of _ dst a b val h
      case vshufps dst a b c => cases w <;> exact tern_of _ dst a b c val h
      case vpsrl n dst src c =>
        cases n <;> cases c <;> first
          | exact absurd h Bool.false_ne_true
          | (cases w <;> exact vpsrld_of _ dst src _ val h)
          | (cases w <;> exact vsh_of _ _ dst src _ val h)
      case vpsll n dst src c => cases w <;> exact vsh_of n _ dst src c val h
      case vmovIn n d src =>
        cases w
        case W128 => exact vmovIn_of n d src val h
        all_goals rcases d with _ | d | d <;> cases n <;> rcases src with _ | _ <;>
          exact (not_encodable rfl h).elim
      case vmovOut n dst s =>
        cases w
        case W128 => exact vmovOut_of n dst s val h
        all_goals rcases s with _ | s | s <;> cases n <;> rcases dst with _ | _ <;>
          exact (not_encodable rfl h).elim
      case vmovq d s =>
        rcases d with d | d | d <;> rcases s with s | s | s
        all_goals first | rfl | exact (not_encodable rfl h).elim
      case vzeroupper => cases w <;> rfl
      case vinserti64x4 dst a b c =>
        cases w
        case W128 => exact ins_of .W128 dst a b c val h
        case W256 => exact ins_of .W256 dst a b c val h
        case W512 => exact ins_of .W512 dst a b c val h
      case vpcmpeq _ dst a b => cases w <;> exact vex3_of _ dst a b val h
      case pcmpeq _ dst src =>
        have hs := psOk_of w dst src (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl) h
        exact ofShape hs w dst src
      case movToAvx n d src =>
        cases w
        case W128 => exact sseMovIn_of n d src val h
        all_goals rcases d with _ | d | d <;> cases n <;> rcases src with _ | _ <;>
          exact (not_encodable rfl h).elim
      case movFromAvx n dst s =>
        cases w
        case W128 => exact sseMovOut_of n dst s val h
        all_goals rcases s with _ | s | s <;> cases n <;> rcases dst with _ | _ <;>
          exact (not_encodable rfl h).elim
      all_goals exact absurd h Bool.false_ne_true
    all_goals exact absurd h Bool.false_ne_true

/-! ## The headline -/

/-- **The headline.** Every Kraken x64 instruction not in `Instr.excluded` (`Statement.lean`)
agrees with Intel's spec (`MatchesSDM`), and its theorem is not vacuous wherever it is encodable
(`Placeable`).

Read it with the scope. `MatchesSDM i` quantifies over the encodings of `i`, so it holds vacuously
for an instruction the encoder does not encode: one outside `Instr.inScope` (`Encodable.lean`,
which also restricts memory operands through `AddrExpr.inScope`), or one no assembler accepts
(`Instr.isEncodable`). The theorem says something exactly where `Instr.inScope` and
`Instr.isEncodable` hold, and there `Placeable` gives an encoding of a fixed length, so the
hypotheses of `MatchesSDM` can be met. A reader must therefore check `Instr.inScope` and
`AddrExpr.inScope` to see what is covered, and the index at the top of `GAPS.md` to see every
place the claim is weaker than "Kraken's semantics equal the SDM's". -/
theorem kraken_matches_sdm (i : Instr) (h : i.excluded = false) : MatchesSDM i ∧ Placeable i := by
  by_cases he : ∃ val, (i.inScope && i.isEncodable val) = true
  · obtain ⟨val, hv⟩ := he
    exact proved_matches i (proved_of_encodable i val h hv)
  · exact matches_of_no_encoding i fun val => Bool.eq_false_iff.mpr fun hv => he ⟨val, hv⟩

end KrakenSDM.Spec
