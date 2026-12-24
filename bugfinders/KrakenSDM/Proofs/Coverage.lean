module

public import KrakenSDM.Coverage
public import KrakenSDM.Proofs.Add
public import KrakenSDM.Proofs.Addps
public import KrakenSDM.Proofs.AddImm
public import KrakenSDM.Proofs.AddMem
public import KrakenSDM.Proofs.Adx
public import KrakenSDM.Proofs.Mulx
public import KrakenSDM.Proofs.Bmi2
public import KrakenSDM.Proofs.Andn
public import KrakenSDM.Proofs.Bextr
public import KrakenSDM.Proofs.Bls
public import KrakenSDM.Proofs.Branch
public import KrakenSDM.Proofs.Bswap
public import KrakenSDM.Proofs.Cbw
public import KrakenSDM.Proofs.BitCount
public import KrakenSDM.Proofs.Btc
public import KrakenSDM.Proofs.Cmp
public import KrakenSDM.Proofs.Cmov
public import KrakenSDM.Proofs.Flag
public import KrakenSDM.Proofs.Imul2
public import KrakenSDM.Proofs.Div
public import KrakenSDM.Proofs.Jcc
public import KrakenSDM.Proofs.Jrcxz
public import KrakenSDM.Proofs.Loop
public import KrakenSDM.Proofs.Pop
public import KrakenSDM.Proofs.Push
public import KrakenSDM.Proofs.Setcc
public import KrakenSDM.Proofs.Sse
public import KrakenSDM.Proofs.SseInt
public import KrakenSDM.Proofs.VexBin
public import KrakenSDM.Proofs.EvexPadd
public import KrakenSDM.Proofs.SseImm
public import KrakenSDM.Proofs.Vmov
public import KrakenSDM.Proofs.VmovA
public import KrakenSDM.Proofs.Vmovd
public import KrakenSDM.Proofs.Vpaddd
public import KrakenSDM.Proofs.Vpsrld
public import KrakenSDM.Proofs.Vzeroupper
public import KrakenSDM.Proofs.Xchg
public import KrakenSDM.Proofs.Shuffle
public import KrakenSDM.Proofs.Sha
public import KrakenSDM.Proofs.Nop
public import KrakenSDM.Proofs.Shift
public import KrakenSDM.Proofs.Shld
public import KrakenSDM.Proofs.Unary
public import KrakenSDM.Proofs.Moffs
public import KrakenSDM.Proofs.Movx
public import KrakenSDM.Proofs.Movbe
public import KrakenSDM.Proofs.Lea
public import KrakenSDM.Proofs.String
public import KrakenSDM.Proofs.MaskedMem
public import KrakenSDM.Proofs.DecodeEvex
public import KrakenSDM.Proofs.EvexMov
public import KrakenSDM.Proofs.EvexTern
public import KrakenSDM.Proofs.EvexPrord
public import KrakenSDM.Proofs.EvexVmovd
public import KrakenSDM.Proofs.EvexPaddd
public import KrakenSDM.Proofs.EvexPsrld
public import KrakenSDM.Proofs.Vpshufb
public import KrakenSDM.Proofs.Vshufps
public import KrakenSDM.Proofs.Pclmulqdq
public import KrakenSDM.Proofs.Vpclmulqdq
public import KrakenSDM.Proofs.Vpermi2
public import KrakenSDM.Proofs.Vpermi2bw
public import KrakenSDM.Proofs.Vperm2i128
public import KrakenSDM.Proofs.Punpck
public import KrakenSDM.Proofs.Vpunpck
public import KrakenSDM.Proofs.Vperm
public import KrakenSDM.Proofs.Vinserti64x4
public import KrakenSDM.Proofs.EvexProrq
public import KrakenSDM.Proofs.ShiftSse
public import KrakenSDM.Proofs.ShiftVex
public import KrakenSDM.Proofs.ShiftEvex
public import KrakenSDM.Proofs.MovdSse
public import KrakenSDM.Proofs.VexPcmpeq

open Kraken.X64

/-!
# Everything `Instr.proved` admits is proved

`proved_matches`: the per-shape theorems, assembled into one statement over `Instr.proved`
(`Coverage.lean`). The headline `kraken_matches_sdm` (`Proofs/Headline.lean`) is stated without
`Instr.proved`; this is the step of its proof that does the work.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- At a width other than 8 bits, every register is a `low` register. -/
theorem Reg.eq_low {w} (r : Reg w) (hw : Wide w) : ∃ b, r = .low b w := by
  cases r with
  | low b _ => exact ⟨b, rfl⟩
  | _ => exact absurd hw id

theorem Wide.of_ne {w : Width} (h : w ≠ .W8) : Wide w := by cases w <;> first | trivial | exact absurd rfl h

/-- Every shape `aluShape` admits is proved, for any `Alu` operation. -/
theorem alu_proved (A : Alu) (w : Width) (dst : Dst w) (src : Operand w) (h : aluShape dst src) :
    MatchesSDM (.regular .W64 w (A.kop dst src)) ∧ Placeable (.regular .W64 w (A.kop dst src)) := by
  by_cases h8 : w = .W8
  · subst h8
    rcases dst with d | m <;> rcases src with (s | s) | c <;> simp only [aluShape] at h
    · exact ⟨alu_rr8_matches A d s, alu_rr_placeable A _ d s⟩
    · exact ⟨alu_rm8_matches A (.inr rfl) d s, alu_rm_placeable A _ d s⟩
    · exact ⟨alu_ri8_matches A d c, alu_ri8_placeable A d c⟩
    · exact ⟨alu_mr8_matches A (.inr rfl) m s, alu_mr_placeable A _ m s⟩
    · exact absurd h (by simp)
    · exact ⟨alu_mi_matches A (.inr rfl) _ m c, alu_mi_placeable A _ m c⟩
  · have hw := Wide.of_ne h8
    rcases dst with d | m <;> rcases src with (s | s) | c <;> simp only [aluShape] at h
    · have hp := alu_rr_placeable A w d s
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      obtain ⟨s, rfl⟩ := Reg.eq_low s hw
      exact ⟨alu_rr_matches A w hw d s, hp⟩
    · have hp := alu_rm_placeable A w d s
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      exact ⟨alu_rm_matches A (.inr rfl) w hw d s, hp⟩
    · obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      exact ⟨alu_ri_matches A w hw d c, alu_ri_placeable A w hw d c⟩
    · have hp := alu_mr_placeable A w m s
      obtain ⟨s, rfl⟩ := Reg.eq_low s hw
      exact ⟨alu_mr_matches A (.inr rfl) w hw m s, hp⟩
    · exact absurd h (by simp)
    · exact ⟨alu_mi_matches A (.inr rfl) w m c, alu_mi_placeable A w m c⟩

/-- Every shape of an ALU operation at a 32-bit address size is proved: with a memory operand in
scope there (`memOf?`, `memInScope32`) it has the rows at 64 bits with a `67`, and otherwise none. -/
theorem alu32_proved (A : Alu) (w : Width) (dst : Dst w) (src : Operand w) :
    MatchesSDM (.regular .W32 w (A.kop dst src)) ∧ Placeable (.regular .W32 w (A.kop dst src)) := by
  cases h : memInScope32 (memOf? dst src)
  · exact matches_of_no_rows _ fun val => by rw [((A.encoder32 w) dst src val).1]; unfold rows32; rw [h]; rfl
  rcases dst with d | m <;> rcases src with (s | s) | c <;>
    simp only [memOf?, memInScope32, Option.any_none, Option.any_some, Bool.false_eq_true] at h
  · refine ⟨?_, alu32_rm_placeable A w d s h⟩
    by_cases h8 : w = .W8
    · subst h8; exact alu_rm8_matches A (.inl rfl) d s
    · obtain ⟨d, rfl⟩ := Reg.eq_low d (Wide.of_ne h8)
      exact alu_rm_matches A (.inl rfl) w (Wide.of_ne h8) d s
  · refine ⟨?_, alu32_mr_placeable A w m s h⟩
    by_cases h8 : w = .W8
    · subst h8; exact alu_mr8_matches A (.inl rfl) m s
    · obtain ⟨s, rfl⟩ := Reg.eq_low s (Wide.of_ne h8)
      exact alu_mr_matches A (.inl rfl) w (Wide.of_ne h8) m s
  · exact ⟨alu_mi_matches A (.inl rfl) w m c, alu32_mi_placeable A w m c h⟩

/-- Every shape of a flag-only operation `kop` (`cmp` or `test`) at a 32-bit address size is proved,
given its memory theorems: with a memory operand in scope there (`memOf?`, `memInScope32`) it has
the rows at 64 bits with a `67`, and otherwise none. -/
theorem cmpish32_proved {kop : ∀ {w}, RegOrMem w → Operand w → Operation w}
    (hrows : ∀ w (dst : RegOrMem w) src val,
      rows (.regular .W32 w (kop dst src)) val = rows32 (memOf? dst src) (rows (.regular .W64 w (kop dst src)) val))
    (rm : ∀ w, Wide w → ∀ (d : Reg64) m, MatchesSDM (.regular .W32 w (kop (.reg (.low d w)) (.regOrMem (.mem m)))))
    (rm8 : ∀ (d : Reg .W8) m, MatchesSDM (.regular .W32 .W8 (kop (.reg d) (.regOrMem (.mem m)))))
    (mr : ∀ w, Wide w → ∀ m (s : Reg64), MatchesSDM (.regular .W32 w (kop (.mem m) (.regOrMem (.reg (.low s w))))))
    (mr8 : ∀ m (s : Reg .W8), MatchesSDM (.regular .W32 .W8 (kop (.mem m) (.regOrMem (.reg s)))))
    (mi : ∀ w m c, MatchesSDM (.regular .W32 w (kop (.mem m) (.imm c))))
    (prm : ∀ w (d : Reg w) m, m.inScope32 = true → Placeable (.regular .W32 w (kop (.reg d) (.regOrMem (.mem m)))))
    (pmr : ∀ w m (s : Reg w), m.inScope32 = true → Placeable (.regular .W32 w (kop (.mem m) (.regOrMem (.reg s)))))
    (pmi : ∀ w m c, m.inScope32 = true → Placeable (.regular .W32 w (kop (.mem m) (.imm c))))
    (w : Width) (dst : RegOrMem w) (src : Operand w) :
    MatchesSDM (.regular .W32 w (kop dst src)) ∧ Placeable (.regular .W32 w (kop dst src)) := by
  cases h : memInScope32 (memOf? dst src)
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  rcases dst with d | m <;> rcases src with (s | s) | c <;>
    simp only [memOf?, memInScope32, Option.any_none, Option.any_some, Bool.false_eq_true] at h
  · refine ⟨?_, prm w d s h⟩
    by_cases h8 : w = .W8
    · subst h8; exact rm8 d s
    · obtain ⟨d, rfl⟩ := Reg.eq_low d (Wide.of_ne h8)
      exact rm w (Wide.of_ne h8) d s
  · refine ⟨?_, pmr w m s h⟩
    by_cases h8 : w = .W8
    · subst h8; exact mr8 m s
    · obtain ⟨s, rfl⟩ := Reg.eq_low s (Wide.of_ne h8)
      exact mr w (Wide.of_ne h8) m s
  · exact ⟨mi w m c, pmi w m c h⟩

/-- Every shape `aluShape` admits is proved for a flag-only operation `kop` (`cmp` or `test`), given
its per-shape theorems. -/
theorem cmpish_proved {kop : ∀ {w}, RegOrMem w → Operand w → Operation w}
    (rr : ∀ w, Wide w → ∀ d s : Reg64, MatchesSDM (.regular .W64 w (kop (.reg (.low d w)) (.regOrMem (.reg (.low s w))))))
    (rr8 : ∀ d s : Reg .W8, MatchesSDM (.regular .W64 .W8 (kop (.reg d) (.regOrMem (.reg s)))))
    (rm : ∀ w, Wide w → ∀ (d : Reg64) m, MatchesSDM (.regular .W64 w (kop (.reg (.low d w)) (.regOrMem (.mem m)))))
    (rm8 : ∀ (d : Reg .W8) m, MatchesSDM (.regular .W64 .W8 (kop (.reg d) (.regOrMem (.mem m)))))
    (mr : ∀ w, Wide w → ∀ m (s : Reg64), MatchesSDM (.regular .W64 w (kop (.mem m) (.regOrMem (.reg (.low s w))))))
    (mr8 : ∀ m (s : Reg .W8), MatchesSDM (.regular .W64 .W8 (kop (.mem m) (.regOrMem (.reg s)))))
    (ri : ∀ w, Wide w → ∀ (d : Reg64) c, MatchesSDM (.regular .W64 w (kop (.reg (.low d w)) (.imm c))))
    (ri8 : ∀ (d : Reg .W8) c, MatchesSDM (.regular .W64 .W8 (kop (.reg d) (.imm c))))
    (mi : ∀ w m c, MatchesSDM (.regular .W64 w (kop (.mem m) (.imm c))))
    (prr : ∀ w (d s : Reg w), Placeable (.regular .W64 w (kop (.reg d) (.regOrMem (.reg s)))))
    (prm : ∀ w (d : Reg w) m, Placeable (.regular .W64 w (kop (.reg d) (.regOrMem (.mem m)))))
    (pmr : ∀ w m (s : Reg w), Placeable (.regular .W64 w (kop (.mem m) (.regOrMem (.reg s)))))
    (pri : ∀ w, Wide w → ∀ (d : Reg64) c, Placeable (.regular .W64 w (kop (.reg (.low d w)) (.imm c))))
    (pri8 : ∀ (d : Reg .W8) c, Placeable (.regular .W64 .W8 (kop (.reg d) (.imm c))))
    (pmi : ∀ w m c, Placeable (.regular .W64 w (kop (.mem m) (.imm c))))
    (w : Width) (dst : RegOrMem w) (src : Operand w) (h : aluShape dst src) :
    MatchesSDM (.regular .W64 w (kop dst src)) ∧ Placeable (.regular .W64 w (kop dst src)) := by
  by_cases h8 : w = .W8
  · subst h8
    rcases dst with d | m <;> rcases src with (s | s) | c <;> simp only [aluShape] at h
    · exact ⟨rr8 d s, prr _ d s⟩
    · exact ⟨rm8 d s, prm _ d s⟩
    · exact ⟨ri8 d c, pri8 d c⟩
    · exact ⟨mr8 m s, pmr _ m s⟩
    · exact absurd h (by simp)
    · exact ⟨mi _ m c, pmi _ m c⟩
  · have hw := Wide.of_ne h8
    rcases dst with d | m <;> rcases src with (s | s) | c <;> simp only [aluShape] at h
    · have hp := prr w d s
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      obtain ⟨s, rfl⟩ := Reg.eq_low s hw
      exact ⟨rr w hw d s, hp⟩
    · have hp := prm w d s
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      exact ⟨rm w hw d s, hp⟩
    · obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      exact ⟨ri w hw d c, pri w hw d c⟩
    · have hp := pmr w m s
      obtain ⟨s, rfl⟩ := Reg.eq_low s hw
      exact ⟨mr w hw m s, hp⟩
    · exact absurd h (by simp)
    · exact ⟨mi w m c, pmi w m c⟩

/-- Every `cmovcc` at a width the encoder emits, from a register or an in-scope memory operand, has
`MatchesSDM` and `Placeable`. -/
theorem cmov_proved (cc : CondCode) (w : Width) (d : Reg w) (src : RegOrMem w) (hw : w ≠ .W8)
    (hs : src.inScope = true) : MatchesSDM (.regular .W64 w (.cmovcc cc d src)) ∧
      Placeable (.regular .W64 w (.cmovcc cc d src)) := by
  have hp := cmov_placeable cc w d src hw
  obtain ⟨d, rfl⟩ := Reg.eq_low d (Wide.of_ne hw)
  rcases src with s | m
  · obtain ⟨s, rfl⟩ := Reg.eq_low s (Wide.of_ne hw)
    exact ⟨cmov_rr_matches cc w d s, hp⟩
  · exact ⟨cmov_rm_matches cc (.inr rfl) w d m, hp⟩

/-- Every `cmovcc` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory operand
in scope there (`memInScope32`), at 16, 32 or 64 bits, it has the row at 64 bits with a `67`, and
otherwise none. -/
theorem cmov32_proved (cc : CondCode) (w : Width) (d : Reg w) (src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (.cmovcc cc d src)) ∧ Placeable (.regular .W32 w (.cmovcc cc d src)) := by
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by simp only [instr_eqns]; unfold rows32; rw [h]; rfl
  · rcases src with s | m
    · cases h
    · by_cases hw : w = .W8
      · subst hw
        exact matches_of_no_rows _ fun val => by simp only [instr_eqns]; unfold rows32; rw [h]; rfl
      · obtain ⟨d, rfl⟩ := Reg.eq_low d (Wide.of_ne hw)
        exact ⟨cmov_rm_matches cc (.inl rfl) w d m,
          placeable_of_one_row _ _ fun val => by
            simp only [instr_eqns]; unfold rows32; rw [h]
            simp only [cmovRows, show (w == .W8) = false by cases w <;> first | exact absurd rfl hw | rfl,
              Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]; rfl⟩

/-- Every `movsx` (`sx`) and `movzx` at a 32-bit address size has `MatchesSDM` and `Placeable`: from
a memory operand in scope there into a register (`movxMem?`, `memInScope32`), it has the rows at 64
bits with a `67`, and otherwise none. -/
theorem movx32_proved (sx : Bool) (w w' : Width) (dst : Dst w) (src : RegOrMem w') :
    MatchesSDM (.regular .W32 w (movxOp sx dst src)) ∧ Placeable (.regular .W32 w (movxOp sx dst src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (movxOp sx dst src)) val =
      rows32 (movxMem? dst src) (movxRows sx w w' dst src) := fun val => by cases sx <;> rfl
  cases h : memInScope32 (movxMem? dst src)
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases dst with d | md
    · rcases src with s | m
      · cases h
      · by_cases hw : w = .W8
        · subst hw
          exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; cases sx <;> cases w' <;> rfl
        · have hwd := Wide.of_ne hw
          obtain ⟨d, rfl⟩ := Reg.eq_low d hwd
          refine ⟨movx_m_matches sx (.inl rfl) w w' hwd d m, ?_⟩
          cases sx <;> cases w <;> cases w' <;> first
            | exact absurd rfl hw
            | exact placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
            | exact placeable_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
    · cases h

/-- Every `movbe` the encoder accepts, between a register and a memory operand in scope, at 16, 32
or 64 bits, has `MatchesSDM` and `Placeable`, at either address size. -/
theorem movbe_proved_aw {aw : Width} (haw : AddrW aw) (w : Width) (dst src : RegOrMem w) (hw : w ≠ .W8)
    (hshape : isMem dst != isMem src) (hp : Placeable (.regular aw w (.movbe dst src))) :
    MatchesSDM (.regular aw w (.movbe dst src)) ∧ Placeable (.regular aw w (.movbe dst src)) := by
  have hwd := Wide.of_ne hw
  refine ⟨?_, hp⟩
  rcases dst with d | m <;> rcases src with s | m' <;> simp [isMem] at hshape
  · obtain ⟨d, rfl⟩ := Reg.eq_low d hwd
    exact movbe_rm_matches haw w hwd d m'
  · obtain ⟨s, rfl⟩ := Reg.eq_low s hwd
    exact movbe_mr_matches haw w hwd m s

/-- Every `movbe` at a 32-bit address size has `MatchesSDM` and `Placeable`: between a register and
a memory operand in scope there, at 16 bits or more, it has the row at 64 bits with a `67`, and
otherwise none. -/
theorem movbe32_proved (w : Width) (dst src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (.movbe dst src)) ∧ Placeable (.regular .W32 w (.movbe dst src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (.movbe dst src)) val =
      rows32 (movbeMem? dst src) (movbeRows w dst src) := fun _ => rfl
  cases h : memInScope32 (movbeMem? dst src)
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  by_cases hw : w = .W8
  · subst hw
    exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  rcases dst with d | m <;> rcases src with s | m'
  all_goals first | cases h | skip
  all_goals
    refine movbe_proved_aw (.inl rfl) w _ _ hw rfl ?_
    cases w <;> first | exact absurd rfl hw |
      exact placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl

/-- Every `lea` at a 32-bit address size has `MatchesSDM` and `Placeable`: with a memory operand in
scope there (`memInScope32`), at 16, 32 or 64 bits, it has the row at 64 bits with a `67`, and
otherwise none. -/
theorem lea32_proved (w : Width) (r : Reg w) (m : AddrExpr) :
    MatchesSDM (.regular .W32 w (.lea r m)) ∧ Placeable (.regular .W32 w (.lea r m)) := by
  have hrows : ∀ val, rows (.regular .W32 w (.lea r m)) val = rows32 (some m) (leaRows w r m) := fun _ => rfl
  cases h : memInScope32 (some m)
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · by_cases hw : w = .W8
    · subst hw
      exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
    · obtain ⟨d, rfl⟩ := Reg.eq_low r (Wide.of_ne hw)
      refine ⟨lea_matches (.inl rfl) w (Wide.of_ne hw) d m, ?_⟩
      cases w <;> first | exact absurd rfl hw |
        exact placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl

/-- Every `mov` at a 32-bit address size has `MatchesSDM` and `Placeable`: with a memory operand in
scope there (`memOf?`, `memInScope32`), it has the rows at 64 bits with a `67` (never a `moffs` one),
and otherwise none. -/
theorem mov32_proved (w : Width) (dst : Dst w) (src : Operand w) :
    MatchesSDM (.regular .W32 w (.mov dst src)) ∧ Placeable (.regular .W32 w (.mov dst src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (.mov dst src)) val = rows32 (memOf? dst src) (movRows val w dst src) :=
    fun _ => rfl
  cases h : memInScope32 (memOf? dst src)
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  rcases dst with d | m <;> rcases src with (s | s) | c <;>
    simp only [memOf?, memInScope32, Option.any_none, Option.any_some, Bool.false_eq_true] at h
  · refine ⟨?_, mov32_rm_placeable w d s h⟩
    by_cases h8 : w = .W8
    · subst h8; exact mov_rm8_matches (.inl rfl) d s
    · obtain ⟨d, rfl⟩ := Reg.eq_low d (Wide.of_ne h8)
      exact mov_rm_matches (.inl rfl) w (Wide.of_ne h8) d s
  · refine ⟨?_, mov32_mr_placeable w m s h⟩
    by_cases h8 : w = .W8
    · subst h8; exact mov_mr8_matches (.inl rfl) m s
    · obtain ⟨s, rfl⟩ := Reg.eq_low s (Wide.of_ne h8)
      exact mov_mr_matches (.inl rfl) w (Wide.of_ne h8) m s
  · exact ⟨mov_mi_matches (.inl rfl) w m c, mov32_mi_placeable w m c h⟩

/-- A shift of a wide register by `cl` or an immediate, at a width its `Shift` is proved for. -/
theorem shift_r_proved (S : Shift) (w : Width) (hw : Wide w) (hok : S.ok w) (r : Reg w) (c : ShiftCountExpr) :
    MatchesSDM (.regular .W64 w (S.kop (.reg r) c)) ∧ Placeable (.regular .W64 w (S.kop (.reg r) c)) := by
  obtain ⟨d, rfl⟩ := Reg.eq_low r hw
  cases c with
  | cl => exact ⟨S.rcl_matches w hw hok d, S.rcl_placeable w d⟩
  | imm8 k => exact ⟨S.ri_matches w hw hok d k, S.ri_placeable w hw d k⟩

/-- A shift of a register or memory operand by `cl` or an immediate, at a wide width its `Shift`
is proved for. -/
theorem shift_proved (S : Shift) (hM : ShiftMem S) (w : Width) (hw : Wide w) (hok : S.ok w) (dst : Dst w)
    (c : ShiftCountExpr) :
    MatchesSDM (.regular .W64 w (S.kop dst c)) ∧ Placeable (.regular .W64 w (S.kop dst c)) := by
  cases dst with
  | reg r => exact shift_r_proved S w hw hok r c
  | mem m =>
    cases c with
    | cl => exact ⟨S.mcl_matches hM (.inr rfl) w hw hok m, S.mcl_placeable w m⟩
    | imm8 k => exact ⟨S.mi_matches hM (.inr rfl) w hw hok m k, S.mi_placeable hM w hw m k⟩

/-- A shift of a register or memory operand by `cl` or an immediate, at any width, for a `Shift`
proved at every width with its 8-bit forms. -/
theorem shift_all_proved (S : Shift) (hM : ShiftMem S) (h8 : Shift8 S) (hok : ∀ w, S.ok w) (w : Width) (dst : Dst w)
    (c : ShiftCountExpr) :
    MatchesSDM (.regular .W64 w (S.kop dst c)) ∧ Placeable (.regular .W64 w (S.kop dst c)) := by
  cases w
  case W8 =>
    cases dst with
    | reg r =>
      cases c with
      | cl => exact ⟨S.rcl8_matches h8 (hok _) r, S.cl_placeable _ _⟩
      | imm8 k => exact ⟨S.ri8_matches h8 (hok _) r k, S.i_placeable hM _ _ k⟩
    | mem m =>
      cases c with
      | cl => exact ⟨S.mcl8_matches h8 hM (.inr rfl) (hok _) m, S.cl_placeable _ _⟩
      | imm8 k => exact ⟨S.mi8_matches h8 hM (.inr rfl) (hok _) m k, S.i_placeable hM _ _ k⟩
  all_goals exact shift_proved S hM _ (by trivial) (hok _) dst c

/-- A shift or rotate at a 32-bit address size, for a `Shift` proved at every width with its 8-bit
forms: of a memory operand in scope there (`memInScope32`), it has the rows at 64 bits with a `67`,
and otherwise none. -/
theorem shift32_proved (S : Shift) (hM : ShiftMem S) (h8 : Shift8 S) (hok : ∀ w, S.ok w) (w : Width)
    (dst : Dst w) (c : ShiftCountExpr) :
    MatchesSDM (.regular .W32 w (S.kop dst c)) ∧ Placeable (.regular .W32 w (S.kop dst c)) := by
  cases h : memInScope32 dst.mem?
  · exact matches_of_no_rows _ fun val => by rw [S.rows32_eq]; unfold rows32; rw [h]; rfl
  · rcases dst with d | m
    · cases h
    · refine ⟨?_, ?_⟩
      · cases c with
        | cl =>
          cases w
          case W8 => exact S.mcl8_matches h8 hM (.inl rfl) (hok _) m
          all_goals exact S.mcl_matches hM (.inl rfl) _ (by trivial) (hok _) m
        | imm8 k =>
          cases w
          case W8 => exact S.mi8_matches h8 hM (.inl rfl) (hok _) m k
          all_goals exact S.mi_matches hM (.inl rfl) _ (by trivial) (hok _) m k
      · cases c with
        | cl => exact placeable_of_one_row _ _ fun val => by rw [S.rows32_eq]; unfold rows32; rw [h]; rfl
        | imm8 k =>
          exact placeable_of_row32 _ (.regular .W64 w (S.kop (.mem m) (.imm8 k))) _ _
            (fun val => by rw [S.rows32_eq, S.rows_eq]) (hM.scope32_eq w _ _) (hM.enc32_eq w _ _)
            (fun hm => by rw [hM.scope_eq]; exact inScope_of_memInScope32 _ hm) (S.i_row hM w _ k)

/-- A double-precision shift of a register or memory operand, with bits from a register, by `cl`
or an immediate, at 16, 32 or 64 bits. -/
theorem dshift_proved (D : DShift) (w : Width) (hw : w ≠ .W8) (dst : Dst w) (src : Reg w) (c : ShiftCountExpr) :
    MatchesSDM (.regular .W64 w (D.kop dst src c)) ∧ Placeable (.regular .W64 w (D.kop dst src c)) := by
  have hw' := Wide.of_ne hw
  obtain ⟨r, rfl⟩ := Reg.eq_low src hw'
  cases c with
  | cl =>
    refine ⟨?_, D.cl_placeable w dst _⟩
    cases dst with
    | reg d =>
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw'
      exact D.rcl_matches w hw' d r
    | mem m => exact D.mcl_matches (.inr rfl) w hw' m r
  | imm8 k =>
    refine ⟨?_, D.i_placeable w dst _ k⟩
    cases dst with
    | reg d =>
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw'
      exact D.ri_matches w hw' d r k
    | mem m => exact D.mi_matches (.inr rfl) w hw' m r k

/-- A double-precision shift at a 32-bit address size: of a memory operand in scope there
(`memInScope32`), at 16, 32 or 64 bits, it has the rows at 64 bits with a `67`, and otherwise none. -/
theorem dshift32_proved (D : DShift) (w : Width) (dst : Dst w) (src : Reg w) (c : ShiftCountExpr)
    (hscope : (Instr.regular .W32 w (D.kop dst src c)).inScope = memInScope32 dst.mem?)
    (henc : ∀ val, (Instr.regular .W32 w (D.kop dst src c)).isEncodable val =
      (Instr.regular .W64 w (D.kop dst src c)).isEncodable val)
    (hscope64 : (Instr.regular .W64 w (D.kop dst src c)).inScope = dst.inScope) :
    MatchesSDM (.regular .W32 w (D.kop dst src c)) ∧ Placeable (.regular .W32 w (D.kop dst src c)) := by
  have hrows : ∀ val, rows (.regular .W32 w (D.kop dst src c)) val =
      rows32 dst.mem? (rows (.regular .W64 w (D.kop dst src c)) val) := fun val => by rw [D.rows32_eq, D.rows_eq]
  cases h : memInScope32 dst.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  have hsc : memInScope32 dst.mem? = true → (Instr.regular .W64 w (D.kop dst src c)).inScope = true :=
    fun hm => by rw [hscope64]; exact inScope_of_memInScope32 _ hm
  by_cases hw : w = .W8
  · subst hw
    exact matches_of_no_rows _ fun val => by rw [D.rows32_eq]; unfold rows32; split <;> rfl
  have hw' := Wide.of_ne hw
  obtain ⟨r, rfl⟩ := Reg.eq_low src hw'
  rcases dst with d | m
  · cases h
  refine ⟨?_, ?_⟩
  · cases c with
    | cl => exact D.mcl_matches (.inl rfl) w hw' m r
    | imm8 k => exact D.mi_matches (.inl rfl) w hw' m r k
  · cases c with
    | cl => exact placeable_of_row32 _ _ _ _ hrows hscope henc hsc (D.cl_row w _ _)
    | imm8 k => exact placeable_of_row32 _ _ _ _ hrows hscope henc hsc (D.i_row w _ _ k)

/-- Every two- or three-operand `imul` shape `imulShape` admits, at 16, 32 or 64 bits, has
`MatchesSDM` and `Placeable`. -/
theorem imul_proved (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) (hw : w ≠ .W8)
    (h : imulShape dst src1 src2) : MatchesSDM (.regular .W64 w (.imul dst src1 src2)) ∧
      Placeable (.regular .W64 w (.imul dst src1 src2)) := by
  have hw' := Wide.of_ne hw
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd rfl hw | rfl
  have hr : ∀ (i : Instr) (d : Reg w) (s : RegOrMem w) (c : ConstExpr),
      (∀ val, rows i val = (if (w == .W8) = true then [] else imulImmRows val w d s c)) →
      ∀ val, rows i val = imulImmRows val w d s c := fun _ _ _ _ h val => by rw [h, h8]; rfl
  match dst, src1, src2, h with
  | none, .reg r, .regOrMem (.reg s), _ =>
    have hp := imul_rr_placeable w hw r (.reg s)
    obtain ⟨r, rfl⟩ := Reg.eq_low r hw'
    obtain ⟨s, rfl⟩ := Reg.eq_low s hw'
    exact ⟨imul_rr_matches w r s, hp⟩
  | none, .reg r, .regOrMem (.mem m), _ =>
    have hp := imul_rr_placeable w hw r (.mem m)
    obtain ⟨r, rfl⟩ := Reg.eq_low r hw'
    exact ⟨imul_rm_matches (.inr rfl) w r m, hp⟩
  | none, .reg r, .imm c, _ =>
    have hp := imul_imm_placeable (.regular .W64 w (.imul none (.reg r) (.imm c))) w hw r (.reg r) c
      (hr _ _ _ _ fun _ => rfl)
    obtain ⟨r, rfl⟩ := Reg.eq_low r hw'
    exact ⟨imul_ri_matches w hw' r r c _ (.inr ⟨rfl, rfl⟩), hp⟩
  | some (.reg d), .reg r, .imm c, _ =>
    have hp := imul_imm_placeable (.regular .W64 w (.imul (some (.reg d)) (.reg r) (.imm c))) w hw d (.reg r) c
      (hr _ _ _ _ fun _ => rfl)
    obtain ⟨d, rfl⟩ := Reg.eq_low d hw'
    obtain ⟨r, rfl⟩ := Reg.eq_low r hw'
    exact ⟨imul_ri_matches w hw' d r c _ (.inl rfl), hp⟩
  | some (.reg d), .mem m, .imm c, _ =>
    have hp := imul_imm_placeable (.regular .W64 w (.imul (some (.reg d)) (.mem m) (.imm c))) w hw d (.mem m) c
      (hr _ _ _ _ fun _ => rfl)
    obtain ⟨d, rfl⟩ := Reg.eq_low d hw'
    exact ⟨imul_rmi_matches (.inr rfl) w d m c, hp⟩
  | none, .mem _, _, h => exact absurd h (by simp [imulShape])
  | some (.reg _), _, .regOrMem _, h => exact absurd h (by simp [imulShape])
  | some (.mem _), _, _, h => exact absurd h (by simp [imulShape])

/-- Every two- or three-operand `imul` at a 32-bit address size in a shape `imulShape` admits, with
its memory operand in scope there (`memInScope32`), has `MatchesSDM` and `Placeable`: its rows are
those at 64 bits with a `67`. -/
theorem imul32_proved (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) (hw : w ≠ .W8)
    (hm : memInScope32 (memOf? src1 src2) = true) (h : imulShape dst src1 src2 = true) :
    MatchesSDM (.regular .W32 w (.imul dst src1 src2)) ∧ Placeable (.regular .W32 w (.imul dst src1 src2)) := by
  have hw' := Wide.of_ne hw
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd rfl hw | rfl
  have hrows : ∀ val, rows (.regular .W32 w (.imul dst src1 src2)) val =
      (imulRows val w dst src1 src2).map (·.withAsz true) := fun val => by
    rw [show rows (.regular .W32 w (.imul dst src1 src2)) val =
      rows32 (memOf? src1 src2) (imulRows val w dst src1 src2) from rfl]
    unfold rows32; rw [hm]; rfl
  match dst, src1, src2, h, hm, hrows with
  | none, .reg r, .regOrMem (.mem m), _, _, hrows =>
    have hp := placeable_of_one_row _
      ((row w .IMUL_GPRv_MEMv [.ofReg r, .ofRm (RegOrMem.mem (w := w) m)]).withAsz true)
      fun val => by rw [hrows]; unfold imulRows; rw [h8]; rfl
    obtain ⟨r, rfl⟩ := Reg.eq_low r hw'
    exact ⟨imul_rm_matches (.inl rfl) w r m, hp⟩
  | some (.reg d), .mem m, .imm c, _, _, hrows =>
    have hp := imul_imm_placeableA (.regular .W32 w (.imul (some (.reg d)) (.mem m) (.imm c))) w hw d (.mem m) c
      true fun val => by rw [hrows]; unfold imulRows; rw [h8]; rfl
    obtain ⟨d, rfl⟩ := Reg.eq_low d hw'
    exact ⟨imul_rmi_matches (.inl rfl) w d m c, hp⟩
  | none, .reg _, .regOrMem (.reg _), _, hm, _ => exact absurd hm (by simp [memOf?, memInScope32])
  | none, .reg _, .imm _, _, hm, _ => exact absurd hm (by simp [memOf?, memInScope32])
  | some (.reg _), .reg _, .imm _, _, hm, _ => exact absurd hm (by simp [memOf?, memInScope32])
  | none, .mem _, _, h, _, _ => exact absurd h (by simp [imulShape])
  | some (.reg _), _, .regOrMem _, h, _, _ => exact absurd h (by simp [imulShape])
  | some (.mem _), _, _, h, _, _ => exact absurd h (by simp [imulShape])

/-- Every `inc`, `dec`, `neg` and `not` has `MatchesSDM` and `Placeable`, into any register or memory
operand. -/
theorem un_proved (U : Unary) (w : Width) (dst : RegOrMem w) :
    MatchesSDM (.regular .W64 w (U.kop dst)) ∧ Placeable (.regular .W64 w (U.kop dst)) := by
  refine ⟨?_, un_placeable U w dst⟩
  rcases dst with d | m
  · by_cases h8 : w = .W8
    · subst h8; exact un_r8_matches U d
    · obtain ⟨d, rfl⟩ := Reg.eq_low d (Wide.of_ne h8)
      exact un_r_matches U w (Wide.of_ne h8) d
  · exact un_m_matches U (.inr rfl) w m

/-- Every shape `aluShape` admits is proved for `mov`. -/
theorem mov_proved (w : Width) (dst : Dst w) (src : Operand w) (h : aluShape dst src) :
    MatchesSDM (.regular .W64 w (.mov dst src)) ∧ Placeable (.regular .W64 w (.mov dst src)) := by
  by_cases h8 : w = .W8
  · subst h8
    rcases dst with d | m <;> rcases src with (s | s) | c <;> simp only [aluShape] at h
    · exact ⟨mov_rr8_matches d s, mov_rr_placeable _ d s⟩
    · exact ⟨mov_rm8_matches (.inr rfl) d s, mov_rm_placeable _ d s⟩
    · exact ⟨mov_ri8_matches d c, mov_ri8_placeable d c⟩
    · exact ⟨mov_mr8_matches (.inr rfl) m s, mov_mr_placeable _ m s⟩
    · exact absurd h (by simp)
    · exact ⟨mov_mi_matches (.inr rfl) _ m c, mov_mi_placeable _ m c⟩
  · have hw := Wide.of_ne h8
    rcases dst with d | m <;> rcases src with (s | s) | c <;> simp only [aluShape] at h
    · have hp := mov_rr_placeable w d s
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      obtain ⟨s, rfl⟩ := Reg.eq_low s hw
      exact ⟨mov_rr_matches w hw d s, hp⟩
    · have hp := mov_rm_placeable w d s
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      exact ⟨mov_rm_matches (.inr rfl) w hw d s, hp⟩
    · obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      exact ⟨mov_ri_matches w hw d c, mov_ri_placeable w hw d c⟩
    · have hp := mov_mr_placeable w m s
      obtain ⟨s, rfl⟩ := Reg.eq_low s hw
      exact ⟨mov_mr_matches (.inr rfl) w hw m s, hp⟩
    · exact absurd h (by simp)
    · exact ⟨mov_mi_matches (.inr rfl) w m c, mov_mi_placeable w m c⟩

/-- Every `movsx` (`sx`) or `movzx` into a register at a width other than 8 bits, from a register or
an in-scope memory operand, has `MatchesSDM` and `Placeable`. -/
theorem movx_proved (sx : Bool) (w w' : Width) (d : Reg w) (src : RegOrMem w') (hw : w ≠ .W8) :
    MatchesSDM (.regular .W64 w (movxOp sx (.reg d) src)) ∧
      Placeable (.regular .W64 w (movxOp sx (.reg d) src)) := by
  have hw := Wide.of_ne hw
  obtain ⟨d, rfl⟩ := Reg.eq_low d hw
  rcases src with s | m
  · refine ⟨?_, movx_r_placeable sx w w' _ s⟩
    by_cases h8 : w' = .W8
    · subst h8; exact movx_r8_matches sx w hw d s
    · obtain ⟨s, rfl⟩ := Reg.eq_low s (Wide.of_ne h8)
      exact movx_rr_matches sx w w' hw (Wide.of_ne h8) d s
  · exact ⟨movx_m_matches sx (.inr rfl) w w' hw d m, movx_m_placeable sx w w' _ m⟩

/-- Every SHA instruction `Instr.proved` admits has `MatchesSDM` and `Placeable`. -/
theorem sha_proved (o : ShaOp) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (h : xmmShape dst src) :
    MatchesSDM (.avx .W64 .W128 (o.kop dst src)) ∧ Placeable (.avx .W64 .W128 (o.kop dst src)) := by
  rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [xmmShape, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact ⟨sha_rr_matches o d s, sha_rr_placeable o d s h.1 h.2⟩
  · exact ⟨sha_m_matches (.inr rfl) o d ms, sha_m_placeable o d h.1 ms⟩

/-- At a width other than 8 bits, the proved `push` shapes. -/
theorem push_proved (w : Width) (src : Operand w) (h : (Instr.regular .W64 w (.push src)).proved) :
    MatchesSDM (.regular .W64 w (.push src)) ∧ Placeable (.regular .W64 w (.push src)) := by
  cases w <;> rcases src with (r | m) | c
  all_goals first | exact absurd h Bool.false_ne_true | skip
  · obtain ⟨d, rfl⟩ := Reg.eq_low r trivial
    exact ⟨push_r_matches _ d, push_r_placeable _ d⟩
  · exact ⟨push_m_matches (.inr rfl) _ _, push_m_placeable _ (.inr rfl) _⟩
  · exact ⟨push_i_matches _ _, push_i_placeable _ (.inr rfl) _⟩
  · obtain ⟨d, rfl⟩ := Reg.eq_low r trivial
    exact ⟨push_r_matches _ d, push_r_placeable _ d⟩
  · exact ⟨push_m_matches (.inr rfl) _ _, push_m_placeable _ (.inl rfl) _⟩
  · exact ⟨push_i_matches _ _, push_i_placeable _ (.inl rfl) _⟩

theorem pop_proved (w : Width) (dst : Dst w) (h : (Instr.regular .W64 w (.pop dst)).proved) :
    MatchesSDM (.regular .W64 w (.pop dst)) ∧ Placeable (.regular .W64 w (.pop dst)) := by
  cases w <;> rcases dst with r | m
  all_goals first | exact absurd h Bool.false_ne_true | skip
  · obtain ⟨d, rfl⟩ := Reg.eq_low r trivial
    exact ⟨pop_r_matches _ d, pop_r_placeable _ d⟩
  · exact ⟨pop_m_matches (.inr rfl) _ _, pop_m_placeable _ (.inr rfl) _⟩
  · obtain ⟨d, rfl⟩ := Reg.eq_low r trivial
    exact ⟨pop_r_matches _ d, pop_r_placeable _ d⟩
  · exact ⟨pop_m_matches (.inr rfl) _ _, pop_m_placeable _ (.inl rfl) _⟩

theorem mul_proved (w : Width) (src : RegOrMem w) :
    MatchesSDM (.regular .W64 w (.mul src)) ∧ Placeable (.regular .W64 w (.mul src)) := by
  refine ⟨?_, mul_placeable _ src⟩
  rcases src with r | m
  · exact mul_r_matches _ r
  · exact mul_m_matches (.inr rfl) _ m

theorem imul1_proved (w : Width) (src : RegOrMem w) :
    MatchesSDM (.regular .W64 w (.imul1 src)) ∧ Placeable (.regular .W64 w (.imul1 src)) := by
  refine ⟨?_, imul1_placeable _ src⟩
  rcases src with r | m
  · exact imul1_r_matches _ r
  · exact imul1_m_matches (.inr rfl) _ m

theorem div_proved (w : Width) (src : RegOrMem w) :
    MatchesSDM (.regular .W64 w (.div src)) ∧ Placeable (.regular .W64 w (.div src)) :=
  dv_proved .u w src

theorem idiv_proved (w : Width) (src : RegOrMem w) :
    MatchesSDM (.regular .W64 w (.idiv src)) ∧ Placeable (.regular .W64 w (.idiv src)) :=
  dv_proved .s w src

theorem jmp_proved (w : Width) (t : RelRegOrMem) :
    MatchesSDM (.regular .W64 w (.jmp t)) ∧ Placeable (.regular .W64 w (.jmp t)) := by
  rcases t with c | r | m
  · exact ⟨jmp_rel_matches _ _, jmp_rel_placeable _ _⟩
  · obtain ⟨d, rfl⟩ := Reg.eq_low r trivial
    exact ⟨jmp_reg_matches _ d, jmp_reg_placeable _ d⟩
  · exact ⟨jmp_m_matches (.inr rfl) _ _, jmp_m_placeable _ _⟩

theorem call_proved (w : Width) (t : RelRegOrMem) :
    MatchesSDM (.regular .W64 w (.call t)) ∧ Placeable (.regular .W64 w (.call t)) := by
  rcases t with c | r | m
  · exact ⟨call_rel_matches _ _, call_rel_placeable _ _⟩
  · obtain ⟨d, rfl⟩ := Reg.eq_low r trivial
    exact ⟨call_reg_matches _ d, call_reg_placeable _ d⟩
  · exact ⟨call_m_matches (.inr rfl) _ _, call_m_placeable _ _⟩

theorem bswap_proved (w : Width) (r : Reg w) (h : (Instr.regular .W64 w (.bswap r)).proved) :
    MatchesSDM (.regular .W64 w (.bswap r)) ∧ Placeable (.regular .W64 w (.bswap r)) := by
  cases w
  all_goals first | exact absurd h Bool.false_ne_true | skip
  all_goals
    obtain ⟨d, rfl⟩ := Reg.eq_low r trivial
    exact ⟨bswap_matches _ d, bswap_placeable _ d⟩

theorem setcc_proved (w : Width) (cc : CondCode) (dst : Dst w) (h : (Instr.regular .W64 w (.setcc cc dst)).proved) :
    MatchesSDM (.regular .W64 w (.setcc cc dst)) ∧ Placeable (.regular .W64 w (.setcc cc dst)) := by
  cases w <;> rcases dst with r | m
  all_goals first | exact absurd h Bool.false_ne_true | skip
  · exact ⟨setcc_r_matches _ _, setcc_placeable _ _⟩
  · exact ⟨setcc_m_matches _ (.inr rfl) _, setcc_placeable _ _⟩

theorem lea_proved (w : Width) (r : Reg w) (m : AddrExpr) (h : (Instr.regular .W64 w (.lea r m)).proved) :
    MatchesSDM (.regular .W64 w (.lea r m)) ∧ Placeable (.regular .W64 w (.lea r m)) := by
  have h : (w != .W8 && m.inScope) = true := h
  simp only [Bool.and_eq_true] at h
  have hw : w ≠ .W8 := fun e => by subst e; exact absurd h.1 (by decide)
  have hp := lea_placeable w r m
  obtain ⟨d, rfl⟩ := Reg.eq_low r (Wide.of_ne hw)
  exact ⟨lea_matches (.inr rfl) w (Wide.of_ne hw) d m, hp⟩

theorem string_proved (movs rep : Bool) (w : Width) :
    MatchesSDM (.regular .W64 w (strOp movs rep)) ∧ Placeable (.regular .W64 w (strOp movs rep)) := by
  cases rep
  · exact ⟨str_matches movs _, str_placeable movs false _⟩
  · exact ⟨rep_matches movs _, str_placeable movs true _⟩

/-- Every shape `xmmShape` admits is proved for an SSE operation `kop`, given its per-shape theorems. -/
theorem xmm_proved (kop : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (rr : ∀ d s : RegMm, d.num < 16 → s.num < 16 →
      MatchesSDM (.avx .W64 .W128 (kop (.avx (.xmm d)) (.avx (.xmm s)))) ∧
        Placeable (.avx .W64 .W128 (kop (.avx (.xmm d)) (.avx (.xmm s)))))
    (rm : ∀ (d : RegMm) (m : AddrExpr), d.num < 16 →
      MatchesSDM (.avx .W64 .W128 (kop (.avx (.xmm d)) (.mem m))) ∧ Placeable (.avx .W64 .W128 (kop (.avx (.xmm d)) (.mem m))))
    (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (h : xmmShape dst src) :
    MatchesSDM (.avx .W64 .W128 (kop dst src)) ∧ Placeable (.avx .W64 .W128 (kop dst src)) := by
  rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [xmmShape, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact rr d s h.1 h.2
  · exact rm d ms h.1

/-- The shapes proved for a legacy SSE move: `xmmShape`, and a store from `xmm0` to `xmm15` to a
memory operand in scope. -/
def xmmMovShape : AvxDst .W128 → AvxRegOrMem .W128 → Bool
  | .mem m, .avx (.xmm s) => s.num < 16 && m.inScope
  | dst, src => xmmShape dst src

/-- Every shape `xmmMovShape` admits is proved for an SSE move `kop`, given its per-shape theorems. -/
theorem xmmMov_proved (kop : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (rr : ∀ d s : RegMm, d.num < 16 → s.num < 16 →
      MatchesSDM (.avx .W64 .W128 (kop (.avx (.xmm d)) (.avx (.xmm s)))) ∧
        Placeable (.avx .W64 .W128 (kop (.avx (.xmm d)) (.avx (.xmm s)))))
    (rm : ∀ (d : RegMm) (m : AddrExpr), d.num < 16 →
      MatchesSDM (.avx .W64 .W128 (kop (.avx (.xmm d)) (.mem m))) ∧ Placeable (.avx .W64 .W128 (kop (.avx (.xmm d)) (.mem m))))
    (mr : ∀ (m : AddrExpr) (s : RegMm), s.num < 16 →
      MatchesSDM (.avx .W64 .W128 (kop (.mem m) (.avx (.xmm s)))) ∧ Placeable (.avx .W64 .W128 (kop (.mem m) (.avx (.xmm s)))))
    (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (h : xmmMovShape dst src) :
    MatchesSDM (.avx .W64 .W128 (kop dst src)) ∧ Placeable (.avx .W64 .W128 (kop dst src)) := by
  rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [xmmMovShape, xmmShape, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact rr d s h.1 h.2
  · exact rm d ms h.1
  · exact mr md s h.1

/-- Every VEX `vmovdqu` or `vmovups` shape `vexMovProved` admits, at either vector length. -/
theorem vmov_proved (c : VCopy) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (h : vexMovProved w dst src) :
    MatchesSDM (.avx .W64 w (c.op dst src)) ∧ Placeable (.avx .W64 w (c.op dst src)) := by
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [vexMovProved, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  all_goals first
    | exact ⟨vmov_rr128_matches _ _ _ h.1 h.2, vmov_rr128_placeable _ _ _ h.1 h.2⟩
    | exact ⟨vmov_load128_matches _ _ h.1 _, vmov_load128_placeable _ _ h.1 _⟩
    | exact ⟨vmov_store128_matches _ _ _ h.1, vmov_store128_placeable _ _ _ h.1⟩
    | exact ⟨vmov_rr256_matches _ _ _ h.1 h.2, vmov_rr256_placeable _ _ _ h.1 h.2⟩
    | exact ⟨vmov_load256_matches _ _ h.1 _, vmov_load256_placeable _ _ h.1 _⟩
    | exact ⟨vmov_store256_matches _ _ _ h.1, vmov_store256_placeable _ _ _ h.1⟩

/-- Every EVEX move shape `evexMovProved` admits that the move encodes with EVEX, at every vector
length. -/
theorem ecopy_shape_proved (c : ECopy) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (h : evexMovProved w dst src) (he : c.Evex dst src) :
    MatchesSDM (.avx .W64 w (c.op dst src)) ∧ Placeable (.avx .W64 w (c.op dst src)) := by
  rcases dst with d | md <;> rcases src with s | ms
  · exact ⟨ecopy_rr_matches c w d s he, ecopy_rr_placeable c w d s he⟩
  · exact ⟨ecopy_load_matches c w d ms he, ecopy_load_placeable c w d ms he⟩
  · exact ⟨ecopy_store_matches c w md s he, ecopy_store_placeable c w md s he⟩
  · exact absurd h Bool.false_ne_true

/-- A `vmovups` shape VEX reaches, in `evexMovProved`, is in `vexMovProved`. -/
theorem vexMovProved_of_rows (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (hv : VexMov.rows .vmovups128 .vmovups256 w dst src ≠ []) (h : evexMovProved w dst src) :
    vexMovProved w dst src := by
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [VexMov.rows, VexMov.rowsRR, VexMov.rowsLoad, VexMov.rowsStore] at hv <;>
    (try split at hv) <;> simp_all [vexMovProved, evexMovProved]

/-- Every `vmovups` shape `avxProved` admits: VEX where it reaches, EVEX elsewhere. -/
theorem vmovups_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (h : avxProved w (.vmovups dst src)) :
    MatchesSDM (.avx .W64 w (.vmovups dst src)) ∧ Placeable (.avx .W64 w (.vmovups dst src)) := by
  have hp : evexMovProved w dst src := by cases w <;> exact h
  by_cases hv : VexMov.rows .vmovups128 .vmovups256 w dst src = []
  · exact ecopy_shape_proved .ups w dst src hp hv
  · exact vmov_proved .ups w dst src (vexMovProved_of_rows w dst src hv hp)

/-- Every `vmovups` at a 32-bit address size: between a vector register and a memory operand in
scope there (`AddrExpr.inScope32`), the row at 64 bits (VEX where it reaches, EVEX elsewhere) with a
`67`; every other shape has no rows. -/
theorem vmovups32_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vmovups dst src)) ∧ Placeable (.avx .W32 w (.vmovups dst src)) := by
  refine avx32_of_mem _ (avxMem? dst src) (fun val => VCopy.rows32 .ups dst src val) fun a ha hs => ?_
  rcases dst with dr | m <;> rcases src with sr | m'
  · simp [avxMem?] at ha
  · obtain rfl : a = m' := by simpa [avxMem?] using ha.symm
    by_cases hv : VexMov.rows .vmovups128 .vmovups256 w (.avx dr) (.mem a) = []
    · exact ⟨ecopy_load_matchesA .ups (.inl rfl) w dr a hv, placeable32_of_one_row _ a hs _
        (ECopy.rows32 .ups _ _) fun val => ECopy.rows_load .ups w dr a val hv⟩
    · cases w <;> rcases dr with d | d | d <;> simp [VexMov.rows, VexMov.rowsLoad] at hv
      · exact ⟨vmov_load128_matchesA .ups (.inl rfl) d hv a, placeable32_of_one_row _ a hs _
          (VCopy.rows32 .ups _ _) fun val => (rows_vmov_load128 .ups d a val hv).trans (if_pos hv)⟩
      · exact ⟨vmov_load256_matchesA .ups (.inl rfl) d hv a, placeable32_of_one_row _ a hs _
          (VCopy.rows32 .ups _ _) fun val => (rows_vmov_load256 .ups d a val hv).trans (if_pos hv)⟩
  · obtain rfl : a = m := by simpa [avxMem?] using ha.symm
    by_cases hv : VexMov.rows .vmovups128 .vmovups256 w (.mem a) (.avx sr) = []
    · exact ⟨ecopy_store_matchesA .ups (.inl rfl) w a sr hv, placeable32_of_one_row _ a hs _
        (ECopy.rows32 .ups _ _) fun val => ECopy.rows_store .ups w a sr val hv⟩
    · cases w <;> rcases sr with s | s | s <;> simp [VexMov.rows, VexMov.rowsStore] at hv
      · exact ⟨vmov_store128_matchesA .ups (.inl rfl) a s hv, placeable32_of_one_row _ a hs _
          (VCopy.rows32 .ups _ _) fun val => (rows_vmov_store128 .ups a s val hv).trans (if_pos hv)⟩
      · exact ⟨vmov_store256_matchesA .ups (.inl rfl) a s hv, placeable32_of_one_row _ a hs _
          (VCopy.rows32 .ups _ _) fun val => (rows_vmov_store256 .ups a s val hv).trans (if_pos hv)⟩
  · simp [avxMem?] at ha

/-- A `vmovdqu` shape VEX reaches, in `evexMovProved`, is in `vexMovProved`. -/
theorem vexMovProved_of_rowsD (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (hv : VexMov.rows .vmovdqu128 .vmovdqu256 w dst src ≠ []) (h : evexMovProved w dst src) :
    vexMovProved w dst src := by
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [VexMov.rows, VexMov.rowsRR, VexMov.rowsLoad, VexMov.rowsStore] at hv <;>
    (try split at hv) <;> simp_all [vexMovProved, evexMovProved]

/-- Every `vmovdqu` shape `avxProved` admits: VEX where it reaches, EVEX elsewhere. -/
theorem vmovdquE_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (h : avxProved w (.vmovdqu dst src)) :
    MatchesSDM (.avx .W64 w (.vmovdqu dst src)) ∧ Placeable (.avx .W64 w (.vmovdqu dst src)) := by
  have hp : evexMovProved w dst src := by cases w <;> exact h
  by_cases hv : VexMov.rows .vmovdqu128 .vmovdqu256 w dst src = []
  · exact ecopy_shape_proved .dqV w dst src hp hv
  · exact vmov_proved .dqu w dst src (vexMovProved_of_rowsD w dst src hv hp)

/-- Every `vmovdqu` at a 32-bit address size: between a vector register and a memory operand in
scope there (`AddrExpr.inScope32`), the row at 64 bits (VEX where it reaches, EVEX elsewhere) with a
`67`; every other shape has no rows. -/
theorem vmovdquE32_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vmovdqu dst src)) ∧ Placeable (.avx .W32 w (.vmovdqu dst src)) := by
  refine avx32_of_mem _ (avxMem? dst src) (fun val => VCopy.rows32 .dqu dst src val) fun a ha hs => ?_
  rcases dst with dr | m <;> rcases src with sr | m'
  · simp [avxMem?] at ha
  · obtain rfl : a = m' := by simpa [avxMem?] using ha.symm
    by_cases hv : VexMov.rows .vmovdqu128 .vmovdqu256 w (.avx dr) (.mem a) = []
    · exact ⟨ecopy_load_matchesA .dqV (.inl rfl) w dr a hv, placeable32_of_one_row _ a hs _
        (ECopy.rows32 .dqV _ _) fun val => ECopy.rows_load .dqV w dr a val hv⟩
    · cases w <;> rcases dr with d | d | d <;> simp [VexMov.rows, VexMov.rowsLoad] at hv
      · exact ⟨vmov_load128_matchesA .dqu (.inl rfl) d hv a, placeable32_of_one_row _ a hs _
          (VCopy.rows32 .dqu _ _) fun val => (rows_vmov_load128 .dqu d a val hv).trans (if_pos hv)⟩
      · exact ⟨vmov_load256_matchesA .dqu (.inl rfl) d hv a, placeable32_of_one_row _ a hs _
          (VCopy.rows32 .dqu _ _) fun val => (rows_vmov_load256 .dqu d a val hv).trans (if_pos hv)⟩
  · obtain rfl : a = m := by simpa [avxMem?] using ha.symm
    by_cases hv : VexMov.rows .vmovdqu128 .vmovdqu256 w (.mem a) (.avx sr) = []
    · exact ⟨ecopy_store_matchesA .dqV (.inl rfl) w a sr hv, placeable32_of_one_row _ a hs _
        (ECopy.rows32 .dqV _ _) fun val => ECopy.rows_store .dqV w a sr val hv⟩
    · cases w <;> rcases sr with s | s | s <;> simp [VexMov.rows, VexMov.rowsStore] at hv
      · exact ⟨vmov_store128_matchesA .dqu (.inl rfl) a s hv, placeable32_of_one_row _ a hs _
          (VCopy.rows32 .dqu _ _) fun val => (rows_vmov_store128 .dqu a s val hv).trans (if_pos hv)⟩
      · exact ⟨vmov_store256_matchesA .dqu (.inl rfl) a s hv, placeable32_of_one_row _ a hs _
          (VCopy.rows32 .dqu _ _) fun val => (rows_vmov_store256 .dqu a s val hv).trans (if_pos hv)⟩
  · simp [avxMem?] at ha

/-- Every EVEX `vmovdqu32` or `vmovdqa32` shape `avxProved` admits, at every vector length. -/
theorem ecopy_proved (c : ECopy) (hc : c = .dqu ∨ c = .dqa) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (h : avxProved w (c.op dst src)) :
    MatchesSDM (.avx .W64 w (c.op dst src)) ∧ Placeable (.avx .W64 w (c.op dst src)) := by
  cases c
  · exact ecopy_shape_proved .dqu w dst src (by cases w <;> exact h) trivial
  · exact ecopy_shape_proved .dqa w dst src (by cases w <;> exact h) trivial
  all_goals rcases hc with hc | hc <;> cases hc

theorem width_3264 {n : Width} (h : (n == .W32) = true ∨ (n == .W64) = true) : n = .W32 ∨ n = .W64 := by
  cases n <;> first | exact .inl rfl | exact .inr rfl | (rcases h with h | h <;> exact absurd h (by decide))

/-- Every `vmovd`/`vmovq` into `xmm` that `avxProved` admits (VEX or EVEX). -/
theorem vmovIn_proved (n : Width) (d : AvxReg .W128) (src : RegOrMem n) (h : avxProved .W128 (.vmovIn n d src)) :
    MatchesSDM (.avx .W64 .W128 (.vmovIn n d src)) ∧ Placeable (.avx .W64 .W128 (.vmovIn n d src)) := by
  rw [show avxProved .W128 (.vmovIn n d src) = vmovInProved n d src from rfl] at h
  cases d with | xmm d => ?_
  rcases src with (⟨r, _⟩ | _ | _ | _ | _) | m <;>
    simp only [vmovInProved, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true] at h
  · have hn := width_3264 h
    by_cases hd : d.num < 16
    · exact ⟨vmovIn_gpr_matches _ _ hd _, vmovIn_gpr_placeable _ hn _ hd _⟩
    · exact ⟨vmovIn_gpr_matchesE _ _ hd _, vmovIn_gpr_placeableE _ hn _ hd _⟩
  · have hn := width_3264 h.1
    by_cases hd : d.num < 16
    · exact ⟨vmovIn_mem_matches _ _ hd _, vmovIn_mem_placeable _ hn _ hd _⟩
    · exact ⟨vmovIn_mem_matchesE _ hn _ hd _, vmovIn_mem_placeableE _ hn _ hd _⟩

/-- Every `vmovd`/`vmovq` out of `xmm` that `avxProved` admits (VEX or EVEX). -/
theorem vmovOut_proved (n : Width) (dst : Dst n) (s : AvxReg .W128) (h : avxProved .W128 (.vmovOut n dst s)) :
    MatchesSDM (.avx .W64 .W128 (.vmovOut n dst s)) ∧ Placeable (.avx .W64 .W128 (.vmovOut n dst s)) := by
  rw [show avxProved .W128 (.vmovOut n dst s) = vmovOutProved n dst s from rfl] at h
  cases s with | xmm s => ?_
  rcases dst with (⟨r, _⟩ | _ | _ | _ | _) | m <;>
    simp only [vmovOutProved, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true] at h
  · have hn := width_3264 h
    by_cases hs : s.num < 16
    · exact ⟨vmovOut_gpr_matches _ _ _ hs, vmovOut_gpr_placeable _ hn _ _ hs⟩
    · exact ⟨vmovOut_gpr_matchesE _ _ _ hs, vmovOut_gpr_placeableE _ hn _ _ hs⟩
  · have hn := width_3264 h.1
    by_cases hs : s.num < 16
    · exact ⟨vmovOut_mem_matches _ _ _ hs, vmovOut_mem_placeable _ hn _ _ hs⟩
    · exact ⟨vmovOut_mem_matchesE _ hn _ _ hs, vmovOut_mem_placeableE _ hn _ _ hs⟩

/-- Every SSE2 `movd`/`movq` into `xmm` that `avxProved` admits. -/
theorem movToAvx_proved (n : Width) (d : AvxReg .W128) (src : RegOrMem n)
    (h : avxProved .W128 (.movToAvx n d src)) :
    MatchesSDM (.avx .W64 .W128 (.movToAvx n d src)) ∧ Placeable (.avx .W64 .W128 (.movToAvx n d src)) := by
  rw [show avxProved .W128 (.movToAvx n d src) = sseMovInProved n d src from rfl] at h
  cases d with | xmm d => ?_
  rcases src with (⟨r, _⟩ | _ | _ | _ | _) | m <;>
    simp only [sseMovInProved, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, decide_eq_true_eq] at h
  · exact ⟨movToAvx_gpr_matches _ _ _, movToAvx_gpr_placeable _ (width_3264 h.1) _ h.2 _⟩
  · exact ⟨movToAvx_mem_matchesA (.inr rfl) _ _ _, movToAvx_mem_placeable _ (width_3264 h.1.1) _ h.1.2 _⟩

/-- Every SSE2 `movd`/`movq` out of `xmm` that `avxProved` admits. -/
theorem movFromAvx_proved (n : Width) (dst : Dst n) (s : AvxReg .W128)
    (h : avxProved .W128 (.movFromAvx n dst s)) :
    MatchesSDM (.avx .W64 .W128 (.movFromAvx n dst s)) ∧ Placeable (.avx .W64 .W128 (.movFromAvx n dst s)) := by
  rw [show avxProved .W128 (.movFromAvx n dst s) = sseMovOutProved n dst s from rfl] at h
  cases s with | xmm s => ?_
  rcases dst with (⟨r, _⟩ | _ | _ | _ | _) | m <;>
    simp only [sseMovOutProved, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, decide_eq_true_eq] at h
  · exact ⟨movFromAvx_gpr_matches _ _ _, movFromAvx_gpr_placeable _ (width_3264 h.1) _ _ h.2⟩
  · exact ⟨movFromAvx_mem_matchesA (.inr rfl) _ _ _, movFromAvx_mem_placeable _ (width_3264 h.1.1) _ _ h.1.2⟩

/-- Every `vmovq xmm, xmm` (VEX or EVEX). -/
theorem vmovq_proved (d s : AvxReg .W128) (h : avxProved .W128 (.vmovq d s)) :
    MatchesSDM (.avx .W64 .W128 (.vmovq d s)) ∧ Placeable (.avx .W64 .W128 (.vmovq d s)) := by
  cases d with | xmm d => ?_
  cases s with | xmm s => ?_
  by_cases hds : d.num < 16 ∧ s.num < 16
  · exact ⟨vmovq_rr_matches _ _ hds.1 hds.2, vmovq_rr_placeable _ _⟩
  · exact ⟨vmovq_rr_matchesE _ _ hds, vmovq_rr_placeable _ _⟩

/-- Every EVEX `vpternlogd` and `vpternlogq` shape `avxProved` admits, at every vector length. -/
theorem tern_proved (n : Width) (hn : TernLane n) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (c : ConstExpr)
    (h : avxProved w (.vpternlog n dst a b c)) :
    MatchesSDM (.avx .W64 w (.vpternlog n dst a b c)) ∧ Placeable (.avx .W64 w (.vpternlog n dst a b c)) := by
  rw [show avxProved w (.vpternlog n dst a b c) = ternProved w dst a b by rcases hn with rfl | rfl <;> cases w <;> rfl] at h
  rcases dst with d | md <;> rcases a with a | ma <;> rcases b with b | mb <;>
    simp only [ternProved, Bool.false_eq_true] at h
  · exact ⟨tern_rr_matches n hn w d a b c, tern_rr_placeable n hn w d a b c⟩
  · exact ⟨tern_mem_matches n hn w d a mb c, tern_mem_placeable n hn w d a mb c⟩

/-- Every EVEX `vprord` shape `avxProved` admits, at every vector length. -/
theorem prord_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : ConstExpr)
    (h : avxProved w (.vpror .W32 dst src c)) :
    MatchesSDM (.avx .W64 w (.vpror .W32 dst src c)) ∧ Placeable (.avx .W64 w (.vpror .W32 dst src c)) := by
  rw [show avxProved w (.vpror .W32 dst src c) = prordProved w dst src by cases w <;> rfl] at h
  rcases dst with d | md <;> rcases src with s | ms <;> simp only [prordProved, Bool.false_eq_true] at h
  · exact ⟨prord_rr_matches w d s c, prord_rr_placeable w d s c⟩
  · exact ⟨prord_mem_matches w d ms c, prord_mem_placeable w d ms c⟩

/-- `vpternlogd` and `vpternlogq` at a 32-bit address size: with a memory source in scope there
(`avxMem3?`), the EVEX row at 64 bits with a `67`; otherwise none. -/
theorem tern32_proved (n : Width) (hn : TernLane n) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w)
    (c : ConstExpr) :
    MatchesSDM (.avx .W32 w (.vpternlog n dst a b c)) ∧ Placeable (.avx .W32 w (.vpternlog n dst a b c)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  exact ⟨tern_mem_matchesA (.inl rfl) n hn w d x m c,
    placeable_of_row32 _ (.avx .W64 w (.vpternlog n (.avx d) (.avx x) (.mem m) c)) (some m) _ (fun _ => rfl)
      (by rcases hn with rfl | rfl <;> rfl) (fun _ => by rcases hn with rfl | rfl <;> cases w <;> rfl)
      (by rcases hn with rfl | rfl <;> exact inScope_of_avxMem3 (.avx d) (.avx x) (.mem m))
      (evexImm_row _ c (ternFormM n w) x.base.num [.reg d.base.num false false, .evexMem (ternFormM n w) m]
        fun _ => by rcases hn with rfl | rfl <;> rfl)⟩

/-- `vprord` at a 32-bit address size: from a memory source in scope there, the EVEX row at 64 bits
with a `67`; otherwise none. -/
theorem prord32_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : ConstExpr) :
    MatchesSDM (.avx .W32 w (.vpror .W32 dst src c)) ∧ Placeable (.avx .W32 w (.vpror .W32 dst src c)) := by
  refine avx32_of_mem _ (avxMem? dst src) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with d | md <;> rcases src with s | ms <;> cases hm
  · exact ⟨prord_mem_matchesA (.inl rfl) w d m c,
      placeable_of_row32 _ (.avx .W64 w (.vpror .W32 (.avx d) (.mem m) c)) (some m) _ (fun _ => rfl) rfl
        (fun _ => by cases w <;> rfl) (inScope_of_avxMem32 (.avx d) (.mem m))
        (evexImm_row _ c (prordFormM w) d.base.num [.evexMem (prordFormM w) m] fun _ => rfl)⟩
  · exact avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl

/-- Every `vpaddd` that `avxProved` admits: VEX where it reaches, EVEX elsewhere. -/
theorem vpaddd_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (h : avxProved w (.vpadd .W32 dst a b)) :
    MatchesSDM (.avx .W64 w (.vpadd .W32 dst a b)) ∧ Placeable (.avx .W64 w (.vpadd .W32 dst a b)) := by
  rw [show avxProved w (.vpadd .W32 dst a b) = vpadddProved w dst a b by cases w <;> rfl] at h
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [vpadddProved, Bool.false_eq_true] at h
  · by_cases hE : vpadddVexRows w (.avx d) (.avx x) (.avx y) = []
    · exact ⟨paddd_rr_matchesE w d x y hE, paddd_rr_placeableE w d x y hE⟩
    · cases w <;> cases d <;> cases x <;> cases y <;> simp only [vpadddVexRows, not_true_eq_false] at hE <;> (try exact absurd rfl hE) <;> (try exact hE.elim) <;>
        split at hE <;> rename_i h16 <;> first
        | exact absurd rfl hE
        | exact ⟨vpaddd_rr128_matches _ _ _ h16, vpaddd_rr128_placeable _ _ _ h16.1 h16.2.1 h16.2.2⟩
        | exact ⟨vpaddd_rr256_matches _ _ _ h16, vpaddd_rr256_placeable _ _ _ h16.1 h16.2.1 h16.2.2⟩
  · by_cases hE : vpadddVexRows w (.avx d) (.avx x) (.mem mb) = []
    · exact ⟨paddd_mem_matchesE w d x mb hE, paddd_mem_placeableE w d x mb hE⟩
    · cases w <;> cases d <;> cases x <;> simp only [vpadddVexRows, not_true_eq_false] at hE <;> (try exact absurd rfl hE) <;> (try exact hE.elim) <;>
        split at hE <;> rename_i h16 <;> first
        | exact absurd rfl hE
        | exact ⟨vpaddd_m128_matches _ _ h16.1 h16.2 _, vpaddd_m128_placeable _ _ h16.1 h16.2 _⟩
        | exact ⟨vpaddd_m256_matches _ _ h16.1 h16.2 _, vpaddd_m256_placeable _ _ h16.1 h16.2 _⟩

/-- `vpaddd` at a 32-bit address size: with a memory source in scope there (`avxMem3?`), the rows at
64 bits with a `67`, VEX where it reaches and EVEX elsewhere; otherwise none. -/
theorem vpaddd32_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vpadd .W32 dst a b)) ∧ Placeable (.avx .W32 w (.vpadd .W32 dst a b)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  by_cases hE : vpadddVexRows w (.avx d) (.avx x) (.mem m) = []
  · exact ⟨paddd_mem_matchesEA (.inl rfl) w d x m hE, placeable32_of_one_row _ m hs _ (fun _ => rfl)
      (fun val => vpaddd_rows_evex _ _ _ _ val hE)⟩
  · cases w <;> cases d <;> cases x <;> simp only [vpadddVexRows, not_true_eq_false] at hE <;>
      (try exact absurd rfl hE) <;> (try exact hE.elim) <;> split at hE <;> rename_i h16 <;> first
      | exact absurd rfl hE
      | exact ⟨vpaddd_m128_matchesA (.inl rfl) _ _ h16.1 h16.2 m, placeable32_of_one_row _ m hs
          (vexRow .VPADDD_XMMdq_XMMdq_MEMdq _ [.reg _ false false, .rmMem m]) (fun _ => rfl)
          fun val => by rw [rows_vpaddd_m128 _ _ h16.1 h16.2, if_pos h16]⟩
      | exact ⟨vpaddd_m256_matchesA (.inl rfl) _ _ h16.1 h16.2 m, placeable32_of_one_row _ m hs
          (vexRow .VPADDD_YMMqq_YMMqq_MEMqq _ [.reg _ false false, .rmMem m]) (fun _ => rfl)
          fun val => by rw [rows_vpaddd_m256 _ _ h16.1 h16.2, if_pos h16]⟩
/-- Every `vpsrld` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`), the EVEX row at 64 bits with a `67`; every other shape has no rows. -/
theorem vpsrld32_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : ConstExpr) :
    MatchesSDM (.avx .W32 w (.vpsrl .W32 dst src (.imm8 c))) ∧ Placeable (.avx .W32 w (.vpsrl .W32 dst src (.imm8 c))) := by
  refine avx32_of_mem _ (avxMem? dst src) (fun val => rfl) fun a ha hs => ?_
  rcases dst with d | md <;> rcases src with s | ms
  · simp [avxMem?] at ha
  · obtain rfl : a = ms := by simpa [avxMem?] using ha.symm
    exact ⟨psrld_mem_matchesEA (.inl rfl) w d a c, psrld_mem_placeable32 w d a c hs⟩
  · exact matches_of_no_rows _ fun val => by
      show rows32 _ (vpsrldRows val w (.mem md) (.avx s) c) = []
      unfold rows32; cases w <;> split <;> rfl
  · simp [avxMem?] at ha

/-- Every `vpsrld` that `avxProved` admits: VEX where it reaches, EVEX elsewhere. -/
theorem vpsrld_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : ConstExpr)
    (h : avxProved w (.vpsrl .W32 dst src (.imm8 c))) :
    MatchesSDM (.avx .W64 w (.vpsrl .W32 dst src (.imm8 c))) ∧ Placeable (.avx .W64 w (.vpsrl .W32 dst src (.imm8 c))) := by
  rw [show avxProved w (.vpsrl .W32 dst src (.imm8 c)) = vpsrldProved w dst src c by cases w <;> rfl] at h
  rcases dst with d | md <;> rcases src with s | ms <;> simp only [vpsrldProved, Bool.false_eq_true] at h
  · cases hE : vpsrldVexShape w (.avx d) (.avx s)
    · exact ⟨psrld_rr_matchesE w d s c hE, psrld_rr_placeableE w d s c hE⟩
    · cases w <;> cases d <;> cases s <;>
        simp only [vpsrldVexShape, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hE
      · exact ⟨vpsrld128_matches _ _ hE.1 hE.2 c, vpsrld128_placeable _ _ hE.1 hE.2 c⟩
      · exact ⟨vpsrld256_matches _ _ hE.1 hE.2 c, vpsrld256_placeable _ _ hE.1 hE.2 c⟩
  · exact ⟨psrld_mem_matchesE w d ms c, psrld_mem_placeableE w d ms c⟩

/-- Every shape at 64-bit address size the encoder accepts of `padd` (byte, word and qword lanes),
`pand`, `pandn`, `por` and `pxor` (`xmmShape`). -/
theorem sseInt_proved {k : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128}
    {f : BitVec 128 → BitVec 128 → BitVec 128} {instr : Bits → Bits → M Bits} {rr rm : FormName}
    (h : SseInt k f instr rr rm) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (hs : xmmShape dst src) :
    MatchesSDM (.avx .W64 .W128 (k dst src)) ∧ Placeable (.avx .W64 .W128 (k dst src)) :=
  xmm_proved k (fun _ _ h1 h2 => ⟨sseInt_rr_matches h _ _, sseInt_rr_placeable h _ _ h1 h2⟩)
    (fun _ _ h1 => ⟨sseInt_m_matches (.inr rfl) h _ _, sseInt_m_placeable h _ h1 _⟩) dst src hs

/-- Every `vpand`, `vpandn`, `vpor` or `vpxor` (`O`) that `vex3Proved` admits: VEX only. -/
theorem vex3_proved {O : VexBin} (hO : O.Ok) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w)
    (h : vex3Proved w dst a b = true) :
    MatchesSDM (.avx .W64 w (O.k w dst a b)) ∧ Placeable (.avx .W64 w (O.k w dst a b)) := by
  cases w <;> rcases dst with (d | d | d) | md <;> rcases a with (x | x | x) | ma <;>
    rcases b with (y | y | y) | mb <;> simp only [vex3Proved, Bool.false_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
  · exact vexBin_proved hO .W128 (by decide) (.xmm d) (.xmm x) (.avx (.xmm y)) ⟨h.1.1, h.1.2, h.2⟩
  · exact vexBin_proved hO .W128 (by decide) (.xmm d) (.xmm x) (.mem mb) ⟨h.1.1, h.1.2, trivial⟩
  · exact vexBin_proved hO .W256 (by decide) (.ymm d) (.ymm x) (.avx (.ymm y)) ⟨h.1.1, h.1.2, h.2⟩
  · exact vexBin_proved hO .W256 (by decide) (.ymm d) (.ymm x) (.mem mb) ⟨h.1.1, h.1.2, trivial⟩

/-- `vex3Rows` has no row for a memory shape VEX does not reach (zmm, or a register from 16 to 31). -/
theorem vex3Rows_m_nil (F : Vex3Forms) (w : AvxWidth) (d a : AvxReg w) (m : AddrExpr)
    (hV : ¬ (w ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) : vex3Rows F w (.avx d) (.avx a) (.mem m) = [] := by
  cases w <;> cases d <;> cases a <;> simp only [vex3Rows, AvxReg.base] at hV ⊢ <;>
    first | rfl | (rw [if_neg (by simpa using hV)])

/-- `vpand`, `vpandn`, `vpor` or `vpxor` at a 32-bit address size: with a memory source in scope there,
the VEX row at 64 bits with a `67` (xmm or ymm, registers 0 to 15); otherwise none. -/
theorem vex3_32_proved {O : VexBin} (hO : O.Ok)
    (hnil : ∀ w (d a : AvxReg w) m val, ¬ (w ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16) →
      rows (.avx .W64 w (O.k w (.avx d) (.avx a) (.mem m))) val = [])
    (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (O.k w dst a b)) ∧ Placeable (.avx .W32 w (O.k w dst a b)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (fun _ => hO.rows32 _ _ _ _ _) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16
  · exact vexBin32_mem hO w hV.1 d x hV.2 m hs
  · exact avx32_no_rows _ _ (fun _ => hO.rows32 _ _ _ _ _) fun val => hnil w d x m val hV

/-- `shapeOf h dst src`: `h`, an `Instr.proved` fact about an SSE operation on `dst` and `src`, as the
same fact about their shape (`xmmShape` or `xmmMovShape`): both reduce to the same Boolean once
the operands are split. -/
macro "shapeOf " h:term:max dst:ident src:ident : term =>
  `(by rcases $dst:ident with (d | d | d) | m <;> rcases $src:ident with (s | s | s) | m' <;> exact $h)

/-- `movs` and `stos` without `rep` at a 32-bit address size (`67`), every width. With `rep` they
are not in `Instr.proved` (`GAPS.md`, GAP-14). -/
theorem string32_proved (movs : Bool) (w : Width) :
    MatchesSDM (.regular .W32 w (strOp movs false)) ∧ Placeable (.regular .W32 w (strOp movs false)) :=
  ⟨str32_matches movs w, str32_placeable movs false w⟩

/-- `jrcxz` (address size 64) and `jecxz` (address size 32, `67`) to any label. -/
theorem jrcxz_proved (a32 : Bool) (w : Width) (l : Label) :
    MatchesSDM (.regular (aW a32) w (.jrcxz l)) ∧ Placeable (.regular (aW a32) w (.jrcxz l)) :=
  ⟨jrcxz_matches a32 w l, jrcxz_placeable a32 w l⟩

/-- `loop`, `loope` and `loopne` (address size 64) and `loopl` (address size 32, `67`) to any
label. -/
theorem loop_proved (a32 : Bool) (w : Width) (c : Option ZfCond) (l : Label) :
    MatchesSDM (.regular (aW a32) w (.loop c l)) ∧ Placeable (.regular (aW a32) w (.loop c l)) :=
  ⟨loop_matches a32 w c l, loop_placeable a32 w c l⟩

/-- `vpsll n`/`vpsrl n`: VEX where it reaches (`ShiftVex.lean`), EVEX elsewhere (`ShiftEvex.lean`). -/
theorem vsh_proved (left : Bool) (n : Width) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : AvxShiftCount)
    (h : (shiftLane n && vshiftProved w dst src c) = true) :
    MatchesSDM (.avx .W64 w (vshOp left n dst src c)) ∧ Placeable (.avx .W64 w (vshOp left n dst src c)) := by
  obtain ⟨hn, hp⟩ := Bool.and_eq_true_iff.mp h
  cases hV : vshiftVexShape w dst src c
  · exact vshE_proved left n hn w dst src c hp hV
  · exact vshV_proved left n hn w dst src c hV

/-- `vpsll n`/`vpsrl n` at a 32-bit address size. -/
theorem vsh32_proved (left : Bool) (n : Width) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (c : AvxShiftCount) (h : (shiftLane n && memInScope32 (vshiftMem? dst src c)) = true) :
    MatchesSDM (.avx .W32 w (vshOp left n dst src c)) ∧ Placeable (.avx .W32 w (vshOp left n dst src c)) := by
  obtain ⟨hn, hm⟩ := Bool.and_eq_true_iff.mp h
  cases hV : vshiftVexShape w dst src c
  · exact vshE32_proved left n hn w dst src c hm hV
  · exact vshV32_proved left n hn w dst src c hm hV

theorem vpsll_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : AvxShiftCount)
    (h : avxProved w (.vpsll n dst src c) = true) :
    MatchesSDM (.avx .W64 w (.vpsll n dst src c)) ∧ Placeable (.avx .W64 w (.vpsll n dst src c)) :=
  vsh_proved true n w dst src c (by cases w <;> exact h)

theorem vpsrl_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : AvxShiftCount)
    (h : avxProved w (.vpsrl n dst src c) = true) :
    MatchesSDM (.avx .W64 w (.vpsrl n dst src c)) ∧ Placeable (.avx .W64 w (.vpsrl n dst src c)) := by
  cases n <;> cases c
  case W32.imm8 c => exact vpsrld_proved w dst src c h
  all_goals exact vsh_proved false _ w dst src _ (by cases w <;> exact h)

/-- SSE2 `psll n` (`ShiftSse.lean`). -/
theorem psll_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (c : AvxShiftCount)
    (h : avxProved w (.psll n dst c) = true) :
    MatchesSDM (.avx .W64 w (.psll n dst c)) ∧ Placeable (.avx .W64 w (.psll n dst c)) := by
  have h' : (shiftLane n && sseShiftProved w dst c) = true := by cases w <;> exact h
  simp only [Bool.and_eq_true] at h'
  exact psSh_proved true n h'.1 w dst c h'.2

/-- SSE2 `psrl n` (`ShiftSse.lean`). -/
theorem psrl_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (c : AvxShiftCount)
    (h : avxProved w (.psrl n dst c) = true) :
    MatchesSDM (.avx .W64 w (.psrl n dst c)) ∧ Placeable (.avx .W64 w (.psrl n dst c)) := by
  have h' : (shiftLane n && sseShiftProved w dst c) = true := by cases w <;> exact h
  simp only [Bool.and_eq_true] at h'
  exact psSh_proved false n h'.1 w dst c h'.2

/-- SSE2 `psll n` at a 32-bit address size. -/
theorem psll32_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (c : AvxShiftCount)
    (h : (Instr.avx .W32 w (.psll n dst c)).proved = true) :
    MatchesSDM (.avx .W32 w (.psll n dst c)) ∧ Placeable (.avx .W32 w (.psll n dst c)) := by
  have h' : (shiftLane n && memInScope32 (psShiftMem? dst c)) = true := h
  exact psSh32_proved true n (Bool.and_eq_true_iff.mp h').1 w dst c

/-- SSE2 `psrl n` at a 32-bit address size. -/
theorem psrl32_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (c : AvxShiftCount)
    (h : (Instr.avx .W32 w (.psrl n dst c)).proved = true) :
    MatchesSDM (.avx .W32 w (.psrl n dst c)) ∧ Placeable (.avx .W32 w (.psrl n dst c)) := by
  have h' : (shiftLane n && memInScope32 (psShiftMem? dst c)) = true := h
  exact psSh32_proved false n (Bool.and_eq_true_iff.mp h').1 w dst c

/-- `proved_matches` for the SSE and AVX operations. -/
theorem proved_matches_avx32 (w : AvxWidth) (op : AvxOperation w) (h : (Instr.avx .W32 w op).proved) :
    MatchesSDM (.avx .W32 w op) ∧ Placeable (.avx .W32 w op) := by
  cases op
  case vmovdqu => exact vmovdquE32_proved _ _ _
  case padd n _ _ =>
    cases n
    case W8 =>
      exact sseInt32_of (.padd .W8) .paddb (fun _ _ _ => rfl)
        (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl) _ _
    case W16 =>
      exact sseInt32_of (.padd .W16) .paddw (fun _ _ _ => rfl)
        (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl) _ _
    case W32 => exact paddd32_proved _ _
    case W64 =>
      exact sseInt32_of (.padd .W64) .paddq (fun _ _ _ => rfl)
        (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl) _ _
  case pand =>
    exact sseInt32_of .pand .pand (fun _ _ _ => rfl)
      (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl) _ _
  case pandn =>
    exact sseInt32_of .pandn .pandn (fun _ _ _ => rfl)
      (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl) _ _
  case por =>
    exact sseInt32_of .por .por (fun _ _ _ => rfl)
      (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl) _ _
  case pxor =>
    exact sseInt32_of .pxor .pxor (fun _ _ _ => rfl)
      (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl) _ _
  case movdqa => exact movdqa32_proved _ _
  case movups => exact movups32_proved _ _
  case movaps => exact movaps32_proved _ _
  case movdqu => exact movdqu32_proved _ _
  case vmovups => exact vmovups32_proved _ _ _
  case vmovaps => exact vmova32_proved .aps _ _ _
  case vmovdqa => exact vmova32_proved .dqa _ _ _
  case vmovdqu32 => exact ecopy32_proved .dqu (fun _ _ => trivial) _ _ _
  case vmovdqa32 => exact ecopy32_proved .dqa (fun _ _ => trivial) _ _ _
  case addps => exact addps32_proved _ _
  case subps => exact subps32_proved _ _
  case sha256msg1 => exact sha256msg132_proved _ _
  case sha256msg2 => exact sha256msg232_proved _ _
  case sha256rnds2 => exact sha256rnds232_proved _ _
  case pshufb => exact pshufb32_proved _ _
  case palignr => exact palignr32_proved _ _ _
  case pblendw => exact pblendw32_proved _ _ _
  case pshufd => exact pshufd32_proved _ _ _
  case pclmulqdq => exact pclmulqdq32_proved _ _ _
  case vpclmulqdq => exact vpclmulqdq32_proved _ _ _ _ _
  case vpadd n _ _ _ =>
    cases n
    case W32 => exact vpaddd32_proved _ _ _ _
    case W8 => exact vpaddN32_proved .W8 (.inl rfl) _ _ _ _
    case W16 => exact vpaddN32_proved .W16 (.inr (.inl rfl)) _ _ _ _
    case W64 => exact vpaddN32_proved .W64 (.inr (.inr rfl)) _ _ _ _
  case vpternlog n _ _ _ _ =>
    cases n
    case W32 => exact tern32_proved _ (.inl rfl) _ _ _ _ _
    case W64 => exact tern32_proved _ (.inr rfl) _ _ _ _ _
    all_goals exact absurd h Bool.false_ne_true
  case vpand => exact vex3_32_proved VexBin.vpand_ok (fun w d a m _ hV => vex3Rows_m_nil _ w d a m hV) _ _ _ _
  case vpandn => exact vex3_32_proved VexBin.vpandn_ok (fun w d a m _ hV => vex3Rows_m_nil _ w d a m hV) _ _ _ _
  case vpor => exact vex3_32_proved VexBin.vpor_ok (fun w d a m _ hV => vex3Rows_m_nil _ w d a m hV) _ _ _ _
  case vpxor => exact vex3_32_proved VexBin.vpxor_ok (fun w d a m _ hV => vex3Rows_m_nil _ w d a m hV) _ _ _ _
  case vpshufb => exact vpshufb32_proved _ _ _ _
  case vshufps => exact vshufps32_proved _ _ _ _ _
  case vpermi2 n _ _ _ =>
    cases n <;> first | exact vpermi2b32_proved _ _ _ _ | exact vpermi2w32_proved _ _ _ _ | exact vpermi2d32_proved _ _ _ _ | exact vpermi2q32_proved _ _ _ _
  case vperm n dst a b => exact vperm32_proved n _ dst a b
  case vinserti64x4 => exact vinserti64x4_32_proved _ _ _ _ _
  case punpckl n _ _ => exact punpckl32_proved n _ _
  case punpckh n _ _ => exact punpckh32_proved n _ _
  case vpunpckl n _ _ _ => exact vpunpckl32_proved n _ _ _ _
  case vpunpckh n _ _ _ => exact vpunpckh32_proved n _ _ _ _
  case vperm2i128 => cases w <;> first | exact vperm2i128_32_proved _ _ _ _ | exact absurd h Bool.false_ne_true
  case vpror n _ _ _ =>
    cases n
    case W32 => exact prord32_proved _ _ _ _
    case W64 => exact prorq32_proved _ _ _ _
    all_goals exact absurd h Bool.false_ne_true
  case psll n dst c => exact psll32_proved n _ dst c h
  case psrl n dst c => exact psrl32_proved n _ dst c h
  case vpsrl n dst src c => exact vsh32_proved false n _ dst src c h
  case vpsll n dst src c => exact vsh32_proved true n _ dst src c h
  case vmovIn => exact vmovIn32_proved _ _ _
  case vmovOut => exact vmovOut32_proved _ _ _
  case movToAvx => exact movToAvx32_proved _ _ _
  case movFromAvx => exact movFromAvx32_proved _ _ _
  case pcmpeq n dst src => exact pcmpeq32_proved n dst src
  case vpcmpeq n _ _ _ =>
    exact vex3_32_proved (VexBin.vpcmpeq_ok n) (fun w d a m _ hV => vex3Rows_m_nil _ w d a m hV) _ _ _ _
  all_goals exact absurd h Bool.false_ne_true

theorem proved_matches_avx64 (w : AvxWidth) (op : AvxOperation w) (h : (Instr.avx .W64 w op).proved) :
    MatchesSDM (.avx .W64 w op) ∧ Placeable (.avx .W64 w op) := by
  cases w
  all_goals first | exact absurd h Bool.false_ne_true | skip
  cases op
  case padd n dst src =>
    cases n
    case W32 =>
      exact xmm_proved (.padd .W32) (fun _ _ h1 h2 => ⟨paddd_rr_matches _ _, paddd_rr_placeable _ _ h1 h2⟩)
        (fun _ _ h1 => ⟨paddd_m_matches (.inr rfl) _ _, paddd_m_placeable _ h1 _⟩) dst src (shapeOf h dst src)
    case W8 => exact sseInt_proved .paddb dst src (shapeOf h dst src)
    case W16 => exact sseInt_proved .paddw dst src (shapeOf h dst src)
    case W64 => exact sseInt_proved .paddq dst src (shapeOf h dst src)
  case pand dst src => exact sseInt_proved .pand dst src h
  case pandn dst src => exact sseInt_proved .pandn dst src h
  case por dst src => exact sseInt_proved .por dst src h
  case pxor dst src => exact sseInt_proved .pxor dst src h
  case addps dst src =>
    exact xmm_proved .addps (fun _ _ h1 h2 => ⟨addps_rr_matches _ _, ps_rr_placeable .add _ _ h1 h2⟩)
      (fun _ _ h1 => ⟨addps_m_matches (.inr rfl) _ _, ps_m_placeable .add _ h1 _⟩) dst src (shapeOf h dst src)
  case subps dst src =>
    exact xmm_proved .subps (fun _ _ h1 h2 => ⟨subps_rr_matches _ _, ps_rr_placeable .sub _ _ h1 h2⟩)
      (fun _ _ h1 => ⟨subps_m_matches (.inr rfl) _ _, ps_m_placeable .sub _ h1 _⟩) dst src (shapeOf h dst src)
  case punpckl n dst src => exact punpckl_proved n dst src (shapeOf h dst src)
  case punpckh n dst src => exact punpckh_proved n dst src (shapeOf h dst src)
  case vpunpckl n dst a b => exact vpunpckl_proved n _ dst a b h
  case vpunpckh n dst a b => exact vpunpckh_proved n _ dst a b h
  case pshufb dst src =>
    exact xmm_proved .pshufb (fun _ _ h1 h2 => ⟨pshufb_rr_matches _ _, pshufb_rr_placeable _ _ h1 h2⟩)
      (fun _ _ h1 => ⟨pshufb_m_matches (.inr rfl) _ _, pshufb_m_placeable _ h1 _⟩) dst src (shapeOf h dst src)
  case palignr dst src c =>
    exact xmm_proved (fun d s => .palignr d s c)
      (fun _ _ _ _ => ⟨palignr_rr_matches _ _ _, palignr_rr_placeable _ _ _⟩)
      (fun _ _ _ => ⟨palignr_rm_matches (.inr rfl) _ _ _, palignr_rm_placeable _ _ _⟩) dst src (shapeOf h dst src)
  case pblendw dst src c =>
    exact xmm_proved (fun d s => .pblendw d s c)
      (fun _ _ _ _ => ⟨pblendw_rr_matches _ _ _, pblendw_rr_placeable _ _ _⟩)
      (fun _ _ _ => ⟨pblendw_rm_matches (.inr rfl) _ _ _, pblendw_rm_placeable _ _ _⟩) dst src (shapeOf h dst src)
  case pshufd dst src c =>
    exact xmm_proved (fun d s => .pshufd d s c)
      (fun _ _ _ _ => ⟨pshufd_rr_matches _ _ _, pshufd_rr_placeable _ _ _⟩)
      (fun _ _ _ => ⟨pshufd_rm_matches (.inr rfl) _ _ _, pshufd_rm_placeable _ _ _⟩) dst src (shapeOf h dst src)
  case pclmulqdq dst src c =>
    exact xmm_proved (fun d s => .pclmulqdq d s c)
      (fun _ _ _ _ => ⟨pclmulqdq_rr_matches _ _ _, pclmulqdq_rr_placeable _ _ _⟩)
      (fun _ _ _ => ⟨pclmulqdq_rm_matches (.inr rfl) _ _ _, pclmulqdq_rm_placeable _ _ _⟩) dst src (shapeOf h dst src)
  case movdqa dst src =>
    exact xmmMov_proved .movdqa (fun _ _ _ _ => ⟨movdqa_rr_matches _ _, movdqa_rr_placeable _ _⟩)
      (fun _ _ h1 => ⟨movdqa_rm_matches (.inr rfl) _ _, movdqa_rm_placeable _ h1 _⟩)
      (fun _ _ h1 => ⟨movdqa_mr_matches (.inr rfl) _ _, movdqa_mr_placeable _ _ h1⟩) dst src (shapeOf h dst src)
  case movaps dst src =>
    exact xmmMov_proved .movaps (fun _ _ _ _ => ⟨movaps_rr_matches _ _, movaps_rr_placeable _ _⟩)
      (fun _ _ h1 => ⟨movaps_rm_matches (.inr rfl) _ _, movaps_rm_placeable _ h1 _⟩)
      (fun _ _ h1 => ⟨movaps_mr_matches (.inr rfl) _ _, movaps_mr_placeable _ _ h1⟩) dst src (shapeOf h dst src)
  case movups dst src =>
    exact xmmMov_proved .movups (fun _ _ _ _ => ⟨movups_rr_matches _ _, movups_rr_placeable _ _⟩)
      (fun _ _ h1 => ⟨movups_rm_matches (.inr rfl) _ _, movups_rm_placeable _ h1 _⟩)
      (fun _ _ h1 => ⟨movups_mr_matches (.inr rfl) _ _, movups_mr_placeable _ _ h1⟩) dst src (shapeOf h dst src)
  case movdqu dst src =>
    exact xmmMov_proved .movdqu (fun _ _ _ _ => ⟨movdqu_rr_matches _ _, movdqu_rr_placeable _ _⟩)
      (fun _ _ h1 => ⟨movdqu_rm_matches (.inr rfl) _ _, movdqu_rm_placeable _ h1 _⟩)
      (fun _ _ h1 => ⟨movdqu_mr_matches (.inr rfl) _ _, movdqu_mr_placeable _ _ h1⟩) dst src (shapeOf h dst src)
  case vmovIn n d src => exact vmovIn_proved n d src h
  case vmovOut n dst s => exact vmovOut_proved n dst s h
  case movToAvx n d src => exact movToAvx_proved n d src h
  case movFromAvx n dst s => exact movFromAvx_proved n dst s h
  case pcmpeq n dst src => exact pcmpeq_proved n dst src (shapeOf h dst src)
  case vmovq d s => exact vmovq_proved d s h
  case vpadd n dst a b =>
    cases n
    case W32 => exact vpaddd_proved _ dst a b h
    case W8 => exact vpaddN_proved .W8 (.inl rfl) _ dst a b h
    case W16 => exact vpaddN_proved .W16 (.inr (.inl rfl)) _ dst a b h
    case W64 => exact vpaddN_proved .W64 (.inr (.inr rfl)) _ dst a b h
  case vpsrl n dst src c => exact vpsrl_proved n _ dst src c h
  case vpsll n dst src c => exact vpsll_proved n _ dst src c h
  case vzeroupper => exact ⟨vzeroupper_matches _, vzeroupper_placeable _⟩
  case sha256msg1 => exact sha_proved .msg1 _ _ h
  case sha256msg2 => exact sha_proved .msg2 _ _ h
  case sha256rnds2 => exact sha_proved .rnds2 _ _ h
  case vmovdqu dst src => exact vmovdquE_proved _ _ _ h
  case vmovups dst src => exact vmovups_proved _ _ _ h
  case vmovaps dst src => exact vmova_all_proved .aps _ _ _ (by first | exact h | (cases w <;> exact h))
  case vmovdqa dst src => exact vmova_all_proved .dqa _ _ _ (by first | exact h | (cases w <;> exact h))
  case vmovdqu32 dst src => exact ecopy_proved .dqu (.inl rfl) _ _ _ h
  case vmovdqa32 dst src => exact ecopy_proved .dqa (.inr rfl) _ _ _ h
  case vpternlog n dst a b c =>
    cases n
    case W32 => exact tern_proved _ (.inl rfl) _ dst a b c h
    case W64 => exact tern_proved _ (.inr rfl) _ dst a b c h
    all_goals exact absurd h Bool.false_ne_true
  case vpand dst a b => exact vex3_proved VexBin.vpand_ok _ dst a b h
  case vpandn dst a b => exact vex3_proved VexBin.vpandn_ok _ dst a b h
  case vpor dst a b => exact vex3_proved VexBin.vpor_ok _ dst a b h
  case vpxor dst a b => exact vex3_proved VexBin.vpxor_ok _ dst a b h
  case vpcmpeq n dst a b => exact vex3_proved (VexBin.vpcmpeq_ok n) _ dst a b h
  case vpshufb dst a b => exact vpshufb_proved _ dst a b h
  case vshufps dst a b c => exact vshufps_proved _ dst a b c h
  case vpclmulqdq dst a b c => exact vpclmulqdq_proved _ dst a b c h
  case vpermi2 n dst a b =>
    cases n <;> first | exact vpermi2b_proved _ dst a b h | exact vpermi2w_proved _ dst a b h | exact vpermi2d_proved _ dst a b h | exact vpermi2q_proved _ dst a b h
  case vperm n dst a b => exact vperm_proved n _ dst a b h
  case vinserti64x4 dst a b c => exact vinserti64x4_proved _ dst a b c h
  case vpror n dst src c =>
    cases n <;> first | exact absurd h Bool.false_ne_true | exact prord_proved _ dst src c h | exact prorq_proved _ dst src c h
  case psll n dst c => exact psll_proved n _ dst c h
  case psrl n dst c => exact psrl_proved n _ dst c h
  -- the other 128-bit operations are not proved; the 256- and 512-bit goals are still unsplit
  all_goals first
    | exact absurd h Bool.false_ne_true
    | (cases op
       case vmovdqu dst src => exact vmovdquE_proved _ _ _ h
       case vmovups dst src => exact vmovups_proved _ _ _ h
       case vmovaps dst src => exact vmova_all_proved .aps _ _ _ (by first | exact h | (cases w <;> exact h))
       case vmovdqa dst src => exact vmova_all_proved .dqa _ _ _ (by first | exact h | (cases w <;> exact h))
       case vmovdqu32 dst src => exact ecopy_proved .dqu (.inl rfl) _ _ _ h
       case vmovdqa32 dst src => exact ecopy_proved .dqa (.inr rfl) _ _ _ h
       case vpternlog n dst a b c =>
         cases n
         case W32 => exact tern_proved _ (.inl rfl) _ dst a b c h
         case W64 => exact tern_proved _ (.inr rfl) _ dst a b c h
         all_goals exact absurd h Bool.false_ne_true
       case vpand dst a b => exact vex3_proved VexBin.vpand_ok _ dst a b h
       case vpandn dst a b => exact vex3_proved VexBin.vpandn_ok _ dst a b h
       case vpor dst a b => exact vex3_proved VexBin.vpor_ok _ dst a b h
       case vpxor dst a b => exact vex3_proved VexBin.vpxor_ok _ dst a b h
       case vpcmpeq n dst a b => exact vex3_proved (VexBin.vpcmpeq_ok n) _ dst a b h
       case vpshufb dst a b => exact vpshufb_proved _ dst a b h
       case vshufps dst a b c => exact vshufps_proved _ dst a b c h
       case vpclmulqdq dst a b c => exact vpclmulqdq_proved _ dst a b c h
       case vpermi2 n dst a b =>
         cases n <;> first | exact vpermi2b_proved _ dst a b h | exact vpermi2w_proved _ dst a b h | exact vpermi2d_proved _ dst a b h | exact vpermi2q_proved _ dst a b h
       case vperm n dst a b => exact vperm_proved n _ dst a b h
       case vinserti64x4 dst a b c => exact vinserti64x4_proved _ dst a b c h
       case vpror n dst src c =>
         cases n <;> first | exact absurd h Bool.false_ne_true | exact prord_proved _ dst src c h | exact prorq_proved _ dst src c h
       case vpadd n dst a b =>
         cases n
         case W32 => exact vpaddd_proved _ dst a b h
         case W8 => exact vpaddN_proved .W8 (.inl rfl) _ dst a b h
         case W16 => exact vpaddN_proved .W16 (.inr (.inl rfl)) _ dst a b h
         case W64 => exact vpaddN_proved .W64 (.inr (.inr rfl)) _ dst a b h
       case vpsrl n dst src c => exact vpsrl_proved n _ dst src c h
       case vpsll n dst src c => exact vpsll_proved n _ dst src c h
       case vzeroupper => exact ⟨vzeroupper_matches _, vzeroupper_placeable _⟩
       case vpunpckl n dst a b => exact vpunpckl_proved n _ dst a b h
       case vpunpckh n dst a b => exact vpunpckh_proved n _ dst a b h
       case psll n dst c => exact psll_proved n _ dst c h
       case psrl n dst c => exact psrl_proved n _ dst c h
       all_goals first | exact vperm2i128_proved _ _ _ _ h | exact absurd h Bool.false_ne_true)

theorem proved_matches_avx (aw : Width) (w : AvxWidth) (op : AvxOperation w) (h : (Instr.avx aw w op).proved) :
    MatchesSDM (.avx aw w op) ∧ Placeable (.avx aw w op) := by
  cases aw
  case W32 => exact proved_matches_avx32 w op h
  case W64 => exact proved_matches_avx64 w op h
  all_goals exact absurd h Bool.false_ne_true

/-- Everything `Instr.proved` admits has `MatchesSDM` and `Placeable`. Each case is the theorem for
its constructor. `kraken_matches_sdm` (`Proofs/Headline.lean`) derives the headline from it. -/
theorem proved_matches (i : Instr) (h : i.proved) : MatchesSDM i ∧ Placeable i := by
  rcases i with ⟨aw, w, op⟩ | ⟨aw, w, op⟩
  · cases aw
    case W32 =>
      cases op
      case movs rep => cases rep; exact string32_proved true w; exact absurd h Bool.false_ne_true
      case stos rep => cases rep; exact string32_proved false w; exact absurd h Bool.false_ne_true
      case jrcxz l => exact jrcxz_proved true w l
      case loop c l => exact loop_proved true w c l
      case inc => exact un32_proved .inc _ _
      case dec => exact un32_proved .dec _ _
      case neg => exact un32_proved .neg _ _
      case not => exact un32_proved .not _ _
      case mov => exact mov32_proved _ _ _
      case movsx => exact movx32_proved true _ _ _ _
      case movbe => exact movbe32_proved _ _ _
      case movzx => exact movx32_proved false _ _ _ _
      case lea => exact lea32_proved _ _ _
      case cmovcc => exact cmov32_proved _ _ _ _
      case setcc => exact setcc32_proved _ _ _
      case mul => exact mul32_proved _ _
      case imul1 => exact imul1_32_proved _ _
      case div => exact dv32_proved .u _ _
      case idiv => exact dv32_proved .s _ _
      case adcx d src => exact adx32_proved false _ d src
      case adox d src => exact adx32_proved true _ d src
      case push => exact push32_proved _ _
      case pop => exact pop32_proved _ _
      case jmp => exact jmp32_proved _ _
      case call => exact call32_proved _ _
      case add => exact alu32_proved .add _ _ _
      case adc => exact alu32_proved .adc _ _ _
      case sub => exact alu32_proved .sub _ _ _
      case sbb => exact alu32_proved .sbb _ _ _
      case and => exact alu32_proved .and _ _ _
      case or => exact alu32_proved .or _ _ _
      case xor => exact alu32_proved .xor _ _ _
      case cmp =>
        exact cmpish32_proved (fun w d s val => ((AluInstr32.cmp w) d s val).1) (cmp_rm_matches (.inl rfl))
          (cmp_rm8_matches (.inl rfl)) (cmp_mr_matches (.inl rfl)) (cmp_mr8_matches (.inl rfl))
          (cmp_mi_matches (.inl rfl)) cmp32_rm_placeable cmp32_mr_placeable cmp32_mi_placeable _ _ _
      case test =>
        exact cmpish32_proved (fun w d s val => ((AluInstr32.test w) d s val).1) (test_rm_matches (.inl rfl))
          (test_rm8_matches (.inl rfl)) (test_mr_matches (.inl rfl)) (test_mr8_matches (.inl rfl))
          (test_mi_matches (.inl rfl)) test32_rm_placeable test32_mr_placeable test32_mi_placeable _ _ _
      case imul dst src1 src2 =>
        have h : (memInScope32 (memOf? src1 src2) && (w != .W8 && imulShape dst src1 src2)) = true := h
        simp only [Bool.and_eq_true] at h
        exact imul32_proved _ _ _ _ (fun e => by subst e; exact absurd h.2.1 (by decide)) h.1 h.2.2
      case shl => exact shift32_proved .shl .shl .shl (fun _ => trivial) _ _ _
      case shr => exact shift32_proved .shr .shr .shr (fun _ => trivial) _ _ _
      case sar => exact shift32_proved .sar .sar .sar (fun _ => trivial) _ _ _
      case rol => exact shift32_proved .rol .rol .rol (fun _ => trivial) _ _ _
      case ror => exact shift32_proved .ror .ror .ror (fun _ => trivial) _ _ _
      case rcl => exact shift32_proved .rcl .rcl .rcl (fun _ => trivial) _ _ _
      case rcr => exact shift32_proved .rcr .rcr .rcr (fun _ => trivial) _ _ _
      case shld => exact dshift32_proved .shld _ _ _ _ rfl (fun _ => rfl) rfl
      case shrd => exact dshift32_proved .shrd _ _ _ _ rfl (fun _ => rfl) rfl
      case mulx => exact mulx32_proved _ _ _ _
      case tzcnt d src => exact cnt32_proved .tz _ d src
      case lzcnt d src => exact cnt32_proved .lz _ d src
      case popcnt d src => exact cnt32_proved .pop _ d src
      case bsr d src => exact cnt32_proved .bsr _ d src
      case bsf d src => exact cnt32_proved .bsf _ d src
      case bt => exact bt32_proved .bt _ _ _
      case bts => exact bt32_proved .bts _ _ _
      case btr => exact bt32_proved .btr _ _ _
      case btc => exact btc32_proved _ _ _
      case rorx => exact rorx32_proved _ _ _ _
      case shlx => exact shiftx32_proved .shlx _ _ _ _
      case shrx => exact shiftx32_proved .shrx _ _ _ _
      case sarx => exact shiftx32_proved .sarx _ _ _ _
      case andn => exact bmiv32_proved .andn _ _ _ _
      case pdep => exact bmiv32_proved .pdep _ _ _ _
      case pext => exact bmiv32_proved .pext _ _ _ _
      case bextr => exact bx32_proved .bextr _ _ _ _
      case bzhi => exact bx32_proved .bzhi _ _ _ _
      case blsi => exact bls32_proved .blsi _ _ _
      case blsmsk => exact bls32_proved .blsmsk _ _ _
      case blsr => exact bls32_proved .blsr _ _ _
      all_goals exact absurd h Bool.false_ne_true
    all_goals first | exact absurd h Bool.false_ne_true | skip
    cases op
    case add => exact alu_proved .add _ _ _ h
    case adc => exact alu_proved .adc _ _ _ h
    case sub => exact alu_proved .sub _ _ _ h
    case sbb => exact alu_proved .sbb _ _ _ h
    case and => exact alu_proved .and _ _ _ h
    case or => exact alu_proved .or _ _ _ h
    case xor => exact alu_proved .xor _ _ _ h
    case cmp =>
      exact cmpish_proved cmp_rr_matches cmp_rr8_matches (cmp_rm_matches (.inr rfl)) (cmp_rm8_matches (.inr rfl))
        (cmp_mr_matches (.inr rfl)) (cmp_mr8_matches (.inr rfl)) cmp_ri_matches cmp_ri8_matches
        (cmp_mi_matches (.inr rfl)) cmp_rr_placeable cmp_rm_placeable
        cmp_mr_placeable cmp_ri_placeable cmp_ri8_placeable cmp_mi_placeable _ _ _ h
    case test =>
      exact cmpish_proved test_rr_matches test_rr8_matches (test_rm_matches (.inr rfl)) (test_rm8_matches (.inr rfl))
        (test_mr_matches (.inr rfl)) (test_mr8_matches (.inr rfl)) test_ri_matches test_ri8_matches
        (test_mi_matches (.inr rfl)) test_rr_placeable test_rm_placeable
        test_mr_placeable test_ri_placeable test_ri8_placeable test_mi_placeable _ _ _ h
    case push => exact push_proved _ _ h
    case pop => exact pop_proved _ _ h
    case inc => exact un_proved .inc _ _
    case dec => exact un_proved .dec _ _
    case neg => exact un_proved .neg _ _
    case not => exact un_proved .not _ _
    case mul => exact mul_proved _ _
    case imul1 => exact imul1_proved _ _
    case div => exact div_proved _ _
    case idiv => exact idiv_proved _ _
    case adcx d src =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact adx_proved false _ d src (Bool.and_eq_true_iff.mp h).1
    case adox d src =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact adx_proved true _ d src (Bool.and_eq_true_iff.mp h).1
    case mulx hi lo src =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact mulx_proved _ hi lo src (Bool.and_eq_true_iff.mp h).1
    case rorx d src c =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact rorx_proved _ d src c (Bool.and_eq_true_iff.mp h).1
    case shlx d src c =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact shiftx_proved .shlx _ d src c (Bool.and_eq_true_iff.mp h).1
    case shrx d src c =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact shiftx_proved .shrx _ d src c (Bool.and_eq_true_iff.mp h).1
    case sarx d src c =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact shiftx_proved .sarx _ d src c (Bool.and_eq_true_iff.mp h).1
    case andn d v src =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact bmiv_proved .andn _ d v src (Bool.and_eq_true_iff.mp h).1
    case pdep d v src =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact bmiv_proved .pdep _ d v src (Bool.and_eq_true_iff.mp h).1
    case pext d v src =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact bmiv_proved .pext _ d v src (Bool.and_eq_true_iff.mp h).1
    case bextr d src c =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact bx_proved .bextr _ d src c (Bool.and_eq_true_iff.mp h).1
    case bzhi d src c =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact bx_proved .bzhi _ d src c (Bool.and_eq_true_iff.mp h).1
    case blsi d src =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact bls_proved .blsi _ d src (Bool.and_eq_true_iff.mp h).1
    case blsmsk d src =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact bls_proved .blsmsk _ d src (Bool.and_eq_true_iff.mp h).1
    case blsr d src =>
      have h : ((w == .W32 || w == .W64) && src.inScope) = true := h
      exact bls_proved .blsr _ d src (Bool.and_eq_true_iff.mp h).1
    case imul dst src1 src2 =>
      have h : (w != .W8 && imulShape dst src1 src2) = true := h
      simp only [Bool.and_eq_true] at h
      exact imul_proved _ _ _ _ (fun e => by subst e; exact absurd h.1 (by decide)) h.2
    case jcc => exact ⟨jcc_matches _ _ _, jcc_placeable _ _ _⟩
    case jrcxz l => exact jrcxz_proved false w l
    case loop c l => exact loop_proved false w c l
    case jmp => exact jmp_proved _ _
    case call => exact call_proved _ _
    case ret => exact ⟨ret_matches _, ret_placeable _⟩
    case cld => exact ⟨cld_matches _, cld_placeable _⟩
    case std => exact ⟨std_matches _, std_placeable _⟩
    case cbw => exact ⟨cbw_matches _, cbw_placeable _⟩
    case cwd => exact ⟨cwd_matches _, cwd_placeable _⟩
    case bswap => exact bswap_proved _ _ h
    case btc dst src =>
      have h8 : (w != .W8) = true := by
        rcases src with (s | s) | c <;> first | exact absurd h Bool.false_ne_true | exact (Bool.and_eq_true_iff.mp h).1
      exact btc_proved _ dst src (fun e => by subst e; exact absurd h8 (by decide))
    case bt dst src =>
      have h8 : (w != .W8) = true := by
        rcases src with (s | s) | c <;> first | exact absurd h Bool.false_ne_true | exact (Bool.and_eq_true_iff.mp h).1
      exact bt_proved .bt _ dst src (fun e => by subst e; exact absurd h8 (by decide))
    case bts dst src =>
      have h8 : (w != .W8) = true := by
        rcases src with (s | s) | c <;> first | exact absurd h Bool.false_ne_true | exact (Bool.and_eq_true_iff.mp h).1
      exact bt_proved .bts _ dst src (fun e => by subst e; exact absurd h8 (by decide))
    case btr dst src =>
      have h8 : (w != .W8) = true := by
        rcases src with (s | s) | c <;> first | exact absurd h Bool.false_ne_true | exact (Bool.and_eq_true_iff.mp h).1
      exact bt_proved .btr _ dst src (fun e => by subst e; exact absurd h8 (by decide))
    case xchg dst src =>
      rcases dst with d | m
      · exact ⟨xchg_matches _ d src, xchg_placeable _ d src⟩
      · exact absurd h Bool.false_ne_true
    case setcc => exact setcc_proved _ _ _ h
    case cmovcc cc d src =>
      have h : (w != .W8 && src.inScope) = true := h
      simp only [Bool.and_eq_true] at h
      exact cmov_proved _ _ _ _ (fun e => by subst e; exact absurd h.1 (by decide)) h.2
    case tzcnt d src | lzcnt d src | popcnt d src | bsr d src | bsf d src =>
      have h : (w != .W8 && src.inScope) = true := h
      simp only [Bool.and_eq_true] at h
      have hw : w ≠ .W8 := fun e => by subst e; exact absurd h.1 (by decide)
      first
        | exact cnt_proved .tz _ d src hw
        | exact cnt_proved .lz _ d src hw
        | exact cnt_proved .pop _ d src hw
        | exact cnt_proved .bsr _ d src hw
        | exact cnt_proved .bsf _ d src hw
    case nop => exact ⟨nop_matches _, nop_placeable _⟩
    case shl => exact shift_all_proved .shl .shl .shl (fun _ => trivial) _ _ _
    case shr => exact shift_all_proved .shr .shr .shr (fun _ => trivial) _ _ _
    case sar => exact shift_all_proved .sar .sar .sar (fun _ => trivial) _ _ _
    case rol => exact shift_all_proved .rol .rol .rol (fun _ => trivial) _ _ _
    case ror => exact shift_all_proved .ror .ror .ror (fun _ => trivial) _ _ _
    case rcl => exact shift_all_proved .rcl .rcl .rcl (fun _ => trivial) _ _ _
    case rcr => exact shift_all_proved .rcr .rcr .rcr (fun _ => trivial) _ _ _
    case shld =>
      have h : (w != .W8) = true := h
      exact dshift_proved .shld _ (fun e => by subst e; exact absurd h (by decide)) _ _ _
    case shrd =>
      have h : (w != .W8) = true := h
      exact dshift_proved .shrd _ (fun e => by subst e; exact absurd h (by decide)) _ _ _
    case mov => exact mov_proved _ _ _ h
    case movsx w' dst src =>
      rcases dst with d | m
      · have h : (w != .W8 && src.inScope) = true := h
        simp only [Bool.and_eq_true] at h
        exact movx_proved true _ _ _ _ (fun e => by subst e; exact absurd h.1 (by decide))
      · exact absurd h Bool.false_ne_true
    case movzx w' dst src =>
      rcases dst with d | m
      · have h : (w != .W8 && src.inScope) = true := h
        simp only [Bool.and_eq_true] at h
        exact movx_proved false _ _ _ _ (fun e => by subst e; exact absurd h.1 (by decide))
      · exact absurd h Bool.false_ne_true
    case lea => exact lea_proved _ _ _ h
    case movbe dst src =>
      have h : (w != .W8 && isMem dst != isMem src && dst.inScope && src.inScope) = true := h
      simp only [Bool.and_eq_true] at h
      refine movbe_proved_aw (.inr rfl) w dst src (fun e => by subst e; exact absurd h.1.1.1 (by decide)) h.1.1.2 ?_
      rcases dst with d | m <;> rcases src with s | m'
      · exact absurd h.1.1.2 (by simp [isMem])
      · exact movbe_rm_placeable w d m'
      · exact movbe_mr_placeable w m s
      · exact absurd h.1.1.2 (by simp [isMem])
    case movs rep => exact string_proved true rep _
    case stos rep => exact string_proved false rep _
    all_goals first | exact absurd h Bool.false_ne_true | (cases w <;> exact absurd h Bool.false_ne_true)
  · exact proved_matches_avx aw w op h
end KrakenSDM.Spec
