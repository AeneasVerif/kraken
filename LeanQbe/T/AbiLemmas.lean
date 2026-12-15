module

public import LeanQbe.T.TargetLemmas
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Target-Generic ABI, Stack Alignment, Region, and Slot-Frame Lemmas

Target-generic helpers (zero `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, zero
untyped-IR imports) supporting `FrameTarget` proofs and downstream `Rega`/`Main`:
* 64-bit stack-pointer alignment and `Int64`/`BitVec 64` arithmetic (`aligned16_*`,
  `ofInt_toInt_*`).
* `AbiGprHolds` canonicalization from sub-word `GprHolds` (`abiGprHolds_*_of_gprHolds`).
* `region` / `cell64` / `array64` splitting and combining (`cell64_region`, `region_cell64`,
  `region_frame_split*`, `array64_region`, `region_array64`).
* `Target.Entry` / `Target.Exit` / `Target.FnSpec` stack-footprint and linking lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open Std Std.ExtHashMap

/-! ## 1. 64-bit stack alignment, `Int64`, and `Nat.blt` arithmetic -/

theorem Nat.blt_iff_lt (a b : Nat) : Nat.blt a b = true ↔ a < b :=
  (Iff.of_eq Nat.ble_eq).trans Nat.lt_iff_add_one_le.symm

theorem Int64_toBitVec_ofNat (o : Nat) : (Int64.ofNat o).toBitVec = BitVec.ofNat 64 o := rfl

theorem ofInt_toInt_ofNat (o : Nat) :
    BitVec.ofInt 64 (Int64.ofNat o).toInt = BitVec.ofNat 64 o := by
  rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]; rfl

theorem ofInt_toInt_ofBitVec (x : BitVec 64) :
    BitVec.ofInt 64 (Int64.ofBitVec x).toInt = x := by
  rw [Int64.toInt, Int64.toBitVec_ofBitVec, BitVec.ofInt_toInt]

theorem ofInt_toInt_add (a b : BitVec 64) :
    BitVec.ofInt 64 (a.toInt + b.toInt) = a + b := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem ofInt_toInt_add_toNat (a b : BitVec 64) :
    BitVec.ofInt 64 (a.toInt + (b.toNat : Int)) = a + b := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

private theorem dvd16_pow64 : (16 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 60, rfl⟩

private theorem ofNat64_mod16 (n : Nat) : (BitVec.ofNat 64 n).toNat % 16 = n % 16 := by
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd n dvd16_pow64]

theorem aligned16_sub {sp : BitVec 64} {n : Nat}
    (hsp : sp.toNat % 16 = 0) (hn : n % 16 = 0) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ dvd16_pow64]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_sub dvd16_pow64
    (Nat.dvd_of_mod_eq_zero ((ofNat64_mod16 n).trans hn))) (Nat.dvd_of_mod_eq_zero hsp))

theorem aligned16_add {sp : BitVec 64} {n : Nat}
    (hsp : sp.toNat % 16 = 0) (hn : n % 16 = 0) :
    (sp + BitVec.ofNat 64 n).toNat % 16 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ dvd16_pow64, Nat.add_mod, hsp, ofNat64_mod16, hn]

theorem aligned16_add8_sub {sp : BitVec 64} {n : Nat}
    (hsp : (sp + 8#64).toNat % 16 = 0) (hn : n % 16 = 8) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ dvd16_pow64] at hsp
  have hx := (ofNat64_mod16 n).trans hn
  have hdv_x : 16 ∣ (BitVec.ofNat 64 n).toNat + 8 :=
    Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hx])
  have hdv_s : 16 ∣ 2 ^ 64 + (sp.toNat + 8) :=
    Nat.dvd_add dvd16_pow64 (Nat.dvd_of_mod_eq_zero hsp)
  have hle : (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := Nat.le_of_lt (BitVec.isLt _)
  have heq : 2 ^ 64 - (BitVec.ofNat 64 n).toNat + sp.toNat =
      2 ^ 64 + (sp.toNat + 8) - ((BitVec.ofNat 64 n).toNat + 8) := by
    rw [← Nat.sub_sub, ← Nat.add_assoc, Nat.sub_right_comm, Nat.add_sub_cancel,
      Nat.sub_add_comm hle]
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ dvd16_pow64, heq]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdv_s hdv_x)

theorem aligned16_add8_sub_call {sp : BitVec 64} {n : Nat}
    (hsp : (sp + 8#64).toNat % 16 = 0) (hn : n % 16 = 8) :
    (sp - BitVec.ofNat 64 n - BitVec.ofNat 64 8 + 8#64).toNat % 16 = 0 := by
  rw [BitVec.sub_add_cancel]; exact aligned16_add8_sub hsp hn

/-! ## 2. `AbiGprHolds` canonicalization from `GprHolds` -/

theorem abiGprHolds_bool_of_gprHolds {w : BitVec 64} {b : Bool} (h : GprHolds w .bool b) :
    AbiGprHolds ((w.setWidth 8).setWidth 64) .bool b := by
  dsimp only [GprHolds] at h; dsimp only [AbiGprHolds]; rw [h]
  cases b <;> rfl

theorem abiGprHolds_bits_of_gprHolds {n : Nat} {w : BitVec 64} {v : BitVec n}
    (h : GprHolds w (.bits n) v) :
    AbiGprHolds ((w.setWidth n).setWidth 64) (.bits n) v :=
  ⟨h.1, by dsimp only [GprHolds] at h; rw [h.2]⟩

theorem abiGprHolds_bits64_of_gprHolds {w v : BitVec 64} (h : GprHolds w (.bits 64) v) :
    AbiGprHolds w (.bits 64) v :=
  ⟨h.1, by dsimp only [GprHolds] at h; rw [BitVec.setWidth_eq] at h; exact h.2⟩

/-! ## 3. `region`, `cell64`, and `array64` splitting/combining -/

theorem cell64_region {a v : BitVec 64} {f : Mem 64} (h : cell64 a v f) : region a 8 f :=
  ⟨Int.toBytes 8 v.toInt, Int.toBytes_length _ _, h.symm⟩

theorem toBytes8_ofInt_ofBytes {bs : List UInt8} (hl : bs.length = 8) :
    Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt = bs := by
  rw [BitVec.toInt_ofInt]; exact Int.toBytes_bmod_ofBytes 8 bs hl

theorem region_cell64 {a : BitVec 64} {f : Mem 64} :
    region a 8 f ↔ ∃ v, cell64 a v f :=
  ⟨fun ⟨bs, hl, hf⟩ => ⟨BitVec.ofInt 64 (Int.ofBytes bs), by
      show (Int.toBytes 8 _).At a = f
      rw [toBytes8_ofInt_ofBytes hl]; exact hf.symm⟩,
   fun ⟨_, h⟩ => cell64_region h⟩

theorem region_sep_cell64 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ v, (cell64 a v ⋆ R) m := by
  obtain ⟨f1, f2, hu, hd, hf1, hf2⟩ := sep_iff.mp h
  obtain ⟨v, hv⟩ := region_cell64.mp hf1
  exact ⟨v, sep_iff.mpr ⟨f1, f2, hu, hd, hv, hf2⟩⟩

theorem region_split3 {a : BitVec 64} {n1 n2 n3 : Nat} (h : n1 + n2 + n3 ≤ 2 ^ 64) :
    region a (n1 + n2 + n3) =
      (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
        region (a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2) n3) := by
  rw [region_split h, region_split (Nat.le_trans (Nat.le_add_right _ _) h), ptr_add_ofNat]

theorem region_frame_split {a : BitVec 64} {slots frame : Nat}
    (hle : slots ≤ frame) (hF : frame ≤ 2 ^ 64) :
    region a frame = (region a slots ⋆ region (a + BitVec.ofNat 64 slots) (frame - slots)) := by
  have he : slots + (frame - slots) = frame := Nat.add_sub_of_le hle
  have h0 := region_split (a := a) (he.symm ▸ hF)
  rwa [he] at h0

theorem region_frame_split_ra {a : BitVec 64} {slots frame : Nat}
    (hle : slots + 8 ≤ frame) (hF : frame ≤ 2 ^ 64) :
    region a frame =
      (region a slots ⋆ (region (a + BitVec.ofNat 64 slots) 8 ⋆
        region (a + BitVec.ofNat 64 slots + 8#64) (frame - slots - 8))) := by
  have h1 : 8 + (frame - slots - 8) = frame - slots :=
    Nat.add_sub_of_le (Nat.le_sub_of_add_le' hle)
  have h2 : slots + (8 + (frame - slots - 8)) = frame := by
    rw [h1, Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) hle)]
  have h0 := region_split (a := a) (h2.symm ▸ hF)
  rw [h2] at h0
  rw [h0, region_split (Nat.le_trans (Nat.le_add_left _ slots) (h2.symm ▸ hF))]

theorem array64_region {a : BitVec 64} {xs : List (BitVec 64)} {f : Mem 64}
    (hxs : 8 * xs.length ≤ 2 ^ 64) (h : array64 a xs f) :
    region a (8 * xs.length) f := by
  induction xs generalizing a f with
  | nil => show region a 0 f; rw [region_zero]; exact h
  | cons v vs ih =>
    have e : 8 * (v :: vs).length = 8 + 8 * vs.length := by
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    have hle : 8 + 8 * vs.length ≤ 2 ^ 64 := e ▸ hxs
    rw [e, region_split hle]
    exact sep_mono (fun _ => cell64_region)
      (sep_mono_r (fun _ => ih (Nat.le_trans (Nat.le_add_left _ _) hle)) h)

theorem region_array64 {a : BitVec 64} {n : Nat} {f : Mem 64}
    (hn : 8 * n ≤ 2 ^ 64) (h : region a (8 * n) f) :
    ∃ xs : List (BitVec 64), xs.length = n ∧ array64 a xs f := by
  induction n generalizing a f with
  | zero => exact ⟨[], rfl, by rw [region_zero] at h; exact h⟩
  | succ n ih =>
    have e : 8 * (n + 1) = 8 + 8 * n := by rw [Nat.mul_succ, Nat.add_comm]
    have hle : 8 + 8 * n ≤ 2 ^ 64 := e ▸ hn
    rw [e, region_split hle] at h
    obtain ⟨f1, f2, hu, hd, h1, h2⟩ := sep_iff.mp h
    obtain ⟨v, hv⟩ := region_cell64.mp h1
    obtain ⟨σ, hl, hσ⟩ := ih (Nat.le_trans (Nat.le_add_left _ _) hle) h2
    exact ⟨v :: σ, congrArg Nat.succ hl, sep_iff.mpr ⟨f1, f2, hu, hd, hv, hσ⟩⟩

/-! ## 4. Target stack footprints and function contract helpers -/

namespace Target

variable (T : Target)

theorem entry_exit {sp : BitVec 64} {ra : T.mach.Addr} {n : Nat}
    (hn : n + T.frame.raBytes ≤ 2 ^ 64) {f : Mem 64} :
    T.Entry sp ra n f → T.Exit sp n f := by
  intro h
  obtain ⟨f1, f2, rfl, hd, ⟨bs1, hl1, rfl⟩, hra⟩ := sep_iff.mp h
  obtain ⟨bs2, hl2, rfl⟩ := T.frameSpec.retAddr_region _ _ _ hra
  refine ⟨bs1 ++ bs2, by rw [List.length_append, hl1, hl2], ?_⟩
  have hsep := Mem.At_append_sep bs1 bs2 (sp - BitVec.ofNat 64 n) (hl1.symm ▸ hl2.symm ▸ hn)
  rw [hl1, BitVec.sub_add_cancel] at hsep
  exact ((congrFun hsep _).mpr (sep_iff.mpr ⟨_, _, rfl, hd, rfl, rfl⟩)).symm

theorem retAddr_of_entry' {m : Mem 64} {sp : BitVec 64} {ra : T.mach.Addr} {n : Nat}
    {R : Mem 64 → Prop} {M : Mem 64} (h : (Eq m ⋆ T.Entry sp ra n ⋆ R) M) :
    (T.frameSpec.RetAddr sp ra ⋆ (Eq m ⋆ region (sp - BitVec.ofNat 64 n) n ⋆ R)) M := by
  have e : (Eq m ⋆ T.Entry sp ra n ⋆ R) =
      (T.frameSpec.RetAddr sp ra ⋆ (Eq m ⋆ region (sp - BitVec.ofNat 64 n) n ⋆ R)) := by
    dsimp only [Entry]
    rw [sep_comm (region _ _), ← sep_assoc (Eq m), sep_comm (Eq m), sep_assoc,
      sep_assoc (T.frameSpec.RetAddr sp ra), ← sep_assoc (Eq m)]
  exact e ▸ h

theorem retAddr_of_entry {m : Mem 64} {sp : BitVec 64} {ra : T.mach.Addr} {n : Nat}
    {R : Mem 64 → Prop} {M : Mem 64} (h : (Eq m ⋆ T.Entry sp ra n ⋆ R) M) :
    ∃ R', (T.frameSpec.RetAddr sp ra ⋆ R') M :=
  ⟨_, T.retAddr_of_entry' h⟩

theorem exit_of_entry {m : Mem 64} {sp : BitVec 64} {ra : T.mach.Addr} {n : Nat}
    {R : Mem 64 → Prop} {M : Mem 64} (hn : n + T.frame.raBytes ≤ 2 ^ 64) :
    (Eq m ⋆ T.Entry sp ra n ⋆ R) M → (Eq m ⋆ T.Exit sp n ⋆ R) M :=
  sep_mono fun _ => sep_mono_r fun _ => T.entry_exit hn

theorem exit_of_entry_assoc {m : Mem 64} {sp : BitVec 64} {ra : T.mach.Addr} {n : Nat}
    {R : Mem 64 → Prop} {M : Mem 64} (hn : n + T.frame.raBytes ≤ 2 ^ 64) :
    (Eq m ⋆ (T.Entry sp ra n ⋆ R)) M → (Eq m ⋆ T.Exit sp n ⋆ R) M := by
  rw [← sep_assoc]
  exact T.exit_of_entry hn

theorem FnSpec.of_spec {h : T.mach.Host} {sym : Sym} {as bs : List Ty}
    {spec spec' : Spec as bs} {n nX : Nat}
    (hf : T.FnSpec h sym spec n nX) (hs : ∀ args m Q X, spec' args m Q X → spec args m Q X) :
    T.FnSpec h sym spec' n nX :=
  fun args m Q X hspec => hf args m Q X (hs args m Q X hspec)

theorem FnSpec.mono_exit {h : T.mach.Host} {sym : Sym} {as bs : List Ty}
    {spec : Spec as bs} {n nX nX' : Nat}
    (hf : T.FnSpec h sym spec n nX) (hX : nX' ≤ nX) : T.FnSpec h sym spec n nX' := by
  intro args m Q X hspec s ra R ha hr hsp hmem
  refine eventually_weaken _ _ _ _ ?_ (hf args m Q X hspec s ra R ha hr hsp hmem)
  rintro st (h1 | ⟨sym', cs, xs, m', h1, h2, h3, h4, h5, ra', n'', F, hn'', hr'⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨sym', cs, xs, m', h1, h2, h3, h4, h5, ra', n'', F, Nat.le_trans hX hn'', hr'⟩

private theorem sep_pull_mid (A B C D : Mem 64 → Prop) :
    (A ⋆ (B ⋆ C) ⋆ D) = (A ⋆ C ⋆ (B ⋆ D)) := by
  rw [← sep_assoc A B C, sep_comm (A ⋆ B) C, ← sep_assoc C A B, sep_comm C A, sep_assoc (A ⋆ C)]

private theorem sub_add_sub_of_le (sp : BitVec 64) {n n' : Nat} (hn : n ≤ n') :
    sp - BitVec.ofNat 64 n' + BitVec.ofNat 64 (n' - n) = sp - BitVec.ofNat 64 n := by
  have h1 : BitVec.ofNat 64 n + BitVec.ofNat 64 (n' - n) = BitVec.ofNat 64 n' := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le hn]
  rw [← h1, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, ← BitVec.add_assoc,
    BitVec.add_assoc (sp + -_), BitVec.add_comm (-_), ← BitVec.sub_eq_add_neg sp,
    ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

theorem FnSpec.mono_stack {h : T.mach.Host} {sym : Sym} {as bs : List Ty}
    {spec : Spec as bs} {n n' nX : Nat}
    (hf : T.FnSpec h sym spec n nX) (hn : n ≤ n') (hn' : n' + T.frame.raBytes ≤ 2 ^ 64) :
    T.FnSpec h sym spec n' nX := by
  intro args m Q X hspec s ra R ha hr hsp hmem
  let sp := T.mach.getGpr s T.frame.sp
  let pad := region (sp - BitVec.ofNat 64 n') (n' - n)
  have eaddr := sub_add_sub_of_le sp hn
  have hsplit : region (sp - BitVec.ofNat 64 n') n' =
      (pad ⋆ region (sp - BitVec.ofNat 64 n) n) := by
    have h0 := region_split (a := sp - BitVec.ofNat 64 n')
      ((Nat.sub_add_cancel hn).symm ▸ Nat.le_trans (Nat.le_add_right n' _) hn')
    rwa [Nat.sub_add_cancel hn, eaddr] at h0
  have hmem' : (T.mach.mem s =⋆ Eq m ⋆ T.Entry sp ra n ⋆ (pad ⋆ R)) :=
    (show (Eq m ⋆ T.Entry sp ra n' ⋆ R) = (Eq m ⋆ T.Entry sp ra n ⋆ (pad ⋆ R)) by
      dsimp only [Target.Entry]; rw [hsplit, sep_assoc pad, sep_pull_mid]) ▸ hmem
  refine eventually_weaken _ _ _ _ ?_ (hf args m Q X hspec s ra _ ha hr hsp hmem')
  rintro st (⟨hpc, rets, m', hQ, hrets, hres, hm⟩ |
    ⟨sym', cs, xs, m', hX', hd, hpc, has, hsp', ra', n'', F, hn'', hb'', hra', hm⟩)
  · refine Or.inl ⟨hpc, rets, m', hQ, hrets, hres, ?_⟩
    have heq : n' - n + (n + T.frame.raBytes) = n' + T.frame.raBytes := by
      rw [← Nat.add_assoc, Nat.sub_add_cancel hn]
    have hsplit' : T.Exit sp n' = (pad ⋆ T.Exit sp n) := by
      have h0 := region_split (a := sp - BitVec.ofNat 64 n') (heq.symm ▸ hn')
      rwa [heq, eaddr] at h0
    exact (show (Eq m' ⋆ T.Exit sp n' ⋆ R) = (Eq m' ⋆ T.Exit sp n ⋆ (pad ⋆ R)) by
      rw [hsplit', sep_pull_mid]) ▸ hm
  · refine Or.inr ⟨sym', cs, xs, m', hX', hd, hpc, has, hsp', ra', n'', F ⋆ pad,
      hn'', hb'', hra', ?_⟩
    exact (show (Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n'' ⋆ F ⋆
          (pad ⋆ R)) =
        (Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n'' ⋆ (F ⋆ pad) ⋆ R) by
      rw [← sep_assoc (_ ⋆ F), sep_assoc (_ ⋆ T.Entry _ _ _)]) ▸ hm

theorem link {h : T.mach.Host} (Γ : Env) (sig : Sym → List Ty × List Ty)
    (bound : Sym → Nat) (nX : Nat) :
    ∀ fs : List Sym,
      (∀ (pre : List Sym) (f : Sym) (post : List Sym), fs = pre ++ f :: post →
        (∀ g, g ∈ pre → T.FnSpec h g (Γ g (sig g).1 (sig g).2) (bound g) nX) →
        T.FnSpec h f (Γ f (sig f).1 (sig f).2) (bound f) nX) →
      ∀ f, f ∈ fs → T.FnSpec h f (Γ f (sig f).1 (sig f).2) (bound f) nX := by
  intro fs hstep
  have key : ∀ k, k ≤ fs.length → ∀ g, g ∈ fs.take k →
      T.FnSpec h g (Γ g (sig g).1 (sig g).2) (bound g) nX := by
    intro k
    induction k with
    | zero => intro _ _ hg; exact nomatch hg
    | succ k ih =>
      intro hk g hg
      have hk' : k < fs.length := Nat.lt_of_succ_le hk
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some,
        List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact ih (Nat.le_of_lt hk') g hg
      · exact hstep (fs.take k) fs[k] (fs.drop (k + 1))
          (by rw [← List.drop_eq_getElem_cons hk', List.take_append_drop])
          (ih (Nat.le_of_lt hk'))
  intro f hf
  exact key fs.length (Nat.le_refl _) f (List.take_length ▸ hf)

end Target

end LeanQbe.T
