module

public import RegexC0.Decode
public import RegexC0.Specs
public import RegexC0.Proofs.Node
public import RegexC0.Proofs.Cat
public import RegexC0.Proofs.Compl
public import RegexC0.Proofs.Star
public import RegexC0.Proofs.Ac
public import RegexC0.Proofs.Distrib
public import RegexC0.Proofs.Deriv
public import RegexC0.Proofs.Load
public import RegexC0.Proofs.Match
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas

/-!
# `RegexC0.Proc`: the membership checker as a verified native procedure

Packages the C0 module of `RegexC0.Program` as a `QbeUnit` (`rxUnit`) and its entry point
`rx_match` as an arch-free `NativeProc` (`rxProc W`) that `LeanQbe.Attest.runExec` can run
natively, in the verified interpreter, or in the kernel.

* ABI: `rx_match(re, |re|, str, |str|, work, W)`; `re` and `str` are the two input buffers and
  `work` is `W` bytes of zeroed scratch; nothing is read back.
* `rxPost`: the return code means what `matchSem` says.
* `rx_lang`, `rx_not_lang`: for `SizedBytes` literals, return code `1` (`0`) proves
  `r.lang w` (`¬ r.lang w`) once the kernel checks that the buffers decode to `r` and `w`
  (`okK`, `encP`: the kernel encodes `r` and compares one `Nat`; `codesK` reads the string).
-/

set_option autoImplicit false

namespace RegexC0

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native RegexSpec
open scoped LeanQbe.T.FC

/-! ## 1. The verified unit -/

/-- Contracts of the functions of `rxm_module`, by name and signature. -/
@[expose] public def rxEnv : Env
  | "rx_node", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => nodeSpec
  | "rx_cat", [.bits 64, .bits 64, .bits 64], [.bits 64] => catSpec
  | "rx_compl", [.bits 64, .bits 64], [.bits 64] => complSpec
  | "rx_star", [.bits 64, .bits 64], [.bits 64] => starSpec
  | "rx_ac", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => acSpec
  | "rx_catd", [.bits 64, .bits 64, .bits 64], [.bits 64] => catdSpec
  | "rx_interd", [.bits 64, .bits 64, .bits 64], [.bits 64] => interdSpec
  | "rx_deriv", [.bits 64, .bits 64, .bits 64], [.bits 64] => derivSpec
  | "rx_load", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => loadSpec
  | "rx_match", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    matchSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem rxm_module_acyclic : rxm_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function of `rxm_module` is well formed and satisfies its contract. -/
public theorem rxModule_ok : ModuleOk rxEnv rxm_module := by
  have h : ∀ (fn : String) (as rs : List Ty) (S : Spec as rs), rxEnv fn as rs = S →
      rxEnv.Has fn S := fun _ _ _ _ h => h ▸ fun _ _ _ _ h => h
  refine Module.moduleOk_of_checkAcyclic rxm_module_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [rxm_module, rxm_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rx_node_wf
    · exact rx_cat_wf
    · exact rx_compl_wf
    · exact rx_star_wf
    · exact rx_ac_wf
    · exact rx_catd_wf
    · exact rx_interd_wf
    · exact rx_deriv_wf
    · exact rx_load_wf
    · exact rx_match_wf
  · have hNode : rxEnv.Has "rx_node" nodeSpec := h _ _ _ _ rfl
    have hCat : rxEnv.Has "rx_cat" catSpec := h _ _ _ _ rfl
    have hCompl : rxEnv.Has "rx_compl" complSpec := h _ _ _ _ rfl
    have hStar : rxEnv.Has "rx_star" starSpec := h _ _ _ _ rfl
    have hAc : rxEnv.Has "rx_ac" acSpec := h _ _ _ _ rfl
    have hCatd : rxEnv.Has "rx_catd" catdSpec := h _ _ _ _ rfl
    have hInterd : rxEnv.Has "rx_interd" interdSpec := h _ _ _ _ rfl
    have hDeriv : rxEnv.Has "rx_deriv" derivSpec := h _ _ _ _ rfl
    have hLoad : rxEnv.Has "rx_load" loadSpec := h _ _ _ _ rfl
    simp only [rxm_module, rxm_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rx_node_wp rxEnv
    · exact rx_cat_wp rxEnv hNode
    · exact rx_compl_wp rxEnv hNode
    · exact rx_star_wp rxEnv hNode
    · exact rx_ac_wp rxEnv hNode
    · exact rx_catd_wp rxEnv hAc hCat
    · exact rx_interd_wp rxEnv hAc
    · exact rx_deriv_wp rxEnv hAc hCatd hInterd hCompl
    · exact rx_load_wp rxEnv hNode hCat hAc hCompl hStar
    · exact rx_match_wp rxEnv hLoad hDeriv

/-- The verified QBE unit of the membership checker. -/
@[expose] public def rxUnit : QbeUnit := ⟨rxm_module, rxEnv, rxModule_ok⟩

/-- Certified interpreter realization of `rxUnit`, for `runExec` without native code. -/
@[expose, interp_realization] public def rxInterpReal : InterpRealization rxUnit :=
  InterpRealization.ofUnit rxUnit rfl

/-! ## 2. ABI, domain, postcondition -/

/-- `rx_match(re_ptr, re_len, str_ptr, str_len, work_ptr, work_len)` with one zeroed scratch
buffer of `W` bytes; nothing is read back. -/
@[expose] public def rxAbi (W : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[W] #[]

/-- The default length-only arena domain. -/
@[expose] public def rxDom (W : Nat) : NativeDom :=
  nativeArenaDom (rxAbi W) maxNativeArenaBytes

/-- The return code means what `matchSem` says about the two inputs. -/
@[expose] public def rxPost : NativePost := fun ins obs =>
  ∃ (_ : 1 < ins.size), matchSem ins[0] ins[1] obs.rc

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Arch-free contract of `rx_match` for every scratch size `W`. -/
public theorem rx_callSpec (W : Nat) :
    QbeCallSpec rxUnit "rx_match" (rxAbi W) (rxDom W) rxPost := by
  refine ⟨rx_match_body, ?_, ?_, fun _ h => h, ?_⟩
  · simp [rxUnit, rxm_module, rxm_fns, rx_match, nativeSig, rxAbi, NativeAbi.ofArgs]
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, rxAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : (rxAbi W).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (rxAbi W).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + W ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [rxAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, rxAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [rxAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2 = List.replicate W 0 := by
      have := hscrEq 0 (by simp [rxAbi, NativeAbi.ofArgs])
      simpa [rxAbi, NativeAbi.ofArgs] using this
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    have hl2 : b2.length = W := by rw [hb2, List.length_replicate]
    have hm' : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 b2 ⋆ LeanQbe.T.Native.arenaMem inRest) m := by
      dsimp only [LeanQbe.T.Native.arenaMem] at hm
      rw [Std.ExtHashMap.sep_emp] at hm
      simp only [bytes]
      framecalc
    refine rx_match_wp rxEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _
      ⟨b0, b1, b2, LeanQbe.T.Native.arenaMem inRest, hm', fun x hx => by
          rw [hb2] at hx; exact List.eq_of_mem_replicate hx,
        toNat_ofNat_len (n := b0.length) (by omega),
        toNat_ofNat_len (n := b1.length) (by omega),
        toNat_ofNat_len (n := b2.length) (by omega),
        by omega, by omega, by omega, fun rc m' hsem => ?_⟩
    refine ⟨#[], by simpa [rxAbi, NativeAbi.ofArgs] using ArenaReadsOuts.empty, by omega, ?_⟩
    rw [← hb0, ← hb1]
    exact hsem
  · simp at hscrLen1

/-- The membership checker as a verified native procedure with `W` bytes of scratch. -/
@[expose] public def rxProc (W : Nat) : NativeProc where
  unit := rxUnit
  fn := "rx_match"
  abi := rxAbi W
  dom := rxDom W
  post := rxPost
  spec := rx_callSpec W

/-! ## 3. What an observed run means to the kernel -/

private theorem rx_sem {W : Nat} {A B : SizedBytes} {rc : BitVec 64}
    (h : (rxProc W).post (sizedInputs #[A, B]) ⟨rc, sizedOutputs #[]⟩)
    (hA : A.len % 8 = 0) (hB : B.len % 8 = 0) (r : RE) (hok : okK r = true)
    (hcnt : fieldK A.toNat 0 = (encP r 0).1) (hbody : Nat.shiftRight A.toNat 384 = (encP r 0).2)
    (w : List Char) (hw : w.map Char.toNat = codesK B.toNat (B.len / 8)) :
    (rc = 1#64 → r.lang w) ∧ (rc = 0#64 → ¬ r.lang w) := by
  obtain ⟨_, hsem⟩ := h
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hsem
  obtain ⟨xs, hxs⟩ := SizedBytes.exists_words64 A hA
  obtain ⟨cs, hcs⟩ := SizedBytes.exists_words64 B hB
  have hw' : w.map Char.toNat = cs.map BitVec.toNat := by
    rw [hw, SizedBytes.toNat_of_bytes64 hcs, SizedBytes.len_of_bytes64 hcs, codesK_eq]
  rw [← inRE_of_encP xs A.toNat r (SizedBytes.toNat_of_bytes64 hxs) hok hcnt hbody]
  exact hsem xs cs hxs hcs w hw'

/-- **Membership from an observed run.** If `rx_match` returned `1` on the buffers `A`, `B`
(`SizedBytes` literals, as `LeanQbe.Attest.runExec` states them) and the kernel checks that `A`
holds the encoding of `r` (`okK`, `encP`: the kernel encodes `r`, it does not decode `A`) and
that `B` holds the code points of `w`, then `w` is in the language of `r`. -/
public theorem rx_lang {W : Nat} {A B : SizedBytes} {rc : BitVec 64}
    (h : (rxProc W).post (sizedInputs #[A, B]) ⟨rc, sizedOutputs #[]⟩) (hrc : rc = 1#64)
    (hA : A.len % 8 = 0) (hB : B.len % 8 = 0) (r : RE) (hok : okK r = true)
    (hcnt : fieldK A.toNat 0 = (encP r 0).1)
    (hbody : Nat.shiftRight A.toNat 384 = (encP r 0).2) (w : List Char)
    (hw : w.map Char.toNat = codesK B.toNat (B.len / 8)) : r.lang w :=
  (rx_sem h hA hB r hok hcnt hbody w hw).1 hrc

/-- **Non-membership from an observed run**: as `rx_lang`, for the return code `0`. -/
public theorem rx_not_lang {W : Nat} {A B : SizedBytes} {rc : BitVec 64}
    (h : (rxProc W).post (sizedInputs #[A, B]) ⟨rc, sizedOutputs #[]⟩) (hrc : rc = 0#64)
    (hA : A.len % 8 = 0) (hB : B.len % 8 = 0) (r : RE) (hok : okK r = true)
    (hcnt : fieldK A.toNat 0 = (encP r 0).1)
    (hbody : Nat.shiftRight A.toNat 384 = (encP r 0).2) (w : List Char)
    (hw : w.map Char.toNat = codesK B.toNat (B.len / 8)) : ¬ r.lang w :=
  (rx_sem h hA hB r hok hcnt hbody w hw).2 hrc

/-- `rx_lang` for a string `s` given by its characters `L`: the kernel checks
`String.ofList L = s` (for a literal `s` it expands `s` to exactly that term) instead of
reducing `s.toList`, which is UTF-8 decoding. -/
public theorem rx_lang_str {W : Nat} {A B : SizedBytes} {rc : BitVec 64}
    (h : (rxProc W).post (sizedInputs #[A, B]) ⟨rc, sizedOutputs #[]⟩) (hrc : rc = 1#64)
    (hA : A.len % 8 = 0) (hB : B.len % 8 = 0) (r : RE) (hok : okK r = true)
    (hcnt : fieldK A.toNat 0 = (encP r 0).1)
    (hbody : Nat.shiftRight A.toNat 384 = (encP r 0).2) (s : String)
    (L : List Char) (hs : String.ofList L = s)
    (hw : L.map Char.toNat = codesK B.toNat (B.len / 8)) : r.lang s.toList := by
  rw [← hs, String.toList_ofList]
  exact rx_lang h hrc hA hB r hok hcnt hbody L hw

/-- `rx_not_lang` for a string `s` given by its characters `L` (see `rx_lang_str`). -/
public theorem rx_not_lang_str {W : Nat} {A B : SizedBytes} {rc : BitVec 64}
    (h : (rxProc W).post (sizedInputs #[A, B]) ⟨rc, sizedOutputs #[]⟩) (hrc : rc = 0#64)
    (hA : A.len % 8 = 0) (hB : B.len % 8 = 0) (r : RE) (hok : okK r = true)
    (hcnt : fieldK A.toNat 0 = (encP r 0).1)
    (hbody : Nat.shiftRight A.toNat 384 = (encP r 0).2) (s : String)
    (L : List Char) (hs : String.ofList L = s)
    (hw : L.map Char.toNat = codesK B.toNat (B.len / 8)) : ¬ r.lang s.toList := by
  rw [← hs, String.toList_ofList]
  exact rx_not_lang h hrc hA hB r hok hcnt hbody L hw

end RegexC0
