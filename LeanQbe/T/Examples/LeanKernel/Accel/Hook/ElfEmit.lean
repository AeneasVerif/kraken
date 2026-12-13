/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.AsmV2.Elf64Sound
public import LeanQbe.T.Native.Spec
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Verified ELF64 `ET_REL` Emitter for `CodeImage` (`Accel/Hook/ElfEmit`)

Target-neutral (`0` Amd64 / `0` Arm64 imports, `<= std3`) wrapper turning any `qbe_realize`
relocation-free `CodeImage` (`img.text`, `img.entries`) into a linkable ELF64 `ET_REL` object via
`LeanQbe.T.Asm.serializeElf64`:
- `.text` alignment `16`, `.rela.text` empty (`relocs := []`), non-executable `.note.GNU-stack`.
- Global defined `STT_FUNC` symbols for every `(name, off) ∈ img.entries`.
- AArch64 `$x` (at `0`) and optional `$d` (at `poolStart` when `< img.text.size`) mapping symbols.
- Direct `<= std3` embedding corollaries (`codeImageToElf64?_text_exact`,
  `codeImageToElf64?_no_relocs`, `codeImageToElf64?_entry_sym`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ElfEmit

open LeanQbe.T.Asm
open LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Native

public section

/-- Construct AArch64 `$x`/`$d` mapping symbols (empty on x86-64). -/
@[expose] def codeImageMapSyms (mach : ElfMach) (textSize : Nat)
    (poolStart? : Option Nat := none) : List ElfMapSym :=
  match mach with
  | .x86_64 => []
  | .aarch64 =>
    match poolStart? with
    | some ps =>
      if ps < textSize then
        [{ name := "$x", textOff := 0 }, { name := "$d", textOff := ps }]
      else
        [{ name := "$x", textOff := 0 }]
    | none => [{ name := "$x", textOff := 0 }]

/-- Convert one `(name, off)` entry of a `CodeImage` into a global `STT_FUNC` `ElfSymDef`. -/
@[expose] def codeImageEntrySym (e : String × Nat) : ElfSymDef :=
  { name := e.1
    textOff := e.2
    isGlobal := true
    isDefined := true
    size := 0
    isFunc := true }

/-- Build a relocation-free `Elf64Input` (`textAlign := 16`, `relocs := []`) from `img`. -/
@[expose] def codeImageToElf64Input (mach : ElfMach) (img : CodeImage)
    (poolStart? : Option Nat := none) : Elf64Input :=
  { mach := mach
    text := img.text
    textAlign := 16
    syms := img.entries.map codeImageEntrySym
    mapSyms := codeImageMapSyms mach img.text.size poolStart?
    relocs := []
    emitTextSectionSym := true }

/-- Fallible ELF64 `ET_REL` serialization of `img` via `LeanQbe.T.Asm.serializeElf64`. -/
@[expose] def codeImageToElf64? (mach : ElfMach) (img : CodeImage)
    (poolStart? : Option Nat := none) : Except String ByteArray :=
  serializeElf64 (codeImageToElf64Input mach img poolStart?)

/-- Pure ELF64 `ET_REL` serializer returning empty `ByteArray` on malformed `CodeImage`. -/
@[expose] def codeImageToElf64 (mach : ElfMach) (img : CodeImage)
    (poolStart? : Option Nat := none) : ByteArray :=
  match codeImageToElf64? mach img poolStart? with
  | .ok bs => bs
  | .error _ => ByteArray.empty

/-- Static C/C++ ABI prototypes for LeanQbe-emitted `lk_wp_hook.o` and `jit_wp_emit.o`. -/
@[expose] def lkHookAbiH : String :=
  "#ifndef LK_HOOK_ABI_H\n" ++
  "#define LK_HOOK_ABI_H\n" ++
  "#ifdef __cplusplus\nextern \"C\" {\n#endif\n" ++
  "u32 lk_ro_is_ptr(u64 o);\n" ++
  "u32 lk_ro_obj_tag(u64 o);\n" ++
  "u64 lk_ro_ctor_get(u64 o, u32 i);\n" ++
  "u32 lk_ro_mpz_valid(u64 o);\n" ++
  "u32 lk_ro_name_eq(u64 a, u64 b);\n" ++
  "u32 lk_ro_expr_is_ground(u64 o);\n" ++
  "u32 lk_ro_expr_eq(u64 a, u64 b, u64 wl);\n" ++
  "u64 lk_ro_trie_find_child(u64 arr_o, u64 target, u32 is_itree);\n" ++
  "u64 lk_ro_env_find(u64 env, u64 name, u64 path_buf, u64 path_cap);\n" ++
  "u32 lk_ro_check_pin_entry(u64 got_ci, u64 exp_ci, u32 pin_kind, u64 wl);\n" ++
  "u32 lk_ro_verify_env_pinned(u64 env, u64 pins, u64 num_pins, u64 wl);\n" ++
  "u32 lk_ro_recognize_trigger(u64 expr_o, u64 rsl_name, u64 out_trig);\n" ++
  "u32 lk_ro_sized_bytes_len(u64 o, u64 out_len);\n" ++
  "u32 lk_ro_sized_bytes_copy(u64 o, u64 dst, u64 cap, u64 out_len);\n" ++
  "u32 lk_hook_eval_ro(u64 env, u64 expr_o, u64 cfg, u64 wl, u64 sc, u64 out_st);\n" ++
  "u32 lk_ro_cinfo_is_safe_decl(u64 ci_o);\n" ++
  "u32 lk_ro_vis_contains(u64 vis, u64 vis_len, u64 nm);\n" ++
  "u32 lk_ro_vis_enqueue(u64 vis, u64 vis_cap, u64 vis_len_out, u64 nm);\n" ++
  "u32 lk_ro_enqueue_cinfo_names(u64 ci_o, u64 vis, u64 vis_cap, u64 vis_len_out);\n" ++
  "u32 lk_ro_push_cinfo_exprs(u64 ci_o, u64 stk, u64 cap, u64 sp_out);\n" ++
  "u32 lk_hook_prepare_wp_ro(u64 env, u64 expr_o, u64 cfg, u64 pg, u64 trig);\n" ++
  "u64 jitwpx64_emit(u64 mod_ptr, u64 mod_len, u64 out_ptr, u64 out_cap, " ++
  "u64 work_ptr, u64 work_cap);\n" ++
  "u64 jitwpa64_emit(u64 mod_ptr, u64 mod_len, u64 out_ptr, u64 out_cap, " ++
  "u64 work_ptr, u64 work_cap);\n" ++
  "#ifdef __cplusplus\n}\n#endif\n" ++
  "#endif\n"

/-- Serialize `img` to an ELF64 `.o` file at `path`, throwing an `IO.userError` on failure. -/
def writeCodeImageElf64 (path : System.FilePath) (mach : ElfMach) (img : CodeImage)
    (poolStart? : Option Nat := none) : IO Unit := do
  match codeImageToElf64? mach img poolStart? with
  | .ok bs => IO.FS.writeBinFile path bs
  | .error msg => throw (IO.userError s!"writeCodeImageElf64({path}): {msg}")

/-- Exact `.text` byte embedding corollary for `codeImageToElf64?`. -/
theorem codeImageToElf64?_text_exact {mach : ElfMach} {img : CodeImage}
    {poolStart? : Option Nat} {elf : ByteArray}
    (h : codeImageToElf64? mach img poolStart? = .ok elf) :
    64 + img.text.size ≤ elf.size ∧ elf.extract 64 (64 + img.text.size) = img.text :=
  serializeElf64_text_exact (codeImageToElf64Input mach img poolStart?) elf h

/-- Closed relocation-free corollary (`sh_size(.rela.text) = 0`) for `codeImageToElf64?`. -/
theorem codeImageToElf64?_no_relocs {mach : ElfMach} {img : CodeImage}
    {poolStart? : Option Nat} {elf : ByteArray}
    (h : codeImageToElf64? mach img poolStart? = .ok elf) :
    ∃ w : Elf64SoundWitness (codeImageToElf64Input mach img poolStart?) elf,
      w.shdrs[3]!.shSize = 0 := by
  obtain ⟨w, hw⟩ := serializeElf64_no_relocs (codeImageToElf64Input mach img poolStart?) elf h rfl
  exact ⟨w, hw⟩

/-- Every `(nm, off) ∈ img.entries` is emitted as a global `STT_FUNC` symbol in `.text`. -/
theorem codeImageToElf64?_entry_sym {mach : ElfMach} {img : CodeImage}
    {poolStart? : Option Nat} {elf : ByteArray}
    (h : codeImageToElf64? mach img poolStart? = .ok elf)
    {nm : String} {off : Nat} (hmem : (nm, off) ∈ img.entries) :
    ∃ (w : Elf64SoundWitness (codeImageToElf64Input mach img poolStart?) elf) (idx : Nat),
      w.symShInfo ≤ idx ∧ idx < w.symEntries.size ∧
      symBind w.symEntries[idx]!.stInfo = 1 ∧
      symType w.symEntries[idx]!.stInfo = 2 ∧
      w.symEntries[idx]!.stShndx = 1 ∧
      w.symEntries[idx]!.stValue = UInt64.ofNat off ∧
      w.symEntries[idx]!.stSize = 0 ∧
      SymEntryAt elf (w.symOff + 24 * idx) w.symEntries[idx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName nm := by
  have hsmem : codeImageEntrySym (nm, off) ∈ (codeImageToElf64Input mach img poolStart?).syms :=
    List.mem_map_of_mem hmem
  exact serializeElf64_global_func_sym (codeImageToElf64Input mach img poolStart?) elf h
    (codeImageEntrySym (nm, off)) hsmem rfl rfl rfl

end

#assert_std3 codeImageToElf64?_text_exact
#assert_std3 codeImageToElf64?_no_relocs
#assert_std3 codeImageToElf64?_entry_sym

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ElfEmit
