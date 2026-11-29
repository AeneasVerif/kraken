set_option autoImplicit false

private def detectHostArch : IO String := do
  let m := (← IO.Process.output { cmd := "uname", args := #["-m"] }).stdout.trimAscii.toString
  if m == "aarch64" || m == "arm64" then pure "arm64"
  else if m == "x86_64" || m == "amd64" then pure "x64"
  else throw (IO.userError s!"unsupported host arch: {m}")

private def findScript (dir? : Option String) (name : String) : IO System.FilePath := do
  let cands := (dir?.toArray.map (System.FilePath.mk ·)) ++
    #[System.FilePath.mk "c", System.FilePath.mk "bv_decide_qbe" / "c"]
  for d in cands do
    if ← (d / name).pathExists then return d / name
  throw (IO.userError s!"cannot locate {name}")

private partial def parseArgs (arch? dir? out? : Option String) :
    List String → IO (Option String × Option String × String)
  | [] => match out? with
    | some o => pure (arch?, dir?, o)
    | none => throw (IO.userError
        "usage: emit_arisca_asm.lean [--arch x64|arm64] [--dir <c_dir>] [-o] <out.s>")
  | "--arch" :: a :: rest => parseArgs (some a) dir? out? rest
  | "--dir" :: d :: rest => parseArgs arch? (some d) out? rest
  | "-o" :: o :: rest => parseArgs arch? dir? (some o) rest
  | o :: rest =>
    if o.startsWith "-" then throw (IO.userError s!"unknown flag: {o}")
    else parseArgs arch? dir? (some o) rest

def main (args : List String) : IO Unit := do
  let (arch?, dir?, outPath) ← parseArgs none none none args
  let arch ← match arch? with
    | some a =>
      let al := a.toLower
      if al == "x64" || al == "amd64" || al == "x86_64" then pure "x64"
      else if al == "arm64" || al == "aarch64" then pure "arm64"
      else throw (IO.userError s!"unknown --arch '{a}' (expected x64 | arm64)")
    | none => detectHostArch
  let script ← findScript dir? s!"emit_arisca_asm_{arch}.lean"
  let child ← IO.Process.output { cmd := "lean", args := #["--run", script.toString, outPath] }
  if child.exitCode != 0 then
    throw (IO.userError
      s!"emit_arisca_asm ({arch}) failed (exit {child.exitCode}):\n{child.stderr}{child.stdout}")
