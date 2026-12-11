import Lake
open Lake DSL

package «tier1_numopt_gpu» where
  moreLinkArgs := #["-ldl", "-lm"]

target numopt_vk.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "numopt_vk.o"
  let srcJob ← inputTextFile <| pkg.dir / "numopt_vk.c"
  let hdrJob ← inputTextFile <| pkg.dir / "numopt_gpu_abi.h"
  let weakArgs := #["-I", pkg.dir.toString]
  let traceArgs := #["-O3", "-std=c11", "-fPIC", "-Wall", "-Wextra", "-Werror"]
  let combinedJob ← srcJob.bindM fun srcFile =>
    hdrJob.mapM fun _ => pure srcFile
  buildO oFile combinedJob weakArgs traceArgs "cc"

target lean_numopt_gpu_shim.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "lean_numopt_gpu_shim.o"
  let srcJob ← inputTextFile <| pkg.dir / "lean_numopt_gpu_shim.c"
  let hdrJob ← inputTextFile <| pkg.dir / "numopt_gpu_abi.h"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString, "-I", pkg.dir.toString]
  let traceArgs := #["-O3", "-std=c11", "-fPIC", "-Wall", "-Wextra", "-Werror"]
  let combinedJob ← srcJob.bindM fun srcFile =>
    hdrJob.mapM fun _ => pure srcFile
  buildO oFile combinedJob weakArgs traceArgs "cc"

extern_lib libnumopt_gpu pkg := do
  let vkO ← fetch <| pkg.target ``numopt_vk.o
  let shimO ← fetch <| pkg.target ``lean_numopt_gpu_shim.o
  let name := nameToStaticLib "numopt_gpu"
  buildStaticLib (pkg.staticLibDir / name) #[vkO, shimO]
