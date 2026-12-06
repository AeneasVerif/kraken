import EmitCommon

set_option autoImplicit false

def main (args : List String) : IO Unit :=
  EmitCommon.dispatchMain "emit_arisca_guest_obj" "emit_arisca_guest_obj"
    (allowWasm := true) (needsWasm := false) args
