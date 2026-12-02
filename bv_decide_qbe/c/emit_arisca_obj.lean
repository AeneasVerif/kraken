import EmitCommon

set_option autoImplicit false

def main (args : List String) : IO Unit :=
  EmitCommon.dispatchMain "emit_arisca_obj" "emit_arisca_obj" (args := args)
