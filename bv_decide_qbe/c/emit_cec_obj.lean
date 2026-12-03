import EmitCommon

set_option autoImplicit false

def main (args : List String) : IO Unit :=
  EmitCommon.dispatchMain "emit_cec_obj" "emit_cec_obj" (args := args)
