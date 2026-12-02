import EmitCommon

set_option autoImplicit false

def main (args : List String) : IO Unit :=
  EmitCommon.dispatchMain "emit_asm" "emit_asm" (args := args)
