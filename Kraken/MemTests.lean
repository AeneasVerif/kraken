module

import Kraken.Mem
meta import Kraken.Mem

private def before : Mem 8 := [0x11, 0x22, 0x33].At 0xff#8

example : (before.storeInt 0xff#8 2 0xabcd).get? 0x01#8 = before.get? 0x01#8 :=
  Mem.get?_storeInt_of_outside before _ _ _ _ (by decide)

#guard (before.storeInt 0xff#8 2 0xabcd).get? 0x00#8 == some 0xab
