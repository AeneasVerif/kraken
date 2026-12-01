module

public import BvDecideQbeTest.AddersBase
public import BvDecideQbeTest.AddersPrefix
public import BvDecideQbeTest.AddersHybridCsa
public meta import BvDecideQbeTest.AddersBase
public meta import BvDecideQbeTest.AddersPrefix
public meta import BvDecideQbeTest.AddersHybridCsa

/-!
# Parametric Bit-Vector Adder Circuit Library (`BvDecideQbeTest.Adders`)

Re-exports the 13 verified parametric `BitVec w` adder families across:
- `BvDecideQbeTest.AddersBase`: helpers, `specAdd`, `rcaAdd`, `claAdd`, `cselAdd`, `cskipAdd`
- `BvDecideQbeTest.AddersPrefix`: `koggeStoneAdd`, `hanCarlsonAdd`, `brentKungAdd`,
  `sklanskyAdd`, `ladnerFischerAdd`
- `BvDecideQbeTest.AddersHybridCsa`: `cselKoggeStoneAdd`, `hanCarlsonRippleAdd`,
  `brentKungSkipAdd`, and 3-operand CSA + prefix `csa{KoggeStone,BrentKung,Sklansky,HanCarlson}`
-/
