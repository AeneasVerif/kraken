module

public import KrakenASL.Step

/-!
# The processor features an encoding needs

Arm's spec describes every processor the architecture allows, and which instructions a processor
runs depends on the extensions it implements. For many instruction classes the decode begins by
asking whether a feature is implemented, and raises an Undefined Instruction exception if it is
not: `LDAPR`, for example, needs FEAT_LRCPC. Kraken's AArch64 semantics give each instruction a
meaning on every processor, and do not say which features they assume (`GAPS.md`, GAP-15). This
file says it on our side, for each encoding class: `Cls.requires` lists the features a class
needs, and `FeaturesOK e σ` (`Statement.lean`) says that the processor of `σ` implements those of
`e`'s class. Soundness assumes `FeaturesOK` of the encoding it is about and of no other, so the
theorem about an instruction assumes only what its own machine code needs, and a program needs the
features of all its instructions, on one processor. Completeness does not assume it: without a
gating feature the spec raises, and completeness holds there with nothing to assume.

**No class in scope needs a feature.** Every class's decode runs on every processor
(`translate/check-features.py` checks the generated spec for a feature test before an Undefined
Instruction exception in each class in scope), so the table is empty and `FeaturesOK` holds of every
state: today the hypothesis weakens no theorem.

The table is keyed by the encoder's class, not by Kraken's mnemonic, because one mnemonic can have
classes with different needs (`LDAPR` without offset needs FEAT_LRCPC; its post-indexed class,
FEAT_LRCPC3). It is in one place so that it can later be checked against, or replaced by, a
notion of required features in Kraken itself (Kraken issue #249 adds one for x86-64).
-/

@[expose] public section

namespace KrakenASL

open Spec

/-- The features of Arm's architecture that the decode of class `c` needs: on a processor without
one of them, the class raises an Undefined Instruction exception. No class in scope needs any, so
every class falls under the catch-all. The catch-all is safe in one direction only: a class that
needs a feature but has no entry here cannot be proved (the spec raises where Kraken does not), so a
forgotten entry fails the build. An entry that names a feature the class does not need would weaken
its theorems silently; `features_needed` (`Statement.lean`, `FeaturesNeeded`) rules that out by
proving, for each entry, that on a processor without the feature the spec raises an Undefined
Instruction exception where Kraken runs on, so soundness fails there. -/
def _root_.KrakenASL.Spec.Cls.requires : Cls → List Feature
  | _ => []

end KrakenASL
