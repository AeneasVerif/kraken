import Bench

/-!
The benchmark proper. `bench.sh` compiles `Bench.lean` and runs this file.

The quadratic rows (`getFuel`, `getWF`) are only run on small inputs: at 656 bytes `getFuel`
already takes about ten seconds.
-/

#bench 10 16 base poly polyrec dual denoteK natNaive listRec listMatch compactList compactNat
#bench 10 16 getFuel getWF
#bench 20 16 getFuel
#bench 40 16 getFuel
#bench 50 16 base poly polyrec dual denoteK natNaive listRec listMatch compactList compactNat
#bench 200 16 base poly polyrec dual denoteK natNaive listRec listMatch compactList compactNat
#bench 1000 16 base poly polyrec dual denoteK natNaive listRec listMatch compactList compactNat
#bench 1000 256 base poly polyrec denoteK
#bench 4000 16 base polyrec denoteK recsCoefLow recsMonLow

#micro 200 get str
#micro 400 get str
#micro 1000 foldl rec nat
#micro 4000 foldl rec nat
