module

import BestWanless315

open BestWanless

/-- Check the published statement using the definitions in the proof file. -/
example {n : Nat} (L : Square n) (hL : IsLatin L) (a b c d : Fin n) :
    4 ∣ near L a c + near L b c + near L a d + near L b d :=
  conjecture_3_15 L hL a b c d

/-- info: 'BestWanless.conjecture_3_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BestWanless.conjecture_3_15
