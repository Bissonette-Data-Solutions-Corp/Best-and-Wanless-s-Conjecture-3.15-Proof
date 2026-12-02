module

public import BestWanless315

public section

namespace BestWanless

/-- Palomar uses this entry point to compare the public proof with the independent statement. -/
theorem Palomar.conjecture_3_15 {n : Nat} (L : Square n) (hL : IsLatin L) (a b c d : Fin n) :
    4 ∣ near L a c + near L b c + near L a d + near L b d := by
  exact _root_.BestWanless.conjecture_3_15 L hL a b c d

end BestWanless

/-- info: 'BestWanless.Palomar.conjecture_3_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BestWanless.Palomar.conjecture_3_15
