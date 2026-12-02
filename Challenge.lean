module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi

public section

/-!
# Best and Wanless’s Conjecture 3.15

For a Latin square, let the count at (r,c) be the number of partial
transversals left after deleting row r and column c. The four counts at
the corners of any rectangle sum to a multiple of four, including repeated
indices. In the definition, p r = c is the unique way to extend a bijection
between the remaining rows and columns to a permutation of all indices.
-/

namespace BestWanless

/-- An order-n square with coordinates and symbols indexed by Fin n. -/
abbrev Square (n : Nat) := Fin n → Fin n → Fin n

/-- Each row and each column is injective in its symbols. -/
@[expose] def IsLatin {n : Nat} (L : Square n) : Prop :=
  (∀ r c d, L r c = L r d → c = d) ∧ (∀ c r u, L r c = L u c → r = u)

/-- Count partial transversals omitting row r and column c. -/
@[expose] def near {n : Nat} (L : Square n) (r c : Fin n) : Nat :=
  ((Finset.univ : Finset (Fin n → Fin n)).filter fun p =>
    (∀ i j, p i = p j → i = j) ∧ p r = c ∧
      (∀ i j, i ≠ r → j ≠ r → L i (p i) = L j (p j) → i = j)).card

/-- Conjecture 3.15, with no distinctness assumption on the row or column indices. -/
theorem Palomar.conjecture_3_15 {n : Nat} (L : Square n) (hL : IsLatin L) (a b c d : Fin n) :
    4 ∣ near L a c + near L b c + near L a d + near L b d := by
  sorry

end BestWanless
