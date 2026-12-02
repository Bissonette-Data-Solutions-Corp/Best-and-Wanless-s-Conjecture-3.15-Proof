module

public import Mathlib

/-!
# The four-corner congruence for near-transversals of Latin squares

Darcy Best and Ian M. Wanless, “Parity of transversals of Latin squares”,
Algebraic Combinatorics 3 (2020), 539–557, Conjecture 3.15. DOI 10.5802/alco.103.

The main theorem is `BestWanless.conjecture_3_15` at the end of this file.
The predicate `IsLatin` requires each row and each column to be injective.
`near L r c` counts partial transversals omitting row r and column c.

`Bridge.near_eq_cellNear` identifies the permutation count with a count of cell sets.
`Bridge.four_eq_axis` counts the four possible pairs of omitted indices by inclusion–exclusion.
`BWColors.rainbow_as_derivative` counts sets using distinct symbols in each rectangle.
Pairing complementary rectangles gives `BWRectangle.grouped_eq_quartet`.
The coefficient identity `BWQuartet.top_relation` removes the two leading terms.
The remaining terms depend on too few column variables to survive the alternating sum.
`BWRectangle.grouped_zero` and `Bridge.four_mod_zero` apply this to the original square.
-/

namespace BestWanless

public abbrev Square (n : Nat) := Fin n → Fin n → Fin n

@[expose] public def IsLatin {n : Nat} (L : Square n) : Prop :=
  (∀ r c d, L r c = L r d → c = d) ∧ (∀ c r u, L r c = L u c → r = u)

@[expose] public def near {n : Nat} (L : Square n) (r c : Fin n) : Nat :=
  ((Finset.univ : Finset (Fin n → Fin n)).filter fun p =>
    (∀ i j, p i = p j → i = j) ∧ p r = c ∧
      (∀ i j, i ≠ r → j ≠ r → L i (p i) = L j (p j) → i = j)).card

def FourCorners {n : Nat} (L : Square n) : Prop :=
  ∀ a b c d, 4 ∣ near L a c + near L a d + near L b c + near L b d

def Conjecture315 : Prop := ∀ n (L : Square n), IsLatin L → FourCorners L

theorem order_zero (L : Square 0) : FourCorners L := by
  intro a; exact Fin.elim0 a

theorem order_two : ∀ L : Square 2, IsLatin L → FourCorners L := by
  unfold IsLatin FourCorners
  decide +kernel


theorem order_one : ∀ L : Square 1, IsLatin L → FourCorners L := by
  unfold IsLatin FourCorners
  decide +kernel

def at3 {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

def third (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

def template (a b c d : Fin 3) : Square 3 :=
  at3 (at3 a b (third a b)) (at3 c d (third c d))
    (at3 (third a c) (third b d) (third (third a b) (third c d)))

private theorem thirdOf : ∀ x y z : Fin 3,
    x ≠ y → x ≠ z → y ≠ z → third x y = z := by decide

private theorem fthird (f : Fin 3 → Fin 3)
    (h : ∀ i j, f i = f j → i = j) : third (f 0) (f 1) = f 2 :=
  thirdOf _ _ _ (fun e => (by decide : (0 : Fin 3) ≠ 1) (h _ _ e))
    (fun e => (by decide : (0 : Fin 3) ≠ 2) (h _ _ e))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (h _ _ e))

private theorem asTemplate (L : Square 3) (h : IsLatin L) :
    template (L 0 0) (L 0 1) (L 1 0) (L 1 1) = L := by
  have h0 := fthird (L 0) (h.1 0)
  have h1 := fthird (L 1) (h.1 1)
  have v0 := fthird (fun r => L r 0) (h.2 0)
  have v1 := fthird (fun r => L r 1) (h.2 1)
  have v2 := fthird (fun r => L r 2) (h.2 2)
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  funext r c
  rcases cases3 r with hr | hr | hr <;> rcases cases3 c with hc | hc | hc <;>
    simp [hr, hc, template, at3, h0, h1, v0, v1, v2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem templateNear : ∀ a b c d : Fin 3,
    a ≠ b → c ≠ d → a ≠ c → b ≠ d → third a b ≠ third c d →
    ∀ r s : Fin 3, near (template a b c d) r s = 1 := by decide +kernel

theorem near_three (L : Square 3) (h : IsLatin L) (r s : Fin 3) : near L r s = 1 := by
  have neq : (0 : Fin 3) ≠ 1 := by decide
  have ht : third (L 0 0) (L 0 1) ≠ third (L 1 0) (L 1 1) := by
    rw [fthird (L 0) (h.1 0), fthird (L 1) (h.1 1)]
    exact fun e => neq (h.2 2 0 1 e)
  have hv := templateNear (L 0 0) (L 0 1) (L 1 0) (L 1 1)
    (fun e => neq (h.1 0 0 1 e)) (fun e => neq (h.1 1 0 1 e))
    (fun e => neq (h.2 0 0 1 e)) (fun e => neq (h.2 1 0 1 e)) ht r s
  simpa only [asTemplate L h] using hv

theorem order_three (L : Square 3) (h : IsLatin L) : FourCorners L := by
  intro a b c d
  simp only [near_three L h]
  decide
/-- Relabeling rows, columns and symbols preserves the count with the correspondingly relabeled holes. -/
theorem near_isotopy {n : Nat} (L M : Square n)
    (A B C : Equiv.Perm (Fin n)) (h : ∀ i j, M (A i) (B j) = C (L i j))
    (r c : Fin n) : near L r c = near M (A r) (B c) := by
  unfold near
  apply Finset.card_equiv (A.arrowCongr B)
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hp (i : Fin n) : A.arrowCongr B p (A i) = B (p i) := by simp
  constructor
  · rintro ⟨hi, hr, hs⟩
    refine ⟨?_, by simpa only [hp, B.apply_eq_iff_eq] using hr, ?_⟩
    · intro i j
      obtain ⟨i, rfl⟩ := A.surjective i
      obtain ⟨j, rfl⟩ := A.surjective j
      simpa only [hp, B.apply_eq_iff_eq, A.apply_eq_iff_eq] using hi i j
    · intro i j
      obtain ⟨i, rfl⟩ := A.surjective i
      obtain ⟨j, rfl⟩ := A.surjective j
      simpa only [hp, h, A.apply_eq_iff_eq, C.apply_eq_iff_eq, ne_eq] using hs i j
  · rintro ⟨hi, hr, hs⟩
    refine ⟨?_, by simpa only [hp, B.apply_eq_iff_eq] using hr, ?_⟩
    · intro i j
      simpa only [hp, B.apply_eq_iff_eq, A.apply_eq_iff_eq] using hi (A i) (A j)
    · intro i j
      simpa only [hp, h, A.apply_eq_iff_eq, C.apply_eq_iff_eq, ne_eq] using hs (A i) (A j)

theorem fourCorners_isotopy {n : Nat} (L M : Square n)
    (A B C : Equiv.Perm (Fin n)) (h : ∀ i j, M (A i) (B j) = C (L i j))
    (hL : FourCorners L) : FourCorners M := by
  intro a b c d
  obtain ⟨a, rfl⟩ := A.surjective a
  obtain ⟨b, rfl⟩ := A.surjective b
  obtain ⟨c, rfl⟩ := B.surjective c
  obtain ⟨d, rfl⟩ := B.surjective d
  simpa only [← near_isotopy L M A B C h] using hL a b c d

/-- The product table of a group with a chosen numbering of its elements. -/
def groupTable {n : Nat} {G : Type*} [Group G] (e : Fin n ≃ G) : Square n :=
  fun i j => e.symm (e i * e j)

theorem groupTable_near_constant {n : Nat} {G : Type*} [Group G] (e : Fin n ≃ G)
    (a b c d : Fin n) : near (groupTable e) a c = near (groupTable e) b d := by
  let l := e b * (e a)⁻¹
  let r := (e c)⁻¹ * e d
  let A := (e.trans (Equiv.mulLeft l)).trans e.symm
  let B := (e.trans (Equiv.mulRight r)).trans e.symm
  let C := ((e.trans (Equiv.mulLeft l)).trans (Equiv.mulRight r)).trans e.symm
  have h (i j : Fin n) : groupTable e (A i) (B j) = C (groupTable e i j) := by
    apply e.injective
    simp [A, B, C, groupTable, mul_assoc]
  have ha : A a = b := by apply e.injective; simp [A, l]
  have hc : B c = d := by apply e.injective; simp [B, r]
  simpa only [ha,hc] using near_isotopy (groupTable e) (groupTable e) A B C h a c

theorem groupTable_fourCorners {n : Nat} {G : Type*} [Group G] (e : Fin n ≃ G) :
    FourCorners (groupTable e) := by
  intro a b c d
  rw [← groupTable_near_constant e a a c d, ← groupTable_near_constant e a b c c,
    ← groupTable_near_constant e a b c d]
  exact ⟨near (groupTable e) a c, by omega⟩

private theorem twoOff {n : Nat} (hn : 3 ≤ n) (a : Fin n) :
    ∃ b u : Fin n, a ≠ b ∧ a ≠ u ∧ b ≠ u := by
  let p : Fin n := ⟨0, by omega⟩
  let q : Fin n := ⟨1, by omega⟩
  let r : Fin n := ⟨2, by omega⟩
  have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; change 0=1 at this; omega
  have hpr : p ≠ r := by intro h; have := congrArg Fin.val h; change 0=2 at this; omega
  have hqr : q ≠ r := by intro h; have := congrArg Fin.val h; change 1=2 at this; omega
  by_cases ha : a = p
  · subst a; exact ⟨q, r, hpq, hpr, hqr⟩
  by_cases hb : a = q
  · subst a; exact ⟨p, r, ha, hqr, hpr⟩
  exact ⟨p, q, ha, hb, hpq⟩

/-- For order at least three, genuine rectangles suffice to prove all degeneracies. -/
theorem fourCorners_of_distinct {n : Nat} (hn : 3 ≤ n) (L : Square n)
    (hd : ∀ a b c d, a ≠ b → c ≠ d →
       4 ∣ near L a c + near L a d + near L b c + near L b d) : FourCorners L := by
  intro a b c d
  by_cases hab : a = b
  · subst b
    by_cases hcd : c=d
    · subst d; exact ⟨near L a c, by omega⟩
    obtain ⟨u,v,hau,hav,huv⟩ := twoOff hn a
    have h1 := hd a u c d hau hcd
    have h2 := hd a v c d hav hcd
    have h3 := hd u v c d huv hcd
    omega
  by_cases hcd : c=d
  · subst d
    obtain ⟨u,v,hcu,hcv,huv⟩ := twoOff hn c
    have h1 := hd a b c u hab hcu
    have h2 := hd a b c v hab hcv
    have h3 := hd a b u v hab huv
    omega
  exact hd a b c d hab hcd


end BestWanless
namespace BWSieve
universe u v
variable {G : Type u} {P : Type v} {R : Type*} [Ring R]
def sieve : List G → (List G → R) → R
  | [], f => f []
  | g :: gs, f => sieve gs f - sieve gs (fun s => f (g :: s))
theorem sieve_zero (gs : List G) : sieve gs (fun _ => (0 : R)) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [sieve, ih]
theorem sieve_add (gs : List G) (f h : List G → R) :
    sieve gs (fun s => f s + h s) = sieve gs f + sieve gs h := by
  induction gs generalizing f h with
  | nil => rfl
  | cons g gs ih =>
    simp only [sieve, ih]
    abel
def inside (hit : G → Bool) (excluded : List G) : R :=
  if excluded.any hit then 0 else 1
theorem sieve_item (gs : List G) (hit : G → Bool) :
    sieve gs (inside (R := R) hit) = (if gs.all hit then 1 else 0) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases hg : hit g with
    | false =>
      have h : (fun s => inside (R := R) hit (g :: s)) = inside hit := by
        funext s; simp [inside, hg]
      simp [sieve, h, hg]
    | true =>
      have h : (fun s => inside (R := R) hit (g :: s)) = (fun _ => 0) := by
        funext s; simp [inside, hg]
      simp [sieve, h, hg, sieve_zero, ih]
def survivors (hit : P → G → Bool) : List P → List G → R
  | [], _ => 0
  | p :: ps, s => inside (hit p) s + survivors hit ps s
def covers (hit : P → G → Bool) (gs : List G) : List P → R
  | [] => 0
  | p :: ps => (if gs.all (hit p) then 1 else 0) + covers hit gs ps
theorem exact_sieve (hit : P → G → Bool) (gs : List G) (ps : List P) :
    sieve gs (survivors (R := R) hit ps) = covers hit gs ps := by
  induction ps with
  | nil => exact sieve_zero (R := R) gs
  | cons p ps ih =>
    change sieve gs (fun s => inside (R := R) (hit p) s + survivors hit ps s) =
      (if gs.all (hit p) then 1 else 0) + covers hit gs ps
    rw [sieve_add, sieve_item, ih]
end BWSieve


namespace BWSieve
variable {G R : Type*} [Ring R]
theorem sieve_smul (gs : List G) (c : R) (f : List G → R) :
    sieve gs (fun s => c * f s) = c * sieve gs f := by
  induction gs generalizing f with
  | nil => rfl
  | cons g gs ih => simp only [sieve, ih, mul_sub]

variable [DecidableEq G]
/-- A term contributes if all of its support avoids the excluded groups. -/
abbrev Term (G R : Type*) := R × Finset G
def value (p : List (Term G R)) (excl : List G) : R :=
  match p with
  | [] => 0
  | (c,t) :: q => c * inside (fun g => decide (g ∈ t)) excl + value q excl

theorem short_support (gs : List G) (hg : gs.Nodup) (t : Finset G)
    (ht : t.card < gs.length) : sieve gs (inside (R := R) (fun g => decide (g ∈ t))) = 0 := by
  rw [sieve_item]
  have h : ¬ gs.all (fun g => decide (g ∈ t)) = true := by
    intro ha
    have hs : gs.toFinset ⊆ t := by
      intro i hi
      simpa using List.all_eq_true.mp ha i (List.mem_toFinset.mp hi)
    have hc := Finset.card_le_card hs
    rw [List.toFinset_card_of_nodup hg] at hc
    omega
  simp [h]

/-- The alternating sum kills every polynomial whose terms use too few groups. -/
theorem cancel_short (gs : List G) (hg : gs.Nodup) (p : List (Term G R))
    (hp : ∀ term ∈ p, term.2.card < gs.length) : sieve gs (value p) = 0 := by
  induction p with
  | nil => exact sieve_zero gs
  | cons term p ih =>
    rcases term with ⟨c,t⟩
    change sieve gs (fun s => c * inside (fun g => decide (g ∈ t)) s + value p s) = 0
    have hst : t.card < gs.length := hp (c,t) List.mem_cons_self
    have hp' : ∀ u ∈ p, u.2.card < gs.length := by
      intro u hu
      exact hp u (List.mem_cons_of_mem _ hu)
    rw [sieve_add, sieve_smul, short_support gs hg t hst, ih hp']
    simp
end BWSieve

namespace BWQuartet
abbrev R := ZMod 4
/-- The coefficient contributed by four complementary rectangles at shift exponent k. -/
def mu (n x y : R) (k : Nat) : R :=
  ((k : R) + 1) * (0 ^ k + (-x) ^ k + (-y) ^ k + (n-x-y) ^ k)
private theorem pow_six : ∀ a : R, a^6 = a^2 := by decide +kernel
private theorem pow_period (a : R) (k : Nat) : a^(k+6) = a^(k+2) := by
  rw [pow_add, pow_add, pow_six]
private theorem mu_period (n x y : R) (k : Nat) :
    mu n x y (k+6) = mu n x y (k+2) := by
  have hc : (6 : R) = 2 := by decide
  simp only [mu, pow_period, Nat.cast_add, Nat.cast_ofNat, hc]
def powerClass : Nat → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | k+6 => powerClass (k+2)
theorem reduce_mu (n x y : R) : ∀ k, mu n x y k = mu n x y (powerClass k).val
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k+6 => (mu_period n x y k).trans (reduce_mu n x y (k+2))
def band (n x y : R) (r : Fin 6) : R :=
  if r = 0 ∨ r = 3 then 0 else
  if r = 1 ∨ r = 5 then 2*n else
  if n.val % 2 = 0 then 2*(x+y+x*y) else (r.val : R) + 1 + 2*x*y
private theorem coefficient_table : ∀ (n x y : R) (r : Fin 6),
    mu n x y r.val = band n x y r := by decide +kernel
theorem coefficients (n x y : R) (k : Nat) : mu n x y k = band n x y (powerClass k) :=
  (reduce_mu n x y k).trans (coefficient_table n x y _)
end BWQuartet

namespace BWQuartet
open Polynomial
/-- A factor for each symbol, recording how many of its cells are available. -/
noncomputable def entryProduct : List R → R[X]
  | [] => 1
  | a :: h => (X + C a) * entryProduct h
/-- Choose one cell from every symbol except one. -/
def omitOne : List R → R
  | [] => 0
  | a :: h => h.prod + a * omitOne h

theorem entry_eval (h : List R) (z : R) :
    (entryProduct h).eval z = (h.map (fun a => a+z)).prod := by
  induction h with
  | nil => simp [entryProduct]
  | cons a h ih => simp [entryProduct, ih, add_comm]

theorem omit_eq_derivative (h : List R) (z : R) :
    (entryProduct h).derivative.eval z = omitOne (h.map (fun a => a+z)) := by
  induction h with
  | nil => simp [entryProduct, omitOne]
  | cons a h ih => simp [entryProduct, omitOne, derivative_mul, entry_eval, ih, add_comm]

noncomputable def quartet (p : R[X]) (n x y : R) : R :=
   p.derivative.eval 0 + p.derivative.eval (-x) + p.derivative.eval (-y) +
     p.derivative.eval (n-x-y)

theorem quartet_sum (p : R[X]) (n x y : R) (M : Nat) (hM : p.derivative.natDegree < M) :
    quartet p n x y = ∑ k ∈ Finset.range M, p.coeff (k+1) * mu n x y k := by
  have he (a : R) : p.derivative.eval a =
      ∑ k ∈ Finset.range M, (p.coeff (k+1) * ((k:R)+1)) * a^k := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_over_range' _ (fun k => by simp) M hM]
    simp only [Polynomial.coeff_derivative]
  simp only [quartet, he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  unfold mu
  ring

theorem high_cancel : ∀ (n x y a b : R),
    2*x*y*b = 2*(n+1)*b + 2*n*a → mu n x y 1*a + (mu n x y 2 - mu n x 0 2)*b = 0 := by decide +kernel

private theorem band_affine : ∀ (n x y : R) (r : Fin 6), band n x y r =
    band n x 0 r + (band n x 1 r - band n x 0 r)*y := by decide +kernel

theorem mu_affine (n x y : R) (k : Nat) : mu n x y k =
    mu n x 0 k + (mu n x 1 k - mu n x 0 k)*y := by
  simp only [coefficients]
  exact band_affine n x y _
end BWQuartet

namespace BWSieve
variable {G R : Type*} [DecidableEq G] [CommRing R]
def wt (t : Finset G) (s : List G) : R := inside (fun g => decide (g ∈ t)) s
private theorem wt_union (t u : Finset G) (s : List G) :
    wt (R := R) (t ∪ u) s = wt t s * wt u s := by
  classical
  have hu : (∃ i ∈ s, i ∈ t ∪ u) ↔ ((∃ i ∈ s, i ∈ t) ∨ (∃ i ∈ s, i ∈ u)) := by
    simp only [Finset.mem_union]
    aesop
  simp only [wt, inside, List.any_eq_true, decide_eq_true_eq, hu]
  split_ifs <;> simp_all

def mulTerm (a b : Term G R) : Term G R := (a.1*b.1, a.2 ∪ b.2)
def convolve (p q : List (Term G R)) : List (Term G R) :=
  p.flatMap (fun a => q.map (mulTerm a))

theorem value_append (p q : List (Term G R)) (s : List G) :
    value (p++q) s = value p s + value q s := by
  induction p with
  | nil => simp [value]
  | cons u p ih => rcases u with ⟨c,t⟩; simp [value, ih, add_assoc]

private theorem value_mulTerm (a : Term G R) (q : List (Term G R)) (s : List G) :
    value (q.map (mulTerm a)) s = (a.1 * wt a.2 s) * value q s := by
  rcases a with ⟨c,t⟩
  induction q with
  | nil => simp [value]
  | cons b q ih =>
    rcases b with ⟨d,u⟩
    change c*d * wt (t∪u) s + value (q.map (mulTerm (c,t))) s =
      (c * wt t s) * (d * wt u s + value q s)
    rw [wt_union, ih]
    simp only
    ring

theorem value_convolve (p q : List (Term G R)) (s : List G) :
    value (convolve p q) s = value p s * value q s := by
  induction p with
  | nil => simp [convolve, value]
  | cons a p ih =>
    rcases a with ⟨c,t⟩
    change value (q.map (mulTerm (c,t)) ++ convolve p q) s =
      (c*wt t s + value p s)*value q s
    rw [value_append, value_mulTerm, ih]
    exact (add_mul _ _ _).symm

/-- A function on exclusions represented by monomials of support size at most d. -/
def Degree (d : Nat) (f : List G → R) : Prop :=
  ∃ p : List (Term G R), (∀ s, value p s = f s) ∧ ∀ t ∈ p, t.2.card ≤ d

theorem degree_const (d : Nat) (c : R) : Degree (G := G) d (fun _ => c) := by
  refine ⟨[(c,∅)], ?_, ?_⟩
  · intro s
    simp [value, inside]
  · intro t ht
    simp only [List.mem_singleton] at ht
    simp [ht]

theorem degree_add {d : Nat} {f g : List G → R} (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun s => f s + g s) := by
  obtain ⟨p,hp,H⟩ := hf
  obtain ⟨q,hq,K⟩ := hg
  refine ⟨p++q, fun s => by rw [value_append, hp, hq], ?_⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (H t) (K t)

theorem degree_mul {d e : Nat} {f g : List G → R} (hf : Degree d f) (hg : Degree e g) :
    Degree (d+e) (fun s => f s * g s) := by
  obtain ⟨p,hp,H⟩ := hf
  obtain ⟨q,hq,K⟩ := hg
  refine ⟨convolve p q, fun s => by rw [value_convolve, hp, hq], ?_⟩
  intro t ht
  obtain ⟨a,ha,ha'⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha'
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (H a ha) (K b hb))

theorem degree_mono {a b : Nat} {f : List G → R} (hf : Degree a f) (hab : a ≤ b) : Degree b f := by
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨p,hp,fun t ht => (h t ht).trans hab⟩

theorem degree_cancel {d : Nat} {f : List G → R} (hf : Degree d f)
    (gs : List G) (hg : gs.Nodup) (hd : d < gs.length) : sieve gs f = 0 := by
  obtain ⟨p,hp,H⟩ := hf
  rw [← funext hp]
  exact cancel_short gs hg p (fun t ht => (H t ht).trans_lt hd)
end BWSieve

namespace BWQuartet
open Polynomial BWSieve
variable {G : Type*} [DecidableEq G]

theorem entry_degree_le (h : List R) : (entryProduct h).natDegree ≤ h.length := by
  let _ : Nontrivial R := ⟨⟨0,1,by decide⟩⟩
  induction h with
  | nil => simp [entryProduct]
  | cons a h ih =>
    change ((X+C a) * entryProduct h).natDegree ≤ h.length+1
    exact natDegree_mul_le.trans (by rw [natDegree_X_add_C]; omega)

/-- The k-th coefficient uses at most length-k chosen columns in each monomial. -/
theorem coeff_degree (h : List (List G → R))
    (hh : ∀ f ∈ h, Degree 1 f) (k : Nat) :
    Degree (h.length-k) (fun s => (entryProduct (h.map (fun f => f s))).coeff k) := by
  induction h generalizing k with
  | nil => exact degree_const _ _
  | cons f h ih =>
    have hf := hh f List.mem_cons_self
    have hrest : ∀ g ∈ h, Degree 1 g := fun g hg => hh g (List.mem_cons_of_mem f hg)
    cases k with
    | zero =>
      have hm := degree_mul hf (ih hrest 0)
      simpa [entryProduct, add_mul, Nat.add_comm] using hm
    | succ k =>
      have jk := ih hrest k
      by_cases hk : k+1 ≤ h.length
      · have hm := degree_mul hf (ih hrest (k+1))
        have he : 1+(h.length-(k+1)) = h.length-k := by omega
        rw [he] at hm
        simpa [entryProduct, add_mul] using degree_add jk hm
      · have hz (s : List G) : (entryProduct (h.map (fun g => g s))).coeff (k+1) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          have hn := entry_degree_le (h.map (fun g => g s))
          simp only [List.length_map] at hn
          omega
        simpa [entryProduct, add_mul, hz] using jk
end BWQuartet

namespace BWQuartet
open Polynomial
private theorem doubleSquare : ∀ a : R, 2*a*a = 2*a := by decide +kernel
private theorem doubleSquareC (a : R) : (2 : Polynomial R) * C a * C a = 2 * C a := by
  simpa only [map_mul, map_ofNat] using congrArg (fun z : R => (C z : Polynomial R)) (doubleSquare a)
theorem double_sum_factors (l : List R) :
    2 * C l.sum * entryProduct l =
      2 * (1 + X) * ((l.length : Polynomial R) * entryProduct l - X * derivative (entryProduct l)) := by
  induction l with
  | nil => simp [entryProduct]
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, entryProduct, Nat.cast_succ, map_add,
      derivative_mul, derivative_X, derivative_C, add_zero, one_mul]
    linear_combination (X + C a) * ih + (entryProduct l) * (doubleSquareC a)
private theorem coeff_nat_mul (n : Nat) (p : Polynomial R) (k : Nat) :
    ((n : Polynomial R) * p).coeff k = (n : R) * p.coeff k := by
  rw [← map_natCast (C : R →+* Polynomial R) n, coeff_C_mul]
private theorem coeff_euler (p : Polynomial R) (k : Nat) :
    (X * derivative p).coeff k = (k : R) * p.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
theorem adjacent_coefficients (l : List R) (k : Nat) :
    2*l.sum*(entryProduct l).coeff (k+1) =
    2*((l.length : R)-((k:R)+1))*(entryProduct l).coeff (k+1) +
      2*((l.length : R)-(k:R))*(entryProduct l).coeff k := by
  let p := entryProduct l
  let q : Polynomial R := (l.length : Polynomial R)*p - X*derivative p
  have hr : (2 : Polynomial R)*(C l.sum*p) = 2*(q+X*q) := by
    dsimp only [q, p]
    linear_combination double_sum_factors l
  have h := congrArg (fun f : Polynomial R => f.coeff (k+1)) hr
  change ((2:Polynomial R)*(C l.sum*p)).coeff (k+1) = ((2:Polynomial R)*(q+X*q)).coeff (k+1) at h
  simp only [← map_ofNat (C : R →+* Polynomial R) 2, coeff_C_mul, coeff_add, coeff_X_mul] at h
  have hq (j : Nat) : q.coeff j = ((l.length:R)-(j:R))*p.coeff j := by
    simp only [q, coeff_sub, coeff_nat_mul, coeff_euler]
    ring
  rw [hq, hq, Nat.cast_succ] at h
  dsimp only [p] at h
  linear_combination h

theorem top_relation (l : List R) (x y : R) (h : l.sum = x*y) :
    2*x*y*(entryProduct l).coeff 3 =
      2*((l.length : R)+1)*(entryProduct l).coeff 3 + 2*(l.length : R)*(entryProduct l).coeff 2 := by
  have H := adjacent_coefficients l 2
  rw [h] at H
  have fourzero : (4 : R) = 0 := by decide
  linear_combination H - (2*(entryProduct l).coeff 3 + (entryProduct l).coeff 2) * fourzero
end BWQuartet

namespace BWQuartet
private theorem peel (f : Nat → R) (K : Nat) :
    (∑ i ∈ Finset.range (K+3), f i) = f 0 + f 1 + f 2 + ∑ i ∈ Finset.range K, f (i+3) := by
  induction K with
  | zero => simp [Finset.sum_range_succ]
  | succ K ih =>
    rw [show K+1+3 = (K+3)+1 by omega, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring
theorem remove_top (n x y : R) (e : Nat → R) (K : Nat)
    (h : 2*x*y*e 2 = 2*(n+1)*e 2 + 2*n*e 1) :
    (∑ k ∈ Finset.range (K+3), mu n x y k * e k) = mu n x 0 2*e 2 +
      ∑ j ∈ Finset.range K, (mu n x 0 (j+3)*e (j+3) +
        (mu n x 1 (j+3) - mu n x 0 (j+3))*(y*e (j+3))) := by
  rw [peel]
  have hc := high_cancel n x y (e 1) (e 2) h
  have hz : mu n x y 0 = 0 := by simp [mu]; decide
  rw [hz, zero_mul, zero_add]
  have ht : mu n x y 1*e 1 + mu n x y 2*e 2 = mu n x 0 2*e 2 := by
    linear_combination hc
  rw [ht]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [mu_affine n x y (j+3)]
  ring
end BWQuartet

namespace BWQuartet
section Degrees
variable {S : Type*} {D : Nat → (S → R) → Prop}
variable (dc : ∀ (d : Nat) (c : R), D d (fun _ => c))
variable (da : ∀ {d} {f g : S → R}, D d f → D d g → D d (fun t => f t + g t))
variable (dm : ∀ {d e} {f g : S → R}, D d f → D e g → D (d+e) (fun t => f t * g t))
variable (up : ∀ {a b} {f : S → R}, D a f → a ≤ b → D b f)
include dc dm in
private theorem degree_scale (c : R) {d : Nat} {f : S → R} (hf : D d f) :
    D d (fun s => c*f s) := by
  simpa only [Nat.zero_add] using dm (dc 0 c) hf
include dc da in
private theorem degree_range (d count : Nat) (f : Nat → S → R)
    (hf : ∀ j < count, D d (f j)) : D d (fun s => ∑ j ∈ Finset.range count, f j s) := by
  induction count with
  | zero => simpa using dc d 0
  | succ t ih =>
    have hprev := ih (fun j hj => hf j (by omega))
    simpa only [Finset.sum_range_succ] using da hprev (hf t (by omega))
include dc da dm up in
theorem column_degree (K : Nat) (n x : R) (y : S → R) (e : Nat → S → R)
    (hy : D 1 y) (h2 : D K (e 2))
    (hTail : ∀ j < K, D (K-(j+1)) (e (j+3)))
    (hpar : ∀ s, 2*x*y s*e 2 s = 2*(n+1)*e 2 s + 2*n*e 1 s) :
    D K (fun s => ∑ k ∈ Finset.range (K+3), mu n x (y s) k * e k s) := by
  have eq : (fun s => ∑ k ∈ Finset.range (K+3), mu n x (y s) k * e k s) =
      (fun s => mu n x 0 2 * e 2 s + ∑ j ∈ Finset.range K,
        (mu n x 0 (j+3)*e (j+3) s + (mu n x 1 (j+3) - mu n x 0 (j+3))*(y s*e (j+3) s))) := by
    funext s
    exact remove_top n x (y s) (fun k => e k s) K (hpar s)
  rw [eq]
  apply da (degree_scale dc dm _ h2)
  apply degree_range dc da
  intro j hj
  have hd := hTail j hj
  have he : D K (e (j+3)) := up hd (by omega)
  have hye : D K (fun s => y s*e (j+3) s) := up (dm hy hd) (by omega)
  exact da (degree_scale dc dm _ he) (degree_scale dc dm _ hye)
end Degrees
open BWSieve

theorem column_sieve {G : Type*} [DecidableEq G] (K : Nat) (gs : List G) (hg : gs.Nodup) (hgs : gs.length = K+1)
    (h : List (List G → R)) (hlen : h.length = K+3) (hd : ∀ f ∈ h, Degree 1 f)
    (x : R) (y : List G → R) (hy : Degree 1 y)
    (hsum : ∀ s, (h.map (fun f => f s)).sum = x*y s) :
    sieve gs (fun s => quartet (entryProduct (h.map (fun f => f s))) (h.length : R) x (y s)) = 0 := by
  let p := fun s => entryProduct (h.map (fun f => f s))
  let e := fun k s => (p s).coeff (k+1)
  have db (s : List G) : (p s).derivative.natDegree < K+3 := by
    have hb := entry_degree_le (h.map (fun f => f s))
    change (p s).natDegree ≤ (h.map (fun f => f s)).length at hb
    simp only [List.length_map, hlen] at hb
    have hder := Polynomial.natDegree_derivative_le (p s)
    omega
  have e2 : Degree K (e 2) := by
    have eq : h.length-3 = K := by omega
    rw [← eq]
    exact coeff_degree h hd 3
  have et : ∀ j < K, Degree (K-(j+1)) (e (j+3)) := by
    intro j hj
    have eq : h.length-((j+3)+1) = K-(j+1) := by omega
    rw [← eq]
    exact coeff_degree h hd ((j+3)+1)
  have ep (s : List G) : 2*x*y s*e 2 s = 2*((h.length : R)+1)*e 2 s + 2*(h.length : R)*e 1 s := by
    have hp := top_relation (h.map (fun f => f s)) x (y s) (hsum s)
    simpa only [List.length_map] using hp
  have hc := column_degree (D := Degree) degree_const (fun hf hg => degree_add hf hg)
    (fun hf hg => degree_mul hf hg) (fun hf hab => degree_mono hf hab)
    K (h.length : R) x y e hy e2 et ep
  have eq : (fun s => quartet (p s) (h.length : R) x (y s)) =
      (fun s => ∑ k ∈ Finset.range (K+3), mu (h.length : R) x (y s) k * e k s) := by
    funext s
    rw [quartet_sum (p s) (h.length : R) x (y s) (K+3) (db s)]
    apply Finset.sum_congr rfl
    intro k hk
    exact mul_comm _ _
  change sieve gs (fun s => quartet (p s) (h.length : R) x (y s)) = 0
  rw [eq]
  exact degree_cancel hc gs hg (by omega)
end BWQuartet

namespace BWRectangle
open BestWanless BWQuartet
variable {n : Nat} (L : Square n)
def tone (s r c : Fin n) : R := if L r c = s then 1 else 0
def mass (X Y : Finset (Fin n)) (s : Fin n) : R :=
  ∑ r ∈ X, ∑ c ∈ Y, tone L s r c

private theorem sum_one {f : Fin n → Fin n} (hf : Function.Injective f) (s : Fin n) :
    (∑ i, (if f i = s then (1 : R) else 0)) = 1 := by
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective hf s
  simp only [← hk, hf.eq_iff]
  simp

theorem whole_rows (h : IsLatin L) (X : Finset (Fin n)) (s : Fin n) :
    mass L X Finset.univ s = (X.card : R) := by
  simp only [mass, tone, sum_one (fun i j => h.1 _ i j)]
  simp

theorem whole_cols (h : IsLatin L) (Y : Finset (Fin n)) (s : Fin n) :
    mass L Finset.univ Y s = (Y.card : R) := by
  rw [mass, Finset.sum_comm]
  simp only [tone, sum_one (fun i j => h.2 _ i j)]
  simp

theorem complement_cols (h : IsLatin L) (X Y : Finset (Fin n)) (s : Fin n) :
    mass L X Yᶜ s = (X.card:R) - mass L X Y s := by
  apply eq_sub_iff_add_eq.mpr
  rw [← whole_rows L h X s]
  simp only [mass, ← Finset.sum_add_distrib, Finset.sum_compl_add_sum]

theorem complement_rows (h : IsLatin L) (X Y : Finset (Fin n)) (s : Fin n) :
    mass L Xᶜ Y s = (Y.card:R) - mass L X Y s := by
  apply eq_sub_iff_add_eq.mpr
  rw [← whole_cols L h Y s]
  simp only [mass, Finset.sum_compl_add_sum]

theorem complement_both (h : IsLatin L) (X Y : Finset (Fin n)) (s : Fin n) :
    mass L Xᶜ Yᶜ s = (n:R) - (X.card:R) - (Y.card:R) + mass L X Y s := by
  rw [complement_cols L h, complement_rows L h]
  have hx : ((Xᶜ.card : Nat) : R) + (X.card : R) = n := by
    rw [← Nat.cast_add, show Xᶜ.card + X.card = n by simp]
  linear_combination hx
end BWRectangle
namespace BWRectangle
open BestWanless BWQuartet
variable {n : Nat} (L : Square n)
def columnWeight (X : Finset (Fin n)) (c s : Fin n) : R := ∑ r ∈ X, tone L s r c
theorem mass_columns (X Y : Finset (Fin n)) (s : Fin n) :
    mass L X Y s = ∑ c ∈ Y, columnWeight L X c s := Finset.sum_comm
theorem mass_insert (X Y : Finset (Fin n)) (c s : Fin n) (hc : c ∉ Y) :
    mass L X (insert c Y) s = columnWeight L X c s + mass L X Y s := by
  rw [mass_columns, Finset.sum_insert hc, mass_columns]
theorem total_symbols (X Y : Finset (Fin n)) :
    (∑ s : Fin n, mass L X Y s) = (X.card : R) * Y.card := by
  calc
    _ = ∑ r ∈ X, ∑ s : Fin n, ∑ c ∈ Y, tone L s r c := Finset.sum_comm
    _ = ∑ r ∈ X, ∑ c ∈ Y, ∑ s : Fin n, tone L s r c := by
      apply Finset.sum_congr rfl
      intro r hr
      exact Finset.sum_comm
    _ = _ := by simp [tone]
def symbolCells (X Y : Finset (Fin n)) (s : Fin n) :=
  (X ×ˢ Y).filter (fun p => L p.1 p.2 = s)
theorem mass_eq_card (X Y : Finset (Fin n)) (s : Fin n) :
    mass L X Y s = ((symbolCells L X Y s).card : R) := by
  unfold mass symbolCells
  rw [← Finset.sum_product X Y (fun p => tone L s p.1 p.2)]
  exact Finset.sum_boole _ _
theorem outside_linear {G : Type*} [DecidableEq G] (U : Finset G) (w : G → R) (e : List G) :
    (∑ g ∈ U \ e.toFinset, w g) = ∑ g ∈ U, w g * (if g ∈ e then 0 else 1) := by
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g hg
  by_cases h : g ∈ e <;> simp [h]
theorem mass_excluding (X U : Finset (Fin n)) (s : Fin n) (e : List (Fin n)) :
    mass L X (U \ e.toFinset) s = ∑ c ∈ U, columnWeight L X c s * (if c ∈ e then 0 else 1) := by
  rw [mass_columns, outside_linear]
theorem card_excluding {G : Type*} [DecidableEq G] (U : Finset G) (e : List G) :
    ((U \ e.toFinset).card : R) = ∑ c ∈ U, (1 : R) * (if c ∈ e then 0 else 1) := by
  rw [← outside_linear U (fun _ => 1) e]
  simp
private theorem product_of_list (l : List R) :
    entryProduct l = (l.map (fun a => Polynomial.X + Polynomial.C a)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [entryProduct, ih]
theorem entryProduct_univ {I : Type*} [Fintype I] (h : I → R) :
    entryProduct ((Finset.univ : Finset I).toList.map h) =
      ∏ i : I, (Polynomial.X + Polynomial.C (h i)) := by
  classical
  rw [product_of_list, List.map_map]
  exact Finset.prod_map_toList Finset.univ _
end BWRectangle

namespace Bridge
open BestWanless

theorem coversPair_iff {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (s : Finset α)
    (hc : s.card ≤ Fintype.card α - 1) :
    ((∀ i, i ≠ a → i ≠ b → i ∈ s) ∧ (a ∈ s ∨ b ∈ s)) ↔
      s = Finset.univ.erase a ∨ s = Finset.univ.erase b := by
  classical
  have left (x y : α) (hxy : x ≠ y)
      (h : ∀ i, i ≠ x → i ≠ y → i ∈ s) (hy : y ∈ s) :
      s = Finset.univ.erase x := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      have hix := (Finset.mem_erase.mp hi).1
      by_cases hiy : i = y
      · simpa [hiy] using hy
      · exact h i hix hiy
    · simpa using hc
  constructor
  · rintro ⟨h, ha | hb⟩
    · exact Or.inr (left b a hab.symm (fun i x y => h i y x) ha)
    · exact Or.inl (left a b hab h hb)
  · rintro (rfl | rfl) <;> simp [hab, Ne.symm hab]
    aesop

abbrev Cell (n : ℕ) := Fin n × Fin n
def graphAt {n : ℕ} (r : Fin n) (p : Fin n → Fin n) : Finset (Cell n) :=
  (Finset.univ.erase r).image fun i => (i, p i)

@[simp] theorem mem_graphAt {n : ℕ} {r i j : Fin n} {p : Fin n → Fin n} :
    (i,j) ∈ graphAt r p ↔ i ≠ r ∧ p i = j := by simp [graphAt]

def rowSet {n : ℕ} (s : Finset (Cell n)) := s.image Prod.fst
def colSet {n : ℕ} (s : Finset (Cell n)) := s.image Prod.snd
def symSet {n : ℕ} (L : Square n) (s : Finset (Cell n)) := s.image (fun v => L v.1 v.2)

@[simp] theorem rows_graphAt {n : ℕ} (r : Fin n) (p : Fin n → Fin n) :
    rowSet (graphAt r p) = Finset.univ.erase r := by
  ext i
  simp [rowSet, graphAt]

@[simp] theorem card_graphAt {n : ℕ} (r : Fin n) (p : Fin n → Fin n) :
    (graphAt r p).card = n-1 := by
  rw [graphAt, Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
  simp

@[simp] theorem mem_rowSet {n : ℕ} {s : Finset (Cell n)} {i : Fin n} :
    i ∈ rowSet s ↔ ∃ j, (i,j) ∈ s := by simp [rowSet, Finset.mem_image]
@[simp] theorem mem_colSet {n : ℕ} {s : Finset (Cell n)} {j : Fin n} :
    j ∈ colSet s ↔ ∃ i, (i,j) ∈ s := by simp [colSet, Finset.mem_image]

theorem cols_graphAt {n : ℕ} (r : Fin n) {p : Fin n → Fin n} (hp : Function.Injective p) :
    colSet (graphAt r p) = Finset.univ.erase (p r) := by
  ext j
  simp only [mem_colSet, mem_graphAt, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨i, hi, rfl⟩ e
    exact hi (hp e)
  · intro h
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hp j
    exact ⟨i, fun e => h (hi.symm.trans (congrArg p e)), hi⟩

def GoodCell {n : ℕ} (L : Square n) (r c : Fin n) (s : Finset (Cell n)) : Prop :=
  s.card = n-1 ∧ rowSet s = Finset.univ.erase r ∧ colSet s = Finset.univ.erase c ∧
    Set.InjOn (fun v : Cell n => L v.1 v.2) (s : Set (Cell n))

noncomputable def cellNear {n : ℕ} (L : Square n) (r c : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (GoodCell L r c)).card

private theorem good_graph {n : ℕ} (L : Square n) (r c : Fin n) (p : Fin n → Fin n)
    (hp : Function.Injective p) (hr : p r = c)
    (hs : ∀ i j, i ≠ r → j ≠ r → L i (p i) = L j (p j) → i = j) :
    GoodCell L r c (graphAt r p) := by
  refine ⟨card_graphAt r p, rows_graphAt r p, hr ▸ cols_graphAt r hp, ?_⟩
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
  obtain ⟨hir, hx'⟩ := mem_graphAt.mp hx
  obtain ⟨hjr, hy'⟩ := mem_graphAt.mp hy
  subst x; subst y
  exact Prod.ext (hs i j hir hjr eq) (congrArg p (hs i j hir hjr eq))

private theorem reconstruct {n : ℕ} (L : Square n) (r c : Fin n) (s : Finset (Cell n))
    (hs : GoodCell L r c s) : ∃ p : Fin n → Fin n,
    ((∀ i j, p i = p j → i=j) ∧ p r=c ∧
    (∀ i j, i ≠ r → j ≠ r → L i (p i) = L j (p j) → i=j)) ∧ graphAt r p=s := by
  classical
  obtain ⟨hsize, hrow, hcol, hsym⟩ := hs
  have hri : Set.InjOn Prod.fst (s : Set (Cell n)) := by
    apply Finset.card_image_iff.mp
    change (rowSet s).card = s.card
    rw [hrow, hsize]
    simp
  have hci : Set.InjOn Prod.snd (s : Set (Cell n)) := by
    apply Finset.card_image_iff.mp
    change (colSet s).card = s.card
    rw [hcol, hsize]
    simp
  have chooseCol (i : Fin n) (hi : i ≠ r) : ∃ j, (i,j) ∈ s := by
    apply mem_rowSet.mp
    rw [hrow]
    simp [hi]
  let p (i : Fin n) := if hi : i=r then c else Classical.choose (chooseCol i hi)
  have hpr : p r = c := by simp [p]
  have hpi (i : Fin n) (hi : i≠r) : (i,p i)∈s := by
    simpa [p,hi] using (chooseCol i hi).choose_spec
  have hpc (i : Fin n) (hi : i≠r) : p i ≠ c := by
    intro he
    have hm : p i ∈ colSet s := mem_colSet.mpr ⟨i, hpi i hi⟩
    rw [he,hcol] at hm
    simp at hm
  refine ⟨p, ⟨?_,hpr,?_⟩,?_⟩
  · intro i j e
    by_cases hi : i=r
    · subst i
      by_contra hj
      exact hpc j (Ne.symm hj) (e.symm.trans hpr)
    · by_cases hj : j=r
      · subst j
        exact (hpc i hi (e.trans hpr)).elim
      · exact congrArg Prod.fst (hci (hpi i hi) (hpi j hj) e)
  · intro i j hi hj eq
    exact congrArg Prod.fst (hsym (hpi i hi) (hpi j hj) eq)
  · ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨hi,he⟩ := mem_graphAt.mp h
      exact he ▸ hpi i hi
    · intro h
      have hm : i ∈ rowSet s := mem_rowSet.mpr ⟨j,h⟩
      rw [hrow] at hm
      have hi := (Finset.mem_erase.mp hm).1
      exact mem_graphAt.mpr ⟨hi,congrArg Prod.snd (hri (hpi i hi) h rfl)⟩

theorem near_eq_cellNear {n : ℕ} (L : Square n) (r c : Fin n) : near L r c = cellNear L r c := by
  classical
  unfold near cellNear
  apply Finset.card_bij (fun p _ => graphAt r p)
  · intro p hp
    obtain ⟨hi,hr,hs⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good_graph L r c p (by intro i j e; exact hi i j e) hr hs⟩
  · intro p hp q hq eg
    have hpr := (Finset.mem_filter.mp hp).2.2.1
    have hqr := (Finset.mem_filter.mp hq).2.2.1
    funext i
    by_cases h : i=r
    · simpa [h] using hpr.trans hqr.symm
    · have hmem : (i,p i) ∈ graphAt r q := eg ▸ mem_graphAt.mpr ⟨h,rfl⟩
      exact (mem_graphAt.mp hmem).2.symm
  · intro s hs
    obtain ⟨p,hp,he⟩ := reconstruct L r c s (Finset.mem_filter.mp hs).2
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,he⟩

def PairCover {α : Type*} [DecidableEq α] (a b : α) (s : Finset α) : Prop :=
  (∀ i, i ≠ a → i ≠ b → i ∈ s) ∧ (a ∈ s ∨ b ∈ s)

def Eligible {n : ℕ} (L : Square n) (s : Finset (Cell n)) : Prop :=
  s.card = n-1 ∧ Set.InjOn (fun v : Cell n => L v.1 v.2) (s : Set (Cell n))

def FourGood {n : ℕ} (L : Square n) (a b c d : Fin n) (s : Finset (Cell n)) : Prop :=
  Eligible L s ∧ PairCover a b (rowSet s) ∧ PairCover c d (colSet s)

theorem erase_ne_erase {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (h : a ≠ b) :
    (Finset.univ.erase a : Finset α) ≠ Finset.univ.erase b := by
  intro he
  have hm : a ∈ (Finset.univ.erase b : Finset α) := by simp [h]
  rw [←he] at hm
  simp at hm

private theorem splitIndicators (A B C D E : Prop) [Decidable A] [Decidable B]
    [Decidable C] [Decidable D] [Decidable E] (hr : ¬(A ∧ B)) (hc : ¬(C ∧ D)) :
    (if A ∧ C ∧ E then 1 else 0 : ℕ) + (if A ∧ D ∧ E then 1 else 0) +
      (if B ∧ C ∧ E then 1 else 0) + (if B ∧ D ∧ E then 1 else 0) =
      (if E ∧ (A ∨ B) ∧ (C ∨ D) then 1 else 0) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
    by_cases e : E <;> simp_all

open scoped Classical in
theorem four_eq_cover_card {n : ℕ} (L : Square n) (a b c d : Fin n)
    (hab : a ≠ b) (hcd : c ≠ d) :
    near L a c + near L a d + near L b c + near L b d =
      (Finset.univ.filter (FourGood L a b c d) : Finset (Finset (Cell n))).card := by
  classical
  simp only [near_eq_cellNear,cellNear,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.card = n-1
  · have hrs : (rowSet s).card ≤ Fintype.card (Fin n) - 1 := by
      rw [Fintype.card_fin,←hs]
      unfold rowSet
      apply Finset.card_image_le
    have hcs : (colSet s).card ≤ Fintype.card (Fin n) - 1 := by
      rw [Fintype.card_fin,←hs]
      unfold colSet
      apply Finset.card_image_le
    have hr : ¬(rowSet s = Finset.univ.erase a ∧ rowSet s = Finset.univ.erase b) :=
      fun h => erase_ne_erase hab (h.1.symm.trans h.2)
    have hc : ¬(colSet s = Finset.univ.erase c ∧ colSet s = Finset.univ.erase d) :=
      fun h => erase_ne_erase hcd (h.1.symm.trans h.2)
    simp only [GoodCell, FourGood, Eligible, hs, true_and, PairCover,
      coversPair_iff a b hab _ hrs, coversPair_iff c d hcd _ hcs]
    exact splitIndicators _ _ _ _ _ hr hc
  · simp [GoodCell, FourGood, Eligible, hs]

section Axes
variable {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
def ordinary (a b : A) : Finset A := (Finset.univ.erase a).erase b
noncomputable def axis (a b : A) (f : Finset A → R) : R :=
  let gs := (ordinary a b).toList
  BWSieve.sieve gs fun x => f ((gs.toFinset \ x.toFinset) ∪ {a,b}) - f (gs.toFinset \ x.toFinset)

private theorem sc_sieve {G : Type*} (gs : List G) (z : R) (f : List G → R) :
    BWSieve.sieve gs (fun x => z*f x) = z*BWSieve.sieve gs f := by
  induction gs generalizing f with
  | nil => rfl
  | cons g gs ih => simp only [BWSieve.sieve, ih, mul_sub]

open scoped Classical in
theorem axis_indicator (a b : A) (T : Finset A) (k : R) :
    axis a b (fun Y => if T ⊆ Y then k else 0) =
      (if PairCover a b T then k else 0) := by
  classical
  let hit (i : A) := decide (i ∈ ordinary a b ∧ i ∈ T)
  have big (xs : List A) : T ⊆ (ordinary a b \ xs.toFinset) ∪ {a,b} ↔ ¬xs.any hit = true := by
    rw [List.any_eq_true]
    constructor
    · rintro h ⟨i,hxs,hi⟩
      have hh : i ∈ ordinary a b ∧ i ∈ T := of_decide_eq_true hi
      rcases Finset.mem_union.mp (h hh.2) with hm | hm
      · exact (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr hxs)
      · have ho := hh.1
        simp [ordinary] at ho
        simp at hm
        aesop
    · intro h i hi
      by_cases ho : i ∈ ordinary a b
      · apply Finset.mem_union_left
        apply Finset.mem_sdiff.mpr
        exact ⟨ho,fun hx => h ⟨i,List.mem_toFinset.mp hx,by simp [hit,ho,hi]⟩⟩
      · apply Finset.mem_union_right
        simp [ordinary] at ho
        simp
        by_cases he : i=b
        · exact Or.inr he
        · exact Or.inl (ho he)
  have allhit : (ordinary a b).toList.all hit = true ↔ ∀ i, i ≠ a → i ≠ b → i ∈ T := by
    simp only [List.all_eq_true,Finset.mem_toList,hit,decide_eq_true_eq]
    constructor
    · intro h i ha hb
      exact (h i (by simp [ordinary,ha,hb])).2
    · intro h i hi
      have h' : i≠b ∧ i≠a := by simpa [ordinary] using hi
      exact ⟨hi,h i h'.2 h'.1⟩
  by_cases hp : a ∈ T ∨ b ∈ T
  · have small (xs : List A) : ¬T ⊆ ordinary a b \ xs.toFinset := by
      intro h
      rcases hp with ha | hb
      · have hm := (Finset.mem_sdiff.mp (h ha)).1
        simp [ordinary] at hm
      · have hm := (Finset.mem_sdiff.mp (h hb)).1
        simp [ordinary] at hm
    unfold axis
    simp only [Finset.toList_toFinset]
    have point : (fun x : List A => (if T ⊆ (ordinary a b \ x.toFinset) ∪ {a,b} then k else 0) -
        (if T ⊆ ordinary a b \ x.toFinset then k else 0)) =
        (fun x => k*BWSieve.inside (R := R) hit x) := by
      funext x
      by_cases hx : x.any hit = true
      · rw [ite_eq_right (fun h => (big x).mp h hx), ite_eq_right (small x)]
        simp [BWSieve.inside,hx]
      · rw [ite_eq_left ((big x).mpr hx), ite_eq_right (small x)]
        simp [BWSieve.inside,hx]
    rw [point,sc_sieve,BWSieve.sieve_item]
    by_cases h : ∀ i, i≠a → i≠b → i∈T
    · rw [ite_eq_left (allhit.mpr h),ite_eq_left (show PairCover a b T from ⟨h,hp⟩),mul_one]
    · rw [ite_eq_right (fun e => h (allhit.mp e)),ite_eq_right (fun e : PairCover a b T => h e.1),mul_zero]
  · have equal (xs : List A) : T ⊆ (ordinary a b \ xs.toFinset) ∪ {a,b} ↔ T ⊆ ordinary a b \ xs.toFinset := by
      constructor
      · intro h i hi
        rcases Finset.mem_union.mp (h hi) with hm | hm
        · exact hm
        · simp at hm
          rcases hm with rfl | rfl
          · exact (hp (Or.inl hi)).elim
          · exact (hp (Or.inr hi)).elim
      · exact fun h => h.trans Finset.subset_union_left
    unfold axis
    simp only [Finset.toList_toFinset, equal, sub_self]
    rw [BWSieve.sieve_zero,ite_eq_right (fun h : PairCover a b T => hp h.2)]
end Axes

section Rectangle
variable {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
private theorem sieve_fin_sum {G P : Type*} [DecidableEq P] (gs : List G)
    (U : Finset P) (f : P → List G → R) :
    BWSieve.sieve gs (fun e => ∑ p ∈ U, f p e) = ∑ p ∈ U, BWSieve.sieve gs (f p) := by
  induction U using Finset.induction with
  | empty => simp [BWSieve.sieve_zero]
  | insert p U hu ih => simp only [Finset.sum_insert hu,BWSieve.sieve_add,ih]

theorem axis_sum {P : Type*} [DecidableEq P] (a b : A) (U : Finset P)
    (f : P → Finset A → R) :
    axis a b (fun X => ∑ p ∈ U, f p X) = ∑ p ∈ U, axis a b (f p) := by
  unfold axis
  simp only [←Finset.sum_sub_distrib,sieve_fin_sum]

@[simp] theorem axis_zero (a b : A) : axis a b (fun _ => (0:R)) = 0 := by
  simp [axis,BWSieve.sieve_zero]

theorem subset_rect_iff {n : ℕ} (s : Finset (Cell n)) (X Y : Finset (Fin n)) :
    s ⊆ X.product Y ↔ rowSet s ⊆ X ∧ colSet s ⊆ Y := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨j,hj⟩ := mem_rowSet.mp hi
      exact (Finset.mem_product.mp (h hj)).1
    · intro j hj
      obtain ⟨i,hi⟩ := mem_colSet.mp hj
      exact (Finset.mem_product.mp (h hi)).2
  · rintro ⟨hr,hc⟩ ⟨i,j⟩ h
    exact Finset.mem_product.mpr ⟨hr (mem_rowSet.mpr ⟨j,h⟩),hc (mem_colSet.mpr ⟨i,h⟩)⟩

noncomputable def candidates {n : ℕ} (L : Square n) : Finset (Finset (Cell n)) := by
  classical exact Finset.univ.filter (Eligible L)

open scoped Classical in
noncomputable def rectN {n : ℕ} (L : Square n) (X Y : Finset (Fin n)) : ℕ :=
  ((X.product Y).powerset.filter (Eligible L)).card

open scoped Classical in
theorem rect_expansion {n : ℕ} (L : Square n) (X Y : Finset (Fin n)) :
    (rectN L X Y : R) = ∑ s ∈ candidates L,
      if rowSet s ⊆ X then (if colSet s ⊆ Y then 1 else 0) else 0 := by
  classical
  have hset : (X.product Y).powerset.filter (Eligible L) =
      (candidates L).filter (fun s => s ⊆ X.product Y) := by
    ext s
    simp [candidates,and_comm]
  rw [rectN,hset,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [subset_rect_iff s X Y]
  by_cases h : rowSet s ⊆ X <;> by_cases h' : colSet s ⊆ Y <;> simp [h,h']

open scoped Classical in
private theorem four_expansion {n : ℕ} (L : Square n) (a b c d : Fin n) :
    ((Finset.univ.filter (FourGood L a b c d)).card : R) = ∑ s ∈ candidates L,
      if PairCover a b (rowSet s) then (if PairCover c d (colSet s) then 1 else 0) else 0 := by
  classical
  have hset : Finset.univ.filter (FourGood L a b c d) = (candidates L).filter
      (fun s => PairCover a b (rowSet s) ∧ PairCover c d (colSet s)) := by
    ext s
    simp [candidates,FourGood]
  rw [hset,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : PairCover a b (rowSet s) <;> by_cases hc : PairCover c d (colSet s) <;> simp [hr,hc]

theorem four_eq_axis {n : ℕ} (L : Square n) (a b c d : Fin n) (hab : a≠b) (hcd : c≠d) :
    ((near L a c + near L a d + near L b c + near L b d : ℕ) : R) =
      axis a b (fun X => axis c d (fun Y => (rectN L X Y : R))) := by
  classical
  have inner (X : Finset (Fin n)) : axis c d (fun Y => (rectN L X Y : R)) =
      ∑ s ∈ candidates L, if rowSet s ⊆ X then (if PairCover c d (colSet s) then 1 else 0) else 0 := by
    rw [show (fun Y => (rectN L X Y : R)) = _ from funext (rect_expansion L X),axis_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hr : rowSet s ⊆ X
    · simp only [hr,ite_true,axis_indicator]
    · simp [hr]
  rw [four_eq_cover_card L a b c d hab hcd, four_expansion,
    show (fun X => axis c d (fun Y => (rectN L X Y : R))) = _ from funext inner,
    axis_sum]
  simp only [axis_indicator]
end Rectangle

end Bridge

namespace BWColors
variable {U V : Type*} [DecidableEq U] [Fintype V] [DecidableEq V]

abbrev choices (W : Finset U) (f : U → V) (z : V) :=
  (q : ↥(Finset.univ.erase z)) → ↥(W.filter fun u => f u = q.val)

omit [DecidableEq U] in
private theorem pick_color (W : Finset U) (f : U → V) (z : V)
    (p : choices W f z) (q : ↥(Finset.univ.erase z)) : f (p q).val = q.val :=
  (Finset.mem_filter.mp (p q).property).2

private def chosen (W : Finset U) (f : U → V) {z : V} (p : choices W f z) : Finset U :=
  Finset.univ.image fun q => (p q).val

private theorem chosen_image (W : Finset U) (f : U → V) (z : V) (p : choices W f z) :
    (chosen W f p).image f = Finset.univ.erase z := by
  ext q
  constructor
  · intro hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    simpa only [pick_color] using v.property
  · intro hq
    let a : ↥(Finset.univ.erase z) := ⟨q,hq⟩
    exact Finset.mem_image.mpr ⟨(p a).val, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
      pick_color W f z p a⟩

private theorem chosen_inj (W : Finset U) (f : U → V) (z : V) (p : choices W f z) :
    Set.InjOn f (chosen W f p : Set U) := by
  intro u hu v hv huv
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hv
  have hab : a = b := Subtype.ext (by simpa only [pick_color] using huv)
  cases hab
  rfl

private theorem chosen_subset (W : Finset U) (f : U → V) (z : V) (p : choices W f z) :
    chosen W f p ⊆ W := by
  intro u hu
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hu
  exact (Finset.mem_filter.mp (p q).property).1

noncomputable def good (W : Finset U) (f : U → V) : Finset (Finset U) := by
  classical
  exact W.powerset.filter fun s => s.card = Fintype.card V - 1 ∧ Set.InjOn f (s : Set U)

omit [DecidableEq U] in
@[simp] private theorem mem_good (W : Finset U) (f : U → V) (s : Finset U) :
    s ∈ good W f ↔ s ⊆ W ∧ s.card = Fintype.card V - 1 ∧ Set.InjOn f (s : Set U) := by
  classical
  simp [good]

private def pack (W : Finset U) (f : U → V) (w : (z : V) × choices W f z) : ↥(good W f) :=
  ⟨chosen W f w.2, (mem_good _ _ _).mpr ⟨chosen_subset _ _ _ _, by
     have hc := congrArg Finset.card (chosen_image W f w.1 w.2)
     rwa [Finset.card_image_of_injOn (chosen_inj _ _ _ _),
       Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc,
    chosen_inj _ _ _ _⟩⟩

private theorem pack_injective (W : Finset U) (f : U → V) : Function.Injective (pack W f) := by
  rintro ⟨z,p⟩ ⟨z',p'⟩ he
  have hs : chosen W f p = chosen W f p' := congrArg Subtype.val he
  have hmiss : Finset.univ.erase z = Finset.univ.erase z' := by
    rw [← chosen_image W f z p, ← chosen_image W f z' p', hs]
  have hz : z = z' := by
    by_contra hn
    have hzmem : z ∈ Finset.univ.erase z' := by simp [hn]
    rw [← hmiss] at hzmem
    simp at hzmem
  subst z'
  have hp : p = p' := by
    funext q
    apply Subtype.ext
    apply chosen_inj W f z p'
    · change (p q).val ∈ chosen W f p'
      rw [← hs]
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    · exact (pick_color W f z p q).trans (pick_color W f z p' q).symm
  subst p'
  rfl

private theorem pack_surjective (W : Finset U) (f : U → V) (hn : 0 < Fintype.card V) :
    Function.Surjective (pack W f) := by
  classical
  rintro ⟨s, hs⟩
  obtain ⟨hW,hc,hi⟩ := (mem_good _ _ _).mp hs
  have hone : (s.image f)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injOn hi, hc]
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hone
  have him (q : V) : q ∈ s.image f ↔ q ∈ Finset.univ.erase z := by
    have hu := Finset.ext_iff.mp hz q
    simp only [Finset.mem_compl, Finset.mem_singleton] at hu
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have avail (q : ↥(Finset.univ.erase z)) : ∃ u ∈ s, f u=q.val :=
    Finset.mem_image.mp ((him _).mpr q.property)
  choose w hw hf using avail
  let p : choices W f z := fun q => ⟨w q, Finset.mem_filter.mpr ⟨hW (hw q), hf q⟩⟩
  refine ⟨⟨z,p⟩, Subtype.ext ?_⟩
  change chosen W f p = s
  ext u
  constructor
  · intro hu
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hu
    exact hw q
  · intro hu
    let q : ↥(Finset.univ.erase z) := ⟨f u, (him _).mp (Finset.mem_image_of_mem f hu)⟩
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hi (hw q) hu (hf q)⟩

/-- The number of rainbow subsets missing one color, for arbitrary allowed cells. -/
theorem rainbow_count (W : Finset U) (f : U → V) (hn : 0 < Fintype.card V) :
    (good W f).card = ∑ z : V, ∏ q ∈ Finset.univ.erase z, (W.filter fun u => f u=q).card := by
  classical
  calc
    (good W f).card = Fintype.card ↥(good W f) := (Fintype.card_coe _).symm
    _ = Fintype.card ((z : V) × choices W f z) :=
      Fintype.card_congr (Equiv.ofBijective (pack W f)
        ⟨pack_injective W f, pack_surjective W f hn⟩).symm
    _ = _ := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro z _
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe]
      exact Finset.prod_finset_coe (fun q : V => (W.filter fun u => f u = q).card) (Finset.univ.erase z)

/-- A formal product-rule expression for the same count, valid in any commutative semiring. -/
theorem rainbow_as_derivative {R : Type*} [CommSemiring R]
    (W : Finset U) (f : U → V) (hn : 0 < Fintype.card V) :
    ((good W f).card : R) = Polynomial.eval 0 (Polynomial.derivative
      (∏ q : V, (Polynomial.X + Polynomial.C ((W.filter fun u => f u=q).card : R)))) := by
  classical
  rw [rainbow_count W f hn, Polynomial.derivative_prod_finset]
  change _ = (Polynomial.evalRingHom (0 : R)) _
  simp [Polynomial.derivative_add]

end BWColors

namespace BWGroup
open BWQuartet BWSieve
variable {G : Type*} [DecidableEq G]
omit [DecidableEq G] in
theorem sieve_local (gs : List G) (f q : List G → R)
    (h : ∀ e, (∀ z ∈ e, z ∈ gs) → f e = q e) : sieve gs f = sieve gs q := by
  induction gs generalizing f q with
  | nil => exact h [] (by simp)
  | cons g gs ih =>
    simp only [sieve]
    congr 1
    · apply ih
      intro e he
      apply h
      intro z hz
      exact List.mem_cons_of_mem _ (he z hz)
    · apply ih
      intro e he
      apply h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (he z hz)

def active (gs e : List G) := gs.toFinset \ e.toFinset

theorem reverse_sieve (gs : List G) (hn : gs.Nodup) (f : Finset G → R) :
    sieve gs (fun e => f (active gs e)) = (-1:R)^gs.length * sieve gs (fun e => f e.toFinset) := by
  induction gs generalizing f with
  | nil => simp [sieve, active]
  | cons g gs ih =>
    obtain ⟨hg,hgs⟩ := List.nodup_cons.mp hn
    have h1 : sieve gs (fun e => f (active (g::gs) e)) =
        sieve gs (fun e => f (insert g (active gs e))) := by
      apply sieve_local
      intro e he
      congr 1
      ext z
      by_cases hz : z = g
      · subst z
        have hge : g ∉ e := fun h => hg (he g h)
        simp [active, hge]
      · simp [active, hz]
    have h2 : sieve gs (fun e => f (active (g::gs) (g::e))) =
        sieve gs (fun e => f (active gs e)) := by
      apply sieve_local
      intro e he
      congr 1
      ext z
      by_cases hz : z = g
      · subst z; simp [active, hg]
      · simp [active, hz]
    rw [sieve, h1, h2, ih hgs (fun s => f (insert g s)), ih hgs f]
    simp only [List.length_cons, pow_succ, sieve, List.toFinset_cons]
    ring

end BWGroup

namespace BWRectangle
open BestWanless BWQuartet
private theorem list_neg_prod (v : List R) :
    (v.map (fun a => -a)).prod = (-1:R)^v.length * v.prod := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih, pow_succ]; ring
private theorem omit_neg (v : List R) :
    omitOne (v.map (fun a => -a)) = -((-1:R)^v.length) * omitOne v := by
  induction v with
  | nil => simp [omitOne]
  | cons a v ih => simp [omitOne, ih, pow_succ]; ring

noncomputable def tally {n : Nat} (L : Square n) (X Y : Finset (Fin n)) : R :=
  omitOne ((Finset.univ : Finset (Fin n)).toList.map (mass L X Y))

theorem rectangle_quartet {n : Nat} (L : Square n) (h : IsLatin L) (X Y : Finset (Fin n)) :
    quartet (entryProduct ((Finset.univ : Finset (Fin n)).toList.map (mass L X Y))) n X.card Y.card =
    tally L X Y + -((-1:R)^n)*tally L X Yᶜ + -((-1:R)^n)*tally L Xᶜ Y + tally L Xᶜ Yᶜ := by
  let u := (Finset.univ : Finset (Fin n)).toList
  have hu : u.length = n := by simp [u]
  let hs := u.map (mass L X Y)
  have hx (s : Fin n) : mass L X Y s + -(X.card:R) = -mass L X Yᶜ s := by
    rw [complement_cols L h]; ring
  have hy (s : Fin n) : mass L X Y s + -(Y.card:R) = -mass L Xᶜ Y s := by
    rw [complement_rows L h]; ring
  have hb (s : Fin n) : mass L X Y s + ((n:R)-X.card-Y.card) = mass L Xᶜ Yᶜ s := by
    rw [complement_both L h]; ring
  have xcase : (entryProduct hs).derivative.eval (-(X.card:R)) = -((-1:R)^n)*tally L X Yᶜ := by
    rw [omit_eq_derivative]
    simpa only [hs, List.map_map, Function.comp_def, hx, List.length_map, hu, tally, u] using omit_neg (u.map (mass L X Yᶜ))
  have ycase : (entryProduct hs).derivative.eval (-(Y.card:R)) = -((-1:R)^n)*tally L Xᶜ Y := by
    rw [omit_eq_derivative]
    simpa only [hs, List.map_map, Function.comp_def, hy, List.length_map, hu, tally, u] using omit_neg (u.map (mass L Xᶜ Y))
  change quartet (entryProduct hs) _ _ _ = _
  rw [quartet, xcase, ycase, omit_eq_derivative, omit_eq_derivative]
  simp [hs, List.map_map, Function.comp_def, hb, tally, u]
end BWRectangle

namespace BWGroup
open BWQuartet BWSieve
variable {G : Type*} [DecidableEq G] [Fintype G]

def sign (gs : List G) : R := -((-1:R)^gs.length)
def grouped (gs : List G) (F : Finset G → R) : R :=
  sieve gs (fun e => F (e.toFinsetᶜ) - F (active gs e))
def side (gs : List G) (F : Finset G → R) : R :=
  sieve gs (fun e => F (active gs e) + sign gs * F ((active gs e)ᶜ))

omit [DecidableEq G] [Fintype G] in
private theorem sieve_sub (gs : List G) (f h : List G → R) :
    sieve gs (fun e => f e - h e) = sieve gs f - sieve gs h := by
  induction gs generalizing f h with
  | nil => rfl
  | cons g gs ih => simp only [sieve, ih]; abel

omit [DecidableEq G] [Fintype G] in
private theorem sieve_neg (gs : List G) (f : List G → R) :
    sieve gs (fun e => -f e) = -sieve gs f := by
  simpa using sieve_smul gs (-1:R) f

theorem grouped_side (gs : List G) (hgs : gs.Nodup) (F : Finset G → R) :
    grouped gs F = -side gs F := by
  simp only [grouped, side, sieve_sub, sieve_add, sieve_smul]
  rw [reverse_sieve gs hgs (fun w => F wᶜ)]
  have hs : (-1:R)^gs.length * (-1:R)^gs.length = 1 := by rw [← mul_pow]; simp
  simp only [sign, neg_mul, ← mul_assoc, hs, one_mul]
  ring

private theorem side_neg (gs : List G) (F : Finset G → R) :
    side gs (fun X => -F X) = -side gs F := by
  simp only [side, mul_neg, ← neg_add, sieve_neg]

theorem two_axis (rs cs : List G) (hr : rs.Nodup) (hc : cs.Nodup)
    (F : Finset G → Finset G → R) :
    grouped rs (fun X => grouped cs (F X)) = sieve rs (fun er => sieve cs (fun ec =>
      F (active rs er) (active cs ec) + sign cs * F (active rs er) (active cs ec)ᶜ +
      sign rs * F (active rs er)ᶜ (active cs ec) +
      (sign rs * sign cs) * F (active rs er)ᶜ (active cs ec)ᶜ)) := by
  rw [grouped_side rs hr]
  have hfun : (fun X => grouped cs (F X)) = (fun X => -side cs (F X)) := by
    funext X; exact grouped_side cs hc (F X)
  rw [hfun, side_neg, neg_neg]
  unfold side
  apply congrArg (sieve rs)
  funext er
  rw [← sieve_smul, ← sieve_add]
  apply congrArg (sieve cs)
  funext ec
  ring
end BWGroup

namespace BWRectangle
open BestWanless BWQuartet BWGroup BWSieve
 theorem grouped_eq_quartet {n : Nat} (L : Square n) (h : IsLatin L)
    (rs cs : List (Fin n)) (hr : rs.Nodup) (hc : cs.Nodup)
    (nr : rs.length+2=n) (nc : cs.length+2=n) :
    grouped rs (fun X => grouped cs (tally L X)) = sieve rs (fun er => sieve cs (fun ec =>
      quartet (entryProduct ((Finset.univ : Finset (Fin n)).toList.map
        (mass L (active rs er) (active cs ec)))) n (active rs er).card (active cs ec).card)) := by
  rw [two_axis rs cs hr hc]
  have hs (gs : List (Fin n)) (hg : gs.length+2=n) : sign gs = -((-1:R)^n) := by
    calc
      sign gs = -((-1:R)^(gs.length+2)) := by simp [sign, pow_add]
      _ = _ := congrArg (fun k : Nat => -((-1:R)^k)) hg
  have sq : (-((-1:R)^n)) * (-((-1:R)^n)) = 1 := by rw [neg_mul_neg, ← mul_pow]; simp
  simp only [rectangle_quartet L h, hs rs nr, hs cs nc, sq, one_mul]
end BWRectangle

namespace BWSieve
variable {G I R : Type*} [DecidableEq G] [CommRing R]

theorem degree_wt (g : G) : Degree 1 (wt (R := R) {g}) := by
  refine ⟨[(1,{g})], ?_, ?_⟩
  · intro s
    simp [value, wt]
  · intro t ht
    simp only [List.mem_singleton] at ht
    simp [ht]

theorem degree_finsum (d : Nat) (t : Finset I) (F : I → List G → R)
    (h : ∀ i ∈ t, Degree d (F i)) : Degree d (fun s => ∑ i ∈ t, F i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using degree_const (G := G) d (0 : R)
  | @insert i t hi ih =>
    have hf := h i (by simp)
    have hg := ih (fun j hj => h j (by simp [hj]))
    simpa [Finset.sum_insert hi] using degree_add hf hg

theorem degree_linear (U : Finset G) (w : G → R) :
    Degree 1 (fun s => ∑ g ∈ U, w g * wt {g} s) := by
  apply degree_finsum
  intro g hg
  exact degree_mul (degree_const 0 (w g)) (degree_wt g)

@[simp] theorem wt_singleton (g : G) (s : List G) : wt (R := R) {g} s =
    if g ∈ s then 0 else 1 := by simp [wt, inside, List.any_eq_true]
end BWSieve
namespace BWRectangle
open BWQuartet BWSieve BestWanless
variable {n : Nat} (L : Square n)
theorem mass_degree (X U : Finset (Fin n)) (i : Fin n) :
    Degree 1 (fun s : List (Fin n) => mass L X (U \ s.toFinset) i) := by
  simpa only [mass_excluding, wt_singleton] using degree_linear U (fun c => columnWeight L X c i)

theorem card_degree (U : Finset (Fin n)) :
    Degree 1 (fun s : List (Fin n) => ((U \ s.toFinset).card : R)) := by
  simpa only [card_excluding, wt_singleton] using degree_linear U (fun _ => (1:R))
end BWRectangle
namespace BWRectangle
open BestWanless BWQuartet BWSieve
variable {n : Nat} (L : Square n)
private theorem sum_symbolList {n : Nat} (f : Fin n → R) :
    ((Finset.univ : Finset (Fin n)).toList.map f).sum = ∑ i, f i := by
  have H (l : List (Fin n)) (hl : l.Nodup) :
      (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      simp [ha, ih hl]
  have hu : (Finset.univ : Finset (Fin n)).toList.toFinset = Finset.univ := by simp
  rw [H _ (Finset.univ : Finset (Fin n)).nodup_toList, hu]

theorem rectangle_column_zero (K : Nat) (hn : n = K+3) (X U : Finset (Fin n))
    (gs : List (Fin n)) (hg : gs.Nodup) (hgs : gs.length=K+1) :
    sieve gs (fun s => quartet
      (entryProduct ((Finset.univ : Finset (Fin n)).toList.map (mass L X (U \ s.toFinset))))
      (n : R) (X.card : R) ((U \ s.toFinset).card : R)) = 0 := by
  let h : List (List (Fin n) → R) := (Finset.univ : Finset (Fin n)).toList.map
    (fun i s => mass L X (U \ s.toFinset) i)
  have hN : h.length = n := by simp [h]
  have hd : ∀ f ∈ h, Degree 1 f := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact mass_degree L X U i
  have ev (s : List (Fin n)) : h.map (fun f => f s) =
      (Finset.univ : Finset (Fin n)).toList.map (mass L X (U \ s.toFinset)) := by
    simp [h, Function.comp_def]
  have hs (s : List (Fin n)) : (h.map (fun f => f s)).sum =
      (X.card : R) * ((U \ s.toFinset).card : R) := by
    rw [ev, sum_symbolList, total_symbols]
  have hz := BWQuartet.column_sieve K gs hg hgs h (by omega) hd (X.card : R)
    (fun s : List (Fin n) => ((U \ s.toFinset).card : R)) (card_degree U) hs
  simpa only [ev, hN] using hz

end BWRectangle
namespace BWRectangle
open BWQuartet BWSieve BestWanless BWGroup
variable {n : Nat} (L : Square n)

theorem grouped_zero (h : IsLatin L) (hn : 3 ≤ n) (rs cs : List (Fin n))
    (hr : rs.Nodup) (hc : cs.Nodup) (nr : rs.length+2=n) (nc : cs.length+2=n) :
    grouped rs (fun X => grouped cs (tally L X)) = 0 := by
  rw [grouped_eq_quartet L h rs cs hr hc nr nc]
  have inner (er : List (Fin n)) := rectangle_column_zero L (n-3) (by omega) (active rs er)
    cs.toFinset cs hc (by omega)
  calc
    _ = sieve rs (fun _ => (0 : R)) := congrArg (sieve rs) (funext inner)
    _ = 0 := sieve_zero rs
end BWRectangle

namespace Bridge
open BestWanless BWQuartet BWRectangle BWGroup BWSieve

/-- Restricting the allowed cells to a rectangle gives the derivative tally. -/
theorem rectN_eq_tally {n : Nat} (hn : 0 < n) (L : Square n) (X Y : Finset (Fin n)) :
    (rectN L X Y : R) = tally L X Y := by
  classical
  let color := fun u : Cell n => L u.1 u.2
  have he : rectN L X Y = (BWColors.good (X ×ˢ Y) color).card := by
    unfold rectN BWColors.good
    apply congrArg Finset.card
    ext s
    simp [Eligible, color]
  have hp : entryProduct ((Finset.univ : Finset (Fin n)).toList.map (mass L X Y)) =
      ∏ q : Fin n, (Polynomial.X + Polynomial.C (((X ×ˢ Y).filter (fun u => color u = q)).card : R)) := by
    rw [entryProduct_univ]
    apply Finset.prod_congr rfl
    intro q hq
    simp only [mass_eq_card, symbolCells, color]
  rw [he, BWColors.rainbow_as_derivative _ _ (by simpa using hn), ← hp, omit_eq_derivative]
  simp [tally, Function.comp_def]

/-- On the ordinary coordinates the full active set is the complement of the exclusions. -/
theorem axis_eq_grouped {A : Type*} [Fintype A] [DecidableEq A] (a b : A) (f : Finset A → R) :
    axis a b f = grouped (ordinary a b).toList f := by
  classical
  unfold axis grouped
  apply sieve_local
  intro e he
  have hs : (((ordinary a b).toList.toFinset \ e.toFinset) ∪ {a,b}) = e.toFinsetᶜ := by
    ext i
    have ho : i ∈ e → i ≠ b ∧ i ≠ a := fun hi => by simpa [ordinary] using he i hi
    simp [ordinary]
    tauto
  simp only [hs, active]

theorem ordinary_length {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    (ordinary a b).toList.length + 2 = n := by
  have hb : b ∈ (Finset.univ.erase a : Finset (Fin n)) := by simp [Ne.symm hab]
  have hcard := Finset.card_erase_add_one hb
  have ha := Finset.card_erase_add_one (Finset.mem_univ a)
  simp only [Finset.card_univ, Fintype.card_fin] at ha
  simp only [ordinary, Finset.length_toList]
  omega

/-- The distinct-index case with no hypotheses beyond the Latin square axioms. -/
theorem four_mod_zero {n : Nat} (hn : 3 ≤ n) (L : Square n) (h : IsLatin L)
    (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) :
    ((near L a c + near L a d + near L b c + near L b d : Nat) : R) = 0 := by
  rw [four_eq_axis L a b c d hab hcd]
  simp only [rectN_eq_tally (by omega : 0 < n), axis_eq_grouped]
  exact grouped_zero L h hn _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
    (ordinary_length a b hab) (ordinary_length c d hcd)
end Bridge

namespace BestWanless
/-- Best and Wanless, Conjecture 3.15, including repeated row or column indices. -/
theorem best_wanless_four_corners : Conjecture315 := by
  intro n L h
  by_cases hn : 3 ≤ n
  · apply fourCorners_of_distinct hn L
    intro a b c d hab hcd
    exact (ZMod.natCast_eq_zero_iff _ 4).mp (Bridge.four_mod_zero hn L h a b c d hab hcd)
  · interval_cases n
    · exact order_zero L
    · exact order_one L h
    · exact order_two L h
end BestWanless
namespace BestWanless
/-- Conjecture 3.15 in the summand order used in the paper. -/
public theorem conjecture_3_15 {n : Nat} (L : Square n) (hL : IsLatin L) (a b c d : Fin n) :
    4 ∣ near L a c + near L b c + near L a d + near L b d := by
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    best_wanless_four_corners n L hL a b c d
end BestWanless

namespace BestWanless
/-- A worked order-five example with nonconstant hole counts. -/
def exampleFive : Square 5 :=
  ![![0,1,2,3,4], ![1,0,3,4,2], ![2,3,4,0,1], ![3,4,1,2,0], ![4,2,0,1,3]]
example : IsLatin exampleFive := by unfold IsLatin; decide +kernel
end BestWanless

#check BestWanless.conjecture_3_15
#print axioms BestWanless.conjecture_3_15
#eval Lean.versionString
#eval (List.finRange 5).map (fun r => (List.finRange 5).map (fun c => BestWanless.near BestWanless.exampleFive r c))