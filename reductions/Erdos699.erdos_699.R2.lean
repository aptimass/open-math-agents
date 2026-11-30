import FormalConjectures.ErdosProblems.«699»
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Prime divisors at the first failing pair of columns

Credit: @aptimass

In a fixed row take a counterexample with least lower index i and then least
upper index j. The witness for (i-1,j) must be either i or i-1. Lucas's
theorem gives the precise row condition in each case. Unless j=i+1, the
witness for (i,j-1) must divide j by the adjacent-column recurrence.
In the adjacent case j=i+1 with i=p prime, the same recurrence forces
p to divide n. In the successor case i=p+1, the zero second digit forces
p² ≤ n since 0 < n/p.

For example, at (26,7,13) the preceding lower and upper witnesses 7 and
13 both fail, and 23 divides both current coefficients. At (28,3,14),
the successor case applies with p=2 and r=7. The gcd is 36, and the
replacement prime has to equal p+1.
-/

namespace OMA.R_Erdos699_erdos_699_R2

private theorem dvd_choose_prime_index_iff {n p : ℕ} (hp : p.Prime) :
    p ∣ n.choose p ↔ p ∣ n / p := by
  let : Fact p.Prime := ⟨hp⟩
  have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := p) (p := p)
  simp [Nat.div_self hp.pos] at e
  simp only [Nat.dvd_iff_mod_eq_zero, show n.choose p % p = n / p % p from e]

private theorem dvd_choose_iff_of_lt_prime {n k p : ℕ} (hp : p.Prime) (hk : k < p) :
    p ∣ n.choose k ↔ n % p < k := by
  let : Fact p.Prime := ⟨hp⟩
  have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  simp only [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right, mul_one] at e
  rw [Nat.dvd_iff_mod_eq_zero, show n.choose k % p = (n % p).choose k % p from e,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hd
    by_contra! h
    have ha : p ∣ (n % p).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial h]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    exact (Nat.not_le_of_gt (Nat.mod_lt n hp.pos)) (hp.dvd_factorial.mp ha)
  · intro h
    simp [Nat.choose_eq_zero_of_lt h]

private theorem small_index {n i j : ℕ} (hi : 1 ≤ i) (hs : i ≤ 2)
    (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hnc : ¬ (n.choose i).Coprime (n.choose j) := by
    intro hc
    have hd : n.choose i ∣ n.choose j * j.choose i := by
      rw [Nat.choose_mul (n := n) hij.le]
      exact Nat.dvd_mul_right _ _
    have hle := Nat.le_of_dvd (Nat.choose_pos hij.le) (hc.dvd_of_dvd_mul_left hd)
    have hpos := Nat.choose_pos (by omega : i-1 ≤ j)
    have hstep := Nat.choose_succ_left j i (by omega)
    have hmono := Nat.choose_le_choose i (by omega : j+1 ≤ n)
    omega
  obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  exact ⟨p, hp, hs.trans hp.two_le, Nat.dvd_gcd ha hb⟩

/-- At a prime lower index p, the units digit of n in base p is below p-1
and its second digit is nonzero. Find a larger prime factor of the upper coefficient
whose units digit in n is below p. -/
def H1 : Prop := ∀ n p j : ℕ, p.Prime → 3 ≤ p → p < j → j ≤ n / 2 →
    p ∣ n.choose j → n % p < p-1 → ¬ p ∣ n / p →
    ((j = p+1 ∧ p ∣ n) ∨ ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ j ∧ n % r < p ∧ ¬ r ∣ n.choose j) →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ n % q < p ∧ q ∣ n.choose j

/-- At the lower index p+1, the second digit of n in base p is zero.
Find a larger prime factor of the upper coefficient reaching column p+1.
Equality q=p+1 can occur only for p=2 and q=3. -/
def H2 : Prop := ∀ n p j : ℕ, p.Prime → p+1 < j → j ≤ n / 2 →
    p ∣ n.choose j → p ∣ n / p →
    (j = p+2 ∨ ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ j ∧ n % r ≤ p ∧ ¬ r ∣ n.choose j) →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ n % q ≤ p ∧ (q = p+1 → q ∣ n / q) ∧ q ∣ n.choose j

theorem main : H1 → H2 → type_of% @Erdos699.erdos_699 := by
  intro atPrime afterPrime n i
  induction i using Nat.strong_induction_on with
  | h i lower =>
    intro j
    induction j using Nat.strong_induction_on with
    | h j upper =>
      intro hi hij hj
      by_cases hs : i ≤ 2
      · exact small_index hi hs hij hj
      obtain ⟨p, hp, hpi, hd⟩ := lower (i-1) (by omega) j (by omega) (by omega) hj
      have hprev := hd.trans (Nat.gcd_dvd_left _ _)
      have hpcol := hd.trans (Nat.gcd_dvd_right _ _)
      by_contra bad
      have exclude (q : ℕ) (hq : q.Prime) (hiq : i ≤ q) (ha : q ∣ n.choose i) :
          ¬ q ∣ n.choose j := fun hb => bad ⟨q, hq, hiq, Nat.dvd_gcd ha hb⟩
      have upperStep : j = i+1 ∨
          ∃ r : ℕ, r.Prime ∧ i ≤ r ∧ r ∣ j ∧ r ∣ n.choose i := by
        by_cases hadj : j = i+1
        · exact Or.inl hadj
        obtain ⟨r, hr, hir, hrd⟩ := upper (j-1) (by omega) hi (by omega) (by omega)
        have hri := hrd.trans (Nat.gcd_dvd_left _ _)
        have hrj := hrd.trans (Nat.gcd_dvd_right _ _)
        have hm := dvd_mul_of_dvd_left hrj (n-(j-1))
        rw [← Nat.choose_succ_right_eq, Nat.sub_add_cancel (by omega : 1 ≤ j)] at hm
        exact Or.inr ⟨r, hr, hir, (hr.dvd_mul.mp hm).resolve_left (exclude r hr hir hri), hri⟩
      by_cases he : p = i-1
      · have hi' : i = p+1 := by rw [he, Nat.sub_add_cancel hi]
        subst i
        simp only [Nat.add_sub_cancel] at hprev
        have hu : j = p+2 ∨ ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ j ∧ n % r ≤ p ∧ ¬ r ∣ n.choose j := by
          rcases upperStep with heq | ⟨r, hr, hir, hrj, hri⟩
          · exact Or.inl (by omega)
          · refine Or.inr ⟨r, hr, by omega, hrj, ?_, exclude r hr hir hri⟩
            by_cases eq : r = p+1
            · have := Nat.mod_lt n hr.pos
              omega
            · have := (dvd_choose_iff_of_lt_prime hr (by omega : p+1 < r)).mp hri
              omega
        obtain ⟨q, hq, hpq, hres, hnext, hcol⟩ :=
          afterPrime n p j hp hij hj hpcol ((dvd_choose_prime_index_iff hp).mp hprev) hu
        apply exclude q hq (by omega) _ hcol
        by_cases eq : q = p+1
        · rw [← eq]
          exact (dvd_choose_prime_index_iff hq).mpr (hnext eq)
        · exact (dvd_choose_iff_of_lt_prime hq (by omega)).mpr (by omega)
      · have hlow : i-1 < p := by omega
        have hres := (dvd_choose_iff_of_lt_prime hp hlow).mp hprev
        by_cases heq : p = i
        · subst i
          have hnext : ¬ p ∣ n / p :=
            fun h => exclude p hp le_rfl ((dvd_choose_prime_index_iff hp).mpr h) hpcol
          have hu : (j = p+1 ∧ p ∣ n) ∨
              ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ j ∧ n % r < p ∧ ¬ r ∣ n.choose j := by
            rcases upperStep with heq | ⟨r, hr, hir, hrj, hri⟩
            · refine Or.inl ⟨heq, ?_⟩
              have hm := dvd_mul_of_dvd_left hpcol (p+1)
              rw [heq, Nat.choose_succ_right_eq] at hm
              have hdif := (hp.dvd_mul.mp hm).resolve_left
                (fun h => hnext ((dvd_choose_prime_index_iff hp).mp h))
              simpa only [Nat.sub_add_cancel (by omega : p ≤ n)] using dvd_add hdif (dvd_refl p)
            · have hlt : p < r := by
                by_contra! h
                have eq : r = p := by omega
                subst r
                exact exclude p hp le_rfl hri hpcol
              exact Or.inr ⟨r, hr, hlt, hrj, (dvd_choose_iff_of_lt_prime hr hlt).mp hri,
                exclude r hr hir hri⟩
          obtain ⟨q, hq, hpq, hr, hcol⟩ :=
            atPrime n p j hp (by omega) hij hj hpcol hres hnext hu
          exact exclude q hq hpq.le ((dvd_choose_iff_of_lt_prime hq hpq).mpr hr) hcol
        · have hlt : i < p := by omega
          exact exclude p hp hlt.le ((dvd_choose_iff_of_lt_prime hp hlt).mpr (by omega)) hpcol

end OMA.R_Erdos699_erdos_699_R2
