import FormalConjectures.ErdosProblems.«779»

/-!
# Prime offsets beyond the square of the next prime

Let r be the first prime omitted from the primorial P. If P+d is prime,
every nontrivial divisor of d is at least r. The short-offset argument
in R1 deals with d < r². Even beyond that square there are gaps between
the possible products of two odd factors at least r. For instance, for
P = 210 and r = 11 the prime 337 has offset 127 in the gap (121,143).

Credit: @aptimass. The primorial divisibility argument also occurs in
the R1.H1 proof by @ivillar.
-/

open Finset Nat

namespace OMA.R_Erdos779_erdos_779_R2

/-- Exclude products of rough odd factors from explicit open intervals. -/
def H1 : Prop :=
  ∀ r t a b : ℕ, r ≤ a → r ≤ b → Odd a → Odd b →
    (r + t) ^ 2 < a * b → r * (r + 2 * t + 2) ≤ a * b

/-- A single prime in any of the indicated intervals above the primorial suffices. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let P := ∏ i ∈ range (n + 1), nth Nat.Prime i
    let r := nth Nat.Prime (n + 1)
    ∃ q : ℕ, q.Prime ∧ P + 1 < q ∧ q < 2 * P ∧
      (q - P < r ^ 2 ∨ ∃ t : ℕ, (r + t) ^ 2 < q - P ∧ q - P < r * (r + 2 * t + 2))

theorem product_gap : H1 := by
  intro r t a b ha hb oa ob hlo
  have hsum : 2 * (r + t) < a + b := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2, four_mul_le_sq_add a b]
  obtain ⟨i, hi⟩ := oa
  obtain ⟨j, hj⟩ := ob
  have hstep : 2 * (r + t) + 2 ≤ a + b := by omega
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  nlinarith [Nat.mul_le_mul_left r hstep, Nat.zero_le (x * y)]

private theorem divisor_lower_bound (n p : ℕ)
    (hp : ((∏ i ∈ range (n + 1), nth Nat.Prime i) + p).Prime) (hpos : 0 < p)
    {d : ℕ} (hd : 1 < d) (hdp : d ∣ p) : nth Nat.Prime (n + 1) ≤ d := by
  let P := ∏ i ∈ range (n + 1), nth Nat.Prime i
  obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hidx : n < count Nat.Prime s := by
    by_contra! h
    have hsP : s ∣ P := by
      unfold P
      conv_lhs => rw [← Nat.nth_count hs]
      exact dvd_prod_of_mem _ (mem_range.mpr (by omega))
    have hsq : s ∣ P + p := dvd_add hsP (hsd.trans hdp)
    have heq : s = P + p := (Nat.prime_dvd_prime_iff_eq hs hp).mp hsq
    have hP : 0 < P := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
    have := Nat.le_of_dvd hP hsP
    omega
  calc nth Nat.Prime (n + 1) ≤ nth Nat.Prime (count Nat.Prime s) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hidx
    _ = s := Nat.nth_count hs
    _ ≤ d := Nat.le_of_dvd (by omega) hsd

theorem main : H1 → H2 → type_of% @Erdos779.erdos_779 := by
  intro gap locate n hn
  let P := ∏ i ∈ range (n + 1), nth Nat.Prime i
  let r := nth Nat.Prime (n + 1)
  obtain ⟨q, hq, hlow, hhigh, hwindow⟩ := locate n hn
  let p := q - P
  change P + 1 < q at hlow
  change q < 2 * P at hhigh
  change p < r ^ 2 ∨ ∃ t : ℕ, (r + t) ^ 2 < p ∧ p < r * (r + 2 * t + 2) at hwindow
  have hshift : P + p = q := by dsimp [p]; omega
  have hp : 1 < p := by omega
  have factors {d : ℕ} (hd : 1 < d) (hdp : d ∣ p) : r ≤ d :=
    divisor_lower_bound n p (hshift ▸ hq) (by omega) hd hdp
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hr : 2 < r := by
    simpa [r] using mono (show 0 < n + 1 by omega)
  have hprime : p.Prime := by
    by_contra hcomp
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ p)).mp hcomp
    have ha' : 1 < a := by
      by_contra! h
      interval_cases a <;> simp_all
    have hb' : 1 < b := by
      by_contra! h
      interval_cases b <;> simp_all
    have had : a ∣ p := ⟨b, hab.symm⟩
    have hbd : b ∣ p := ⟨a, by rw [mul_comm, hab]⟩
    have hra : r ≤ a := factors ha' had
    have hrb : r ≤ b := factors hb' hbd
    have odd_factor {d : ℕ} (hd : d ∣ p) : Odd d := by
      rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
      intro he
      have h : r ≤ 2 := factors (by decide) (he.trans hd)
      omega
    rcases hwindow with hs | ⟨t, hlo, hhi⟩
    · have := Nat.mul_le_mul hra hrb
      rw [← hab, pow_two] at hs
      omega
    · have := gap r t a b hra hrb (odd_factor had) (odd_factor hbd) (hab ▸ hlo)
      omega
  refine ⟨p, hprime, hshift ▸ hq, lt_of_lt_of_le (mono (Nat.lt_succ_self n)) (factors hp dvd_rfl), ?_⟩
  omega

end OMA.R_Erdos779_erdos_779_R2
