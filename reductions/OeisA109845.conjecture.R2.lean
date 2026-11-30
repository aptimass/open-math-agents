import FormalConjectures.OEIS.«109845»

/-!
# Reduction of the A109845 prime-term conjecture

Write N for a recurrence output and F for its predecessor plus one. Both
branches give F ∣ N - 1 and N < F². If F divides the Carmichael function
of N, each prime power dividing F divides p - 1 for some prime divisor
p of N. With two distinct prime factors, write N = A * B as the product
of their full prime powers. For each prime power dividing F, at least one
of A and B is 1 modulo that power. Their product is also 1, so both are 1.
Then both exceed F, contradicting the size bound. A similar bound rules
out a single prime factor with multiplicity at least two. To eliminate
the remaining cases it suffices to show F does not divide the totient,
since the Carmichael function divides the totient.

Credit: @aptimass
-/

namespace OMA.R_OeisA109845_conjecture_R2

open OeisA109845

private theorem term_lower (j : ℕ) : 3 ≤ a (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 3 ≤ a (j + 2)
    rw [a]
    split
    · have : a (j + 1) + 1 + 3 ≤ a (j + 1) * a (j + 1) := by nlinarith
      omega
    · nlinarith

private theorem step_bounds (j : ℕ) :
    (a (j + 1) + 1) ∣ (a (j + 2) - 1) ∧ a (j + 2) < (a (j + 1) + 1)^2 := by
  let x := a (j + 1)
  have hx : 3 ≤ x := term_lower j
  change (x + 1) ∣ (a (j + 2) - 1) ∧ a (j + 2) < (x + 1)^2
  rw [a]
  change (x + 1) ∣ ((if j % 2 = 0 then x*x-(x+1) else x*x+x+1) - 1) ∧ _
  split <;> rename_i h
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hx
    have he : x*x-(x+1) = (x+1)*(t+1)+1 := by
      rw [ht]
      apply Nat.sub_eq_of_eq_add
      ring
    constructor
    · rw [he]
      exact ⟨t+1, by omega⟩
    · nlinarith [Nat.sub_le (x*x) (x+1)]
  · constructor
    · exact ⟨x, by simp; ring⟩
    · nlinarith

/-- A nontrivial prime power dividing an lcm divides one member. -/
theorem prime_power_in_lcm {r k : ℕ} (hr : r.Prime) (hk : 0 < k)
    (s : Finset ℕ) (f : ℕ → ℕ) (h : r^k ∣ s.lcm f) : ∃ p ∈ s, r^k ∣ f p := by
  induction s using Finset.induction_on with
  | empty =>
    have : r^k = 1 := Nat.dvd_one.mp (by simpa using h)
    exact (ne_of_gt (one_lt_pow₀ hr.one_lt hk.ne') this).elim
  | @insert p s hp ih =>
    rw [Finset.lcm_insert, lcm_eq_nat_lcm] at h
    by_cases hzero : f p = 0
    · exact ⟨p, Finset.mem_insert_self .., hzero ▸ dvd_zero _⟩
    by_cases hrest : r^k ∣ s.lcm f
    · obtain ⟨v, hv, hd⟩ := ih hrest
      exact ⟨v, Finset.mem_insert_of_mem hv, hd⟩
    have hs : s.lcm f ≠ 0 := fun e => hrest (e ▸ dvd_zero _)
    rw [hr.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hzero hs),
      Nat.factorization_lcm hzero hs, Finsupp.sup_apply, le_sup_iff] at h
    refine ⟨p, Finset.mem_insert_self .., ?_⟩
    exact (hr.pow_dvd_iff_le_factorization hzero).2
      (h.resolve_right fun e => hrest ((hr.pow_dvd_iff_le_factorization hs).2 e))

/-- Away from the primes of the modulus, prime powers in its unit group
exponent already occur in some p - 1. -/
theorem local_divisor {F N : ℕ} (hn : 2 ≤ N) (hmod : F ∣ N - 1)
    (hit : F ∣ ArithmeticFunction.carmichael N) (r k : ℕ)
    (hr : r.Prime) (hk : r^k ∣ F) : ∃ p ∈ N.primeFactors, r^k ∣ p - 1 := by
  have hn0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hn0⟩
  by_cases hk0 : k = 0
  · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < N)
    exact ⟨p, hp, by simp [hk0]⟩
  have hd := hk.trans hit
  rw [ArithmeticFunction.carmichael_factorization N] at hd
  obtain ⟨p, hm, hd⟩ := prime_power_in_lcm hr (by omega) _ _ hd
  have hp := Nat.prime_of_mem_primeFactors hm
  have hpN := Nat.dvd_of_mem_primeFactors hm
  have ht := hd.trans (ArithmeticFunction.carmichael_dvd_totient _)
  rw [Nat.totient_prime_pow hp (hp.factorization_pos_of_dvd hn0 hpN)] at ht
  have hcop : (N - 1).Coprime N :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ N)).2 (Nat.coprime_one_left N)
  have hcop' := Nat.Coprime.of_dvd (hk.trans hmod) hpN hcop
  exact ⟨p, hm, (hcop'.pow_right _).dvd_of_dvd_mul_left ht⟩

/-- When the product is 1 modulo d, either factor being 1 forces the other to be 1. -/
theorem both_one {d A B : ℕ} (h : 1 ≡ A*B [MOD d])
    (he : 1 ≡ A [MOD d] ∨ 1 ≡ B [MOD d]) :
    1 ≡ A [MOD d] ∧ 1 ≡ B [MOD d] := by
  rcases he with ha | hb
  · exact ⟨ha, h.trans (by simpa using (ha.symm.mul_right B))⟩
  · exact ⟨h.trans (by simpa using (hb.symm.mul_left A)), hb⟩

/-- A composite hit below the square of F requires at least three distinct primes. -/
theorem prime_of_carmichael_of_card_le_two {F N : ℕ}
    (hn : 2 ≤ N) (hmod : F ∣ N - 1) (hsize : N < F^2)
    (hit : F ∣ ArithmeticFunction.carmichael N) (hcard : N.primeFactors.card ≤ 2) : N.Prime := by
  by_contra hcomp
  have hc := local_divisor hn hmod hit
  have hn0 : N ≠ 0 := by omega
  have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < N))
  by_cases hsingle : N.primeFactors.card = 1
  · obtain ⟨p, hs⟩ := Finset.card_eq_one.mp hsingle
    have hd : F ∣ p - 1 := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).2
      intro r k hr hk
      obtain ⟨s, hs', hd⟩ := hc r k hr hk
      have he : s = p := by simpa [hs] using hs'
      exact he ▸ hd
    have hm : N.minFac ∈ N.primeFactors :=
      (Nat.minFac_prime (by omega)).mem_primeFactors (Nat.minFac_dvd N) hn0
    have he : N.minFac = p := by simpa [hs] using hm
    have hp := Nat.minFac_prime (show N ≠ 1 by omega)
    have hmin := Nat.minFac_sq_le_self (by omega : 0 < N) hcomp
    rw [he] at hp hmin
    have := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) hd
    exact (Nat.not_le_of_gt hsize) ((Nat.pow_le_pow_left (by omega : F ≤ p) 2).trans hmin)
  · obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp (show N.primeFactors.card = 2 by omega)
    have pm : p ∈ N.primeFactors := by simp [hs]
    have qm : q ∈ N.primeFactors := by simp [hs]
    have hp := Nat.prime_of_mem_primeFactors pm
    have hq := Nat.prime_of_mem_primeFactors qm
    let A := p ^ N.factorization p
    let B := q ^ N.factorization q
    have ha : 1 < A := one_lt_pow₀ hp.one_lt
      (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors pm)).ne'
    have hb : 1 < B := one_lt_pow₀ hq.one_lt
      (hq.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors qm)).ne'
    have he : N = A * B := by
      simpa [hs, hpq, A, B] using Nat.prod_primeFactors_pow_factorization hn0
    have dvd_both (r k : ℕ) (hr : r.Prime) (hk : r^k ∣ F) :
        r^k ∣ A - 1 ∧ r^k ∣ B - 1 := by
      have hm := (Nat.modEq_iff_dvd' (by omega : 1 ≤ N)).2 (hk.trans hmod)
      rw [he] at hm
      obtain ⟨s, sm, hd⟩ := hc r k hr hk
      have smod := (Nat.modEq_iff_dvd' (Nat.prime_of_mem_primeFactors sm).one_le).2 hd
      rw [hs] at sm
      simp only [Finset.mem_insert, Finset.mem_singleton] at sm
      have hAB := both_one hm (by
        rcases sm with rfl | rfl
        · left
          simpa [A] using smod.pow (N.factorization s)
        · right
          simpa [B] using smod.pow (N.factorization s))
      exact ⟨hAB.1.dvd', hAB.2.dvd'⟩
    have dA := (Nat.dvd_iff_prime_pow_dvd_dvd (A-1) F).2 fun r k hr hk => (dvd_both r k hr hk).1
    have dB := (Nat.dvd_iff_prime_pow_dvd_dvd (B-1) F).2 fun r k hr hk => (dvd_both r k hr hk).2
    have leA := Nat.le_of_dvd (by omega : 0 < A - 1) dA
    have leB := Nat.le_of_dvd (by omega : 0 < B - 1) dB
    have hmul := Nat.mul_le_mul (show F ≤ A by omega) (show F ≤ B by omega)
    exact hsize.not_ge (by simpa [pow_two, he] using hmul)

/-- The preceding term plus one divides the exponent of the unit group
at arbitrarily large indices. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ j > b, (a (j + 1) + 1) ∣ ArithmeticFunction.carmichael (a (j + 2))

/-- On terms with at least three distinct prime factors, the totient
eventually fails the same divisibility test. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ j ≥ b, 3 ≤ (a (j + 2)).primeFactors.card →
    ¬ (a (j + 1) + 1) ∣ (a (j + 2)).totient

theorem main : H1 → H2 → type_of% @OeisA109845.conjecture := by
  intro hits excludes
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨c, hc⟩ := excludes
  obtain ⟨j, hj, hjc⟩ := hits (max b c)
  have hlate : c ≤ j := by omega
  have hcard : (a (j+2)).primeFactors.card ≤ 2 := by
    by_contra! h
    exact hc j hlate h (hjc.trans (ArithmeticFunction.carmichael_dvd_totient _))
  obtain ⟨hd, hsize⟩ := step_bounds j
  exact ⟨j+2, prime_of_carmichael_of_card_le_two (le_trans (by decide : 2 ≤ 3) (term_lower (j+1)))
    hd hsize hjc hcard, by omega⟩

end OMA.R_OeisA109845_conjecture_R2
