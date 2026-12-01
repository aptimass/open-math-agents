import FormalConjectures.OEIS.«234809»

-- Reduction OeisA234809.conjecture.R2 of Number of integers $0 < k < n$ such that $p = k + \phi(n - k)$ and $2(n - p) + 1$ are both prime
-- Credit: @aptimass
/-!
Write n = p+d, with d the cototient of m = n-k. The additive question uses
all cototient offsets d for which 2d+1 is prime. The strict inequality m<n
costs an additional descent step only when the first preimage m is at least p+d.

A prime divisor r of m gives m/r ≤ d. For composite m take its least prime
factor to get m ≤ d². When d is even and positive, m is even, giving m ≤ 2d.
These bounds limit the descent test to finitely many prime translates for each d.
At n=4 the translate 2+2 uses the preimage 4, and the earlier preimage 2
gives the valid translate 3+1.
-/

namespace OMA.R_OeisA234809_conjecture_R2

private theorem cofactor_bound (p : ℕ) (hp : p.Prime) (u : ℕ) :
    (p * u).totient + u ≤ p * u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu : u = 0
    · simp [hu]
    by_cases hd : p ∣ u
    · obtain ⟨v, hv⟩ := hd
      have hvpos : 0 < v := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at hv
        contradiction
      have hvlt : v < u := by
        rw [hv]
        simpa using (Nat.mul_lt_mul_of_pos_right hp.one_lt hvpos)
      have hrec := Nat.mul_le_mul_left p (ih v hvlt)
      rw [Nat.totient_mul_of_prime_of_dvd hp ⟨v, hv⟩, hv, ← Nat.mul_add]
      exact hrec
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      calc
        (p - 1) * u.totient + u ≤ (p - 1) * u + u := by
          gcongr
          exact Nat.totient_le _
        _ = p * u := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_one_add_one hp.ne_zero]

private theorem composite_bound {m : ℕ} (hm : 2 < m) (hc : ¬ m.Prime) :
    m ≤ (if Even (m - m.totient) then 2 * (m - m.totient) else (m - m.totient) ^ 2) := by
  split_ifs with h
  · obtain ⟨a, ha⟩ := Nat.totient_even hm
    obtain ⟨b, hb⟩ := h
    have hle := Nat.totient_le m
    have he : m = 2 * (a + b) := by omega
    have hco := cofactor_bound 2 Nat.prime_two (a + b)
    rw [← he] at hco
    omega
  · have hmul' := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hle := Nat.minFac_le_div (by omega : 0 < m) hc
    have hco := cofactor_bound _ (Nat.minFac_prime (by omega : m ≠ 1)) (m / m.minFac)
    rw [hmul'] at hco
    have hdiv : m / m.minFac ≤ (m - m.totient) := by omega
    calc
      m = m.minFac * (m / m.minFac) := hmul'.symm
      _ ≤ (m - m.totient) * (m - m.totient) := Nat.mul_le_mul (hle.trans hdiv) hdiv
      _ = (m - m.totient) ^ 2 := (sq _).symm

private theorem count_pos {n t : ℕ} (ht : 0 < t) (hsmall : t < n)
    (hq : (2 * (t - t.totient) + 1).Prime) (hp : (n - (t - t.totient)).Prime) :
    0 < OeisA234809.a n := by
  have hle := Nat.totient_le t
  have hback : n - (n - t) = t := by omega
  have hsum : n - t + t.totient = n - (t - t.totient) := by omega
  have hdiff : n - (n - (t - t.totient)) = (t - t.totient) := by omega
  unfold OeisA234809.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨n - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  simp [hback, hsum, hdiff, hp, hq]

/-- Additive coverage by primes and a fixed set of offsets.
The cototient preimage is unrestricted in size. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ p d : ℕ, n = p + d ∧ p.Prime ∧ (2 * d + 1).Prime ∧
    ∃ m : ℕ, m - m.totient = d

/-- At the first occurrence of an offset d, each prime translate p+d up to that
occurrence already has a representation using an earlier preimage.
For fixed d, every variable in this test ranges over a finite interval. -/
def H2 : Prop :=
  ∀ d m : ℕ, 1 < d → (2 * d + 1).Prime → m ≤ (if Even d then 2 * d else d ^ 2) →
    m - m.totient = d → (∀ s < m, s - s.totient ≠ d) →
    ∀ p : ℕ, p.Prime → p + d ≤ m →
      ∃ s < m, let e := s - s.totient
        (2 * e + 1).Prime ∧ (p + d - e).Prime

theorem main : H1 → H2 → type_of% @OeisA234809.conjecture := by
  classical
  intro coverage earlier n hn
  let cototient (m : ℕ) := m - m.totient
  let good (m : ℕ) := (2 * cototient m + 1).Prime ∧ (n - cototient m).Prime
  have hex : ∃ m, good m := by
    obtain ⟨p, d, hn', hp, hq, m, hm⟩ := coverage n hn
    change cototient m = d at hm
    exact ⟨m, by simpa [good, hm, hn'] using And.intro hq hp⟩
  let t := Nat.find hex
  have ht : good t := Nat.find_spec hex
  have hq := ht.1
  have hp := ht.2
  have hmin : ∀ s < t, ¬ good s := fun _ hs => Nat.find_min hex hs
  have hdpos : 0 < cototient t := by have := hq.two_le; omega
  have htpos : 0 < t := by unfold cototient at hdpos; omega
  by_cases small : t < n
  · exact count_pos htpos small hq hp
  exfalso
  have hd : 1 < cototient t := by
    by_contra! hd
    have he : cototient t = 1 := by omega
    have htwo : cototient 2 = 1 := by decide
    exact hmin 2 (by omega) (by simpa only [good, htwo, he] using ht)
  have hc : ¬ t.Prime := by
    intro prime
    have htφ := Nat.totient_prime prime
    unfold cototient at hd
    omega
  have hb := composite_bound (by omega : 2 < t) hc
  have first : ∀ s < t, cototient s ≠ cototient t := by
    intro s hs he
    exact hmin s hs (by simpa only [good, he] using ht)
  have hn' : n - cototient t + cototient t = n := by have := hp.pos; omega
  obtain ⟨s, hs, hsrep⟩ := earlier (cototient t) t hd hq hb rfl first
    (n - cototient t) hp (by omega)
  exact hmin s hs (by simpa only [hn', good] using hsrep)

end OMA.R_OeisA234809_conjecture_R2
