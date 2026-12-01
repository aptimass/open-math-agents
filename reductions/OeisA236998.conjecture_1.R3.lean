import FormalConjectures.OEIS.«236998»

/-!
# A least-prime-factor reduction for A236998

A witness for a divisor scales whenever every prime of the cofactor is at
least that divisor. In particular a witness for the least prime factor scales
even when the cofactor has many prime factors. The only primes without a
known witness below the conjectured range are 2 and 5.
-/

-- Credit: @aptimass

namespace OMA.R_OeisA236998_conjecture_1_R3

-- The explicit multiple and small-base lemmas below are due to @julianibarz (R2).
private theorem positive_of_split {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : IsSquare (x.totient * y.totient)) : 0 < OeisA236998.a (x + y) := by
  have hmem : x ∈ Finset.Icc 1 ((x + y - 1) / 2) := by
    rw [Finset.mem_Icc]
    omega
  rw [OeisA236998.a]
  apply (Finset.sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).2
  refine ⟨x, hmem, ?_⟩
  simp [hs]

private theorem positive_ten_mul {n : ℕ} (hn : 0 < n) (h : 10 ∣ n) :
    0 < OeisA236998.a n := by
  obtain ⟨m, rfl⟩ := h
  rw [show 10 * m = 2 * m + 2 * (2 * (2 * m)) by omega]
  apply positive_of_split (by omega) (by omega)
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 (2 * m)),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 m)]
  exact ⟨2 * (2 * m).totient, by ring⟩

private theorem positive_three_mul {n : ℕ} (hn : 0 < n) (h : 3 ∣ n) (h10 : ¬10 ∣ n) :
    0 < OeisA236998.a n := by
  obtain ⟨m, rfl⟩ := h
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨k, rfl⟩ := hm.two_dvd
    have hk : ¬5 ∣ k := by
      rintro ⟨l, rfl⟩
      exact h10 ⟨3 * l, by omega⟩
    rw [show 3 * (2 * k) = k + 5 * k by omega]
    apply positive_of_split (by omega) (by omega)
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_five hk]
    exact ⟨2 * k.totient, by ring⟩
  · rw [show 3 * m = m + 2 * m by omega]
    apply positive_of_split (by omega) (by omega)
    rw [Nat.totient_two_mul_of_odd hm]
    exact IsSquare.mul_self _

private theorem positive_seven_mul {n : ℕ} (hn : 0 < n) (h : 7 ∣ n) (h3 : ¬3 ∣ n) :
    0 < OeisA236998.a n := by
  obtain ⟨m, rfl⟩ := h
  have hm3 : ¬3 ∣ m := fun hd => h3 (dvd_mul_of_dvd_right hd 7)
  have hφ3 : (3 * m).totient = 2 * m.totient :=
    Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hm3
  rcases Nat.even_or_odd m with hm | hm
  · have hEven : 2 ∣ 3 * m := dvd_mul_of_dvd_right hm.two_dvd 3
    rw [show 7 * m = m + 2 * (3 * m) by omega]
    apply positive_of_split (by omega) (by omega)
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two hEven, hφ3]
    exact ⟨2 * m.totient, by ring⟩
  · rw [show 7 * m = 3 * m + 2 * (2 * m) by omega]
    apply positive_of_split (by omega) (by omega)
    rw [hφ3, Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 m),
      Nat.totient_two_mul_of_odd hm]
    exact IsSquare.mul_self _

private theorem positive_small_base :
    0 < OeisA236998.a 16 ∧ 0 < OeisA236998.a 25 := by
  have h7 : (7 : ℕ).totient = 6 := Nat.totient_prime Nat.prime_seven
  have h9 : (9 : ℕ).totient = 6 := Nat.totient_prime_pow_succ Nat.prime_three 1
  have h18 : (18 : ℕ).totient = 6 := by
    change (2 * (9 : ℕ)).totient = 6
    rw [Nat.totient_two_mul_of_odd (show Odd (9 : ℕ) from ⟨4, rfl⟩), h9]
  constructor
  · apply positive_of_split (x := 7) (y := 9) (by omega) (by omega)
    rw [h7, h9]
    exact IsSquare.mul_self _
  · apply positive_of_split (x := 7) (y := 18) (by omega) (by omega)
    rw [h7, h18]
    exact IsSquare.mul_self _

private theorem small_repeated_prime {m p : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hm : m ≤ 8) (hn : 8 < p * m) (h3 : ¬3 ∣ p * m) (h7 : ¬7 ∣ p * m)
    (h10 : ¬10 ∣ p * m) : p * m = 16 ∨ p * m = 25 := by
  have hm0 : 0 < m := by
    by_contra! h0
    simp [Nat.le_zero.mp h0] at hn
  have hp2 := hp.two_le
  have hp8 := (Nat.le_of_dvd hm0 hd).trans hm
  interval_cases p <;> norm_num at hp <;> omega

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → 0 < OeisA236998.a p

def H2 : Prop :=
  ∀ n : ℕ, 8 < n → Squarefree n → (n.minFac = 2 ∨ n.minFac = 5) →
    ¬3 ∣ n → ¬7 ∣ n → ¬10 ∣ n →
    (∀ d m : ℕ, d * m = n → 8 < d → 1 < m → m.minFac < d) →
    0 < OeisA236998.a n

theorem pos_iff_split (n : ℕ) : 0 < OeisA236998.a n ↔
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = n ∧ IsSquare (x.totient * y.totient) := by
  unfold OeisA236998.a
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨x, hmem, h⟩
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hmem
    refine ⟨x, n - x, by omega, by omega, by omega, ?_⟩
    split at h <;> simp_all
  · rintro ⟨x, y, hx, hxy, rfl, hs⟩
    refine ⟨x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [hs]

theorem scale_split {d m : ℕ} (hm : 0 < m) (hd : 0 < OeisA236998.a d)
    (hscale : ∀ x y : ℕ, 0 < x → x < y → x + y = d →
      ∃ c : ℕ, (m*x).totient = c*x.totient ∧ (m*y).totient = c*y.totient) :
    0 < OeisA236998.a (d * m) := by
  obtain ⟨x, y, hx, hxy, he, r, hr⟩ := (pos_iff_split d).mp hd
  obtain ⟨c, hc, hc'⟩ := hscale x y hx hxy he
  apply (pos_iff_split _).mpr
  refine ⟨m*x, m*y, Nat.mul_pos hm hx, Nat.mul_lt_mul_of_pos_left hxy hm, ?_, c*r, ?_⟩
  · rw [← Nat.mul_add, he, Nat.mul_comm]
  · rw [hc, hc', show c*x.totient*(c*y.totient) = c*c*(x.totient*y.totient) by ring, hr]
    ring

theorem lift_rough {d m : ℕ} (hm : 0 < m) (hd : 0 < OeisA236998.a d)
    (h : d ≤ m.minFac) : 0 < OeisA236998.a (d * m) := by
  apply scale_split hm hd
  intro x y hx hxy he
  exact ⟨m.totient, Nat.totient_mul (Nat.coprime_of_lt_minFac (by omega) (by omega)),
    Nat.totient_mul (Nat.coprime_of_lt_minFac (by omega) (by omega))⟩

theorem lift_repeat {d p : ℕ} (hp : p.Prime) (hpd : p ∣ d) (hd : 0 < OeisA236998.a d) :
    0 < OeisA236998.a (d * p) := by
  apply scale_split hp.pos hd
  intro x y _ _ he
  rw [← he] at hpd
  by_cases hx : p ∣ x
  · exact ⟨p, Nat.totient_mul_of_prime_of_dvd hp hx,
      Nat.totient_mul_of_prime_of_dvd hp ((Nat.dvd_add_right hx).mp hpd)⟩
  · exact ⟨p-1, Nat.totient_mul_of_prime_of_not_dvd hp hx,
      Nat.totient_mul_of_prime_of_not_dvd hp (fun hy => hx ((Nat.dvd_add_left hy).mp hpd))⟩

theorem main : H1 → H2 → type_of% @OeisA236998.conjecture_1 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h10 : 10 ∣ n
    · exact positive_ten_mul (by omega) h10
    by_cases h3 : 3 ∣ n
    · exact positive_three_mul (by omega) h3 h10
    by_cases h7 : 7 ∣ n
    · exact positive_seven_mul (by omega) h7 h3
    by_cases hsf : Squarefree n
    · by_cases hex : ∃ d m : ℕ, d*m = n ∧ 8 < d ∧ 1 < m ∧ d ≤ m.minFac
      · obtain ⟨d, m, rfl, hd, hm, hrough⟩ := hex
        exact lift_rough (by omega) (ih d (by simpa using Nat.mul_lt_mul_of_pos_left hm (show 0 < d by omega)) hd) hrough
      · by_cases he : n.minFac = 2 ∨ n.minFac = 5
        · apply h2 n hn hsf he h3 h7 h10
          intro d m heq hd hm
          exact lt_of_not_ge (fun h => hex ⟨d,m,heq,hd,hm,h⟩)
        · let p := n.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          have hbase : 0 < OeisA236998.a p := by
            by_cases hl : 8 < p
            · exact h1 p hp hl
            · have hp2 := hp.two_le
              have he' : ¬(p = 2 ∨ p = 5) := he
              have h3p : p ≠ 3 := fun heq => h3 (heq ▸ (show p ∣ n from Nat.minFac_dvd n))
              have h7p : p ≠ 7 := fun heq => h7 (heq ▸ (show p ∣ n from Nat.minFac_dvd n))
              interval_cases p <;> norm_num at hp <;> omega
          obtain ⟨m, hm⟩ := Nat.minFac_dvd n
          change n = p * m at hm
          by_cases hone : m = 1
          · have heq : n = p := by simpa [hone] using hm
            exact heq.symm ▸ hbase
          · have hm0 : 0 < m := by
              by_contra! hz
              have : m = 0 := by omega
              simp [this] at hm
              omega
            have hrough : p ≤ m.minFac := Nat.minFac_le_of_dvd
              (Nat.minFac_prime hone).two_le ((Nat.minFac_dvd m).trans ⟨p, by rw [hm, Nat.mul_comm]⟩)
            rw [hm]
            exact lift_rough hm0 hbase hrough
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, m, rfl⟩ := hsf
      by_cases hd : 8 < p*m
      · rw [show p*p*m = (p*m)*p by ring]
        exact lift_repeat hp (dvd_mul_right p m) (ih _ (by simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < p*m by omega)) hd)
      · have he : p * (p*m) = p*p*m := by ring
        rw [← he] at hn h3 h7 h10 ⊢
        rcases small_repeated_prime hp (dvd_mul_right p m) (by omega) hn h3 h7 h10 with h | h
        · rw [h]
          exact positive_small_base.1
        · rw [h]
          exact positive_small_base.2

end OMA.R_OeisA236998_conjecture_1_R3
