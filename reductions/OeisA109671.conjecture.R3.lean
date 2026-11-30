import FormalConjectures.OEIS.«109671»

/-!
# A divisor descent for A109671

The terms immediately after certain powers of two realize every value of the form
`3 ^ k - 1` with positive exponent. Euler's theorem and tripling show that every
positive integer divides a positive attained value. To obtain the target itself,
remove the power of two in the cofactor at the boundary term and then cancel
its odd prime factors one at a time.
-/
-- Credit: @aptimass
namespace OMA.R_OeisA109671_conjecture_R3

open OeisA109671 Finset

/-- Proper power-of-two quotients of the dyadic boundary values occur. -/
def H1 : Prop := ∀ k t : ℕ, 0 < k → 0 < t → 2 ^ t ∣ 3 ^ k - 1 →
  ∃ n : ℕ, 0 < n ∧ a n = (3 ^ k - 1) / 2 ^ t

/-- Cancel one prime factor of at least five from an attained value coprime to three. -/
def H2 : Prop := ∀ p x : ℕ, p.Prime → 5 ≤ p → ¬ 3 ∣ p * x →
  (∃ n : ℕ, 0 < n ∧ a n = p*x) → ∃ j : ℕ, 0 < j ∧ a j = x

-- The tripling block and its focusing proof are from the checked R1 and R1.H1,
-- following Daniel Larsen, Focusing Sequences and Self-Similarity (2020).
lemma a_even (n : ℕ) : a (2 * n) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * n / 2 = n by omega]

lemma a_odd (n : ℕ) (hn : 0 < n) :
    a (2 * n + 1) =
      if a (2 * n - 1) > a n then a (2 * n - 1) - a n else a (2 * n - 1) + a n := by
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega]

lemma a_dyadic (n k : ℕ) : a (2 ^ k * n) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, a_even, ih]

lemma a_block_scale (seed : ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1) :
    ∀ k j : ℕ, 0 < j → j < 2 ^ k → a (3 * 2 ^ k + j) = 3 * a j := by
  have one : a 1 = 1 := by rw [a.eq_def]; decide
  have three : a 3 = 2 := by
    change a (2 * 1 + 1) = 2
    rw [a_odd 1 (by decide), show 2 * 1 - 1 = 1 by decide, one]
    decide
  intro k
  induction k with
  | zero =>
    intro j hj hlt
    simp at hlt
    omega
  | succ k ih =>
    have hb : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ']; ring
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    intro j
    induction j using Nat.strong_induction_on with
    | _ j smaller =>
      intro hj hjk
      obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' j
      · calc
          a (3 * 2 ^ (k + 1) + 2 * q) = a (3 * 2 ^ k + q) := by
            rw [show 3 * 2 ^ (k + 1) + 2 * q = 2 * (3 * 2 ^ k + q) by omega, a_even]
          _ = 3 * a q := ih q (by omega) (by omega)
          _ = 3 * a (2 * q) := by rw [a_even]
      · rcases Nat.eq_zero_or_pos q with rfl | hq
        · rw [show 2 * 0 + 1 = 1 by decide, hb, a_odd _ (by positivity), ← hb,
            seed (k + 1) (by omega), mul_comm 3 (2 ^ k), a_dyadic, three, one]
          decide
        · rw [show 3 * 2 ^ (k + 1) + (2 * q + 1) = 2 * (3 * 2 ^ k + q) + 1 by omega,
            a_odd _ (by positivity), a_odd q hq,
            show 2 * (3 * 2 ^ k + q) - 1 = 3 * 2 ^ (k + 1) + (2 * q - 1) by omega,
            smaller (2 * q - 1) (by omega) (by omega) (by omega), ih q hq (by omega)]
          split <;> split <;> omega

private theorem firstValue : a 1 = 1 := by rw [a.eq_def]; decide

private theorem parity (n : ℕ) : a n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [a.eq_def]
        decide
      rw [a_even, ih k (by omega)]
      split <;> split <;> omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [firstValue]
      have hp := ih (2 * k - 1) (by omega)
      have hq := ih k (by omega)
      rw [a_odd k hk]
      generalize hx : a (2 * k - 1) = x at hp ⊢
      generalize hy : a k = y at hq ⊢
      have hshift : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
      have hprev : (2 * k - 1) % 3 = (2 * (k % 3) + 2) % 3 := by omega
      have hnext : (2 * k + 1) % 3 = (2 * (k % 3) + 1) % 3 := by omega
      rw [hprev] at hp
      rw [hnext]
      have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hc with h | h | h <;> simp [h] at hp hq ⊢ <;> split <;> omega

private theorem seed : ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1 := by
  let prefixSum (s : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, s i

  have prefixSucc (s : ℕ → ℕ) (k : ℕ) :
      prefixSum s (k + 1) = prefixSum s k + s k := by
    exact sum_range_succ s k

  have oddSumLe (s t : ℕ → ℕ) (k : ℕ)
      (h : ∀ i < k, s i = t (2 * i + 1)) :
      prefixSum s k ≤ prefixSum t (2 * k) := by
    induction k with
    | zero => simp [prefixSum]
    | succ k ih =>
      rw [prefixSucc, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        prefixSucc, prefixSucc, h k (by omega)]
      have hle := ih fun i hi => h i (by omega)
      omega

  let Focus (s : ℕ → ℕ) (m : ℕ) : Prop :=
    ∀ i < m, 2 * s i ≤ prefixSum s i + 2

  have focusInterleave {s t : ℕ → ℕ} {m n : ℕ}
      (hs : Focus s m) (hn : n ≤ 2 * m + 1)
      (hseed : t 0 = 1) (heven : ∀ j < m, s j = t (2 * j + 1))
      (hstep : ∀ j, 2 * j + 2 < n → t (2 * j + 2) ≤ t (2 * j) + t (2 * j + 1)) :
      Focus t n := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · cases k with
        | zero => simp [hseed, prefixSum]
        | succ k =>
          have hi' : 2 * k + 2 < n := by omega
          have hk : k < m := by omega
          have hf := ih (2 * k) (by omega) (by omega)
          have hg := hs k hk
          rw [heven k hk] at hg
          have hle := oddSumLe s t k fun j hj => heven j (by omega)
          have ht := hstep k hi'
          rw [Nat.mul_succ, prefixSucc t (2 * k + 1), prefixSucc t (2 * k)]
          omega
      · have hk : k < m := by omega
        have hf := hs k hk
        have ht := oddSumLe s t k fun j hj => heven j (by omega)
        rw [heven k hk] at hf
        rw [prefixSucc]
        omega

  let reverseBlock (n i : ℕ) : ℕ := a (n - (i + 1))

  -- Reading the old block backward bounds the new odd terms by the remaining budget.
  have firstDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
      (hfocus : Focus (reverseBlock n) (n - 1)) :
      reverseBlock (2 * n) 0 = 1 := by
    have bound (j : ℕ) (hj : j < n) :
        a (2 * j + 1) ≤ prefixSum (reverseBlock n) (n - 1 - j) + 2 := by
      induction j with
      | zero =>
        simpa only [Nat.mul_zero, Nat.zero_add, firstValue] using
          (show 1 ≤ prefixSum (reverseBlock n) (n - 1 - 0) + 2 by omega)
      | succ j ih =>
        have hj' : j < n := by omega
        let k := n - 1 - (j + 1)
        have eq : n - 1 - j = k + 1 := by dsimp [k]; omega
        have hk : k < n - 1 := by dsimp [k]; omega
        have ha : reverseBlock n k = a (j + 1) := by
          unfold reverseBlock
          congr 1
          dsimp [k]
          omega
        have hb := ih hj'
        rw [eq, prefixSucc, ha] at hb
        have hc := hfocus k hk
        rw [ha] at hc
        rw [a_odd (j + 1) (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
        change (if a (2 * j + 1) > a (j + 1) then a (2 * j + 1) - a (j + 1)
          else a (2 * j + 1) + a (j + 1)) ≤ prefixSum (reverseBlock n) k + 2
        split <;> omega
    have hlast := bound (n - 1) (by omega)
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, Nat.sub_self] at hlast
    simp only [prefixSum, sum_range_zero, Nat.zero_add] at hlast
    have hmod : (2 * n - 1) % 3 ≠ 0 := by
      obtain ⟨q, hq⟩ := hm
      omega
    have hp := parity (2 * n - 1)
    rw [if_neg hmod] at hp
    change a (2 * n - 1) = 1
    omega

  have focusDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
      (hfocus : Focus (reverseBlock n) (n - 1)) :
      Focus (reverseBlock (2 * n)) (2 * n - 1) := by
    refine focusInterleave hfocus (by omega) (firstDouble hn hm hfocus) ?_ ?_
    · intro j hj
      unfold reverseBlock
      rw [show 2 * n - (2 * j + 1 + 1) = 2 * (n - (j + 1)) by omega, a_even]
    · intro j hj
      let k := n - (j + 1)
      have hk : 0 < k := by dsimp [k]; omega
      unfold reverseBlock
      rw [show 2 * n - (2 * j + 2 + 1) = 2 * k - 1 by dsimp [k]; omega,
        show 2 * n - (2 * j + 1) = 2 * k + 1 by dsimp [k]; omega,
        show 2 * n - (2 * j + 1 + 1) = 2 * k by dsimp [k]; omega,
        a_even, a_odd k hk]
      split <;> omega

  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨j, rfl⟩
  have hf (j : ℕ) : Focus (reverseBlock (3 * 2 ^ j)) (3 * 2 ^ j - 1) := by
    induction j with
    | zero =>
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by simpa using (show i < 2 → i = 0 ∨ i = 1 by omega) hi
      rcases hi' with rfl | rfl
      · change 2 * a 2 ≤ prefixSum (reverseBlock 3) 0 + 2
        have h : a 2 = 1 := by rw [show (2 : ℕ) = 2 * 1 by decide, a_even, firstValue]
        simp [h, prefixSum]
      · change 2 * a 1 ≤ prefixSum (reverseBlock 3) 1 + 2
        rw [firstValue]
        omega
    | succ j ih =>
      rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
      exact focusDouble (by positivity) (dvd_mul_right 3 _) ih
  rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
  exact firstDouble (by positivity) (dvd_mul_right 3 _) (hf j)

private theorem triple_occurs {m : ℕ} (h : m ∈ a '' Set.Ioi 0) : 3*m ∈ a '' Set.Ioi 0 := by
  obtain ⟨n, hn, ha⟩ := h
  refine ⟨3 * 2 ^ n + n, show 0 < 3 * 2 ^ n + n by positivity, ?_⟩
  rw [a_block_scale seed n n hn Nat.lt_two_pow_self, ha]

private theorem left_boundary (k : ℕ) :
    a (2 ^ (2 * k + 1) - 1) = 3 ^ k := by
  induction k with
  | zero => exact firstValue
  | succ k ih =>
    let b := 2 ^ (2 * k + 1)
    have hb : 1 < b := by dsimp [b]; exact one_lt_pow' (by decide) (by omega)
    have h := a_block_scale seed (2*k+1) (b-1) (by omega) (by omega)
    have hpow : 2 ^ (2 * (k+1) + 1) = 4*b := by
      rw [show 2 * (k+1) + 1 = (2*k+1)+2 by omega, pow_add]
      dsimp [b]
      ring
    change a (3*b + (b-1)) = 3 * a (b-1) at h
    change a (b-1) = 3^k at ih
    rw [hpow, show 4*b-1 = 3*b+(b-1) by omega, h, ih, pow_succ']

theorem right_boundary (k : ℕ) (hk : 0 < k) :
    a (2 ^ (2*k+1) + 1) = 3 ^ k - 1 := by
  have hm := a_dyadic 1 (2*k)
  simp only [mul_one, firstValue] at hm
  have hl := left_boundary k
  have he : 2 ^ (2*k+1) = 2 * 2 ^ (2*k) := pow_succ' _ _
  have hp : 1 < 3 ^ k := one_lt_pow' (by decide) (by omega)
  rw [he] at hl ⊢
  rw [a_odd _ (by positivity), hl, hm, if_pos hp]

private theorem euler_dvd (m : ℕ) (h3 : ¬ 3 ∣ m) :
    m ∣ 3 ^ m.totient - 1 := by
  have hc : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  exact (Nat.ModEq.pow_totient hc).symm.dvd'

private theorem by_triples {P : ℕ → Prop}
    (base : ∀ m, 0 < m → ¬ 3 ∣ m → P m)
    (step : ∀ m, 0 < m → P m → P (3*m)) : ∀ m, 0 < m → P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hd : 3 ∣ m
    · obtain ⟨r, rfl⟩ := hd
      exact step r (by omega) (ih r (by omega) (by omega))
    · exact base m hm hd

/-- Every positive integer divides a positive value of the sequence. -/
theorem attained_multiple : ∀ m : ℕ, 0 < m → ∃ v, 0 < v ∧ m ∣ v ∧ v ∈ a '' Set.Ioi 0 := by
  apply by_triples
  · intro m hm h3
    have hk := Nat.totient_pos.mpr hm
    refine ⟨3 ^ m.totient - 1, ?_, euler_dvd m h3, 2 ^ (2*m.totient+1)+1, Nat.zero_lt_succ _,
      right_boundary _ hk⟩
    have : 1 < 3 ^ m.totient := one_lt_pow' (by decide) (by omega)
    omega
  · intro m _ h
    obtain ⟨v, hv, hd, ho⟩ := h
    exact ⟨3*v, by omega, Nat.mul_dvd_mul_left 3 hd, triple_occurs ho⟩

private theorem cancel_odd (h : H2) (m q : ℕ) (hq : Odd q)
    (h3 : ¬ 3 ∣ q*m) (ho : q*m ∈ a '' Set.Ioi 0) : m ∈ a '' Set.Ioi 0 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    by_cases h1 : q = 1
    · simpa [h1] using ho
    obtain ⟨p, hp, r, hr⟩ := Nat.exists_prime_and_dvd h1
    have hod : Odd p ∧ Odd r := Nat.odd_mul.mp (hr ▸ hq)
    have hrpos : 0 < r := by obtain ⟨i, hi⟩ := hod.2; omega
    have hlt : r < q := by rw [hr]; exact lt_mul_of_one_lt_left hrpos hp.one_lt
    have h3' : ¬ 3 ∣ p*(r*m) := by simpa [hr, mul_assoc] using h3
    have hp3 : p ≠ 3 := by rintro rfl; exact h3' (dvd_mul_right _ _)
    have hp5 : 5 ≤ p := by
      have hl := hp.two_le
      have ⟨i, hi⟩ := hod.1
      omega
    apply ih r hlt hod.2 (fun hd => h3' (dvd_mul_of_dvd_right hd _))
    exact h p (r*m) hp hp5 h3' (by simpa [hr, mul_assoc] using ho)

theorem main : H1 → H2 → type_of% @OeisA109671.conjecture := by
  intro h1 h2
  change ∀ m : ℕ, 0 < m → m ∈ a '' Set.Ioi 0
  refine by_triples (P := fun m => m ∈ a '' Set.Ioi 0) ?_ (fun _ _ => triple_occurs)
  intro m hm h3
  let k := m.totient
  have hk : 0 < k := Nat.totient_pos.mpr hm
  have hpow : 1 < 3 ^ k := one_lt_pow' (by decide) (by omega)
  obtain ⟨s, hs⟩ := euler_dvd m h3
  change 3 ^ k - 1 = m * s at hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; omega
  obtain ⟨t, q, hq, hsplit⟩ := Nat.exists_eq_two_pow_mul_odd hs0
  have hprod : 3 ^ k - 1 = 2^t * (q*m) := by rw [hs, hsplit]; ring
  have hocc : q*m ∈ a '' Set.Ioi 0 := by
    cases t with
    | zero =>
      simp only [pow_zero, one_mul] at hprod
      exact ⟨2^(2*k+1)+1, Nat.zero_lt_succ _, (right_boundary k hk).trans hprod⟩
    | succ t =>
      have hd : 2^(t+1) ∣ 3^k-1 := ⟨_, hprod⟩
      have hh := h1 k (t+1) hk (by omega) hd
      rwa [hprod, Nat.mul_div_cancel_left _ (by positivity)] at hh
  refine cancel_odd h2 m q hq ?_ hocc
  intro hd
  have hd' : 3 ∣ 3^k - 1 := hprod ▸ dvd_mul_of_dvd_right hd _
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hj, pow_succ] at hd' hpow
  omega

end OMA.R_OeisA109671_conjecture_R3
