import FormalConjectures.OEIS.«232194»

/-!
# Reduction to two binary linear equations in primes

For a counted decomposition, putting p = nx+y and q = ny-x gives
(n+1)p+(n-1)q = n(n²+1). For n > 24, every prime solution yields a
positive decomposition via 2x = n(n+1)-p-q. In particular the two
residuals need no interval, congruence or parity conditions on the primes.
-/

-- Credit: @aptimass
namespace OMA.R_OeisA232194_conjecture_2_R2

/-- Every representation in the even-index family has a second first prime. -/
def H1 : Prop :=
  ∀ k : ℕ, 12 ≤ k →
    let n := 2 * (k : ℤ) + 2
    let R := fun p q : ℕ => (2 * (k : ℤ) + 3) * p + (2 * (k : ℤ) + 1) * q = n * (n^2 + 1)
    ∀ p q : ℕ, p.Prime → q.Prime → R p q →
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ p ∧ R r s

/-- Every representation in the odd-index family has a second first prime. -/
def H2 : Prop :=
  ∀ k : ℕ, 12 ≤ k →
    let m := (2 * (k : ℤ) + 1) * (2 * (k : ℤ) * (k + 1) + 1)
    let R := fun p q : ℕ => ((k : ℤ) + 1) * p + (k : ℤ) * q = m
    ∀ p q : ℕ, p.Prime → q.Prime → R p q →
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ p ∧ R r s

theorem companion (h1 : H1) (h2 : H2) (n : ℕ) (hn : 24 < n) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime)
    (h : ((n : ℤ)+1)*p + ((n : ℤ)-1)*q = n*((n : ℤ)^2+1)) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ p ∧
      ((n : ℤ)+1)*r + ((n : ℤ)-1)*s = n*((n : ℤ)^2+1) := by
  let k := (n-1)/2
  have hk : 12 ≤ k := by dsimp [k]; omega
  have hc : n = 2*k+2 ∨ n = 2*k+1 := by dsimp [k]; omega
  rcases hc with he | ho
  · have he' : (n : ℤ) = 2*(k : ℤ)+2 := by exact_mod_cast he
    rw [he'] at h ⊢
    obtain ⟨r, s, hr, hs, hd, hrs⟩ := h1 k hk p q hp hq (by dsimp; linarith only [h])
    exact ⟨r, s, hr, hs, hd, by linarith only [hrs]⟩
  · have ho' : (n : ℤ) = 2*(k : ℤ)+1 := by exact_mod_cast ho
    rw [ho'] at h ⊢
    obtain ⟨r, s, hr, hs, hd, hrs⟩ := h2 k hk p q hp hq (by dsimp; linarith only [h])
    exact ⟨r, s, hr, hs, hd, by linarith only [hrs]⟩

private theorem forward {n x : ℕ} (hx : x < n) :
    ((n : ℤ)+1)*(n*x+(n-x) : ℕ) + ((n : ℤ)-1)*(n*(n-x)-x : ℕ) =
      n*((n : ℤ)^2+1) := by
  have hsub : x ≤ n*(n-x) := by
    have := Nat.mul_le_mul_left n (by omega : 1 ≤ n-x)
    omega
  push_cast [Nat.cast_sub hsub, Nat.cast_sub (Nat.le_of_lt hx)]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
private theorem small (n : ℕ) (hn : n ≤ 24) :
    OeisA232194.a n = 1 ↔ n ∈ ({3, 4, 6, 20, 24} : Finset ℕ) := by
  interval_cases n <;> decide +kernel

private theorem product_ne_two {a b : ℤ} (ha : 3 ≤ a) : a * b ≠ 2 := by
  by_cases hb : b ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ a) hb
    omega
  · have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ b) (by omega : 0 ≤ a)
    omega

private theorem recover {n p q : ℕ} (hn : 24 < n) (hp : p.Prime) (hq : q.Prime)
    (h : ((n : ℤ) + 1) * p + (n - 1 : ℤ) * q = n * ((n : ℤ)^2 + 1)) :
    ∃ x : ℕ, 1 ≤ x ∧ x < n ∧ n*x+(n-x) = p ∧ n*(n-x)-x = q := by
  have hn' : (24 : ℤ) < n := by exact_mod_cast hn
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply product_ne_two (a := (n : ℤ) - 1) (b := n^2 + n - q) (by omega)
    push_cast at h
    linarith only [h]
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply product_ne_two (a := (n : ℤ) + 1) (b := p - ((n : ℤ)^2 - n)) (by omega)
    push_cast at h
    linarith only [h]
  have hpo := hp.eq_two_or_odd.resolve_left hp2
  have hqo := hq.eq_two_or_odd.resolve_left hq2
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self n
  let z : ℤ := t - (p / 2 : ℕ) - (q / 2 : ℕ) - 1
  have hz : 2*z = (n : ℤ)*(n+1)-p-q := by dsimp [z]; omega
  have hzp : (p : ℤ) = n + (n-1 : ℤ)*z := by
    have he : 2*(p : ℤ) = 2*(n + (n-1 : ℤ)*z) := by
      linear_combination h - ((n : ℤ) - 1)*hz
    omega
  have hzq : (q : ℤ) = (n : ℤ)^2 - (n+1 : ℤ)*z := by
    linarith only [hz, hzp]
  have zp : 0 ≤ z := by
    by_contra!
    have := mul_le_mul_of_nonneg_left (by omega : z ≤ -1) (by omega : 0 ≤ (n : ℤ)-1)
    have := hp.two_le
    omega
  have zn : z < n := by
    by_contra!
    have := mul_le_mul_of_nonneg_left (by omega : (n : ℤ) ≤ z) (by omega : 0 ≤ (n : ℤ)+1)
    nlinarith only [this, hzq, hn', Nat.cast_nonneg (α := ℤ) q]
  have zne : z ≠ 0 := by
    intro he
    rw [he] at hzq
    have hqq : q = n*n := by exact_mod_cast (by linarith only [hzq] : (q : ℤ) = n*n)
    rw [hqq, Nat.prime_mul_iff] at hq
    omega
  let x := z.toNat
  have hx : (x : ℤ) = z := Int.toNat_of_nonneg zp
  have hxn : x < n := by omega
  have hsub : x ≤ n * (n-x) := by
    have := Nat.mul_le_mul_left n (by omega : 1 ≤ n-x)
    omega
  refine ⟨x, by omega, hxn, ?_, ?_⟩
  · zify [Nat.le_of_lt hxn]
    rw [hx]
    linarith only [hzp]
  · zify [hsub, Nat.le_of_lt hxn]
    rw [hx]
    linarith only [hzq]

theorem main : H1 → H2 → type_of% @OeisA232194.conjecture_2 := by
  intro h1 h2 n
  by_cases hn : n ≤ 24
  · exact small n hn
  have hlarge : 24 < n := by omega
  have hnot : n ∉ ({3, 4, 6, 20, 24} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ⟨fun h => False.elim ?_, fun h => False.elim (hnot h)⟩
  unfold OeisA232194.a at h
  simp only [Finset.sum_boole, Nat.cast_id] at h
  obtain ⟨x, hx, hu⟩ := Finset.card_eq_one_iff_existsUnique.mp h
  obtain ⟨hxI, hp, hq⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hxn⟩ := Finset.mem_Ico.mp hxI
  obtain ⟨r, s, hr, hs, hne, he⟩ := companion h1 h2 n hlarge _ _ hp hq (forward hxn)
  obtain ⟨z, hzpos, hzn, hzr, hzs⟩ := recover hlarge hr hs he
  have heq : z = x := hu z (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hzpos, hzn⟩, hzr.symm ▸ hr, hzs.symm ▸ hs⟩)
  subst z
  exact hne hzr.symm

end OMA.R_OeisA232194_conjecture_2_R2
