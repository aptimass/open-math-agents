import FormalConjectures.OEIS.«109909»

-- Reduction OeisA109909.conjecture.R2
-- Credit: @aptimass

/-!
For an even input 2m use D = m² - 1. For an odd input n use D = n² - 4.
A centered offset d gives a candidate q with d² + cq = D, where c is 1 or 4.
A composite q has a least prime divisor p inside the disk d² + cp² ≤ D.
Coprimality of d and D rules out the zero root. Every remaining blocking
prime gives a pair of opposite square roots of D, indexed by a root r ≤ p/2.
-/

namespace OMA.R_OeisA109909_conjecture_R2

/-- Even rows where both the second candidate and the nearest admissible nonzero offset fail. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → ¬ (4*m-5).Prime →
  let D := m^2-1
  let s := if m%2 = 0 then 2 else 1
  (∃ p : ℕ, p.Prime ∧ 3 < p ∧ s^2+p^2 ≤ D ∧ s^2 % p = D % p) →
  ∃ d < m, d%2 = m%2 ∧ d.Coprime D ∧
    ∀ p r : ℕ, p.Prime → 3 < p → 0 < r → 2*r ≤ p →
      d^2+p^2 ≤ D → r^2 % p = D % p → d % p ≠ r ∧ d % p ≠ p-r

/-- Odd rows where both outer candidates and the central candidate fail. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → n%2 = 1 → ¬ (n-2).Prime → ¬ (2*n-5).Prime →
  let D := n^2-4
  (∃ p : ℕ, p.Prime ∧ 3 < p ∧ 1+4*p^2 ≤ D ∧ 1 = D % p) →
  ∃ d < n, d%2 = 1 ∧ d.Coprime D ∧
    ∀ p r : ℕ, p.Prime → 3 < p → 0 < r → 2*r ≤ p →
      d^2+4*p^2 ≤ D → r^2 % p = D % p → d % p ≠ r ∧ d % p ≠ p-r

section

private theorem test_center {c D s : ℕ} {P : Prop} (hs : s ≤ 2)
    (blocked : (∃ p : ℕ, p.Prime ∧ 3 < p ∧ s^2+c*p^2 ≤ D ∧ s^2 % p = D % p) → P)
    (clearCenter : (∀ p r : ℕ, p.Prime → 3 < p → 0 < r → 2*r ≤ p →
      s^2+c*p^2 ≤ D → r^2 % p = D % p → s % p ≠ r ∧ s % p ≠ p-r) → P) : P := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ s^2+c*p^2 ≤ D ∧ s^2 % p = D % p
  · exact blocked h
  apply clearCenter
  intro p r hp hlarge _ hr hbound hroot
  have hmod : s % p = s := Nat.mod_eq_of_lt (by omega)
  have hne : s ≠ r := fun he => h ⟨p, hp, hlarge, hbound, he ▸ hroot⟩
  omega

private theorem square_mod_three (x : ℕ) : x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
  have h := Nat.mod_lt x (by decide : 0 < 3)
  rw [Nat.pow_mod]
  interval_cases x % 3 <;> decide

private theorem prime_of_uncovered {d c q D : ℕ}
    (hq : 1 < q) (ho : q%2 = 1) (he : d^2+c*q = D)
    (hc : d.Coprime D) (hD : D%3 ≠ 1)
    (havoid : ∀ p r : ℕ, p.Prime → 3 < p → 0 < r → 2*r ≤ p →
      d^2+c*p^2 ≤ D → r^2 % p = D % p → d % p ≠ r ∧ d % p ≠ p-r) :
    q.Prime := by
  by_contra hcomp
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ q := Nat.minFac_dvd _
  have hbound : d^2+c*p^2 ≤ D := he ▸
    Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.minFac_sq_le_self (by omega) hcomp)) _
  have hmod : d^2 % p = D % p := by
    apply (Nat.modEq_iff_dvd' (by omega : d^2 ≤ D)).mpr
    rw [← he, Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right hdvd _
  have hroot : (d%p)^2 % p = D % p := (Nat.pow_mod d 2 p).symm.trans hmod
  have hpos : 0 < d%p := by
    by_contra! hz
    have hzero : d%p = 0 := by omega
    rw [hzero] at hroot
    have hDzero : D%p = 0 := by simpa using hroot.symm
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, Nat.dvd_of_mod_eq_zero hzero, Nat.dvd_of_mod_eq_zero hDzero⟩) hc
  have hlarge : 3 < p := by
    have htwo := hp.two_le
    by_contra! hsmall
    obtain h | h : p = 2 ∨ p = 3 := by omega
    · rw [h] at hdvd
      omega
    · rw [h] at hroot hpos
      have hlt := Nat.mod_lt d (by decide : 0 < 3)
      interval_cases d % 3 <;> simp_all
  have hlt := Nat.mod_lt d hp.pos
  by_cases hhalf : 2*(d%p) ≤ p
  · exact (havoid p _ hp hlarge hpos hhalf hbound hroot).1 rfl
  · let r := p-d%p
    have hr : (r : ZMod p) = -(d%p : ℕ) := by
      dsimp [r]
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hs : r^2 % p = (d%p)^2 % p := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      push_cast
      rw [hr, neg_sq]
    exact (havoid p r hp hlarge (by dsimp [r]; omega) (by dsimp [r]; omega)
      hbound (hs.trans hroot)).2 (by dsimp [r]; omega)

private theorem count_witness {n k : ℕ} (hk : 0 < k) (hb : k < n)
    (hp : (k*(n-k)-1).Prime) : 0 < OeisA109909.a n := by
  apply Finset.card_pos.mpr
  exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨k, Finset.mem_Ico.mpr ⟨hk,hb⟩,rfl⟩, hp⟩⟩

private theorem centered_witness {n k d c D : ℕ} (hk : 0 < k) (hb : k < n)
    (hq : 2 < k*(n-k)) (hpar : k*(n-k)%2 = 0)
    (he : d^2 + c*(k*(n-k)-1) = D) (hc : d.Coprime D) (hD : D%3 ≠ 1)
    (havoid : ∀ p r : ℕ, p.Prime → 3 < p → 0 < r → 2*r ≤ p →
      d^2+c*p^2 ≤ D → r^2 % p = D % p → d % p ≠ r ∧ d % p ≠ p-r) :
    0 < OeisA109909.a n := by
  exact count_witness hk hb (prime_of_uncovered (by omega) (by omega) he hc hD havoid)

end

theorem main : H1 → H2 → type_of% @OeisA109909.conjecture := by
  intro hEven hOdd n hn
  by_cases h₁ : (n-2).Prime
  · apply count_witness (k := 1) (by decide) (by omega)
    simpa [Nat.sub_sub] using h₁
  by_cases h₂ : (2*n-5).Prime
  · apply count_witness (k := 2) (by decide) (by omega)
    rwa [show 2*(n-2)-1 = 2*n-5 by omega]
  by_cases hpar : n%2 = 0
  · let m := n/2
    have hn' : n = 2*m := by dsimp [m]; omega
    have hm : 2 < m := by
      by_contra! h
      have he : n = 4 := by omega
      exact h₁ (he ▸ (by decide : (4-2 : ℕ).Prime))
    let s : ℕ := if m%2 = 0 then 2 else 1
    have hs : s ≤ 2 := by dsimp [s]; split <;> decide
    have hsc : s.Coprime (m^2-1) := by
      dsimp [s]
      split
      next he =>
        apply Nat.prime_two.coprime_iff_not_dvd.mpr
        have hpow : m^2 % 2 = 0 := by rw [Nat.pow_mod, he]
        have hpos : 0 < m^2 := by positivity
        omega
      next => simp
    have hev := hEven m (by omega) (by rwa [show 4*m-5 = 2*n-5 by omega])
    obtain ⟨d, hd, hdpar, hc, havoid⟩ := test_center (c := 1) (D := m^2-1) hs
      (fun h => hev (by simpa [s] using h)) (fun h =>
        ⟨s, by omega, by dsimp [s]; split <;> omega, hsc, by simpa using h⟩)
    let k := m-d
    have hk : 0 < k := by dsimp [k]; omega
    have hb : k < n := by dsimp [k]; omega
    have hkd : k+d = m := by dsimp [k]; omega
    have hprod : k*(n-k) + d^2 = m^2 := by
      rw [hn', ← hkd, show 2*(k+d)-k = k+2*d by omega]
      ring
    have hq : 2 < k*(n-k) := by
      have hke : 2 ≤ k := by dsimp [k]; omega
      have hnk : 2 ≤ n-k := by omega
      exact lt_of_lt_of_le (by decide : 2 < 2*2) (Nat.mul_le_mul hke hnk)
    have hpar' : k*(n-k)%2 = 0 := by
      rw [Nat.mul_mod, show k%2 = 0 by dsimp [k]; omega, zero_mul, Nat.zero_mod]
    have hD : (m^2-1)%3 ≠ 1 := by
      have hm : 1 ≤ m^2 := by nlinarith [show 2 ≤ m by omega]
      rcases square_mod_three m with h | h <;> omega
    exact centered_witness hk hb hq hpar' (c := 1) (D := m^2-1)
      (by simp only [one_mul]; omega) hc hD (by simpa using havoid)
  · have hod := hOdd n hn (by omega) h₁ h₂
    obtain ⟨d, hd, hdpar, hc, havoid⟩ := test_center (c := 4) (D := n^2-4)
      (by decide : 1 ≤ 2) (fun ⟨p,hp,hb,hd,hr⟩ =>
        hod ⟨p,hp,hb,by simpa using hd,by simpa [Nat.mod_eq_of_lt (by omega : 1 < p)] using hr⟩)
      (fun h => ⟨1, by omega, by decide, by simp, h⟩)
    let k := (n-d)/2
    have hsum : n = 2*k+d := by dsimp [k]; omega
    have hk : 0 < k := by omega
    have hb : k < n := by omega
    have hprod : d^2+4*(k*(n-k)) = n^2 := by
      rw [hsum, show 2*k+d-k = k+d by omega]
      ring
    have hq : 2 < k*(n-k) := by
      have hnk : 3 ≤ n-k := by omega
      exact lt_of_lt_of_le (by decide : 2 < 1*3) (Nat.mul_le_mul hk hnk)
    have hpar' : k*(n-k)%2 = 0 := by
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · simp [h]
      · simp [show (n-k)%2 = 0 by omega]
    have hD : (n^2-4)%3 ≠ 1 := by
      have hn4 : 4 ≤ n^2 := by nlinarith
      rcases square_mod_three n with h | h <;> omega
    exact centered_witness hk hb hq hpar' (c := 4) (D := n^2-4)
      (by omega) hc hD havoid

end OMA.R_OeisA109909_conjecture_R2
