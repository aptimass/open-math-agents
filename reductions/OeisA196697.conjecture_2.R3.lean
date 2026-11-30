import FormalConjectures.OEIS.«196697»

/-!
# Lifting both ends of a row of A196697

For a seed exponent s ≥ 3, translate it to s+t. Euler's theorem supplies shifts t
for which each odd seed candidate divides its counterpart at both k=j and k=t+j.
Even a prime at the seed becomes a proper divisor in the larger row. H1 below is
proved unconditionally. H2 concerns only the middle interval and only candidates
coprime to 2^t-1. One can retain the period-120 sieve by taking s ≡ 85 mod 120.
-/

-- Credit: @aptimass
namespace OMA.R_OeisA196697_conjecture_2_R3

/-- Simultaneous compositeness at both ends of the lifted row. -/
def H1 : Prop :=
  ∀ s t : ℕ, 3 ≤ s → 3 ≤ t → (2 ^ (s+1)).factorial ∣ t →
    ∀ k < s+t, (k < s ∨ t < k) →
      ∀ c ∈ ({2^(s+t) + 2^k + 1, 2^(s+t) + 2^k - 1,
        2^(s+t) - 2^k + 1, 2^(s+t) - 2^k - 1} : Finset ℕ), ¬ c.Prime

/-- Unbounded lifted rows whose middle interval contains no prime surviving the sieve. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ s t : ℕ, b < s+t ∧ 3 ≤ s ∧ 3 ≤ t ∧ (2 ^ (s+1)).factorial ∣ t ∧
    ∀ k : ℕ, s ≤ k → k ≤ t →
      ∀ c ∈ ({2^(s+t) + 2^k + 1, 2^(s+t) + 2^k - 1,
        2^(s+t) - 2^k + 1, 2^(s+t) - 2^k - 1} : Finset ℕ),
        c.Coprime (2^t - 1) → ¬ c.Prime

lemma even_power {i : ℕ} (hi : 0 < i) : 2^i % 2 = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp [pow_succ]

private lemma twice_power {j s : ℕ} (h : j < s) : 2 * 2^j ≤ 2^s := by
  simpa [pow_succ, Nat.mul_comm] using Nat.pow_le_pow_right (by decide : 0 < 2) h

private lemma lift_at_seed {s t j k : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t)
    (hshift : (2^(s+1)).factorial ∣ t) (hj : 0 < j) (hjs : j < s)
    (hk : k < s+t) (hkj : k = j ∨ k = j+t)
    (c : ℕ) (hc : c ∈ ({2^(s+t) + 2^k + 1, 2^(s+t) + 2^k - 1,
      2^(s+t) - 2^k + 1, 2^(s+t) - 2^k - 1} : Finset ℕ)) : ¬ c.Prime := by
  have hs8 : 8 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have grow : 8 * 2^s ≤ 2^(s+t) := by
    simpa [pow_add, Nat.mul_comm] using Nat.pow_le_pow_right (by decide : 0 < 2)
      (show s+3 ≤ s+t by omega)
  have small := twice_power hjs
  have large := twice_power hk
  have eu := even_power (show 0 < s by omega)
  have ev := even_power hj
  have transfer (d : ℕ) (hd : 1 < d) (hbound : d ≤ 2^s * 2) (ho : d % 2 = 1)
      (hlt : d < c)
      (f : 2^(s+t) ≡ 2^s [MOD d] → 2^k ≡ 2^j [MOD d] → c ≡ d [MOD d]) : ¬ c.Prime := by
    have hb : d ≤ 2^(s+1) := by simpa [pow_succ] using hbound
    obtain ⟨u, he⟩ := (Nat.dvd_factorial (Nat.totient_pos.mpr (show 0 < d by omega))
      ((Nat.totient_le d).trans hb)).trans hshift
    have period : 2^t ≡ 1 [MOD d] := by
      simpa [he, pow_mul] using (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr
        (Nat.odd_iff.mpr ho))).pow u
    have step (i : ℕ) : 2^(i+t) ≡ 2^i [MOD d] := by
      simpa [pow_add] using period.mul_left (2^i)
    have hkc : 2^k ≡ 2^j [MOD d] := hkj.elim (fun h => h ▸ Nat.ModEq.rfl) (fun h => h ▸ step j)
    exact fun hp => (Nat.prime_def_lt'.mp hp).2 d hd hlt
      (((f (step s) hkc).dvd_iff (dvd_refl d)).mpr (dvd_refl d))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h | h | h | h
  · apply transfer (2^s + 2^j + 1) (by omega) (by omega) (by omega) (by omega)
    intro a b
    simpa only [h] using (a.add b).add_right 1
  · apply transfer (2^s + 2^j - 1) (by omega) (by omega) (by omega) (by omega)
    intro a b
    rw [h]
    exact Nat.ModEq.sub_right (by omega) (by omega) (a.add b)
  · apply transfer (2^s - 2^j + 1) (by omega) (by omega) (by omega) (by omega)
    intro a b
    rw [h]
    exact (Nat.ModEq.sub (by omega) (by omega) a b).add_right 1
  · apply transfer (2^s - 2^j - 1) (by omega) (by omega) (by omega) (by omega)
    intro a b
    rw [h]
    exact Nat.ModEq.sub_right (by omega) (by omega) (Nat.ModEq.sub (by omega) (by omega) a b)

/-- Euler's theorem discharges the boundary hypothesis for every seed. -/
theorem boundary_lift : H1 := by
  intro s t hs ht hshift k hk hedge c hc
  by_cases hz : k = 0
  · subst k
    have hx : 8 ≤ 2^(s+t) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ s+t by omega)
    have he := even_power (show 0 < s+t by omega)
    simp only [pow_zero, Finset.mem_insert, Finset.mem_singleton] at hc
    intro hp
    exact (Nat.prime_def_lt'.mp hp).2 2 (by decide) (by omega) (by omega)
  · rcases hedge with h | h
    · exact lift_at_seed hs ht hshift (by omega : 0 < k) h hk (Or.inl rfl) c hc
    · exact lift_at_seed hs ht hshift (by omega : 0 < k-t) (by omega) hk
        (Or.inr (by omega)) c hc

theorem main : H1 → H2 → type_of% @OeisA196697.conjecture_2 := by
  intro edge middle
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨s, t, hb, hs, ht, hp, hm⟩ := middle b
  refine ⟨s+t, ?_, hb⟩
  change OeisA196697.a (s+t) = 0
  unfold OeisA196697.a
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro c hc
  obtain ⟨k, hk, hz⟩ := Finset.mem_biUnion.mp hc
  have hk' := Finset.mem_range.mp hk
  by_cases he : k < s ∨ t < k
  · exact edge s t hs ht hp k hk' he c hz
  · intro prime
    apply hm k (by omega) (by omega) c hz _ prime
    apply prime.coprime_iff_not_dvd.mpr
    intro dvd
    have pos : 1 < 2^t := Nat.one_lt_two_pow (by omega)
    have le := Nat.le_of_dvd (show 0 < 2^t-1 by omega) dvd
    have grow : 8 * 2^t ≤ 2^(s+t) := by
      simpa [pow_add] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 3+t ≤ s+t by omega)
    have half := twice_power hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    omega

end OMA.R_OeisA196697_conjecture_2_R3
