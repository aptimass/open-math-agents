import FormalConjectures.OEIS.«262781»

-- Reduction OeisA262781.conjecture_2.R3 of Representations of $n$ as $x^2 + \phi(y^2) + \phi(z^2)$ — conjecture 2
-- Credit: @aptimass
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA262781_conjecture_2_R3

/-- Finite part: the classification holds up to the largest listed singleton. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 649 → (OeisA262781.a n = 1 ↔ n ∈ OeisA262781.singletons)

/-- Infinite part, free of the triple sum: every n > 649 has two distinct admissible
representations. -/
def H2 : Prop := ∀ n : ℕ, 649 < n → ∃ x y z x' y' z' : ℕ,
    (x, y, z) ≠ (x', y', z') ∧
    (0 < y ∧ y ≤ z ∧ (y.Prime ∨ z.Prime) ∧ x ^ 2 + Nat.totient (y ^ 2) + Nat.totient (z ^ 2) = n) ∧
    (0 < y' ∧ y' ≤ z' ∧ (y'.Prime ∨ z'.Prime) ∧
      x' ^ 2 + Nat.totient (y' ^ 2) + Nat.totient (z' ^ 2) = n)

theorem le_totient_sq (y : ℕ) (hy : 0 < y) : y ≤ Nat.totient (y ^ 2) := by
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  have h2 : Nat.totient (y * y) = Nat.totient y * y := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [h, Nat.mul_assoc]
  rw [pow_two, h2]
  exact Nat.le_mul_of_pos_left y hp

theorem a_eq_card (n : ℕ) : OeisA262781.a n =
    (((Finset.range (n + 1)).sigma (fun _ => (Finset.Ico 1 (n + 1)).sigma
      (fun y => Finset.Ico y (n + 1)))).filter (fun t : (Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
        (t.2.1.Prime ∨ t.2.2.Prime) ∧
          t.1 ^ 2 + Nat.totient (t.2.1 ^ 2) + Nat.totient (t.2.2 ^ 2) = n)).card := by
  rw [Finset.card_filter, Finset.sum_sigma]
  unfold OeisA262781.a
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_sigma]

theorem mem_of_rep (n x y z : ℕ)
    (h : 0 < y ∧ y ≤ z ∧ (y.Prime ∨ z.Prime) ∧
      x ^ 2 + Nat.totient (y ^ 2) + Nat.totient (z ^ 2) = n) :
    (⟨x, y, z⟩ : (Σ _ : ℕ, Σ _ : ℕ, ℕ)) ∈
      (((Finset.range (n + 1)).sigma (fun _ => (Finset.Ico 1 (n + 1)).sigma
      (fun y => Finset.Ico y (n + 1)))).filter (fun t : (Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
        (t.2.1.Prime ∨ t.2.2.Prime) ∧
          t.1 ^ 2 + Nat.totient (t.2.1 ^ 2) + Nat.totient (t.2.2 ^ 2) = n)) := by
  obtain ⟨hy, hyz, hp, he⟩ := h
  have h1 := le_totient_sq y hy
  have h2 := le_totient_sq z (lt_of_lt_of_le hy hyz)
  have h3 : x ≤ x ^ 2 := by nlinarith
  simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
  refine ⟨⟨by omega, ⟨by omega, by omega⟩, hyz, by omega⟩, hp, he⟩

theorem main : H1 → H2 → type_of% @OeisA262781.conjecture_2 := by
  intro h1 h2 n
  by_cases hn : n ≤ 649
  · exact h1 n hn
  · have hn' : 649 < n := by omega
    obtain ⟨x, y, z, x', y', z', hne, hr, hr'⟩ := h2 n hn'
    have hcard : 1 < OeisA262781.a n := by
      rw [a_eq_card, Finset.one_lt_card]
      refine ⟨⟨x, y, z⟩, mem_of_rep n x y z hr, ⟨x', y', z'⟩, mem_of_rep n x' y' z' hr', ?_⟩
      intro heq
      apply hne
      cases heq
      rfl
    constructor
    · intro h
      omega
    · intro h
      exfalso
      simp only [OeisA262781.singletons, Finset.mem_insert, Finset.mem_singleton] at h
      omega

end OMA.R_OeisA262781_conjecture_2_R3
