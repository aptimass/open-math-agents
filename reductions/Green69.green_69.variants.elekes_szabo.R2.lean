import FormalConjectures.GreensOpenProblems.«69»

-- Reduction Green69.green_69.variants.elekes_szabo.R2 of Elekes–Szabó conjecture.
-- Credit: @aptimass
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R2

open scoped Finset
open Green69

/-- The conjecture restricted to point sets with at most four points on any line. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ A : Finset (ℝ × ℝ), n₀ < #A → AtMostOnLine 4 A →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard → ∃ S ⊆ A, #S = 10 ∧ OnCubic S

/-- Any five points of the plane lie on a (possibly degenerate) conic. -/
def H2 : Prop :=
  ∀ T : Finset (ℝ × ℝ), #T = 5 → ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
    ∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] Q = 0

theorem main : H1 → H2 → type_of% @Green69.green_69.variants.elekes_szabo := by
  intro h1 h2 c hc
  obtain ⟨n₀, hn₀⟩ := h1 c hc
  refine ⟨max n₀ 10, fun A hA hcount => ?_⟩
  by_cases hL : AtMostOnLine 4 A
  · exact hn₀ A (lt_of_le_of_lt (le_max_left _ _) hA) hL hcount
  have hA10 : 10 < #A := lt_of_le_of_lt (le_max_right _ _) hA
  unfold AtMostOnLine at hL
  push Not at hL
  obtain ⟨S0, hS0A, hS0col, hS0card⟩ := hL
  obtain ⟨S, hSS0, hScard⟩ := Finset.exists_subset_card_eq (show 5 ≤ #S0 by omega)
  have hSA : S ⊆ A := hSS0.trans hS0A
  have hScol : Collinear ℝ (S : Set (ℝ × ℝ)) := hS0col.subset (by exact_mod_cast hSS0)
  have hdiff : 5 ≤ #(A \ S) := by
    rw [Finset.card_sdiff_of_subset hSA]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint S T :=
    Finset.disjoint_of_subset_right hTsub Finset.disjoint_sdiff
  obtain ⟨Q, hQ0, hQdeg, hQzero⟩ := h2 T hTcard
  -- two distinct points of S
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < #S by omega)
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show p ∈ (S : Set (ℝ × ℝ)) from hp)).mp hScol
  let L : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (q.2 - p.2) * MvPolynomial.X 0 + MvPolynomial.C (-(q.1 - p.1)) * MvPolynomial.X 1
      + MvPolynomial.C (-((q.2 - p.2) * p.1) + (q.1 - p.1) * p.2)
  have hLeval : ∀ a : ℝ × ℝ, MvPolynomial.eval ![a.1, a.2] L
      = (q.2 - p.2) * (a.1 - p.1) - (q.1 - p.1) * (a.2 - p.2) := by
    intro a
    simp [L]
    ring
  have hL0 : L ≠ 0 := by
    intro h
    have := hLeval (p.1 + (q.2 - p.2), p.2 - (q.1 - p.1))
    rw [h] at this
    simp at this
    have h1 : q.2 - p.2 = 0 := by nlinarith [sq_nonneg (q.2 - p.2), sq_nonneg (q.1 - p.1)]
    have h2 : q.1 - p.1 = 0 := by nlinarith [sq_nonneg (q.2 - p.2), sq_nonneg (q.1 - p.1)]
    exact hpq (Prod.ext (by linarith) (by linarith)).symm
  have hLdeg : L.totalDegree ≤ 1 := by
    have e1 : (MvPolynomial.C (q.2 - p.2) * MvPolynomial.X 0 :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    have e2 : (MvPolynomial.C (-(q.1 - p.1)) * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le e1 e2)
  have hLzero : ∀ a ∈ S, MvPolynomial.eval ![a.1, a.2] L = 0 := by
    intro a ha
    obtain ⟨r, hr⟩ := hv a ha
    obtain ⟨s, hs⟩ := hv q hq
    rw [hLeval, hr, hs]
    simp
    ring
  refine ⟨S ∪ T, Finset.union_subset hSA (hTsub.trans Finset.sdiff_subset), ?_, L * Q,
    mul_ne_zero hL0 hQ0, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hScard, hTcard]
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · intro a ha
    rw [map_mul]
    rcases Finset.mem_union.mp ha with ha | ha
    · rw [hLzero a ha, zero_mul]
    · rw [hQzero a ha, mul_zero]

end OMA.R_Green69_green_69_variants_elekes_szabo_R2
