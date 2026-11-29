import FormalConjectures.ErdosProblems.«373»

-- Reduction Erdos373.erdos_373.variants.maximal_solution.R2 of Erdős Problem 373 — maximal solution
-- Credit: @aptimass
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split by the gap n - a_1 (membership of (16, [14, 5, 2]) is proved inside main):
--   H1: no solution with n > 16 has gap exactly 2, i.e. n (n - 1) is not a product of factorials.
--   H2: every solution with n > 16 has gap at most 2 (no solution with a_1 ≤ n - 3).

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R2

def H1 : Prop := ∀ n : ℕ, ∀ l : List ℕ, 16 < n → (n, l) ∈ Erdos373.S → l.headI + 2 ≠ n

def H2 : Prop := ∀ n : ℕ, ∀ l : List ℕ, 16 < n → (n, l) ∈ Erdos373.S → n ≤ l.headI + 2

theorem main : H1 → H2 → type_of% @Erdos373.erdos_373.variants.maximal_solution := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide⟩
  · rintro ⟨n, l⟩ hs
    by_contra hn
    have hn' : 16 < n := by simpa using hn
    have a := h1 n l hn' hs
    have b := h2 n l hn' hs
    have c : l.headI < n - 1 := hs.2.2.1
    omega

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R2
