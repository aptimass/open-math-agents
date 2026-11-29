import FormalConjectures.ErdosProblems.«373»

-- Reduction Erdos373.erdos_373.variants.suranyi.R1 of Erdős Problem 373 — suranyi
-- Credit: @aptimass
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R1

open scoped Nat

/-- No large solution with `a = n - 2`: `(a + 2) ! = a ! * b !`, i.e. `(a + 1) (a + 2) = b !`,
has no solution with `a + 2 > 10`. -/
def H1 : Prop := ∀ a b : ℕ, 10 < a + 2 → 1 < b → b ≤ a → (a + 2) ! = a ! * b ! → False

/-- No large solution with `a < n - 2`. -/
def H2 : Prop := ∀ n a b : ℕ, 10 < n → 1 < b → b ≤ a → a + 2 < n → n ! = a ! * b ! → False

theorem main : H1 → H2 → type_of% @Erdos373.erdos_373.variants.suranyi := by
  intro h1 h2
  ext ⟨n, a, b⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hn, ha, hb, hba, hne⟩
    have hb2 : 2 ≤ b ! := by
      calc 2 = 2 ! := rfl
        _ ≤ b ! := Nat.factorial_le hb
    have hapos : 0 < a ! := Nat.factorial_pos a
    have hlt : a ! < n ! := by rw [h]; nlinarith
    have han : a < n := (Nat.factorial_lt (by omega)).mp hlt
    by_cases hbig : 10 < n
    · exfalso
      rcases Nat.lt_or_ge (a + 2) n with h' | h'
      · exact h2 n a b hbig hb hba h' h
      · have hna : n = a + 2 := by omega
        subst hna
        exact h1 a b hbig hb hba h
    · have hn10 : n ≤ 10 := by omega
      interval_cases n <;> interval_cases a <;> interval_cases b <;>
        simp_all [Nat.factorial]
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end OMA.R_Erdos373_erdos_373_variants_suranyi_R1
