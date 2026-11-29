import FormalConjectures.ErdosProblems.«1182»

-- Reduction Erdos1182.erdos_1182.variants.brandt_expects.R2 of Erdős Problem 1182 — brandt expects
-- Credit: @aptimass
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Unlike R1 (which splits the conjunction but keeps `F`), this reduction removes the `sSup` in the
-- definition of `F`: both steps are plain statements about connected graphs on `Fin n`.

namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R2

/-- Lower half, graph form (the open half): for all large `n`, every connected graph on `n`
vertices with at most `2 n + 1` edges is `3`-good. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
    G.edgeSet.ncard ≤ 2 * n + 1 → Erdos1182.IsTriangleGood G

/-- Upper half, graph form: for all large `n` there is a connected graph on `n` vertices with
fewer than `6 n` edges that is not `3`-good. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n), G.Connected ∧
    G.edgeSet.ncard < 6 * n ∧ ¬ Erdos1182.IsTriangleGood G

theorem main : H1 → H2 → type_of% @Erdos1182.erdos_1182.variants.brandt_expects := by
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 6] with n hn1 hn2 hn6
  constructor
  · have hch : 2 * n + 1 ≤ n.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn6
      simp only [show 6 + m - 1 = 5 + m by omega]
      nlinarith
    exact Erdos1182.le_F hch hn1
  · obtain ⟨G, hG, hlt, hbad⟩ := hn2
    by_contra hcon
    have hle : G.edgeSet.ncard ≤ Erdos1182.F n := by omega
    set S : Set ℕ := {q : ℕ | q ≤ n.choose 2 ∧
      ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q →
        Erdos1182.IsTriangleGood G} with hS
    have hF : Erdos1182.F n = sSup S := rfl
    by_cases hne : S.Nonempty
    · have hmem : sSup S ∈ S := Nat.sSup_mem hne ⟨n.choose 2, fun p hp => hp.1⟩
      rw [← hF] at hmem
      exact hbad (hmem.2 G hG hle)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hF, hne] at hcon
      simp at hcon
      omega

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R2
