import FormalConjectures.OEIS.«262403»

/-!
# A sumset and a midpoint condition for A262403

Credit: @aptimass

Write P(i) for the number of primes up to the i-th triangular number.
An ordinary sumset allows the same index twice. If P(n) = 2 P(c), a
second index attaining P(c) already gives two summands. When c is the
unique such index, two distinct summands must lie on opposite sides
of c, with equally many primes in the intervening triangular intervals.
Monotonicity and positivity put both summands strictly before n.
-/

namespace OMA.R_OeisA262403_conjecture_1_R2

open OeisA262403
open scoped Pointwise

private theorem triangular_mono : Monotone Nat.triangular := by
  intro i j hij
  unfold Nat.triangular
  gcongr

private theorem count_mono : Monotone primeCountTriangular :=
  Nat.monotone_primeCounting.comp triangular_mono

private theorem interval_count {i j : ℕ} (h : i ≤ j) :
    ((Finset.Ioc (Nat.triangular i) (Nat.triangular j)).filter Nat.Prime).card =
      primeCountTriangular j - primeCountTriangular i := by
  have he : (Finset.Ioc (Nat.triangular i) (Nat.triangular j)).filter Nat.Prime =
      (Nat.triangular j).primesLE \ (Nat.triangular i).primesLE := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hl, hr⟩, hp⟩
      exact ⟨⟨hr, hp⟩, fun hle => hl.not_ge hle.1⟩
    · rintro ⟨⟨hr, hp⟩, hnot⟩
      exact ⟨⟨lt_of_not_ge (fun hle => hnot ⟨hle, hp⟩), hr⟩, hp⟩
  rw [he, Finset.card_sdiff_of_subset (Nat.primesLE_mono (triangular_mono h))]
  simp [Nat.primesLE_card_eq_primeCounting, primeCountTriangular]

private theorem positive_of_sum {n i j : ℕ} (hi : 2 ≤ i) (hij : i < j)
    (hs : primeCountTriangular n = primeCountTriangular i + primeCountTriangular j) :
    0 < a n := by
  have htwo : 0 < primeCountTriangular 2 := by decide
  have hsmall := count_mono hi
  have hjn : j < n := by
    by_contra! h
    have := count_mono h
    omega
  unfold a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨i, Finset.mem_Icc.mpr ⟨hi, by omega⟩, Finset.card_pos.mpr ?_⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hs⟩⟩

/-- All required values belong to the ordinary sumset of values from index two onward. -/
def H1 : Prop :=
  primeCountTriangular '' Set.Ioi 4 ⊆
    (primeCountTriangular '' Set.Ici 2) + (primeCountTriangular '' Set.Ici 2)

/-- When an isolated value has an attained double, match the prime counts
in two intervals meeting at its triangular endpoint. -/
def H2 : Prop :=
  ∀ c : ℕ, 2 < c →
    primeCountTriangular (c - 1) < primeCountTriangular c →
    primeCountTriangular c < primeCountTriangular (c + 1) →
    2 * primeCountTriangular c ∈ Set.range primeCountTriangular →
    ∃ i j : ℕ, 2 ≤ i ∧ i < c ∧ c < j ∧
      ((Finset.Ioc (Nat.triangular i) (Nat.triangular c)).filter Nat.Prime).card =
      ((Finset.Ioc (Nat.triangular c) (Nat.triangular j)).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @OeisA262403.conjecture_1 := by
  intro hsum hmid n hn
  obtain ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, hs⟩ :=
    hsum (Set.mem_image_of_mem primeCountTriangular hn)
  change 2 ≤ i at hi
  change 2 ≤ j at hj
  change primeCountTriangular i + primeCountTriangular j = primeCountTriangular n at hs
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact positive_of_sum hi hij hs.symm
  · have hlarge : 2 < i := by
      have h5 := count_mono (show 5 ≤ n by omega)
      have hval5 : primeCountTriangular 5 = 6 := by decide
      have hval2 : primeCountTriangular 2 = 2 := by decide
      by_contra! h
      have := count_mono h
      omega
    have hleft := count_mono (Nat.sub_le i 1)
    have hright := count_mono (Nat.le_succ i)
    rcases hleft.lt_or_eq with hl | hl
    · rcases hright.lt_or_eq with hr | hr
      · obtain ⟨k, m, hk, hki, him, he⟩ := hmid i hlarge hl hr ⟨n, by omega⟩
        rw [interval_count hki.le, interval_count him.le] at he
        have := count_mono hki.le
        have := count_mono him.le
        exact positive_of_sum hk (hki.trans him) (by omega)
      · exact positive_of_sum hi (Nat.lt_succ_self i) (by omega)
    · exact positive_of_sum (i := i - 1) (j := i) (by omega) (by omega) (by omega)
  · exact positive_of_sum hj hji (by omega)

end OMA.R_OeisA262403_conjecture_1_R2
