import FormalConjectures.OEIS.«255916»

/-!
# Descent at 29 for the heptagonal, octagonal and nonagonal sum

Multiplying the completed norm `210*n + 211` by `29^2` sends `n` to
`841*n + 844`. The binary identities `19^2 + 120*2^2 = 29^2` and
`13^2 + 168*2^2 = 29^2` give different changes of variables near the
two boundaries of the ordinary polygonal indices.

Credit: @aptimass
-/

namespace OMA.R_OeisA255916_conjecture_1_R3

private theorem heptagonal_twice (k : ℤ) :
    2 * (Nat.generalizedPolygonalNumber 7 k : ℤ) = 5 * k ^ 2 - 3 * k := by
  obtain ⟨t, ht⟩ := k.even_mul_pred_self
  have he : 5 * k ^ 2 - 3 * k = 2 * (5 * t + k) := by linarith only [ht]
  have hn : 0 ≤ 5 * t + k := by
    by_cases h : k ≤ 0
    · nlinarith [sq_nonneg k]
    · nlinarith [mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ 5*k-3)]
  unfold Nat.generalizedPolygonalNumber
  norm_num [he, hn]

private theorem polygonal_twice (m x : ℕ) :
    2 * (Nat.polygonalNumber (m + 2) x : ℤ) =
      (m : ℤ) * (x : ℤ) ^ 2 - m * x + 2 * x := by
  have hd : 2 ∣ m * x * (x - 1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right x.even_mul_pred_self.two_dvd m
  have h := Nat.div_mul_cancel hd
  cases x with
  | zero => simp
  | succ x =>
    simp only [Nat.succ_sub_one] at h
    unfold Nat.polygonalNumber
    simp only [Nat.add_sub_cancel, Nat.succ_sub_one]
    zify at h ⊢
    push_cast at *
    linarith only [h]

private theorem sum_formula (k : ℤ) (x y : ℕ) :
    2 * ((Nat.generalizedPolygonalNumber 7 k + Nat.polygonalNumber 8 x +
      Nat.polygonalNumber 9 y : ℕ) : ℤ) =
      5*k^2 - 3*k + 6*(x : ℤ)^2 - 4*x + 7*(y : ℤ)^2 - 5*y := by
  push_cast
  have hx := polygonal_twice 6 x
  have hy := polygonal_twice 7 y
  norm_num1 at hx hy
  linarith only [heptagonal_twice k, hx, hy]

private theorem positive_iff (n : ℕ) :
    0 < OeisA255916.a n ↔ ∃ k x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧
      5*k^2 - 3*k + 6*x^2 - 4*x + 7*y^2 - 5*y = 2*(n : ℤ) := by
  unfold OeisA255916.a
  simp only [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_range, Nat.pos_iff_ne_zero, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, not_not]
  constructor
  · rintro ⟨i, _, x, _, y, _, h⟩
    refine ⟨(i : ℤ) - (n + 1 : ℤ), x, y, by positivity, by positivity, ?_⟩
    rw [← sum_formula, h]
  · rintro ⟨k,x,y,hx,hy,h⟩
    have hsum := sum_formula k x.toNat y.toNat
    rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, h] at hsum
    have he : Nat.generalizedPolygonalNumber 7 k + Nat.polygonalNumber 8 x.toNat +
        Nat.polygonalNumber 9 y.toNat = n := by omega
    have hxb : x.toNat ≤ n := by unfold Nat.polygonalNumber at he; omega
    have hyb : y.toNat ≤ n := by unfold Nat.polygonalNumber at he; omega
    have hk := heptagonal_twice k
    have hk₀ : 0 ≤ k * (k-1) := by
      rcases le_or_gt k 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hbound : -(n : ℤ) ≤ k ∧ k ≤ n := by
      have hle : (Nat.generalizedPolygonalNumber 7 k : ℤ) ≤ n := by omega
      constructor <;> nlinarith [sq_nonneg k]
    let i := (k + (n : ℤ) + 1).toNat
    have hi : (i : ℤ) = k + n + 1 := Int.toNat_of_nonneg (by omega)
    exact ⟨i, by omega, x.toNat, by omega, y.toNat, by omega, by
      rwa [show (i : ℤ) - (n + 1 : ℤ) = k by omega]⟩

/-- The changes of indices keep the octagonal and nonagonal indices nonnegative. -/
theorem dilate (n : ℕ) (h : 0 < OeisA255916.a n) :
    0 < OeisA255916.a (841*n+844) := by
  obtain ⟨k,x,y,hx,hy,hs⟩ := (positive_iff n).mp h
  apply (positive_iff _).mpr
  by_cases hzero : y = 0
  · subst y
    rcases show x = 0 ∨ x = 1 ∨ 2 ≤ x by omega with h | h | h
    · subst x
      exact ⟨-29*k+9, 6, 13, by decide, by decide, by push_cast; linarith only [hs]⟩
    · subst x
      exact ⟨-29*k+9, 10, 19, by decide, by decide, by push_cast; linarith only [hs]⟩
    · exact ⟨-29*k+9, 13*x-14, 24*x-3, by omega, by omega, by push_cast; linarith only [hs]⟩
  · by_cases hk : k ≤ 0
    · exact ⟨-19*k-24*x+14, 19*x-20*k, 29*y-10, by omega, by omega, by
        push_cast; linarith only [hs]⟩
    · exact ⟨-19*k+24*x-2, 19*x+20*k-12, 29*y-10, by omega, by omega, by
        push_cast; linarith only [hs]⟩

/-- Norms coprime to 29. -/
def H1 : Prop := ∀ n : ℕ, ¬ 29 ∣ 210*n+211 → 0 < OeisA255916.a n

/-- Norms divisible by 29 exactly once. -/
def H2 : Prop := ∀ n : ℕ, 29 ∣ 210*n+211 → ¬ 841 ∣ 210*n+211 → 0 < OeisA255916.a n

theorem main : H1 → H2 → type_of% @OeisA255916.conjecture_1 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h29 : 29 ∣ 210*n+211
    · by_cases h841 : 841 ∣ 210*n+211
      · obtain ⟨q,hq⟩ := h841
        have he : n = 841*(q/210) + 3 := by omega
        by_cases hsmall : q/210 = 0
        · have hn : n = 3 := by omega
          rw [hn, OeisA255916.a_3]
          decide
        · let m := q/210-1
          have hn : n = 841*m+844 := by dsimp [m]; omega
          exact hn ▸ dilate m (ih m (by omega))
      · exact h2 n h29 h841
    · exact h1 n h29

end OMA.R_OeisA255916_conjecture_1_R3
