import FormalConjectures.ErdosProblems.«424»
import Mathlib

/-!
Reduction R2 of Erdos Problem 424 (exact natural density of `generatedSet`) into
three pure-`ℕ` counting hypotheses, eliminating `ℝ`, `Filter`, `Topology`, and
`Set.partialDensity` from every hypothesis while discharging the modular split,
the 3-adic orbit contraction on `2 mod 3`, the `2x - 1` bijection into `0 mod 3`,
and the reduction of positive limit to frequently-positive linear counts:

1. `H1`: Frequently-positive pure-`ℕ` linear count (positive upper density).
2. `H2`: Pure-`ℕ` cross-multiplied Cauchy bound on the 3-adic primitive core `B2`
   of `generatedSet ∩ {a | a % 3 = 2}` after removing `3^(k+1) * x - 1`.
3. `H3`: Pure-`ℕ` cross-multiplied Cauchy bound on the odd-factor residual `B0`
   of `generatedSet ∩ {a | a % 3 = 0}` after removing `2 * x - 1`.
-/

open Set Filter Erdos424
open scoped Topology

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R2

/-- Pure-`ℕ` positive upper density: arbitrarily large prefixes contain at least `n / K`
generated elements. -/
def H1 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    n ≤ K * (Erdos424.generatedSet ∩ Set.Iio n).ncard

/-- Pure-`ℕ` Cauchy bound on the 3-adic primitive core of generated elements `≡ 2 (mod 3)`. -/
def H2 : Prop :=
  let B2 := {a : ℕ | a ∈ Erdos424.generatedSet ∧ a % 3 = 2 ∧
    ¬ ∃ k x : ℕ, x ∈ Erdos424.generatedSet ∧ x % 3 = 2 ∧ a + 1 = 3 ^ (k + 1) * x}
  ∀ K : ℕ, 0 < K → ∃ N : ℕ, 0 < N ∧ ∀ m ≥ N, ∀ n ≥ N,
    K * (n * (B2 ∩ Set.Iio m).ncard) ≤ K * (m * (B2 ∩ Set.Iio n).ncard) + m * n

/-- Pure-`ℕ` Cauchy bound on the residual of generated multiples of 3 not of the form `2x - 1`. -/
def H3 : Prop :=
  let B0 := {a : ℕ | a ∈ Erdos424.generatedSet ∧ a % 3 = 0 ∧
    ¬ (2 ∣ a + 1 ∧ (a + 1) / 2 ∈ Erdos424.generatedSet)}
  ∀ K : ℕ, 0 < K → ∃ N : ℕ, 0 < N ∧ ∀ m ≥ N, ∀ n ≥ N,
    K * (n * (B0 ∩ Set.Iio m).ncard) ≤ K * (m * (B0 ∩ Set.Iio n).ncard) + m * n

section Proof

private lemma generation_mono : Monotone sequenceSet :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

private lemma generated_two : 2 ∈ generatedSet :=
  mem_iUnion.mpr ⟨0, by simp [sequenceSet]⟩

private lemma generated_three : 3 ∈ generatedSet :=
  mem_iUnion.mpr ⟨0, by simp [sequenceSet]⟩

private lemma closed_generated {a b : ℕ} (ha : a ∈ generatedSet)
    (hb : b ∈ generatedSet) (hne : a ≠ b) : a * b - 1 ∈ generatedSet := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨max i j + 1, Or.inr
    ⟨a, b, generation_mono (le_max_left _ _) hi, generation_mono (le_max_right _ _) hj, hne, rfl⟩⟩

private lemma generation_constraints (i : ℕ) :
    ∀ n ∈ sequenceSet i, 2 ≤ n ∧ n % 3 ≠ 1 := by
  induction i with
  | zero =>
    intro n hn
    simp only [sequenceSet, mem_insert_iff, mem_singleton_iff] at hn
    rcases hn with rfl | rfl <;> decide
  | succ i ih =>
    intro n hn
    rcases hn with hn | ⟨a, b, ha, hb, _, hn⟩
    · exact ih n hn
    · have ha' := ih a ha
      have hb' := ih b hb
      have hab : 4 ≤ a * b := Nat.mul_le_mul ha'.1 hb'.1
      have hA : a % 3 = 0 ∨ a % 3 = 2 := by omega
      have hB : b % 3 = 0 ∨ b % 3 = 2 := by omega
      have hAB : (a * b) % 3 ≠ 2 := by
        rw [Nat.mul_mod]
        rcases hA with hA | hA <;> rcases hB with hB | hB <;> simp [hA, hB]
      omega

private lemma generated_constraints {n : ℕ} (hn : n ∈ generatedSet) :
    2 ≤ n ∧ n % 3 ≠ 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hn
  exact generation_constraints i n hi

private lemma power_three_generated (k : ℕ) : 3 ^ (k + 1) ∈ generatedSet := by
  have oddPow (j : ℕ) : (3 ^ j : ℕ) % 2 = 1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
  have affine (j : ℕ) : ((3 ^ (j + 1) + 1) / 2 : ℕ) ∈ generatedSet := by
    induction j with
    | zero => exact generated_two
    | succ j ih =>
      have h := oddPow (j + 1)
      have hm : (3 ^ (j + 1) : ℕ) % 3 = 0 := by rw [pow_succ]; simp
      have hne : ((3 ^ (j + 1) + 1) / 2 : ℕ) ≠ 3 := by omega
      have he : ((3 ^ (j + 1 + 1) + 1) / 2 : ℕ) = 3 * ((3 ^ (j + 1) + 1) / 2) - 1 := by
        rw [pow_succ]
        omega
      rw [he]
      exact closed_generated generated_three ih hne.symm
  cases k with
  | zero => exact generated_three
  | succ k =>
    have hpow : (9 : ℕ) ≤ 3 ^ (k + 1 + 1) := by
      change (3 : ℕ) ^ 2 ≤ 3 ^ (k + 1 + 1)
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < (3 : ℕ))).mpr (by omega)
    have h := oddPow (k + 1 + 1)
    have he : (3 ^ (k + 1 + 1) : ℕ) = 2 * ((3 ^ (k + 1 + 1) + 1) / 2) - 1 := by omega
    rw [he]
    exact closed_generated generated_two (affine (k + 1)) (by omega)

private lemma partial_density_eq (S : Set ℕ) (n : ℕ) :
    S.partialDensity univ n = ((S ∩ Iio n).ncard : ℝ) / (n : ℝ) := by
  simp only [Set.partialDensity, inter_univ, univ_inter, Set.ncard_Iio_nat]

private lemma count_union {S T : Set ℕ} (hd : Disjoint S T) (n : ℕ) :
    ((S ∪ T) ∩ Iio n).ncard = (S ∩ Iio n).ncard + (T ∩ Iio n).ncard := by
  rw [union_inter_distrib_right]
  exact Set.ncard_union_eq
    (Set.disjoint_left.mpr fun _ hS hT => Set.disjoint_left.mp hd hS.1 hT.1)
    ((finite_Iio n).subset inter_subset_right) ((finite_Iio n).subset inter_subset_right)

private lemma pure_nat_cauchy_to_real (S : Set ℕ)
    (h : ∀ K : ℕ, 0 < K → ∃ N : ℕ, 0 < N ∧ ∀ m ≥ N, ∀ n ≥ N,
      K * (n * (S ∩ Iio m).ncard) ≤ K * (m * (S ∩ Iio n).ncard) + m * n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |S.partialDensity univ m - S.partialDensity univ n| < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hKpos_r : (0 : ℝ) < K := (div_pos one_pos hε).trans hK
  have hKp : 0 < K := Nat.cast_pos.mp hKpos_r
  have hKε : 1 / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hKpos_r]
    have := (div_lt_iff₀ hε).mp hK
    linarith
  obtain ⟨N, hNp, hN⟩ := h K hKp
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmn : (0 : ℝ) < (m : ℝ) * n := mul_pos hmp hnp
  have h1 : ((K * (n * (S ∩ Iio m).ncard) : ℕ) : ℝ) ≤
      ((K * (m * (S ∩ Iio n).ncard) + m * n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hN m hm n hn)
  have h2 : ((K * (m * (S ∩ Iio n).ncard) : ℕ) : ℝ) ≤
      ((K * (n * (S ∩ Iio m).ncard) + n * m : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hN n hn m hm)
  push_cast at h1 h2
  rw [partial_density_eq, partial_density_eq]
  have hdiff : ((S ∩ Iio m).ncard : ℝ) / m - ((S ∩ Iio n).ncard : ℝ) / n =
      (((S ∩ Iio m).ncard : ℝ) * n - (m : ℝ) * (S ∩ Iio n).ncard) / ((m : ℝ) * n) := by
    field_simp [hmp.ne', hnp.ne']
  rw [hdiff]
  refine (?_ : |(((S ∩ Iio m).ncard : ℝ) * n - (m : ℝ) * (S ∩ Iio n).ncard) / ((m : ℝ) * n)| ≤
      1 / (K : ℝ)).trans_lt hKε
  rw [abs_div, abs_of_pos hmn, div_le_div_iff₀ hmn hKpos_r]
  rcases le_total (((S ∩ Iio m).ncard : ℝ) * n - (m : ℝ) * (S ∩ Iio n).ncard) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg]
    nlinarith
  · rw [abs_of_nonneg hpos]
    nlinarith

private lemma ncard_three (Q : Set ℕ) (n : ℕ) :
    (((fun x : ℕ => 3 * x) '' Q) ∩ Iio n).ncard = (Q ∩ Iio ((n + 2) / 3)).ncard := by
  have eq : ((fun x : ℕ => 3 * x) '' Q) ∩ Iio n =
      (fun x : ℕ => 3 * x) '' (Q ∩ Iio ((n + 2) / 3)) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, by change x < (n + 2) / 3; change 3 * x < n at hy; omega⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxlt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by change 3 * x < n; change x < (n + 2) / 3 at hxlt; omega⟩
  rw [eq]
  exact InjOn.ncard_image fun x _ y _ (he : 3 * x = 3 * y) => by omega

private lemma ncard_mul_sub (d : ℕ) (hd : 0 < d) (Q : Set ℕ) (pos : ∀ x ∈ Q, 0 < x) (n : ℕ) :
    (((fun x : ℕ => d * x - 1) '' Q) ∩ Iio n).ncard = (Q ∩ Iio (n / d + 1)).ncard := by
  have hlt (x : ℕ) (hx : 0 < x) : d * x - 1 < n ↔ x < n / d + 1 := by
    constructor
    · intro h
      have hdiv := Nat.div_add_mod n d
      have hmod : n % d < d := Nat.mod_lt n hd
      have hle : d * x ≤ d * (n / d) + n % d := by omega
      have hlt' : d * x < d * (n / d + 1) := by
        calc d * x ≤ d * (n / d) + n % d := hle
          _ < d * (n / d) + d := by omega
          _ = d * (n / d + 1) := by ring
      exact (Nat.mul_lt_mul_left hd).mp hlt'
    · intro h
      have hle : x ≤ n / d := by omega
      have hmul : d * x ≤ d * (n / d) := Nat.mul_le_mul_left d hle
      have hdiv : d * (n / d) ≤ n := Nat.mul_div_le n d
      have hdx : 1 ≤ d * x := Nat.mul_pos hd hx
      omega
  have eq : ((fun x : ℕ => d * x - 1) '' Q) ∩ Iio n =
      (fun x : ℕ => d * x - 1) '' (Q ∩ Iio (n / d + 1)) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, (hlt x (pos x hx)).mp hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxlt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hlt x (pos x hx)).mpr hxlt⟩
  rw [eq]
  apply InjOn.ncard_image
  intro x hx y hy he
  have hdx : 1 ≤ d * x := Nat.mul_pos hd (pos x hx.1)
  have hdy : 1 ≤ d * y := Nat.mul_pos hd (pos y hy.1)
  change d * x - 1 = d * y - 1 at he
  have hmul : d * x = d * y := by omega
  exact Nat.eq_of_mul_eq_mul_left hd hmul

private lemma count_step (Q : Set ℕ) (m s : ℕ) (hlo : m ≤ s) (hhi : s ≤ m + 1) :
    (Q ∩ Iio m).ncard ≤ (Q ∩ Iio s).ncard ∧ (Q ∩ Iio s).ncard ≤ (Q ∩ Iio m).ncard + 1 := by
  constructor
  · exact ncard_le_ncard (fun _ hx => ⟨hx.1, lt_of_lt_of_le hx.2 hlo⟩)
        ((finite_Iio s).subset inter_subset_right)
  · have hsubset : Q ∩ Iio s ⊆ insert m (Q ∩ Iio m) := by
      intro x hx
      by_cases h : x = m
      · exact Or.inl h
      · have hxs : x < s := hx.2
        exact Or.inr ⟨hx.1, show x < m by omega⟩
    exact (ncard_le_ncard hsubset (((finite_Iio m).subset inter_subset_right :
      (Q ∩ Iio m).Finite).insert m)).trans (ncard_insert_le _ _)

private lemma density_bounds (Q : Set ℕ) (n : ℕ) :
    0 ≤ Q.partialDensity univ n ∧ Q.partialDensity univ n ≤ 1 := by
  rw [partial_density_eq]
  have hle : (Q ∩ Iio n).ncard ≤ n := by
    simpa only [Set.ncard_Iio_nat] using ncard_le_ncard
      (show Q ∩ Iio n ⊆ Iio n from inter_subset_right) (finite_Iio n)
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)⟩

private lemma density_round (d : ℕ) (hd : 0 < d) (Q : Set ℕ) (n s : ℕ) (hn : d ≤ n)
    (hlo : n / d ≤ s) (hhi : s ≤ n / d + 1) :
    |((Q ∩ Iio s).ncard : ℝ) / (n : ℝ) - (1 / (d : ℝ)) * Q.partialDensity univ (n / d)| ≤
      2 / (n : ℝ) := by
  let m := n / d
  let z := Q.partialDensity univ m
  have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hn hd)
  have hdiv := Nat.div_add_mod n d
  have hmod : n % d < d := Nat.mod_lt n hd
  have hrem0 : 0 ≤ (n : ℝ) - (d : ℝ) * (m : ℝ) := by
    have h1 : d * m ≤ n := Nat.mul_div_le n d
    have h1' : (d : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast h1
    linarith
  have hrem1 : (n : ℝ) - (d : ℝ) * (m : ℝ) ≤ (d : ℝ) := by
    have h2 : n ≤ d * m + d := by dsimp [m]; omega
    have h2' : (n : ℝ) ≤ (d : ℝ) * (m : ℝ) + (d : ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨hz0, hz1⟩ := density_bounds Q m
  have hp0 : 0 ≤ ((n : ℝ) - (d : ℝ) * (m : ℝ)) / (d : ℝ) * z :=
    mul_nonneg (div_nonneg hrem0 hdp.le) hz0
  have hp1 : ((n : ℝ) - (d : ℝ) * (m : ℝ)) / (d : ℝ) * z ≤ 1 := by
    have hfrac : ((n : ℝ) - (d : ℝ) * (m : ℝ)) / (d : ℝ) ≤ 1 :=
      (div_le_one hdp).mpr hrem1
    calc ((n : ℝ) - (d : ℝ) * (m : ℝ)) / (d : ℝ) * z
        ≤ 1 * 1 := mul_le_mul hfrac hz1 hz0 zero_le_one
      _ = 1 := one_mul 1
  have hcounts := count_step Q m s hlo hhi
  have hdif0 : 0 ≤ ((Q ∩ Iio s).ncard : ℝ) - (Q ∩ Iio m).ncard :=
    sub_nonneg.mpr (Nat.cast_le.mpr hcounts.1)
  have hdif1 : ((Q ∩ Iio s).ncard : ℝ) - (Q ∩ Iio m).ncard ≤ 1 := by
    have h : ((Q ∩ Iio s).ncard : ℝ) ≤ (Q ∩ Iio m).ncard + 1 := by exact_mod_cast hcounts.2
    linarith
  change |((Q ∩ Iio s).ncard : ℝ) / (n : ℝ) - (1 / (d : ℝ)) * z| ≤ _
  have heq : ((Q ∩ Iio s).ncard : ℝ) / (n : ℝ) - (1 / (d : ℝ)) * z =
      (((Q ∩ Iio s).ncard : ℝ) - (Q ∩ Iio m).ncard -
        (((n : ℝ) - (d : ℝ) * (m : ℝ)) / (d : ℝ) * z)) / (n : ℝ) := by
    dsimp [z]
    rw [partial_density_eq]
    field_simp [hnp.ne', hmp.ne', hdp.ne']
    ring
  rw [heq, abs_div, abs_of_pos hnp]
  apply div_le_div_of_nonneg_right _ hnp.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma reciprocal_small (c δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, c / (n : ℝ) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (c / δ)
  refine ⟨max 3 m, le_max_left _ _, ?_⟩
  intro n hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm' : c < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
  have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  exact (div_le_iff₀ hp).mpr (by nlinarith)

private lemma abs_difference_le (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private lemma contracting_cauchy (f b : ℕ → ℝ)
    (bounds : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |b m - b n| < ε)
    (recurrence : ∀ n : ℕ, 3 ≤ n → |f n - (b n + (2 / 3 : ℝ) * f (n / 3))| ≤ 4 / (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |f m - f n| < ε := by
  let good : Set ℝ := {r | 0 ≤ r ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |f m - f n| ≤ r}
  have hne : good.Nonempty := by
    refine ⟨1, by norm_num, 0, fun m _ n _ => ?_⟩
    obtain ⟨hm0, hm1⟩ := bounds m
    obtain ⟨hn0, hn1⟩ := bounds n
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbb : BddBelow good := ⟨0, fun _ hr => hr.1⟩
  have shrink (r : ℝ) (hr : r ∈ good) (δ : ℝ) (hδ : 0 < δ) :
      (2 / 3 : ℝ) * r + δ ∈ good := by
    obtain ⟨_, L, hL⟩ := hr
    obtain ⟨J, hJ⟩ := hb (δ / 3) (by positivity)
    obtain ⟨K, _, hK⟩ := reciprocal_small 4 (δ / 3) (by positivity)
    refine ⟨by positivity, max (3 * L) (max J K), fun m hm n hn => ?_⟩
    have hB := (hJ m (by omega) n (by omega)).le
    have hF := hL (m / 3) (by omega) (n / 3) (by omega)
    let e (i : ℕ) := f i - (b i + (2 / 3 : ℝ) * f (i / 3))
    have hmE : |e m| ≤ δ / 3 := (recurrence m (by omega)).trans (hK m (by omega))
    have hnE : |e n| ≤ δ / 3 := (recurrence n (by omega)).trans (hK n (by omega))
    have hE : |e m - e n| ≤ δ / 3 + δ / 3 :=
      (abs_difference_le _ _).trans (add_le_add hmE hnE)
    have hmul : |(2 / 3 : ℝ) * (f (m / 3) - f (n / 3))| ≤ (2 / 3 : ℝ) * r := by
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 / 3 : ℝ))]
      exact mul_le_mul_of_nonneg_left hF (by norm_num)
    have heq : f m - f n = ((b m - b n) + (2 / 3 : ℝ) * (f (m / 3) - f (n / 3))) + (e m - e n) := by
      dsimp [e]
      ring
    rw [heq]
    have hcore := abs_add_le (b m - b n) ((2 / 3 : ℝ) * (f (m / 3) - f (n / 3)))
    have htotal := abs_add_le ((b m - b n) + (2 / 3 : ℝ) * (f (m / 3) - f (n / 3))) (e m - e n)
    linarith
  have h0 : 0 ≤ sInf good := le_csInf hne fun _ hr => hr.1
  have hzero : sInf good = 0 := by
    by_contra hneq
    have hp : 0 < sInf good := lt_of_le_of_ne h0 (Ne.symm hneq)
    obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt hne
      (show sInf good < sInf good + sInf good / 10 by linarith)
    have hlower := csInf_le hbb (shrink r hr (sInf good / 10) (by positivity))
    linarith
  intro ε hε
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt hne (by simpa [hzero] using hε)
  obtain ⟨_, N, hN⟩ := hr
  exact ⟨N, fun m hm n hn => (hN m hm n hn).trans_lt hlt⟩

private lemma cauchy_linear_scaled (d : ℕ) (hd : 0 < d) (κ : ℝ) (hκ : 0 ≤ κ) (u v g : ℕ → ℝ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |u m - u n| < ε)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |v m - v n| < ε)
    (estimate : ∀ n : ℕ, 3 ≤ n → |g n - (u n + κ * v (n / d))| ≤ 2 / (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |g m - g n| < ε := by
  intro ε hε
  obtain ⟨Lu, hLu⟩ := hu (ε / 4) (by positivity)
  obtain ⟨Lv, hLv⟩ := hv (ε / (4 * (κ + 1))) (by positivity)
  obtain ⟨K, _, hK⟩ := reciprocal_small 2 (ε / 4) (by positivity)
  refine ⟨max Lu (max (d * Lv) K), fun m hm n hn => ?_⟩
  have hU := hLu m (by omega) n (by omega)
  have hmd : Lv ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith [le_max_left (d * Lv) K, le_max_right Lu (max (d * Lv) K)])
  have hnd : Lv ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith [le_max_left (d * Lv) K, le_max_right Lu (max (d * Lv) K)])
  have hV := (hLv (m / d) hmd (n / d) hnd).le
  let e (j : ℕ) := g j - (u j + κ * v (j / d))
  have hmE : |e m| ≤ ε / 4 := (estimate m (by omega)).trans (hK m (by omega))
  have hnE : |e n| ≤ ε / 4 := (estimate n (by omega)).trans (hK n (by omega))
  have hE : |e m - e n| ≤ ε / 4 + ε / 4 :=
    (abs_difference_le _ _).trans (add_le_add hmE hnE)
  have hmul : |κ * (v (m / d) - v (n / d))| ≤ ε / 4 := by
    rw [abs_mul, abs_of_nonneg hκ]
    have h1 : κ * |v (m / d) - v (n / d)| ≤ κ * (ε / (4 * (κ + 1))) :=
      mul_le_mul_of_nonneg_left hV hκ
    have h2 : κ * (ε / (4 * (κ + 1))) ≤ (κ + 1) * (ε / (4 * (κ + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (κ + 1) * (ε / (4 * (κ + 1))) = ε / 4 := by
      have hkp : (κ + 1) ≠ 0 := by linarith
      field_simp [hkp]
    linarith
  have heq : g m - g n = ((u m - u n) + κ * (v (m / d) - v (n / d))) + (e m - e n) := by
    dsimp [e]
    ring
  rw [heq]
  have hcore := abs_add_le (u m - u n) (κ * (v (m / d) - v (n / d)))
  have htotal := abs_add_le ((u m - u n) + κ * (v (m / d) - v (n / d))) (e m - e n)
  linarith

private lemma proportion_tends_of_cauchy (S : Set ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |S.partialDensity univ m - S.partialDensity univ n| < ε) :
    ∃ α : ℝ, S.HasDensity α := by
  have hSeq : CauchySeq (S.partialDensity univ) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m hm n hn => by simpa [Real.dist_eq] using hN m hm n hn⟩
  exact cauchySeq_tendsto_of_complete hSeq

private lemma split_partial_density (n : ℕ) :
    generatedSet.partialDensity univ n =
      (generatedSet ∩ {a | a % 3 = 0}).partialDensity univ n +
        (generatedSet ∩ {a | a % 3 = 2}).partialDensity univ n := by
  let L : Set ℕ := (generatedSet ∩ {a | a % 3 = 0}) ∩ Iio n
  let R : Set ℕ := (generatedSet ∩ {a | a % 3 = 2}) ∩ Iio n
  have hUnion : L ∪ R = generatedSet ∩ Iio n := by
    ext a
    constructor
    · rintro (h | h) <;> exact ⟨h.1.1, h.2⟩
    · rintro ⟨ha, hn⟩
      have hc := (generated_constraints ha).2
      have hm : a % 3 = 0 ∨ a % 3 = 2 := by omega
      exact hm.elim (fun h => Or.inl ⟨⟨ha, h⟩, hn⟩) (fun h => Or.inr ⟨⟨ha, h⟩, hn⟩)
  have hDis : Disjoint L R := by
    rw [Set.disjoint_left]
    intro a ha hb
    have h0 : a % 3 = 0 := ha.1.2
    have h2 : a % 3 = 2 := hb.1.2
    omega
  have hL : L.Finite := (Set.finite_Iio n).subset Set.inter_subset_right
  have hR : R.Finite := (Set.finite_Iio n).subset Set.inter_subset_right
  simp only [Set.partialDensity, inter_univ, univ_inter]
  change ((generatedSet ∩ Iio n).ncard : ℝ) / (Iio n).ncard =
    (L.ncard : ℝ) / (Iio n).ncard + (R.ncard : ℝ) / (Iio n).ncard
  rw [← hUnion, Set.ncard_union_eq hDis hL hR, Nat.cast_add, add_div]

theorem main : H1 → H2 → H3 → type_of% @Erdos424.erdos_424.variants.exact_density := by
  intro h1 h2 h3
  let A : Set ℕ := generatedSet ∩ {x : ℕ | x % 3 = 2}
  let G0 : Set ℕ := generatedSet ∩ {x : ℕ | x % 3 = 0}
  let B2 : Set ℕ := {a : ℕ | a ∈ generatedSet ∧ a % 3 = 2 ∧
    ¬ ∃ k x : ℕ, x ∈ generatedSet ∧ x % 3 = 2 ∧ a + 1 = 3 ^ (k + 1) * x}
  let B0 : Set ℕ := {a : ℕ | a ∈ generatedSet ∧ a % 3 = 0 ∧
    ¬ (2 ∣ a + 1 ∧ (a + 1) / 2 ∈ generatedSet)}
  let Q : Set ℕ := {q : ℕ | ∃ k x : ℕ, x ∈ A ∧ q = 3 ^ k * x}
  let U : Set ℕ := (fun x : ℕ => 3 * x - 1) '' Q
  let W0 : Set ℕ := (fun x : ℕ => 2 * x - 1) '' A
  have hB2Real := pure_nat_cauchy_to_real B2 h2
  have hB0Real := pure_nat_cauchy_to_real B0 h3
  have Apos : ∀ x ∈ A, 0 < x := fun x hx => by
    have := (generated_constraints hx.1).1; omega
  have Qpos : ∀ q ∈ Q, 0 < q := by
    rintro q ⟨k, x, hx, rfl⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Apos x hx)
  have hU (z : ℕ) : z ∈ U ↔ ∃ k x : ℕ, x ∈ A ∧ z + 1 = 3 ^ (k + 1) * x := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hp := Qpos q hq
      obtain ⟨k, x, hx, rfl⟩ := hq
      refine ⟨k, x, hx, ?_⟩
      change 3 * (3 ^ k * x) - 1 + 1 = 3 ^ (k + 1) * x
      rw [pow_succ, show 3 ^ k * 3 * x = 3 * (3 ^ k * x) by ac_rfl]
      omega
    · rintro ⟨k, x, hx, hz⟩
      refine ⟨3 ^ k * x, ⟨k, x, hx, rfl⟩, ?_⟩
      change 3 * (3 ^ k * x) - 1 = z
      rw [pow_succ, show 3 ^ k * 3 * x = 3 * (3 ^ k * x) by ac_rfl] at hz
      omega
  have Usub : U ⊆ A := by
    intro z hz
    obtain ⟨k, x, hx, heq⟩ := (hU z).mp hz
    have hp : (3 ^ (k + 1) : ℕ) % 3 = 0 := by rw [pow_succ]; simp
    have hxmod : x % 3 = 2 := hx.2
    have hne : (3 ^ (k + 1) : ℕ) ≠ x := fun he => by rw [he] at hp; omega
    have hg := closed_generated (power_three_generated k) hx.1 hne
    have hz' : z = 3 ^ (k + 1) * x - 1 := by omega
    have hprod : (z + 1) % 3 = 0 := by rw [heq, Nat.mul_mod, hp]; simp
    exact ⟨hz' ▸ hg, by change z % 3 = 2; omega⟩
  have hUpper : Q = A ∪ ((fun x : ℕ => 3 * x) '' Q) := by
    ext q
    constructor
    · rintro ⟨k, x, hx, rfl⟩
      cases k with
      | zero => exact Or.inl (by simpa using hx)
      | succ k =>
        refine Or.inr ⟨3 ^ k * x, ⟨k, x, hx, rfl⟩, ?_⟩
        change 3 * (3 ^ k * x) = 3 ^ (k + 1) * x
        rw [pow_succ]; ac_rfl
    · rintro (ha | ⟨y, ⟨k, x, hx, rfl⟩, rfl⟩)
      · exact ⟨0, q, ha, by simp⟩
      · refine ⟨k + 1, x, hx, ?_⟩
        change 3 * (3 ^ k * x) = 3 ^ (k + 1) * x
        rw [pow_succ]; ac_rfl
  have hUpperDis : Disjoint A ((fun x : ℕ => 3 * x) '' Q) := by
    apply Set.disjoint_left.mpr
    rintro _ ha ⟨q, _, rfl⟩
    have h : (3 * q) % 3 = 2 := ha.2
    omega
  have hLower : A = B2 ∪ U := by
    ext z
    constructor
    · intro hz
      by_cases h : z ∈ U
      · exact Or.inr h
      · refine Or.inl ⟨hz.1, hz.2, fun ⟨k, x, hx, hm, he⟩ => h ((hU z).mpr ⟨k, x, ⟨hx, hm⟩, he⟩)⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.1⟩
      · exact Usub h
  have hLowerDis : Disjoint B2 U := by
    apply Set.disjoint_left.mpr
    intro z hb hu
    obtain ⟨k, x, hx, he⟩ := (hU z).mp hu
    exact hb.2.2 ⟨k, x, hx.1, hx.2, he⟩
  have qCount (n : ℕ) :
      (Q ∩ Iio n).ncard = (A ∩ Iio n).ncard + (Q ∩ Iio ((n + 2) / 3)).ncard := by
    calc (Q ∩ Iio n).ncard = ((A ∪ ((fun x : ℕ => 3 * x) '' Q)) ∩ Iio n).ncard :=
          congrArg (fun S => (S ∩ Iio n).ncard) hUpper
      _ = _ := by rw [count_union hUpperDis n, ncard_three]
  have aCount (n : ℕ) :
      (A ∩ Iio n).ncard = (B2 ∩ Iio n).ncard + (Q ∩ Iio (n / 3 + 1)).ncard := by
    calc (A ∩ Iio n).ncard = ((B2 ∪ U) ∩ Iio n).ncard :=
          congrArg (fun S => (S ∩ Iio n).ncard) hLower
      _ = _ := by
          rw [count_union hLowerDis n]
          exact congrArg ((B2 ∩ Iio n).ncard + ·) (ncard_mul_sub 3 (by decide) Q Qpos n)
  let c0 (n : ℕ) : ℝ := ((Q ∩ Iio ((n + 2) / 3)).ncard : ℝ) / (n : ℝ)
  let c1 (n : ℕ) : ℝ := ((Q ∩ Iio (n / 3 + 1)).ncard : ℝ) / (n : ℝ)
  have fEq (n : ℕ) : Q.partialDensity univ n = A.partialDensity univ n + c0 n := by
    dsimp only [c0]
    rw [partial_density_eq, partial_density_eq, qCount, Nat.cast_add, add_div]
  have gEq (n : ℕ) : A.partialDensity univ n = B2.partialDensity univ n + c1 n := by
    dsimp only [c1]
    rw [partial_density_eq, partial_density_eq, aCount, Nat.cast_add, add_div]
  have e0 (n : ℕ) (hn : 3 ≤ n) : |c0 n - (1 / (3 : ℝ)) * Q.partialDensity univ (n / 3)| ≤ 2 / (n : ℝ) :=
    density_round 3 (by decide) Q n ((n + 2) / 3) hn (by omega) (by omega)
  have e1 (n : ℕ) (hn : 3 ≤ n) : |c1 n - (1 / (3 : ℝ)) * Q.partialDensity univ (n / 3)| ≤ 2 / (n : ℝ) :=
    density_round 3 (by decide) Q n (n / 3 + 1) hn (by omega) (by omega)
  have hQCauchy := contracting_cauchy (Q.partialDensity univ) (B2.partialDensity univ)
    (density_bounds Q) hB2Real (fun n hn => by
      have he : Q.partialDensity univ n - (B2.partialDensity univ n + (2 / 3 : ℝ) * Q.partialDensity univ (n / 3)) =
          (c0 n - (1 / (3 : ℝ)) * Q.partialDensity univ (n / 3)) +
            (c1 n - (1 / (3 : ℝ)) * Q.partialDensity univ (n / 3)) := by
        norm_num
        linarith [fEq n, gEq n]
      rw [he]
      calc _ ≤ |c0 n - (1 / (3 : ℝ)) * Q.partialDensity univ (n / 3)| +
              |c1 n - (1 / (3 : ℝ)) * Q.partialDensity univ (n / 3)| := abs_add_le _ _
        _ ≤ 2 / (n : ℝ) + 2 / (n : ℝ) := add_le_add (e0 n hn) (e1 n hn)
        _ = 4 / (n : ℝ) := by ring)
  -- Recover Cauchy for `A` via `A.partialDensity = B2.partialDensity + c1`
  have hACauchy := cauchy_linear_scaled 3 (by decide) (1 / 3 : ℝ) (by norm_num)
    (B2.partialDensity univ) (Q.partialDensity univ) (A.partialDensity univ) hB2Real hQCauchy
    (fun n hn => by
      have he : A.partialDensity univ n - (B2.partialDensity univ n + (1 / 3 : ℝ) * Q.partialDensity univ (n / 3)) =
          c1 n - (1 / (3 : ℝ)) * Q.partialDensity univ (n / 3) := by
        norm_num
        linarith [gEq n]
      rw [he]
      exact e1 n hn)
  -- Now establish `G0 = B0 ∪ W0` and recover Cauchy for `G0` from `B0` and `A`
  have hW0 (z : ℕ) : z ∈ W0 ↔ z % 3 = 0 ∧ 2 ∣ z + 1 ∧ (z + 1) / 2 ∈ generatedSet := by
    constructor
    · rintro ⟨x, hx, hzx⟩
      change 2 * x - 1 = z at hzx
      have hx2 := (generated_constraints hx.1).1
      have hxm : x % 3 = 2 := hx.2
      exact ⟨by omega, ⟨x, by omega⟩, (show (z + 1) / 2 = x by omega) ▸ hx.1⟩
    · rintro ⟨hz0, hdiv2, hmem⟩
      let x := (z + 1) / 2
      have h2x : 2 * x = z + 1 := by dsimp [x]; omega
      have hx2 := (generated_constraints hmem).1
      have hxm : x % 3 = 2 := by omega
      exact ⟨x, ⟨hmem, hxm⟩, show 2 * x - 1 = z by omega⟩
  have W0sub : W0 ⊆ G0 := by
    rintro z ⟨x, hx, rfl⟩
    have hx2 := (generated_constraints hx.1).1
    have hxm : x % 3 = 2 := hx.2
    by_cases heq2 : x = 2
    · subst x
      exact ⟨generated_three, by decide⟩
    · exact ⟨closed_generated generated_two hx.1 (Ne.symm heq2), by change (2 * x - 1) % 3 = 0; omega⟩
  have hG0Split : G0 = B0 ∪ W0 := by
    ext z
    constructor
    · intro hz
      by_cases h : z ∈ W0
      · exact Or.inr h
      · exact Or.inl ⟨hz.1, hz.2, fun hh => h ((hW0 z).mpr ⟨hz.2, hh.1, hh.2⟩)⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.1⟩
      · exact W0sub h
  have hG0Dis : Disjoint B0 W0 := by
    apply Set.disjoint_left.mpr
    intro z hb hw
    have hw' := (hW0 z).mp hw
    exact hb.2.2 ⟨hw'.2.1, hw'.2.2⟩
  have g0Count (n : ℕ) :
      (G0 ∩ Iio n).ncard = (B0 ∩ Iio n).ncard + (A ∩ Iio (n / 2 + 1)).ncard := by
    calc (G0 ∩ Iio n).ncard = ((B0 ∪ W0) ∩ Iio n).ncard :=
          congrArg (fun S => (S ∩ Iio n).ncard) hG0Split
      _ = _ := by
          rw [count_union hG0Dis n]
          exact congrArg ((B0 ∩ Iio n).ncard + ·) (ncard_mul_sub 2 (by decide) A Apos n)
  let c2 (n : ℕ) : ℝ := ((A ∩ Iio (n / 2 + 1)).ncard : ℝ) / (n : ℝ)
  have g0Eq (n : ℕ) : G0.partialDensity univ n = B0.partialDensity univ n + c2 n := by
    dsimp only [c2]
    rw [partial_density_eq, partial_density_eq, g0Count, Nat.cast_add, add_div]
  have e2 (n : ℕ) (hn : 3 ≤ n) : |c2 n - (1 / (2 : ℝ)) * A.partialDensity univ (n / 2)| ≤ 2 / (n : ℝ) :=
    density_round 2 (by decide) A n (n / 2 + 1) (by omega) (by omega) (by omega)
  have hG0Cauchy := cauchy_linear_scaled 2 (by decide) (1 / 2 : ℝ) (by norm_num)
    (B0.partialDensity univ) (A.partialDensity univ) (G0.partialDensity univ) hB0Real hACauchy
    (fun n hn => by
      have he : G0.partialDensity univ n - (B0.partialDensity univ n + (1 / 2 : ℝ) * A.partialDensity univ (n / 2)) =
          c2 n - (1 / (2 : ℝ)) * A.partialDensity univ (n / 2) := by
        norm_num
        linarith [g0Eq n]
      rw [he]
      exact e2 n hn)
  obtain ⟨α0, hα0⟩ := proportion_tends_of_cauchy G0 hG0Cauchy
  obtain ⟨α2, hα2⟩ := proportion_tends_of_cauchy A hACauchy
  have hHas : generatedSet.HasDensity (α0 + α2) := by
    unfold Set.HasDensity at hα0 hα2 ⊢
    simp only [split_partial_density]
    exact hα0.add hα2
  -- Deduce `0 < α0 + α2` from `hHas` and `H1` (positive upper density)
  obtain ⟨K, hKp, hFreq⟩ := h1
  have hKpos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hKp
  have hPos : 0 < α0 + α2 := by
    by_contra hgt
    have hle : α0 + α2 ≤ 0 := le_of_not_gt hgt
    have hε : 0 < 1 / (2 * (K : ℝ)) := by positivity
    have hev : ∀ᶠ n : ℕ in atTop,
        generatedSet.partialDensity univ n < (α0 + α2) + 1 / (2 * (K : ℝ)) :=
      hHas.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    obtain ⟨n, hnN, hnCount⟩ := hFreq N
    have hupper : generatedSet.partialDensity univ n < 1 / (2 * (K : ℝ)) :=
      (hN n (by omega)).trans_le (by linarith)
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlower_nat : (n : ℝ) ≤ (K : ℝ) * ((generatedSet ∩ Iio n).ncard : ℝ) := by
      exact_mod_cast hnCount
    have hlower : 1 / (K : ℝ) ≤ generatedSet.partialDensity univ n := by
      rw [partial_density_eq, div_le_div_iff₀ hKpos_r hnp]
      linarith
    have hhalf : (1 : ℝ) / (2 * (K : ℝ)) = (1 / 2 : ℝ) * (1 / (K : ℝ)) := by ring
    have h1K : 0 < 1 / (K : ℝ) := by positivity
    linarith
  exact ⟨α0 + α2, hPos, hHas⟩

end Proof

end OMA.R_Erdos424_erdos_424_variants_exact_density_R2
