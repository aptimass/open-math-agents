import FormalConjectures.ErdosProblems.«102»

/-!
# Reduction R2 of Erdős Problem 102 (five-points variant)

Splits the target into three steps:
- `H1`: the pure point-set collinear-quadruple subquadratic bound in the non-vacuous regime
  `13 ≤ m` (Erdős Problem 101 form, free of `Erdos102` definitions, `AffineSubspace`, and `ℕ∞`);
- `H2`: every collinear 5-point subset of `P` witnesses a line containing at least 5 points of `P`
  (proved below as `h2_holds`);
- `H3`: when every line contains fewer than 5 points of `P`, `richLineCount P` is bounded above by
  the number of collinear 4-point subsets of `P` (proved below as `h3_holds`).
-/

open EuclideanGeometry Filter

namespace OMA.R_Erdos102_erdos_102_variants_five_R2

def H1 : Prop :=
  ∀ m : ℕ, 13 ≤ m → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℝ², P.card = n →
      (∀ S : Finset ℝ², S ⊆ P → S.card = 5 → ¬ Collinear ℝ (S : Set ℝ²)) →
      m * {Q : Finset ℝ² | Q ⊆ P ∧ Q.card = 4 ∧ Collinear ℝ (Q : Set ℝ²)}.ncard < n ^ 2

def H2 : Prop :=
  ∀ P : Finset ℝ², ∀ S : Finset ℝ², S ⊆ P → S.card = 5 →
    Collinear ℝ (S : Set ℝ²) →
    ∃ L : AffineSubspace ℝ ℝ², IsLine L ∧ 5 ≤ Erdos102.pointsOn P L

def H3 : Prop :=
  ∀ P : Finset ℝ²,
    (∀ L : AffineSubspace ℝ ℝ², IsLine L → Erdos102.pointsOn P L < 5) →
    Erdos102.richLineCount P ≤
      {Q : Finset ℝ² | Q ⊆ P ∧ Q.card = 4 ∧ Collinear ℝ (Q : Set ℝ²)}.ncard

lemma range_pair_eq (p₁ p₂ : ℝ²) :
    Set.range ![p₁, p₂] = ({p₁, p₂} : Set ℝ²) := by
  ext x
  simp [or_comm]

lemma isLine_affineSpan_pair {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) :
    IsLine (affineSpan ℝ ({p₁, p₂} : Set ℝ²)) := by
  unfold IsLine
  rw [direction_affineSpan, ← range_pair_eq]
  exact (affineIndependent_of_ne ℝ hne).finrank_vectorSpan (Fintype.card_fin 2)

lemma affineSpan_pair_eq_of_isLine {L : AffineSubspace ℝ ℝ²} (hL : IsLine L)
    {p₁ p₂ : ℝ²} (hp₁ : p₁ ∈ L) (hp₂ : p₂ ∈ L) (hne : p₁ ≠ p₂) :
    affineSpan ℝ ({p₁, p₂} : Set ℝ²) = L := by
  have hi : AffineIndependent ℝ ![p₁, p₂] := affineIndependent_of_ne ℝ hne
  rw [← range_pair_eq]
  refine hi.affineSpan_eq_of_le_of_card_eq_finrank_add_one ?_ ?_
  · rw [range_pair_eq, affineSpan_le]
    rintro x (rfl | rfl)
    · exact hp₁
    · exact hp₂
  · rw [Fintype.card_fin, hL]

lemma collinear_of_isLine {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) {s : Set ℝ²}
    (hs : s ⊆ (L : Set ℝ²)) : Collinear ℝ s := by
  have hsub : vectorSpan ℝ (L : Set ℝ²) ≤ L.direction := by
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr subset_rfl)
  have hfin : Module.finrank ℝ (vectorSpan ℝ (L : Set ℝ²)) ≤ 1 := by
    calc
      Module.finrank ℝ (vectorSpan ℝ (L : Set ℝ²)) ≤ Module.finrank ℝ L.direction :=
        Submodule.finrank_mono hsub
      _ = 1 := hL
  exact (collinear_iff_finrank_le_one.mpr hfin).subset hs

lemma h2_holds : H2 := by
  intro P S hSP hScard hScol
  have h1lt : 1 < S.card := by omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1lt
  refine ⟨affineSpan ℝ ({p₁, p₂} : Set ℝ²), isLine_affineSpan_pair hne, ?_⟩
  classical
  unfold Erdos102.pointsOn
  rw [← hScard]
  refine Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨hSP hx, ?_⟩)
  exact hScol.mem_affineSpan_of_mem_of_ne
    (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) (Finset.mem_coe.mpr hx) hne

lemma h3_holds : H3 := by
  intro P hno5
  classical
  unfold Erdos102.richLineCount
  refine Set.ncard_le_ncard_of_injOn (fun L => P.filter (· ∈ L)) ?_ ?_ ?_
  · rintro L ⟨hL, h3⟩
    have hlt5 : Erdos102.pointsOn P L < 5 := hno5 L hL
    have hcard4 : (P.filter (· ∈ L)).card = 4 := by
      unfold Erdos102.pointsOn at h3 hlt5
      omega
    refine ⟨Finset.filter_subset _ _, hcard4, ?_⟩
    refine collinear_of_isLine hL ?_
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  · rintro L₁ ⟨hL₁, h3₁⟩ L₂ ⟨hL₂, _⟩ hfeq
    dsimp at hfeq
    have h1lt : 1 < (P.filter (· ∈ L₁)).card := by
      unfold Erdos102.pointsOn at h3₁
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1lt
    have hp₁' : p₁ ∈ P.filter (· ∈ L₂) := hfeq ▸ hp₁
    have hp₂' : p₂ ∈ P.filter (· ∈ L₂) := hfeq ▸ hp₂
    have h1 : affineSpan ℝ ({p₁, p₂} : Set ℝ²) = L₁ :=
      affineSpan_pair_eq_of_isLine hL₁ (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 hne
    have h2 : affineSpan ℝ ({p₁, p₂} : Set ℝ²) = L₂ :=
      affineSpan_pair_eq_of_isLine hL₂ (Finset.mem_filter.mp hp₁').2 (Finset.mem_filter.mp hp₂').2 hne
    exact h1.symm.trans h2
  · exact P.powerset.finite_toSet.subset (fun Q hQ => Finset.mem_powerset.mpr hQ.1)

theorem main : H1 → H2 → H3 → type_of% @Erdos102.erdos_102.variants.five := by
  intro h1 h2 h3 c hc
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / c)
  have hm : 1 / c < (max 13 m₀ : ℕ) :=
    lt_of_lt_of_le hm₀ (Nat.cast_le.mpr (le_max_right 13 m₀))
  have hm13 : 13 ≤ max 13 m₀ := le_max_left 13 m₀
  have hm_pos_real : (0 : ℝ) < (max 13 m₀ : ℕ) := lt_trans (one_div_pos.mpr hc) hm
  have hmc : 1 < ((max 13 m₀ : ℕ) : ℝ) * c := (div_lt_iff₀ hc).mp hm
  filter_upwards [h1 (max 13 m₀) hm13] with n hn
  change ((5 : ℕ) : ℕ∞) ≤ Erdos102.h c n
  rw [Erdos102.le_h_iff]
  rintro P ⟨hcard, hrich⟩
  by_contra hno5
  have hno5_lt : ∀ L : AffineSubspace ℝ ℝ², IsLine L → Erdos102.pointsOn P L < 5 := by
    intro L hL
    by_contra hge
    exact hno5 ⟨L, hL, Nat.not_lt.mp hge⟩
  have hno5_col : ∀ S : Finset ℝ², S ⊆ P → S.card = 5 → ¬ Collinear ℝ (S : Set ℝ²) := by
    intro S hSP hScard hScol
    exact hno5 (h2 P S hSP hScard hScol)
  have hquad_lt :
      max 13 m₀ * {Q : Finset ℝ² | Q ⊆ P ∧ Q.card = 4 ∧ Collinear ℝ (Q : Set ℝ²)}.ncard < n ^ 2 :=
    hn P hcard hno5_col
  have hrich_le : Erdos102.richLineCount P ≤
      {Q : Finset ℝ² | Q ⊆ P ∧ Q.card = 4 ∧ Collinear ℝ (Q : Set ℝ²)}.ncard :=
    h3 P hno5_lt
  have hle_nat : max 13 m₀ * Erdos102.richLineCount P < n ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (max 13 m₀) hrich_le) hquad_lt
  have hlt_real : ((max 13 m₀ : ℕ) : ℝ) * (Erdos102.richLineCount P : ℝ) < (n : ℝ) ^ 2 := by
    exact_mod_cast hle_nat
  have hge_real : (n : ℝ) ^ 2 ≤ ((max 13 m₀ : ℕ) : ℝ) * (Erdos102.richLineCount P : ℝ) := by
    have hn2_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    calc
      (n : ℝ) ^ 2 = 1 * (n : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ (((max 13 m₀ : ℕ) : ℝ) * c) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hmc.le hn2_nonneg
      _ = ((max 13 m₀ : ℕ) : ℝ) * (c * (n : ℝ) ^ 2) := mul_assoc _ _ _
      _ ≤ ((max 13 m₀ : ℕ) : ℝ) * (Erdos102.richLineCount P : ℝ) :=
        mul_le_mul_of_nonneg_left hrich hm_pos_real.le
  exact not_lt_of_ge hge_real hlt_real

end OMA.R_Erdos102_erdos_102_variants_five_R2
