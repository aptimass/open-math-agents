import FormalConjectures.OEIS.«2»

/-!
# Kolakoski density from paired run lengths at square checkpoints

Reduction OeisA2.density_one.R3. Credit: @aptimass.
-/

namespace OMA.R_OeisA2_density_one_R3

open OeisA2 Filter

lemma stages {m n : ℕ} (h : m ≤ n) : List.IsPrefix (wordPrefix m) (wordPrefix n) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih => exact ih.trans (List.prefix_append _ _)

lemma symbolAt (n i : ℕ) (h : i < (wordPrefix n).length) :
    a (i+1) = (wordPrefix n)[i] := by
  have hi : i < (wordPrefix i).length := by have := prefix_length i; omega
  rw [a, List.getD_eq_getElem _ _ hi]
  rcases le_total i n with hin | hni
  · exact (stages hin).getElem hi
  · exact ((stages hni).getElem h).symm

lemma expandRun (n : ℕ) : wordPrefix (n+1) = wordPrefix n ++
    List.replicate (a (n+3)) (if n % 2 = 0 then 1 else 2) := by
  have h := cursor_lt_prefix_length n
  have he := symbolAt n (n+2) h
  change wordPrefix n ++ _ = _
  simp only [List.getD_eq_getElem _ _ h]
  rw [← he]
  rcases a_one_or_two (n := n+3) (by omega) with hx | hx <;> simp [hx]

lemma countTake (n i : ℕ) (h : i ≤ (wordPrefix n).length) :
    Nat.count (fun j => a j = 1) (i+1) = ((wordPrefix n).take i).count 1 := by
  induction i with
  | zero => simp [Nat.count_one, a_0]
  | succ i ih =>
    have hi : i < (wordPrefix n).length := h
    rw [Nat.count_succ, ih (by omega), List.take_succ_eq_append_getElem hi,
      List.count_append, symbolAt n i hi]
    by_cases he : (wordPrefix n)[i] = 1 <;> simp [he]

lemma pairedEndpoint (k : ℕ) :
    2 * ((wordPrefix (2*k)).count 1 : ℝ) - ((wordPrefix (2*k)).length : ℝ) =
      (∑ j ∈ Finset.range k, ((a (2*j+3) : ℝ) - a (2*j+4))) - 1 := by
  induction k with
  | zero => norm_num [wordPrefix]
  | succ k ih =>
    rw [show 2 * (k+1) = (2*k+1)+1 by omega, expandRun (2*k+1), expandRun (2*k),
      Finset.sum_range_succ]
    simp only [Nat.mul_mod_right, Nat.add_mod, Nat.zero_add, Nat.mod_succ,
      List.count_append, List.length_append, List.length_replicate, List.count_replicate]
    simp at *
    linarith

lemma lengthStep (n d : ℕ) :
    (wordPrefix (n+d)).length ≤ (wordPrefix n).length + 2*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, expandRun, List.length_append, List.length_replicate]
    have := a_one_or_two (n := n+d+3) (by omega)
    omega

lemma countedDensity (b : ℕ) :
    ({j : ℕ | a j = 1} : Set ℕ).partialDensity Set.univ b =
    (Nat.count (fun j => a j = 1) b : ℝ) / b := by
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio,
    Nat.count_eq_card_filter_range]
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [and_comm]

lemma bracket (L : ℕ → ℕ) (hL : ∀ k, k ≤ L k) (N b : ℕ) (hb : L N ≤ b) :
    ∃ q ≥ N, L q ≤ b ∧ b < L (q+1) := by
  have hx : ∃ i, b < L (N+i) := ⟨b+1, by have := hL (N+(b+1)); omega⟩
  have hs := Nat.find_spec hx
  cases he : Nat.find hx with
  | zero => simp [he] at hs; omega
  | succ i =>
    have hm := Nat.find_min hx (m := i) (by omega)
    rw [he] at hs
    exact ⟨N+i, by omega, by omega, hs⟩

/-- Upper bound on the excess length of the odd runs after the seed, sampled at square pair counts. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ q ≥ N,
    (∑ j ∈ Finset.range (q^2), ((a (2*j+3) : ℝ) - a (2*j+4))) ≤ ε * (q : ℝ)^2

/-- Lower bound on the same signed sum. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ q ≥ N,
    -(ε * (q : ℝ)^2) ≤ ∑ j ∈ Finset.range (q^2), ((a (2*j+3) : ℝ) - a (2*j+4))

theorem main : H1 → H2 → type_of% @OeisA2.density_one := by
  intro upper lower
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu⟩ := upper ε hε
  obtain ⟨v, hv⟩ := lower ε hε
  obtain ⟨t, ht⟩ := exists_nat_gt (16 / ε)
  let L (q : ℕ) := (wordPrefix (2*q^2)).length + 1
  let C (b : ℕ) := Nat.count (fun j => a j = 1) b
  have hsize (q : ℕ) : 2*q^2+4 ≤ L q := by
    have := prefix_length (2*q^2)
    dsimp [L]
    omega
  let N := max (max u v) (max 1 t)
  refine ⟨L N, fun b hb => ?_⟩
  obtain ⟨q, hq, hleft, hright⟩ := bracket L (fun k => by
    have := hsize k
    nlinarith only [this, Nat.le_mul_self k]) N b hb
  have huq := hu q (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq)
  have hvq := hv q (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq)
  have htq : t ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  have hq1 : 1 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hgap : b ≤ L q + 8*q+4 := by
    have hs := lengthStep (2*q^2) (4*q+2)
    rw [show 2*q^2 + (4*q+2) = 2*(q+1)^2 by ring] at hs
    dsimp [L] at hright ⊢
    omega
  have hcount : C (L q) = (wordPrefix (2*q^2)).count 1 := by
    simpa [C, L] using countTake (2*q^2) (wordPrefix (2*q^2)).length le_rfl
  have hidentity :
      2*(C (L q) : ℝ) - (L q : ℝ) =
        (∑ j ∈ Finset.range (q^2), ((a (2*j+3) : ℝ) - a (2*j+4))) - 2 := by
    rw [hcount]
    dsimp [L]
    push_cast
    linarith only [pairedEndpoint (q^2)]
  have hcLower : C (L q) ≤ C b := Nat.count_monotone _ hleft
  have hcUpper : C b ≤ C (L q) + (b-L q) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hleft
    rw [hd]
    simp only [C, Nat.count_add, Nat.add_sub_cancel_left]
    exact Nat.add_le_add_left (Nat.count_le _) _
  have hc : C b + L q ≤ C (L q) + b := by omega
  have hbpos : 0 < b := by have := hsize q; omega
  have hsq : q^2 ≤ b := by have := hsize q; omega
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hbpos
  have hsqR : (q : ℝ)^2 ≤ b := by exact_mod_cast hsq
  have hgapR : (b : ℝ) ≤ L q + 8*(q : ℝ)+4 := by exact_mod_cast hgap
  have hcR : (C b : ℝ) + L q ≤ C (L q) + (b : ℝ) := by exact_mod_cast hc
  have hlowR : (C (L q) : ℝ) ≤ C b := by exact_mod_cast hcLower
  have htR : (16 : ℝ) < ε * q := by
    have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le ht (show (t : ℝ) ≤ q by exact_mod_cast htq))
    linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hslack : 8*(q : ℝ)+6 < ε * b := by
    nlinarith only [hqR, mul_lt_mul_of_pos_right htR (show (0 : ℝ) < q by linarith),
      mul_le_mul_of_nonneg_left hsqR hε.le]
  rw [countedDensity, Real.dist_eq, abs_lt]
  change -(ε) < (C b : ℝ) / b - 1 / 2 ∧ (C b : ℝ) / b - 1 / 2 < ε
  constructor
  · apply (lt_sub_iff_add_lt).2
    apply (lt_div_iff₀ hbR).2
    nlinarith only [hidentity, hvq, hgapR, hlowR, hslack, mul_le_mul_of_nonneg_left hsqR hε.le]
  · apply (sub_lt_iff_lt_add).2
    apply (div_lt_iff₀ hbR).2
    nlinarith only [hidentity, huq, hgapR, hcR, hslack, mul_le_mul_of_nonneg_left hsqR hε.le]

end OMA.R_OeisA2_density_one_R3
