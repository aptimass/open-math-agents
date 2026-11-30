import FormalConjectures.ErdosProblems.«125»
import Mathlib.Combinatorics.Additive.Energy

/-! Reduction of Erdős 125 to a cross-correlation of two integer digit weights.
The weight at difference d counts ordered pairs of finite digit blocks with that
difference. Its recurrence removes the lowest signed digit. Multiplying the weights
and summing over d counts exactly the equal sums. Cauchy–Schwarz then converts
an upper bound for this one-dimensional sum into a lower bound for the occupied
proportion. The lower-density hypothesis is the settled R1.H1 step.
Credit: @aptimass. -/

open Finset Nat Pointwise Filter

namespace OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R3

/-- Settled by the Pach–Pintz lower-density argument in R1.H1. -/
def H1 : Prop :=
  ({x : ℕ | (digits 3 x).toFinset ⊆ {0, 1}} +
    {x : ℕ | (digits 4 x).toFinset ⊆ {0, 1}}).lowerDensity = 0

/-- At arbitrarily large block sizes the mixed signed-digit weight has bounded
normalized mean. In base four, a lowest residue of two has weight zero. -/
def H2 : Prop :=
  let W (p : ℤ) : ℕ → ℤ → ℕ := Nat.rec (fun d => if d = 0 then 1 else 0)
    (fun _ prev d => (if d % p = 0 then 2 else if d % p = 1 ∨ d % p = p - 1 then 1 else 0) *
      prev ((d + 1) / p))
  ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, ∃ k m : ℕ,
    let N := 3 ^ k + 4 ^ m
    M ≤ N ∧ N * (∑ d ∈ Icc (-(4 ^ m : ℤ)) (4 ^ m), W 3 k d * W 4 m d) ≤ C * (2 ^ k * 2 ^ m) ^ 2

lemma block_sum (p : ℕ) (hp : p = 3 ∨ p = 4) (S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ S.image (fun a => p * a) ∪ S.image (fun a => p * a + 1), f x) =
    ∑ a ∈ S, (f (p * a) + f (p * a + 1)) := by
  have hd : Disjoint (S.image (fun a => p * a)) (S.image (fun a => p * a + 1)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, h⟩ := mem_image.mp hy
    rcases hp with rfl | rfl <;> omega
  have h₀ : Function.Injective (fun a : ℕ => p * a) := by
    rintro a b h
    rcases hp with rfl | rfl <;> dsimp at h <;> omega
  have h₁ : Function.Injective (fun a : ℕ => p * a + 1) := by
    rintro a b h
    rcases hp with rfl | rfl <;> dsimp at h <;> omega
  rw [sum_union hd, sum_image h₀.injOn, sum_image h₁.injOn, sum_add_distrib]

lemma block_digit_pairs (p : ℕ) (hp : p = 3 ∨ p = 4) (a a' : ℕ) (d : ℤ) :
    let e := fun (x y : ℕ) => if (x : ℤ) - y = d then 1 else 0
    e (p * a) (p * a') + e (p * a) (p * a' + 1) +
      (e (p * a + 1) (p * a') + e (p * a + 1) (p * a' + 1)) =
    (if d % (p : ℤ) = 0 then 2 else if d % (p : ℤ) = 1 ∨ d % (p : ℤ) = (p : ℤ) - 1 then 1 else 0) *
      (if (a : ℤ) - a' = (d + 1) / (p : ℤ) then 1 else 0 : ℕ) := by
  rcases hp with rfl | rfl <;> dsimp <;> split_ifs <;> omega

lemma block_overlap (p : ℕ) (hp : p = 3 ∨ p = 4) (T : ℕ → Finset ℕ) (h0 : T 0 = {0})
    (hs : ∀ k, T (k + 1) = (T k).image (fun a => p * a) ∪ (T k).image (fun a => p * a + 1))
    (W : ℕ → ℤ → ℕ) (w0 : ∀ d, W 0 d = if d = 0 then 1 else 0)
    (ws : ∀ k d, W (k + 1) d =
      (if d % (p : ℤ) = 0 then 2 else if d % (p : ℤ) = 1 ∨ d % (p : ℤ) = (p : ℤ) - 1 then 1 else 0) *
        W k ((d + 1) / (p : ℤ)))
    (k : ℕ) (d : ℤ) :
    (∑ a ∈ T k, ∑ a' ∈ T k, if (a : ℤ) - a' = d then 1 else 0) = W k d := by
  induction k generalizing d with
  | zero => simp only [h0, w0, sum_singleton, Nat.cast_zero, sub_zero, eq_comm (a := (0 : ℤ))]
  | succ k ih =>
    rw [hs, block_sum p hp]
    simp_rw [block_sum p hp, ← sum_add_distrib]
    simp_rw [block_digit_pairs p hp, ← mul_sum]
    rw [ws, ih]

lemma energy_by_difference (S B : Finset ℕ) (W : ℤ → ℕ)
    (hw : ∀ d, (∑ a ∈ S, ∑ a' ∈ S, if (a : ℤ) - a' = d then 1 else 0) = W d) :
    S.addEnergy B = ∑ b ∈ B, ∑ b' ∈ B, W ((b' : ℤ) - b) := by
  rw [Finset.addEnergy, card_filter, sum_product_right]
  simp_rw [sum_product]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro b' hb'
  rw [← hw]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro a' ha'
  simp only [show a + b = a' + b' ↔ (a : ℤ) - a' = (b' : ℤ) - b by omega]

lemma block_stats (p : ℕ) (hp : p = 3 ∨ p = 4) (T : ℕ → Finset ℕ)
    (h0 : T 0 = {0})
    (hs : ∀ k, T (k + 1) = (T k).image (fun a => p * a) ∪ (T k).image (fun a => p * a + 1))
    (k : ℕ) :
    (T k).card = 2 ^ k ∧ ∀ a ∈ T k, a < p ^ k ∧ (digits p a).toFinset ⊆ {0, 1} := by
  have hp' : 1 < p := by omega
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    constructor
    · have h := block_sum p hp (T k) (fun _ => 1)
      rw [hs]
      simpa [ih.1, pow_succ] using h
    · intro x hx
      rw [hs, mem_union] at hx
      obtain ⟨a, ha, i, hi, rfl⟩ : ∃ a ∈ T k, ∃ i : ℕ, (i = 0 ∨ i = 1) ∧ x = i + p * a := by
        rcases hx with hx | hx
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
          exact ⟨a, ha, 0, Or.inl rfl, by simp⟩
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
          exact ⟨a, ha, 1, Or.inr rfl, by omega⟩
      obtain ⟨haLt, haDigits⟩ := ih.2 a ha
      constructor
      · rw [pow_succ']
        rcases hp with rfl | rfl <;> omega
      · by_cases hz : i = 0 ∧ a = 0
        · simp [hz.1, hz.2]
        · rw [digits_add p hp' i a (by omega) (by omega), List.toFinset_cons]
          exact insert_subset (by rcases hi with rfl | rfl <;> simp) haDigits

lemma group_difference (B : Finset ℕ) (D : Finset ℤ) (W V : ℤ → ℕ)
    (hD : ∀ b ∈ B, ∀ c ∈ B, (b : ℤ) - c ∈ D)
    (hV : ∀ d, (∑ b ∈ B, ∑ c ∈ B, if (b : ℤ) - c = d then 1 else 0) = V d) :
    (∑ b ∈ B, ∑ c ∈ B, W ((c : ℤ) - b)) = ∑ d ∈ D, W d * V d := by
  let g := fun z : ℕ × ℕ => (z.1 : ℤ) - z.2
  have hmem : ∀ z ∈ B ×ˢ B, g z ∈ D := fun z hz =>
    hD _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  have hc (d : ℤ) : ((B ×ˢ B).filter (fun z => g z = d)).card = V d := by
    rw [card_filter, sum_product]
    exact hV d
  calc
    _ = ∑ z ∈ B ×ˢ B, W (g z) := by rw [sum_product_right]
    _ = ∑ d ∈ D, ∑ z ∈ (B ×ˢ B).filter (fun z => g z = d), W d :=
      (sum_fiberwise_of_maps_to' hmem W).symm
    _ = _ := by simp [hc, mul_comm]

lemma upper_of_counts (S : Set ℕ) (C : ℕ) (hC : 0 < C)
    (h : ∀ M : ℕ, ∃ N ≥ M, 0 < N ∧ N ≤ C * (S ∩ Set.Iio N).ncard) :
    0 < S.upperDensity := by
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  apply lt_of_lt_of_le (one_div_pos.mpr hc)
  apply le_limsup_of_frequently_le
  · apply frequently_atTop.mpr
    intro M
    obtain ⟨N, hm, hn, hcard⟩ := h M
    refine ⟨N, hm, ?_⟩
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    apply (div_le_div_iff₀ hc (by exact_mod_cast hn)).mpr
    simpa [mul_comm] using (show (N : ℝ) ≤ C * ((S ∩ Set.Iio N).ncard : ℝ) by exact_mod_cast hcard)
  · exact isBoundedUnder_of_eventually_le (.of_forall fun n => Set.partialDensity_le_one S Set.univ n)

theorem main : H1 → H2 → type_of% @Erdos125.erdos_125.variants.zero_lower_positive_upper_density := by
  intro hlow hweight
  refine ⟨hlow, ?_⟩
  let W (p : ℤ) : ℕ → ℤ → ℕ := Nat.rec (fun d => if d = 0 then 1 else 0)
    (fun _ prev d => (if d % p = 0 then 2 else if d % p = 1 ∨ d % p = p - 1 then 1 else 0) *
      prev ((d + 1) / p))
  let T (p : ℕ) : ℕ → Finset ℕ := Nat.rec {0}
    (fun _ S => S.image (fun a => p * a) ∪ S.image (fun a => p * a + 1))
  let A := {x : ℕ | (digits 3 x).toFinset ⊆ {0, 1}}
  let B := {x : ℕ | (digits 4 x).toFinset ⊆ {0, 1}}
  obtain ⟨C, hC, hscales⟩ := hweight
  apply upper_of_counts (A + B) C hC
  intro M
  obtain ⟨k, m, hM, hbound⟩ := hscales M
  let N : ℕ := 3 ^ k + 4 ^ m
  let D : Finset ℤ := Icc (-(4 ^ m : ℤ)) (4 ^ m)
  change N * (∑ d ∈ D, W 3 k d * W 4 m d) ≤ C * (2 ^ k * 2 ^ m) ^ 2 at hbound
  have ha := block_stats 3 (Or.inl rfl) (T 3) rfl (fun _ => rfl) k
  have hb := block_stats 4 (Or.inr rfl) (T 4) rfl (fun _ => rfl) m
  have hwa := block_overlap 3 (Or.inl rfl) (T 3) rfl (fun _ => rfl)
    (W 3) (fun _ => rfl) (fun _ _ => rfl) k
  have hwb := block_overlap 4 (Or.inr rfl) (T 4) rfl (fun _ => rfl)
    (W 4) (fun _ => rfl) (fun _ _ => rfl) m
  have he : (T 3 k).addEnergy (T 4 m) = ∑ d ∈ D, W 3 k d * W 4 m d := by
    rw [energy_by_difference _ _ _ hwa]
    apply group_difference _ _ _ _ _ hwb
    intro b h c h'
    have hb₁ := (hb.2 b h).1
    have hb₂ := (hb.2 c h').1
    change _ ∈ Icc _ _
    rw [mem_Icc]
    have h₁ : (b : ℤ) < 4 ^ m := by exact_mod_cast hb₁
    have h₂ : (c : ℤ) < 4 ^ m := by exact_mod_cast hb₂
    omega
  rw [← he] at hbound
  have hcs := le_card_add_mul_addEnergy (T 3 k) (T 4 m)
  rw [ha.1, hb.1, ← mul_pow] at hcs
  have hpos : 0 < (T 3 k).addEnergy (T 4 m) := by
    apply addEnergy_pos <;> rw [← Finset.card_pos]
    · rw [ha.1]; positivity
    · rw [hb.1]; positivity
  have hcount : N ≤ C * (T 3 k + T 4 m).card := by
    apply Nat.le_of_mul_le_mul_right (c := (T 3 k).addEnergy (T 4 m)) _ hpos
    simpa only [Nat.mul_assoc] using hbound.trans (Nat.mul_le_mul_left C hcs)
  have hsub : (↑(T 3 k + T 4 m) : Set ℕ) ⊆ (A + B) ∩ Set.Iio N := by
    intro x hx
    obtain ⟨a, ha', b, hb', rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a_lt, a_mem⟩ := ha.2 a ha'
    obtain ⟨b_lt, b_mem⟩ := hb.2 b hb'
    exact ⟨Set.mem_add.mpr ⟨a, a_mem, b, b_mem, rfl⟩, Nat.add_lt_add a_lt b_lt⟩
  refine ⟨N, hM, by dsimp [N]; positivity, hcount.trans (Nat.mul_le_mul_left C ?_)⟩
  simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub

end OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R3
