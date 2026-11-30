import FormalConjectures.ErdosProblems.«963»

/-! Reduction of the positive variant by simultaneous approximation and integer compression.
Credit: @aptimass. -/

namespace OMA.R_Erdos963_erdos_963_variants_positive_R3

open Finset

/-- Odd configurations in the finite interval after eliminating large divisible subsets. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ A : Finset ℤ, A.card = 2 ^ (k + 1) →
    (∀ a ∈ A, 0 < a ∧ a ≤ (2 * (4 * A.card + 8) ^ A.card : ℕ)) →
    (∀ d : ℕ, 2 ≤ d → (A.filter (fun a ↦ (d : ℤ) ∣ a)).card < 2 ^ k) →
    (∀ a ∈ A, Odd a) →
    ∃ B ⊆ A, k + 1 ≤ B.card ∧ AddDissociated (B : Set ℤ)

/-- Mixed configurations left after the same divisibility test. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ A : Finset ℤ, A.card = 2 ^ (k + 1) →
    (∀ a ∈ A, 0 < a ∧ a ≤ (2 * (4 * A.card + 8) ^ A.card : ℕ)) →
    (∀ d : ℕ, 2 ≤ d → (A.filter (fun a ↦ (d : ℤ) ∣ a)).card < 2 ^ k) →
    (∃ a ∈ A, Even a) →
    ∃ B ⊆ A, k + 1 ≤ B.card ∧ AddDissociated (B : Set ℤ)

/-- Pigeonholing the vectors of fractional parts gives one denominator for all coordinates. -/
theorem approximate {n K : ℕ} (hK : 0 < K) (x : Fin n → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ^ n ∧ ∃ z : Fin n → ℤ,
      ∀ i, |(z i : ℝ) - q * x i| ≤ 1 / K := by
  classical
  let bin (a : ℝ) : Fin K := ⟨⌊(K : ℝ) * Int.fract a⌋₊,
    (Nat.floor_lt (by positivity : 0 ≤ (K : ℝ) * Int.fract a)).2
      (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one a) (Nat.cast_pos.mpr hK : (0 : ℝ) < K))⟩
  let f (p : Fin (K ^ n + 1)) (i : Fin n) := bin ((p.val : ℝ) * x i)
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have pair (a b : Fin (K ^ n + 1)) (hlt : a < b) (he : f a = f b) :
      ∃ q : ℕ, 0 < q ∧ q ≤ K ^ n ∧ ∃ z : Fin n → ℤ,
        ∀ i, |(z i : ℝ) - q * x i| ≤ 1 / K := by
    have hv : a.val < b.val := hlt
    refine ⟨b.val - a.val, by omega, by have := b.isLt; omega,
      fun i ↦ ⌊(b.val : ℝ) * x i⌋ - ⌊(a.val : ℝ) * x i⌋, ?_⟩
    intro i
    let u := (a.val : ℝ) * x i
    let v := (b.val : ℝ) * x i
    have hflo : ⌊(K : ℝ) * Int.fract u⌋₊ = ⌊(K : ℝ) * Int.fract v⌋₊ :=
      congrArg Fin.val (congrFun he i)
    have hu := Nat.floor_le (by positivity : 0 ≤ (K : ℝ) * Int.fract u)
    have hv' := Nat.floor_le (by positivity : 0 ≤ (K : ℝ) * Int.fract v)
    have hu' := Nat.lt_floor_add_one ((K : ℝ) * Int.fract u)
    have hv'' := Nat.lt_floor_add_one ((K : ℝ) * Int.fract v)
    rw [hflo] at hu hu'
    have hpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hdiff : |Int.fract u - Int.fract v| ≤ 1 / K := by
      apply abs_le.mpr
      constructor
      · rw [← neg_div, div_le_iff₀ hpos]
        linarith only [hu, hv'']
      · rw [le_div_iff₀ hpos]
        linarith only [hu', hv']
    rw [Nat.cast_sub hv.le, Int.cast_sub]
    rw [sub_mul]
    change |(⌊v⌋ : ℝ) - (⌊u⌋ : ℝ) - (v - u)| ≤ _
    calc
      _ = |Int.fract u - Int.fract v| := by unfold Int.fract; congr 1; ring
      _ ≤ _ := hdiff
  rcases lt_or_gt_of_ne hab with h | h
  · exact pair a b h heq
  · exact pair b a h heq.symm

-- Each rounded subset sum has error less than one quarter. Equal real sums therefore
-- produce integer sums less than one apart.
private theorem round_preserves {n : ℕ} {x : Fin n → ℝ} {z : Fin n → ℤ} {c : ℝ}
    (he : ∀ i, |(z i : ℝ) - c * x i| ≤ 1 / (4 * n + 8 : ℝ)) :
    ∀ s t : Finset (Fin n), s.sum x = t.sum x → s.sum z = t.sum z := by
  intro s t h
  have bound (u : Finset (Fin n)) : |((u.sum z : ℤ) : ℝ) - c * u.sum x| < 1 / 4 := by
    rw [Int.cast_sum, Finset.mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum (fun i _ ↦ he i)).trans_lt ?_)
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hc : (u.card : ℝ) ≤ n := by exact_mod_cast (show u.card ≤ n by simpa using u.card_le_univ)
    linarith
  have hs := abs_lt.mp (bound s)
  have ht := abs_lt.mp (bound t)
  rw [h] at hs
  have h₁ : ((s.sum z : ℤ) : ℝ) < t.sum z + (1 : ℝ) := by linarith
  have h₂ : ((t.sum z : ℤ) : ℝ) < s.sum z + (1 : ℝ) := by linarith
  have h₃ : s.sum z < t.sum z + 1 := by exact_mod_cast h₁
  have h₄ : t.sum z < s.sum z + 1 := by exact_mod_cast h₂
  omega

private theorem initial_model {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hp : ∀ i, 0 < x i) :
    ∃ z : Fin n → ℤ, StrictMono z ∧ (∀ i, 0 < z i) ∧
      ∀ s t : Finset (Fin n), s.sum x = t.sum x → s.sum z = t.sum z := by
  classical
  let G := insert (1 : ℝ) (((univ.image x) ∪
    ((univ : Finset (Fin n × Fin n)).image fun p ↦ x p.2 - x p.1)).filter (0 < ·))
  let δ := G.min' (insert_nonempty ..)
  have hδ : 0 < δ := by
    have hm : δ ∈ G := min'_mem .. 
    rcases mem_insert.mp hm with h | h
    · rw [h]; norm_num
    · exact (mem_filter.mp h).2
  have small {a : ℝ} (ha : a ∈ G) : δ ≤ a := min'_le _ _ ha
  obtain ⟨q, hq, _, z, hz⟩ := approximate (K := 4 * n + 8) (by omega) (fun i ↦ x i / δ)
  let c : ℝ := q / δ
  have herr (i) : |(z i : ℝ) - c * x i| ≤ 1 / (4 * n + 8 : ℝ) := by
    simpa only [c, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_mul_div,
      mul_div_assoc] using hz i
  have heps : 1 / (4 * n + 8 : ℝ) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have sep {a : ℝ} (ha : a ∈ G) : 1 ≤ c * a := by
    have hqa : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hmul := mul_le_mul_of_nonneg_left (small ha) (show (0 : ℝ) ≤ q by positivity)
    dsimp [c]
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_right hqa hδ.le]
  refine ⟨z, ?_, ?_, round_preserves herr⟩
  · intro i j hij
    have hg : x j - x i ∈ G := mem_insert_of_mem (mem_filter.mpr
      ⟨mem_union_right _ (mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩), sub_pos.mpr (hx hij)⟩)
    have hh := sep hg
    rw [mul_sub] at hh
    have hi := abs_le.mp ((herr i).trans heps)
    have hj := abs_le.mp ((herr j).trans heps)
    exact_mod_cast (show (z i : ℝ) < z j by linarith)
  · intro i
    have hh := sep (a := x i) (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i)), hp i⟩))
    have hi := abs_le.mp ((herr i).trans heps)
    exact_mod_cast (show (0 : ℝ) < z i by linarith)

-- If M exceeds the ceiling, approximate q times the vector divided by M.
-- Subtract the rounded vector. The remaining multiple is at least one half,
-- so integer gaps stay positive, while the upper bound drops by at least one.
private theorem bounded_model {n : ℕ} (M : ℕ) (z : Fin n → ℤ) (hz : StrictMono z)
    (hp : ∀ i, 0 < z i) (hM : ∀ i, z i ≤ M) :
    ∃ w : Fin n → ℤ, StrictMono w ∧ (∀ i, 0 < w i ∧ w i ≤ (2 * (4 * n + 8) ^ n : ℕ)) ∧
      ∀ s t : Finset (Fin n), s.sum z = t.sum z → s.sum w = t.sum w := by
  induction M using Nat.strong_induction_on generalizing z with
  | h M ih =>
    by_cases hb : M ≤ 2 * (4 * n + 8) ^ n
    · exact ⟨z, hz, fun i ↦ ⟨hp i, (hM i).trans (by exact_mod_cast hb)⟩, fun _ _ h ↦ h⟩
    have hm : 0 < M := by omega
    have hm' : (0 : ℝ) < M := by exact_mod_cast hm
    obtain ⟨q, hq, hqle, r, hr⟩ := approximate (K := 4 * n + 8) (by omega)
      (fun i ↦ (z i : ℝ) / M)
    let c : ℝ := 1 - q / M
    let y (i : Fin n) := z i - r i
    have hc : 1 / 2 ≤ c := by
      have : (q : ℝ) / M ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hm' (by norm_num)]
        exact_mod_cast (show q * 2 ≤ 1 * M by omega)
      dsimp [c]; linarith
    have he (i) : |(y i : ℝ) - c * (z i : ℝ)| ≤ 1 / (4 * n + 8 : ℝ) := by
      dsimp [y, c]
      push_cast
      have hri := hr i
      push_cast at hri
      calc
        _ = |-((r i : ℝ) - q * ((z i : ℝ) / M))| := by congr 1; ring
        _ ≤ _ := by rwa [abs_neg]
    have he' (i) : |(y i : ℝ) - c * (z i : ℝ)| ≤ 1 / 8 := by
      refine (he i).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstrict : StrictMono y := by
      intro i j hij
      have hd : (1 : ℝ) ≤ (z j : ℝ) - z i := by
        exact_mod_cast (show 1 ≤ z j - z i by have := hz hij; omega)
      have hs := mul_le_mul_of_nonneg_left hd (show 0 ≤ c by linarith)
      rw [mul_one, mul_sub] at hs
      have hi := abs_le.mp (he' i)
      have hj := abs_le.mp (he' j)
      exact_mod_cast (show (y i : ℝ) < y j by linarith)
    have hpos (i) : 0 < y i := by
      have hz' : (1 : ℝ) ≤ z i := by exact_mod_cast (show 1 ≤ z i by have := hp i; omega)
      have := mul_le_mul_of_nonneg_left hz' (show 0 ≤ c by linarith)
      have hi := abs_le.mp (he' i)
      exact_mod_cast (show (0 : ℝ) < y i by linarith)
    have hmax (i) : y i ≤ (M - 1 : ℕ) := by
      have hi := abs_le.mp (he' i)
      have hmz : (z i : ℝ) ≤ M := by exact_mod_cast hM i
      have hmul := mul_le_mul_of_nonneg_left hmz (show 0 ≤ c by linarith)
      have hcM : c * M = (M : ℝ) - q := by
        dsimp [c]; field_simp
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hy : y i < (M : ℤ) := by exact_mod_cast (show (y i : ℝ) < M by linarith)
      omega
    obtain ⟨w, hw, hwB, hwrel⟩ := ih (M - 1) (by omega) y hstrict hpos hmax
    refine ⟨w, hw, hwB, fun s t h ↦ hwrel s t (round_preserves he s t ?_)⟩
    exact_mod_cast h

private theorem pull_subset {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} {x : Fin n → α} {w : Fin n → β}
    (hx : Function.Injective x) (hw : Function.Injective w)
    (hr : ∀ s t : Finset (Fin n), s.sum x = t.sum x → s.sum w = t.sum w)
    {k : ℕ} (h : ∃ D ⊆ univ.image w, k ≤ D.card ∧ AddDissociated (D : Set β)) :
    ∃ B ⊆ univ.image x, k ≤ B.card ∧ AddDissociated (B : Set α) := by
  obtain ⟨D, hD, hcard, hdiss⟩ := h
  obtain ⟨I, rfl⟩ := subset_univ_image_iff.mp hD
  rw [card_image_of_injective _ hw] at hcard
  refine ⟨I.image x, image_subset_image (subset_univ _), by rwa [card_image_of_injective _ hx], ?_⟩
  intro s hs t ht hst
  obtain ⟨S, hS, rfl⟩ := subset_image_iff.mp (coe_subset.mp hs)
  obtain ⟨T, hT, rfl⟩ := subset_image_iff.mp (coe_subset.mp ht)
  change (S.image x).sum id = (T.image x).sum id at hst
  rw [sum_image hx.injOn, sum_image hx.injOn] at hst
  have hwt : (S.image w).sum id = (T.image w).sum id := by
    rw [sum_image hw.injOn, sum_image hw.injOn]
    exact hr S T hst
  have hST := hdiss (coe_subset.mpr (image_subset_image (f := w) hS))
    (coe_subset.mpr (image_subset_image (f := w) hT)) hwt
  rw [image_injective hw hST]

private theorem finite_interval {α : Type*} [LinearOrder α] [AddCommGroup α]
    (e : α →+ ℝ) (he : StrictMono e) (A : Finset α) (hp : ∀ a ∈ A, 0 < e a)
    {k : ℕ} (hc : A.card = 2 ^ k)
    (h : ∀ C : Finset ℤ, C.card = 2 ^ k →
      (∀ a ∈ C, 0 < a ∧ a ≤ (2 * (4 * C.card + 8) ^ C.card : ℕ)) →
      ∃ D ⊆ C, k ≤ D.card ∧ AddDissociated (D : Set ℤ)) :
    ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set α) := by
  classical
  let x := A.orderEmbOfFin hc
  have hx (i) : x i ∈ A := by
    rw [← image_orderEmbOfFin_univ A hc]
    exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨z, hz, hzpos, hzrel⟩ := initial_model (fun i ↦ e (x i))
    (he.comp x.strictMono) (fun i ↦ hp _ (hx i))
  let M := univ.sup fun i ↦ (z i).toNat
  have hM (i) : z i ≤ (M : ℤ) := by
    have hh : (z i).toNat ≤ M := le_sup (f := fun j ↦ (z j).toNat) (mem_univ i)
    omega
  obtain ⟨w, hw, hwb, hwrel⟩ := bounded_model M z hz hzpos hM
  have hcard : (univ.image w).card = 2 ^ k := by simp [card_image_of_injective _ hw.injective]
  have hh := h (univ.image w) hcard (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    rw [hcard]
    exact hwb i)
  rw [← image_orderEmbOfFin_univ A hc]
  apply pull_subset x.injective hw.injective _ hh
  intro s t hst
  apply hwrel
  apply hzrel
  simpa only [map_sum] using congrArg e hst

private theorem insert_nonmultiple {D : Finset ℤ} {d a : ℤ} (hd : AddDissociated (D : Set ℤ))
    (hD : ∀ b ∈ D, d ∣ b) (ha : ¬ d ∣ a) : AddDissociated (↑(insert a D) : Set ℤ) := by
  by_contra hn
  obtain ⟨s, t, hs, ht, hdis, hne, heq⟩ := not_addDissociated_iff_exists_disjoint.mp hn
  rw [coe_subset] at hs ht
  have member {s t : Finset ℤ} (hs : s ⊆ insert a D) (ht : t ⊆ insert a D)
      (hdj : Disjoint s t) (heq : s.sum id = t.sum id) (has : a ∈ s) : False := by
    have he := subset_insert_iff.mp hs
    have hf := (subset_insert_iff_of_notMem (disjoint_left.mp hdj has)).mp ht
    have h₁ : d ∣ (s.erase a).sum id := Finset.dvd_sum fun i hi ↦ hD i (he hi)
    have h₂ : d ∣ t.sum id := Finset.dvd_sum fun i hi ↦ hD i (hf hi)
    have hh : a + (s.erase a).sum id = t.sum id := (add_sum_erase s id has).trans heq
    exact ha ((dvd_add_left h₁).mp (hh ▸ h₂))
  by_cases has : a ∈ s
  · exact member hs ht hdis heq has
  by_cases hat : a ∈ t
  · exact member ht hs hdis.symm heq.symm hat
  exact hne (hd (coe_subset.mpr ((subset_insert_iff_of_notMem has).mp hs))
    (coe_subset.mpr ((subset_insert_iff_of_notMem hat).mp ht)) heq)

-- A nonmultiple extends any dissociated subset of the multiples. When all elements
-- are divisible, exact division instead reduces the upper bound on the entries.
private theorem divisible_step (h₁ : H1) (h₂ : H2) {k : ℕ}
    (prev : ∀ C : Finset ℤ, C.card = 2 ^ k → (∀ a ∈ C, 0 < a) →
      ∃ D ⊆ C, k ≤ D.card ∧ AddDissociated (D : Set ℤ))
    (M : ℕ) (hlimit : M ≤ 2 * (4 * (2 ^ (k+1)) + 8) ^ (2 ^ (k+1)))
    (A : Finset ℤ) (hc : A.card = 2 ^ (k+1)) (hA : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    ∃ D ⊆ A, k+1 ≤ D.card ∧ AddDissociated (D : Set ℤ) := by
  classical
  induction M using Nat.strong_induction_on generalizing A with
  | h M ih =>
    by_cases hs : ∀ d : ℕ, 2 ≤ d → (A.filter (fun a ↦ (d : ℤ) ∣ a)).card < 2 ^ k
    · have hb (a) (ha : a ∈ A) : 0 < a ∧ a ≤ (2 * (4 * A.card + 8) ^ A.card : ℕ) := by
        rw [hc]
        exact ⟨(hA a ha).1, (hA a ha).2.trans (by exact_mod_cast hlimit)⟩
      by_cases ho : ∀ a ∈ A, Odd a
      · exact h₁ k A hc hb hs ho
      · push Not at ho
        obtain ⟨a, ha, he⟩ := ho
        exact h₂ k A hc hb hs ⟨a, ha, by simpa using he⟩
    push Not at hs
    obtain ⟨d, hd, hcount⟩ := hs
    by_cases hall : ∀ a ∈ A, (d : ℤ) ∣ a
    · let x := A.orderEmbOfFin hc
      have hx (i) : x i ∈ A := by
        rw [← image_orderEmbOfFin_univ A hc]
        exact mem_image_of_mem _ (mem_univ i)
      let y (i) := x i / (d : ℤ)
      have hxy (i) : (d : ℤ) * y i = x i := Int.mul_ediv_cancel' (hall _ (hx i))
      have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
      have hpos (i) : 0 < y i := by
        have h := (hA _ (hx i)).1
        rw [← hxy i] at h
        exact pos_of_mul_pos_right h (by omega)
      have hy : StrictMono y := by
        intro i j hij
        have h := x.strictMono hij
        change x i < x j at h
        rw [← hxy i, ← hxy j] at h
        exact lt_of_mul_lt_mul_left h (by omega)
      have hcard : (univ.image y).card = 2 ^ (k+1) := by
        simp [card_image_of_injective _ hy.injective]
      have hm : 0 < M := by
        have hn : A.Nonempty := card_pos.mp (hc ▸ (by positivity))
        obtain ⟨a, ha⟩ := hn
        have := hA a ha
        omega
      have hbound (a) (ha : a ∈ univ.image y) : 0 < a ∧ a ≤ (M - 1 : ℕ) := by
        obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        have h := (hA _ (hx i)).2
        rw [← hxy i] at h
        have hlt : y i < (M : ℤ) := by nlinarith [hpos i, mul_nonneg (sub_nonneg.mpr hd') (hpos i).le]
        exact ⟨hpos i, by omega⟩
      have hh := ih (M-1) (by omega) (by omega) (univ.image y) hcard hbound
      rw [← image_orderEmbOfFin_univ A hc]
      apply pull_subset x.injective hy.injective _ hh
      intro s t heq
      apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega)
      simpa only [mul_sum, hxy] using (show s.sum x = t.sum x from heq)
    · push Not at hall
      obtain ⟨a, ha, hnd⟩ := hall
      obtain ⟨C, hC, hcC⟩ := exists_subset_card_eq hcount
      have incl {b : ℤ} (hb : b ∈ C) : b ∈ A ∧ (d : ℤ) ∣ b := mem_filter.mp (hC hb)
      obtain ⟨D, hD, hcD, hdD⟩ := prev C hcC (fun b hb ↦ (hA b (incl hb).1).1)
      have hdvd : ∀ b ∈ D, (d : ℤ) ∣ b := fun _ hb ↦ (incl (hD hb)).2
      have haD : a ∉ D := fun h ↦ hnd (hdvd a h)
      refine ⟨insert a D, insert_subset ha (fun b hb ↦ (incl (hD hb)).1), ?_,
        insert_nonmultiple hdD hdvd hnd⟩
      rw [card_insert_of_notMem haD]; omega

private theorem integers (h₁ : H1) (h₂ : H2) (k : ℕ) (A : Finset ℤ)
    (hc : A.card = 2 ^ k) (hA : ∀ a ∈ A, 0 < a) :
    ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℤ) := by
  induction k generalizing A with
  | zero => exact ⟨∅, empty_subset _, Nat.zero_le _, by simp⟩
  | succ k prev =>
    apply finite_interval (Int.castAddHom ℝ) (fun i j h ↦ by change (i : ℝ) < j; exact_mod_cast h) A
      (fun a ha ↦ by change (0 : ℝ) < a; exact_mod_cast hA a ha) hc
    intro C hC hbound
    apply divisible_step h₁ h₂ prev (2 * (4 * C.card + 8) ^ C.card) _ C hC hbound
    rw [hC]

theorem main : H1 → H2 → type_of% @Erdos963.erdos_963.variants.positive := by
  classical
  intro h₁ h₂ A hA
  by_cases hn : A.card = 0
  · exact ⟨∅, empty_subset _, by simp [hn], by simp⟩
  let k := Nat.log 2 A.card
  obtain ⟨C, hCA, hc⟩ := exists_subset_card_eq (Nat.pow_log_le_self 2 hn)
  obtain ⟨B, hBC, hcard, hd⟩ := finite_interval (AddMonoidHom.id ℝ) (fun _ _ h ↦ h)
    C (fun a ha ↦ hA a (hCA ha)) hc (fun D hD hb ↦ integers h₁ h₂ k D hD (fun a ha ↦ (hb a ha).1))
  exact ⟨B, hBC.trans hCA, hcard, hd⟩

end OMA.R_Erdos963_erdos_963_variants_positive_R3
