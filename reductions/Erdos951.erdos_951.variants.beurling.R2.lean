import FormalConjectures.ErdosProblems.«951»

/-! Reduction of Beurling rigidity to rationality and algebraic integrality
of the generators. Credit: @aptimass. The counting hypothesis implies multiplicative independence.
For integral generators the represented positive integers have density one,
which supplies enough pairs of multiples to recover every ordinary prime. -/

open Filter Asymptotics
open scoped Finsupp

namespace OMA.R_Erdos951_erdos_951_variants_beurling_R2

private theorem add_val (a : ℕ → ℝ) (k l : ℕ →₀ ℕ) :
    beurlingInteger a (k+l) = beurlingInteger a k * beurlingInteger a l := by
  simp [Finsupp.prod_add_index', pow_add]

private theorem smul_val (a : ℕ → ℝ) (k : ℕ →₀ ℕ) (n : ℕ) :
    beurlingInteger a (n • k) = beurlingInteger a k ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_val, ih, pow_succ]

private theorem mixed_distinct {k l : ℕ →₀ ℕ} (hkl : k ≠ l) (n : ℕ) :
    ∀ i ≤ n, ∀ j ≤ n, i • k + (n-i) • l = j • k + (n-j) • l → i = j := by
  intro i hi j hj he
  obtain ⟨t, ht⟩ : ∃ t, k t ≠ l t := by
    by_contra! hc
    exact hkl (Finsupp.ext hc)
  have h := DFunLike.congr_fun he t
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  zify [hi, hj] at h
  have eq : ((i : ℤ) - j) * ((k t : ℤ) - l t) = 0 := by linarith only [h]
  rcases mul_eq_zero.mp eq with hh | hh <;> omega

private theorem below_finite {a : ℕ → ℝ} (he : ((fun x : ℝ => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log)) (x : ℝ) : ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}).Finite := by
  have h := (he.trans Real.isLittleO_log_id_atTop).bound (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨y, hy⟩ := (h.and ((eventually_ge_atTop x).and (eventually_gt_atTop 0))).exists
  obtain ⟨hb, hxy, hy⟩ := hy
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hy] at hb
  have hpos : 0 < ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ y}).ncard := by
    by_contra! hz
    have hz' := Nat.eq_zero_of_le_zero hz
    rw [hz'] at hb
    simp [abs_of_pos hy] at hb
    linarith
  exact (Set.finite_of_ncard_pos hpos).subset fun k hk => le_trans hk hxy

/-- Equal products yield a jump of at least n+1 at the nth power of their common value. -/
private theorem no_collision {a : ℕ → ℝ} (ha : IsBeurlingPrimes a) (he : ((fun x : ℝ => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log)) :
    Function.Injective (beurlingInteger a) := by
  classical
  intro k l h
  by_contra hkl
  have hpos : 0 < beurlingInteger a k := by
    apply Finset.prod_pos
    intro i _
    exact pow_pos (lt_trans zero_lt_one (ha.1.trans_le (ha.2.1.monotone (Nat.zero_le i)))) _
  obtain ⟨t, ht⟩ := (ha.2.2.eventually_gt_atTop (1 / beurlingInteger a k)).exists
  let u := k + Finsupp.single t 1
  let v := l + Finsupp.single t 1
  let q := beurlingInteger a u
  have hq : 1 < q := by
    dsimp only [q,u]
    rw [add_val, mul_comm]
    simpa using (div_lt_iff₀ hpos).mp ht
  have huv : beurlingInteger a v = q := by simp only [q,u,v,add_val,h]
  have hne : u ≠ v := fun h' => hkl (add_right_cancel h')
  let c := 1 / (4 * Real.log q)
  have hc : 0 < c := by have := Real.log_pos hq; dsimp [c]; positivity
  have hcoeff : c * Real.log q = 1/4 := by
    dsimp [c]
    field_simp [(Real.log_pos hq).ne']
  have hpow : Tendsto (fun n : ℕ => q^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hprev : Tendsto (fun n : ℕ => q^n - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using hpow.atTop_add (tendsto_const_nhds (x := (-1:ℝ)))
  have hb := he.bound hc
  obtain ⟨n, hn, hx, hy, hbig⟩ := ((eventually_ge_atTop 4).and
    ((hpow.eventually hb).and ((hprev.eventually hb).and (hprev.eventually_ge_atTop 1)))).exists
  have hlog := Real.log_le_log (by linarith : 0 < q^n - 1) (by linarith : q^n-1 ≤ q^n)
  have hlog' := Real.log_nonneg hbig
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog', Real.log_pow, abs_mul, Nat.abs_cast,
    abs_of_pos (Real.log_pos hq)] at hx hy
  let X := {k : ℕ →₀ ℕ | beurlingInteger a k ≤ (q^n)}
  let Y := {k : ℕ →₀ ℕ | beurlingInteger a k ≤ (q^n-1)}
  have hyx : Y ⊆ X := fun b hb => le_trans hb (by linarith : q^n-1 ≤ q^n)
  have jump := Set.ncard_sdiff_add_ncard_of_subset hyx (below_finite he _)
  have hmul : n+1 ≤ (X \ Y).ncard := by
    apply Set.le_ncard_of_inj_on_range (fun i => i • u + (n-i) • v) _ _ ((below_finite he _).subset Set.sdiff_subset)
    · intro i hi
      have hh : beurlingInteger a (i • u + (n-i) • v) = q^n := by
        rw [add_val, smul_val, smul_val, huv, ← pow_add]; congr 1
        omega
      exact ⟨le_of_eq hh, fun hp => by change _ ≤ q^n-1 at hp; rw [hh] at hp; linarith⟩
    · intro i hi j hj hh
      exact mixed_distinct hne n i (by omega) j (by omega) hh
  have hj : (n:ℝ) + 1 + (Y.ncard:ℝ) ≤ (X.ncard:ℝ) := by exact_mod_cast (by omega : n+1+Y.ncard ≤ X.ncard)
  change |(X.ncard:ℝ) - q^n| ≤ _ at hx
  change |(Y.ncard:ℝ) - (q^n-1)| ≤ _ at hy
  rw [Real.log_pow] at hlog
  have hy' := (abs_le.mp hy).1
  have hx' := (abs_le.mp hx).2
  have hlogbound := mul_le_mul_of_nonneg_left hlog hc.le
  have hscale : c * ((n:ℝ) * Real.log q) = (n:ℝ)/4 := by rw [mul_left_comm, hcoeff]; ring
  rw [hscale] at hlogbound hx'
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  linarith


private theorem value_add (b : ℕ → ℕ) (k l : ℕ →₀ ℕ) :
    ((k+l).prod fun i e => b i ^ e) = (k.prod fun i e => b i ^ e) * (l.prod fun i e => b i ^ e) := by
  simp [Finsupp.prod_add_index', pow_add]

private theorem factor_dvd {b : ℕ → ℕ} {k : ℕ →₀ ℕ} {i : ℕ} (hi : 0 < k i) :
    b i ∣ (k.prod fun i e => b i ^ e) := by
  have h := value_add b (k - Finsupp.single i 1) (Finsupp.single i 1)
  rw [Finsupp.sub_add_single_one_cancel hi.ne'] at h
  exact ⟨((k - Finsupp.single i 1).prod fun j e => b j ^ e), by simpa [mul_comm] using h⟩

private theorem value_pos {b : ℕ → ℕ} (hb : ∀ i, 1 < b i) (k : ℕ →₀ ℕ) : 0 < (k.prod fun i e => b i ^ e) :=
  Finset.prod_pos fun i _ => pow_pos (by have := hb i; omega) _

/-- To cancel the denominator in a representation of p as a quotient, compare it
with representations of m and p*m for m escaping each proposed denominator factor. -/
private theorem all_represented {b : ℕ → ℕ} (hb : ∀ i, 1 < b i)
    (hinj : Function.Injective (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e))
    (pairs : ∀ p d : ℕ, 2 ≤ p → 2 ≤ d → ∃ n : ℕ, ¬ d ∣ n ∧
      n ∈ Set.range (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e) ∧ p*n ∈ Set.range (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e)) :
    ∀ p : ℕ, 0 < p → p ∈ Set.range (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e) := by
  intro p hp
  by_cases h1 : p = 1
  · exact ⟨0, by simp [h1]⟩
  have hp2 : 2 ≤ p := by omega
  obtain ⟨n, _, ⟨u, hu⟩, ⟨v, hv⟩⟩ := pairs p 2 hp2 le_rfl
  have huv : u ≤ v := by
    intro i
    by_contra! bad
    obtain ⟨m, hnot, ⟨s, hs⟩, ⟨t, ht⟩⟩ := pairs p (b i) hp2 (hb i)
    have hrel : v+s = u+t := hinj (by simp only [value_add, hu,hv,hs,ht]; ring)
    have hh := DFunLike.congr_fun hrel i
    simp only [Finsupp.add_apply] at hh
    exact hnot (hs ▸ factor_dvd (b := b) (k := s) (i := i) (by omega))
  refine ⟨v-u, ?_⟩
  have hz := congrArg (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e) (tsub_add_cancel_of_le huv)
  dsimp only at hv hu
  rw [value_add, hv, hu] at hz
  have hn : 0 < n := hu ▸ value_pos hb u
  exact Nat.eq_of_mul_eq_mul_right hn hz

private theorem prime_enumeration {b : ℕ → ℕ} (hb : ∀ i, 1 < b i)
    (hm : StrictMono b) (hinj : Function.Injective (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e))
    (surj : ∀ p : ℕ, 0 < p → p ∈ Set.range (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e)) :
    b = Nat.nth Nat.Prime := by
  have hpr (i : ℕ) : (b i).Prime := by
    by_contra h
    obtain ⟨m,n,hm',hn',hprod⟩ := (Nat.not_prime_iff_exists_mul_eq (hb i)).mp h
    have hmn : 0 < m*n := hprod ▸ (by have := hb i; omega : 0 < b i)
    obtain ⟨u, hu⟩ := surj m (Nat.pos_of_mul_pos_right hmn)
    obtain ⟨v, hv⟩ := surj n (Nat.pos_of_mul_pos_left hmn)
    have hsum : u + v = Finsupp.single i 1 := hinj (by
      dsimp only at hu hv ⊢
      rw [value_add, hu, hv, hprod]
      simp)
    have hh := DFunLike.congr_fun hsum i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hh
    rcases (by omega : 0 < u i ∨ 0 < v i) with h | h
    · exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_mul_pos_right hmn) hm') (hu ▸ factor_dvd h)
    · exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_mul_pos_left hmn) hn') (hv ▸ factor_dvd h)
  have hhit {p : ℕ} (hp : p.Prime) : p ∈ Set.range b := by
    obtain ⟨k,hk⟩ := surj p hp.pos
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! hh
      have hz : k = 0 := Finsupp.ext hh
      simp [hz] at hk
      exact hp.ne_one hk.symm
    exact ⟨i, ((Nat.dvd_prime hp).mp (hk ▸ factor_dvd (b := b) (Nat.pos_of_ne_zero hi))).resolve_left
      (by have := hb i; omega)⟩
  apply (hm.range_inj (Nat.nth_strictMono Nat.infinite_setOfPred_prime)).mp
  rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
  exact Set.Subset.antisymm (Set.range_subset_iff.mpr hpr) fun _ hp => hhit hp

/-- A density-one set contains n and p*n with n congruent to one modulo d. -/
private theorem progression_pair (S : Set ℕ)
    (dense : ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in atTop,
      (((Set.Iic X \ S).ncard : ℕ) : ℝ) ≤ c * X)
    (p d : ℕ) (hp : 2 ≤ p) (hd : 2 ≤ d) :
    ∃ n : ℕ, ¬ d ∣ n ∧ n ∈ S ∧ p*n ∈ S := by
  classical
  let A := p*d
  let C := p*(A+1)
  have hA : 0 < A := Nat.mul_pos (by omega) (by omega)
  have hC : 0 < C := Nat.mul_pos (by omega) (by omega)
  let f (i : ℕ) := A*(i+1)+1
  have avoid {e : ℕ} (h : 2 ≤ e) (he : e ∣ A) (i : ℕ) : ¬ e ∣ f i := by
    intro hdiv
    have hone := (Nat.dvd_add_right (dvd_mul_of_dvd_left he (i+1))).mp hdiv
    have := Nat.le_of_dvd (by decide : 0 < 1) hone
    omega
  have fp := avoid hp (show p ∣ A from dvd_mul_right _ _)
  have fd := avoid hd (show d ∣ A from dvd_mul_left _ _)
  have hinj : Function.Injective f := by
    intro i j h
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hA (Nat.add_right_cancel h))
  by_contra! hbad
  let g (i : ℕ) := if f i ∈ S then p*f i else f i
  have ginj : Function.Injective g := by
    intro i j he
    dsimp only [g] at he
    split at he <;> split at he
    · exact hinj (Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) he)
    · exact False.elim (fp j (he ▸ dvd_mul_right p (f i)))
    · exact False.elim (fp i (he.symm ▸ dvd_mul_right p (f j)))
    · exact hinj he
  have ht : Tendsto (fun n : ℕ => C*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simpa using Nat.mul_le_mul_right n hC) tendsto_id
  have hc : (0:ℝ) < 1 / (2*C) := by positivity
  obtain ⟨n,hn,hden⟩ := ((eventually_gt_atTop 0).and (ht.eventually (dense _ hc))).exists
  have hle : n ≤ (Set.Iic (C*n) \ S).ncard := by
    apply Set.le_ncard_of_inj_on_range g _ (fun _ _ _ _ h => ginj h) (Set.finite_Iic _).sdiff
    intro i hi
    have hfi : f i ≤ (A+1)*n := by
      dsimp [f]
      have := Nat.mul_le_mul_left A (show i+1 ≤ n by omega)
      nlinarith
    have hbound : p*f i ≤ C*n := by simpa only [C, mul_assoc] using Nat.mul_le_mul_left p hfi
    dsimp only [g]
    split
    · rename_i h
      exact ⟨hbound,hbad (f i) (fd i) h⟩
    · rename_i h
      exact ⟨le_trans (by simpa using Nat.mul_le_mul_right (f i) (by omega : 1 ≤ p)) hbound,h⟩
  have hreal : (n:ℝ) ≤ ((Set.Iic (C*n) \ S).ncard:ℝ) := by exact_mod_cast hle
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Nat.cast_mul] at hden
  field_simp at hden
  nlinarith

private theorem cast_value (b : ℕ → ℕ) (k : ℕ →₀ ℕ) :
    (((k.prod fun i e => b i ^ e) : ℕ) : ℝ) = beurlingInteger (fun i => (b i : ℝ)) k := by
  simp [beurlingInteger, Finsupp.prod]

/-- The rigidity conjecture for systems of natural number generators. -/
private theorem integer_case (b : ℕ → ℕ) (ha : IsBeurlingPrimes (fun i => (b i : ℝ)))
    (he : ((fun x : ℝ => ({k : ℕ →₀ ℕ | beurlingInteger (fun i => (b i : ℝ)) k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log)) (hi : Function.Injective (beurlingInteger (fun i => (b i : ℝ)))) :
    b = Nat.nth Nat.Prime := by
  let a (i : ℕ) : ℝ := b i
  let S := Set.range (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e)
  have hb (i : ℕ) : 1 < b i := by
    exact_mod_cast ha.1.trans_le (ha.2.1.monotone (Nat.zero_le i))
  have hm : StrictMono b := fun i j hij => by exact_mod_cast (show (b i : ℝ) < b j from ha.2.1 hij)
  have hinj : Function.Injective (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e) := fun k l h => hi ((cast_value b k).symm.trans ((congrArg (Nat.cast : ℕ → ℝ) h).trans (cast_value b l)))
  apply prime_enumeration hb hm hinj
  apply all_represented hb hinj
  apply progression_pair S
  intro c hc
  have hsmall := (he.trans Real.isLittleO_log_id_atTop).bound (half_pos hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/c)] with X hX hlarge
  have hle : ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ X}).ncard ≤ (Set.Iic X ∩ S).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun k : ℕ →₀ ℕ => k.prod fun i e => b i ^ e) _ hinj.injOn ((Set.finite_Iic _).inter_of_left _)
    intro k hk
    refine ⟨?_, ⟨k,rfl⟩⟩
    change beurlingInteger a k ≤ (X:ℝ) at hk
    rw [← cast_value] at hk
    exact_mod_cast hk
  have hcard := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iic X) S (Set.finite_Iic _)
  simp only [Set.ncard_Iic_nat] at hcard
  change |(({k : ℕ →₀ ℕ | beurlingInteger a k ≤ X}).ncard:ℝ) - X| ≤ c/2 * |(X:ℝ)| at hX
  rw [Nat.abs_cast] at hX
  have hbnd := (abs_le.mp hX).1
  have h1 : (2:ℝ) ≤ X*c := (div_le_iff₀ hc).mp hlarge
  have hz : (((Set.Iic X \ S).ncard:ℕ):ℝ) + (({k : ℕ →₀ ℕ | beurlingInteger a k ≤ X}).ncard:ℝ) ≤ (X:ℝ)+1 := by
    exact_mod_cast (by omega : (Set.Iic X \ S).ncard + ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ X}).ncard ≤ X+1)
  linarith

/-- Every generator of an independent system satisfying the counting estimate is rational. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, IsBeurlingPrimes a → ((fun x : ℝ => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log) → Function.Injective (beurlingInteger a) →
    ∀ i, ∃ q : ℚ, (q : ℝ) = a i

/-- For a system of positive rational generators, the estimate forces algebraic
integrality over the integers. -/
def H2 : Prop :=
  ∀ b : ℕ → ℚ, IsBeurlingPrimes (fun i => (b i : ℝ)) → ((fun x : ℝ => ({k : ℕ →₀ ℕ | beurlingInteger (fun i => (b i : ℝ)) k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log) →
    Function.Injective (beurlingInteger (fun i => (b i : ℝ))) → ∀ i, IsIntegral ℤ (b i)

theorem main : H1 → H2 → type_of% @Erdos951.erdos_951.variants.beurling := by
  intro h1 h2 a ha he
  have hi := no_collision ha he
  choose q hq using h1 a ha he hi
  have eqr : (fun i => (q i : ℝ)) = a := funext hq
  have hqint := h2 q (eqr ▸ ha) (eqr ▸ he) (eqr ▸ hi)
  have hex (i : ℕ) : ∃ n : ℕ, (n : ℝ) = a i := by
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hqint i)
    change (z : ℚ) = q i at hz
    have hz' : (z : ℝ) = a i := by rw [← hq, ← hz]; norm_cast
    have hp : (0:ℝ) < z := hz' ▸ (zero_lt_one.trans (ha.1.trans_le (ha.2.1.monotone (Nat.zero_le i))))
    exact ⟨z.toNat, by rw [← hz']; exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hp.le)⟩
  choose b hb using hex
  have eqb : (fun i => (b i : ℝ)) = a := funext hb
  have h := integer_case b (eqb ▸ ha) (eqb ▸ he) (eqb ▸ hi)
  rw [← eqb, h]
  rfl

end OMA.R_Erdos951_erdos_951_variants_beurling_R2
