import FormalConjectures.OEIS.«261627»

-- Reduction OeisA261627.conjecture_1.R3 of Primes $p$ such that $n - (p n' - 1)$ and $n + (p n' - 1)$ are both prime — conjecture 1
-- Credit: @aptimass
/-!
# Cube-root sifting of Goldbach multipliers

Retain prime endpoints and sift their multiplier at its own cube root.
A composite survivor gives a unique pair of prime factors ordered by size.
At n = 72 the sifted multipliers are 6, 13, 15 and 21, so three quarters
is attained in the proposed upper bound.
-/

namespace OMA.R_OeisA261627_conjecture_1_R3

/-- At least one Goldbach pair has a multiplier with no prime factor at or below
its cube root. Such a multiplier can be prime or a product of two primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n →
    let c := if n % 2 = 1 then 1 else 2
    ∃ m : ℕ, m ≤ n ∧ 2 ≤ m ∧ m < m.minFac ^ 3 ∧
      let k := m * c - 1
      k < n ∧ (n - k).Prime ∧ (n + k).Prime

/-- Upper-bound the number of ordered-by-size prime factor pairs producing a
Goldbach pair by three quarters of the number of cube-root-sifted multipliers.
Both sides can vanish, so this estimate has no existence requirement. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n →
    let c := if n % 2 = 1 then 1 else 2
    let eligible := fun m : ℕ =>
      let k := m * c - 1
      k < n ∧ (n - k).Prime ∧ (n + k).Prime
    let I := Finset.range (n + 1)
    let rough := I.filter (fun m => 2 ≤ m ∧ m < m.minFac ^ 3 ∧ eligible m)
    let pairs := (I ×ˢ I).filter (fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.2 < t.1 ^ 2 ∧
      t.1 * t.2 ≤ n ∧ eligible (t.1 * t.2))
    4 * pairs.card ≤ 3 * rough.card

lemma switchFactors {m : ℕ} (hm : 2 ≤ m) (hc : ¬ m.Prime) (hr : m < m.minFac ^ 3) :
    let r := m.minFac
    let s := m / r
    r.Prime ∧ s.Prime ∧ r ≤ s ∧ s < r ^ 2 ∧ r * s = m := by
  let r := m.minFac
  let s := m / r
  have hp : r.Prime := Nat.minFac_prime (by omega)
  have hprod : s * r = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hc
  have hr0 : 0 < r := hp.pos
  have hs : s < r ^ 2 := by
    apply (Nat.mul_lt_mul_right hr0).mp
    simpa only [hprod, pow_succ r 2] using (show m < r ^ 3 from hr)
  have hsp : s.Prime := by
    by_contra h
    have hs2 := hp.two_le.trans hrs
    have hd : s.minFac ∣ m := (Nat.minFac_dvd s).trans ⟨r, hprod.symm⟩
    have hl : r ≤ s.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le hd
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < s) h
    exact (Nat.not_le_of_lt hs) ((Nat.pow_le_pow_left hl 2).trans hsq)
  exact ⟨hp, hsp, hrs, hs, by rwa [Nat.mul_comm]⟩

theorem main : H1 → H2 → type_of% @OeisA261627.conjecture_1 := by
  intro h1 h2 n hn
  let c := if n % 2 = 1 then 1 else 2
  let eligible := fun m : ℕ =>
    let k := m * c - 1
    k < n ∧ (n - k).Prime ∧ (n + k).Prime
  let I := Finset.range (n + 1)
  let rough := I.filter (fun m => 2 ≤ m ∧ m < m.minFac ^ 3 ∧ eligible m)
  let pairs := (I ×ˢ I).filter (fun t =>
    t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.2 < t.1 ^ 2 ∧
    t.1 * t.2 ≤ n ∧ eligible (t.1 * t.2))
  have hbound : 4 * pairs.card ≤ 3 * rough.card := h2 n hn
  obtain ⟨m, hmn, hm, hrough, he⟩ := h1 n hn
  have hpos : 0 < rough.card := Finset.card_pos.mpr
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hrough, he⟩⟩
  change 0 < (I.filter (fun p => p.Prime ∧ eligible p)).card
  by_contra h
  have hle : rough.card ≤ pairs.card := by
    apply Finset.card_le_card_of_injOn (fun m : ℕ => (m.minFac, m / m.minFac))
    · intro x hx
      obtain ⟨hxI, hx2, hxr, hxe⟩ := Finset.mem_filter.mp hx
      have hxn : x ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hxI)
      have hnp : ¬ x.Prime := fun hp => h (Finset.card_pos.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hxI, hp, hxe⟩⟩)
      obtain ⟨hp, hq, hpq, hsize, hprod⟩ := switchFactors hx2 hnp hxr
      have hqle : x / x.minFac ≤ n := (Nat.div_le_self _ _).trans hxn
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩, hp, hq, hpq, hsize, ?_, ?_⟩
      · simpa only [hprod] using hxn
      · simpa only [hprod] using hxe
    · intro x _ y _ hxy
      have hprod := congrArg (fun t : ℕ × ℕ => t.2 * t.1) hxy
      simpa only [Nat.div_mul_cancel (Nat.minFac_dvd _)] using hprod
  omega

end OMA.R_OeisA261627_conjecture_1_R3
