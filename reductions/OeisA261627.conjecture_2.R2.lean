import FormalConjectures.OEIS.«261627»

-- Reduction OeisA261627.conjecture_2.R2 of Primes $p$ such that $n - (p n' - 1)$ and $n + (p n' - 1)$ are both prime — conjecture 2
-- Credit: @aptimass
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
A prime divisible by three must equal three. When three divides the center, the
exceptional witness is the prime three itself. Otherwise the lower endpoint of
an exceptional pair must be three, which determines the witness. The remaining
witnesses lie in a single residue class of the scaled prime modulo three.
-/

namespace OMA.R_OeisA261627_conjecture_2_R2

private theorem prime_mod_three {p : ℕ} (hp : p.Prime) : p % 3 ≠ 0 ∨ p = 3 := by
  by_cases h : p % 3 = 0
  · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  · exact Or.inl h

private theorem exceptional_residue (n : ℕ) (hn : 142 < n) :
    let s := if n % 2 = 1 then 1 else 2
    let e := if n % 3 = 0 then 3 else (n - 2) / s
    e * s % 3 ≠ (if n % 3 = 0 then 2 else 1) := by
  dsimp only
  split <;> split <;> simp_all <;> omega

private theorem classify (n p s : ℕ) (hn : 142 < n) (hs : s = 1 ∨ s = 2)
    (hp : p.Prime) (hl : (n - (p * s - 1)).Prime) (hu : (n + (p * s - 1)).Prime) :
    p * s % 3 = (if n % 3 = 0 then 2 else 1) ∨
      p = (if n % 3 = 0 then 3 else (n - 2) / s) := by
  have hp2 := hp.two_le
  have hl2 := hl.two_le
  have hlow := prime_mod_three hl
  have hupp := prime_mod_three hu
  have hprime := prime_mod_three hp
  have ht : 2 ≤ p * s := by rcases hs with rfl | rfl <;> omega
  by_cases h : n % 3 = 0
  · simp only [if_pos h]
    have ht1 : p * s % 3 ≠ 1 := by omega
    by_cases ht0 : p * s % 3 = 0
    · right
      rcases hs with rfl | rfl <;> omega
    · left
      omega
  · simp only [if_neg h]
    by_cases ht1 : p * s % 3 = 1
    · exact Or.inl ht1
    · right
      have hsmall : n - (p * s - 1) = 3 := by
        omega
      rcases hs with rfl | rfl <;> omega

private theorem count_one (n : ℕ) :
    let s := if n % 2 = 1 then 1 else 2
    OeisA261627.a n = 1 ↔ ∃! p : ℕ,
      p.Prime ∧ (n - (p * s - 1)).Prime ∧ (n + (p * s - 1)).Prime := by
  dsimp only
  rw [OeisA261627.a, Finset.card_eq_one_iff_existsUnique]
  apply existsUnique_congr
  intro p
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, _, hl, hu⟩
    exact ⟨hp, hl, hu⟩
  · rintro ⟨hp, hl, hu⟩
    have hl2 := hl.two_le
    have hp2 := hp.two_le
    exact ⟨by split at hl2 <;> omega, hp, by omega, hl, hu⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem small : ∀ n : Fin 143,
    OeisA261627.a n = 1 ↔ (n : ℕ) ∈ OeisA261627.singletons := by decide +kernel

/-- If the exceptional candidate qualifies, find a witness in the regular residue class. -/
def H1 : Prop :=
  ∀ n : ℕ, 142 < n →
    let s := if n % 2 = 1 then 1 else 2
    let e := if n % 3 = 0 then 3 else (n - 2) / s
    let r := if n % 3 = 0 then 2 else 1
    let good := fun p : ℕ =>
      p.Prime ∧ (n - (p * s - 1)).Prime ∧ (n + (p * s - 1)).Prime
    good e → ∃ p, p * s % 3 = r ∧ good p

/-- If the exceptional candidate fails, regular witnesses cannot occur singly. -/
def H2 : Prop :=
  ∀ n : ℕ, 142 < n →
    let s := if n % 2 = 1 then 1 else 2
    let e := if n % 3 = 0 then 3 else (n - 2) / s
    let r := if n % 3 = 0 then 2 else 1
    let good := fun p : ℕ =>
      p.Prime ∧ (n - (p * s - 1)).Prime ∧ (n + (p * s - 1)).Prime
    ¬ good e → ¬ ∃! p, p * s % 3 = r ∧ good p

theorem main : H1 → H2 → type_of% @OeisA261627.conjecture_2 := by
  intro h₁ h₂ n
  by_cases hn : n ≤ 142
  · exact small ⟨n, by omega⟩
  have hb : 142 < n := by omega
  have hout : n ∉ OeisA261627.singletons := by
    simp [OeisA261627.singletons]
    omega
  refine ⟨fun h => False.elim ?_, fun h => (hout h).elim⟩
  let s := if n % 2 = 1 then 1 else 2
  let e := if n % 3 = 0 then 3 else (n - 2) / s
  let r := if n % 3 = 0 then 2 else 1
  let good := fun p : ℕ =>
    p.Prime ∧ (n - (p * s - 1)).Prime ∧ (n + (p * s - 1)).Prime
  obtain ⟨p, hp, unique⟩ : ∃! p, good p := (count_one n).mp h
  by_cases he : good e
  · obtain ⟨q, hq, hgood⟩ := h₁ n hb he
    have hqe : q = e := (unique q hgood).trans (unique e he).symm
    exact exceptional_residue n hb (hqe ▸ hq : e * s % 3 = r)
  · apply h₂ n hb he
    have hs : s = 1 ∨ s = 2 := by dsimp [s]; split <;> simp
    have hr : p * s % 3 = r ∨ p = e := classify n p s hb hs hp.1 hp.2.1 hp.2.2
    refine ⟨p, ⟨hr.resolve_right (fun hpe => he (hpe ▸ hp : good e)), hp⟩, ?_⟩
    exact fun q hq => unique q hq.2

end OMA.R_OeisA261627_conjecture_2_R2
