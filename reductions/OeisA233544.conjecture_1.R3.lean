import FormalConjectures.OEIS.«233544»
import Mathlib.Data.Nat.Factorization.Induction

-- Reduction OeisA233544.conjecture_1.R3 of Representations $n = k^2 + m$ ($0 < k^2 \le m$) with $\sigma(k^2) + \phi(m)$ prime — conjecture 1
-- Credit: @aptimass
/-!
# Factorization of the predecessor

Use k = 1 whenever the totient of the normalized predecessor plus one is prime.
This includes all prime bases and both lifts of each odd prime. The remaining
bases are generated from proper prime powers by multiplying coprime factors.
-/

namespace OMA.R_OeisA233544_conjecture_1_R3

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem count_witness {n k : ℕ} (hk : 0 < k) (hb : 2 * k ^ 2 ≤ n)
    (hp : (σ 1 (k ^ 2) + (n - k ^ 2).totient).Prime) : 0 < OeisA233544.a n := by
  have hkn : k ≤ n := by nlinarith [Nat.le_mul_self k]
  unfold OeisA233544.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkn⟩, hb⟩, by simp [hp]⟩

private theorem of_unit_index {t n : ℕ} (ht : 0 < t)
    (hl : n = t + 1 ∨ Odd t ∧ n = 2 * t + 1) (hp : (t.totient + 1).Prime) :
    0 < OeisA233544.a n := by
  have hn : 1 < n := by rcases hl with h | ⟨_, h⟩ <;> omega
  have he : (n - 1).totient = t.totient := by
    rcases hl with rfl | ⟨ho, rfl⟩
    · simp
    · simpa using Nat.totient_two_mul_of_odd ho
  apply count_witness (k := 1) (by decide) (by norm_num; omega)
  simpa [he, Nat.add_comm] using hp

/-- A proper prime power whose totient plus one is composite needs a larger square. -/
def H1 : Prop :=
  ∀ p r n : ℕ, p.Prime →
    let t := p ^ (r + 2)
    t % 4 ≠ 2 → (n = t + 1 ∨ Odd t ∧ n = 2 * t + 1) →
    ¬ (p ^ (r + 1) * (p - 1) + 1).Prime →
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ^ 2 ≤ n ∧ (σ 1 (k ^ 2) + (n - k ^ 2).totient).Prime

/-- Extend coverage from two smaller coprime bases to their product when
the product of their totients plus one is composite. -/
def H2 : Prop :=
  let covered (t : ℕ) := ∀ m : ℕ, 0 < t → t % 4 ≠ 2 →
    (m = t + 1 ∨ Odd t ∧ m = 2 * t + 1) → 0 < OeisA233544.a m
  ∀ a b n : ℕ, 1 < a → 1 < b → a.Coprime b → covered a → covered b →
    (a * b) % 4 ≠ 2 → (n = a * b + 1 ∨ Odd (a * b) ∧ n = 2 * (a * b) + 1) →
    ¬ (a.totient * b.totient + 1).Prime →
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ^ 2 ≤ n ∧ (σ 1 (k ^ 2) + (n - k ^ 2).totient).Prime

theorem main : H1 → H2 → type_of% @OeisA233544.conjecture_1 := by
  intro hpow hmul
  have of_larger {n : ℕ} (hw : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ^ 2 ≤ n ∧
      (σ 1 (k ^ 2) + (n - k ^ 2).totient).Prime) : 0 < OeisA233544.a n := by
    obtain ⟨k, hk, hb, hp⟩ := hw
    exact count_witness (by omega : 0 < k) hb hp
  have allBases (t : ℕ) : ∀ n : ℕ, 0 < t → t % 4 ≠ 2 →
      (n = t + 1 ∨ Odd t ∧ n = 2 * t + 1) → 0 < OeisA233544.a n := by
    induction t using Nat.recOnPosPrimePosCoprime with
    | prime_pow p e hp he =>
      intro n ht hnorm hl
      cases e with
      | zero => omega
      | succ r =>
        by_cases h : ((p ^ (r + 1)).totient + 1).Prime
        · exact of_unit_index ht hl h
        cases r with
        | zero =>
          simp only [zero_add, pow_one, Nat.totient_prime hp] at h
          have hcancel : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
          exact (h (hcancel ▸ hp)).elim
        | succ s =>
          apply of_larger (hpow p s n hp hnorm hl ?_)
          simpa only [Nat.totient_prime_pow_succ hp] using h
    | zero =>
      intro n ht hnorm hl
      exact (Nat.lt_irrefl 0 ht).elim
    | one =>
      intro n ht hnorm hl
      exact of_unit_index ht hl (by decide)
    | coprime a b ha hb hab iha ihb =>
      intro n ht hnorm hl
      by_cases h : ((a * b).totient + 1).Prime
      · exact of_unit_index ht hl h
      · apply of_larger (hmul a b n ha hb hab iha ihb hnorm hl ?_)
        simpa only [Nat.totient_mul hab] using h
  intro n hn
  by_cases h : (n - 1) % 4 = 2
  · let t := (n - 1) / 2
    apply allBases t n
    · dsimp [t]; omega
    · dsimp [t]; omega
    · dsimp [t]
      exact Or.inr ⟨⟨(n - 1) / 4, by omega⟩, by omega⟩
  · exact allBases (n - 1) n (by omega) h (Or.inl (by omega))

end OMA.R_OeisA233544_conjecture_1_R3
