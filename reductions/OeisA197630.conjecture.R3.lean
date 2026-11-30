import FormalConjectures.OEIS.«197630»

/-! A factorial sieve for prime Lerch quotients. -/
namespace OMA.R_OeisA197630_conjecture_R3
open OeisA197630 Finset

private theorem growth (p : ℕ) (h : 7 ≤ p) :
    p^3 + p + (p-1).factorial < ∑ k ∈ Ico 1 p, k ^ (p-1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have ha : 7+t-1 = t+6 := by omega
  have hb : (7+t)^3 + (7+t) < (t+5)^4 := by
    ring_nf
    omega
  have hc : (t+5)^4 ≤ (t+5)^(t+6) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [ha]
  have hs : 7+t = (t+5+1)+1 := by omega
  conv_rhs => rw [hs, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
  have hf := Nat.factorial_le_pow (t+6)
  omega

def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
    (∑ k ∈ Ico 1 p, k ^ (p-1)) = p^2 * lerchQuotient p + p + (p-1).factorial

def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
    Nat.Coprime ((∑ k ∈ Ico 1 p, k ^ (p-1)) - p) (p-1).factorial →
    ¬ (lerchQuotient p).Prime

theorem main : H1 → H2 → type_of% @OeisA197630.conjecture := by
  intro he hr n hn hl
  by_cases hn2 : n = 2
  · subst n
    rw [a_2] at hl
    exact (Nat.not_prime_zero hl).elim
  by_cases hn3 : n = 3
  · subst n
    exact a_3
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have h7 : 7 ≤ p := by
    rw [← Nat.nth_prime_three_eq_seven]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : 3 ≤ n-1)
  rw [a, if_pos hn] at hl
  change (lerchQuotient p).Prime at hl
  have h := he p hp h7
  have hg := growth p h7
  rw [h] at hg
  have hlt : p < lerchQuotient p := by
    by_contra! hf
    have := Nat.mul_le_mul_left (p^2) hf
    rw [pow_succ p 2] at hg
    omega
  exfalso
  apply hr p hp h7 _ hl
  rw [h, show p^2 * lerchQuotient p + p + (p-1).factorial - p =
      p^2 * lerchQuotient p + (p-1).factorial by omega, Nat.coprime_add_self_left]
  exact ((hp.coprime_factorial_of_lt (by omega)).pow_left 2).mul_left
    (hl.coprime_factorial_of_lt (by omega))

end OMA.R_OeisA197630_conjecture_R3
