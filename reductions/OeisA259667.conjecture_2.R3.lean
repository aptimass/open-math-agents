import FormalConjectures.OEIS.«259667»
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Catalan residues and sums of powers of nine

Reduction OeisA259667.conjecture_2.R3. Credit: @aptimass.
The Lucas calculation follows the R1 reduction of @marcusbuffett.

For a ternary expansion with digits zero and one, let e and o record its
occupied positions 2i and 2i+1 respectively. The value modulo 64 depends
only on the sizes and sums of these two sets, since 9^i is 1+8i modulo 64.
Every candidate beyond exponent eight contains position zero. If it has
fewer than six ones, the congruence forces exactly two in each parity class.
This leaves the four-term equation in H1. The example 256 has
e = {0,1} and o = {0,2}.

For the larger supports, a least exceptional power cannot be a product of
two smaller numbers both omitting ternary digit two. Both factors would be
powers of two, hence each would be 4 or 256 by minimality. Their products
all contain a ternary two. In particular this descent disposes of any
support that is a disjoint union of a finite set and a positive translate
of that set, since its value has a factor of the form 1+3^d.
-/

namespace OMA.R_OeisA259667_conjecture_2_R3

/-- Four nonzero digits, two in each parity class of positions. -/
def H1 : Prop := ∀ a b c k : ℕ, 0 < a → b < c → 8 ∣ 1 + a + 3 * (b + c) → 8 < k →
  1 + 9 ^ a + 3 * (9 ^ b + 9 ^ c) ≠ 2 ^ k

/-- An odd prime factor for the remaining ternary supports. -/
def H2 : Prop := ∀ e o : Finset ℕ, 0 ∈ e → 6 ≤ e.card + o.card →
  64 ∣ e.card + 3 * o.card + 8 * ((∑ i ∈ e, i) + 3 * ∑ i ∈ o, i) →
  let n := (∑ i ∈ e, 9 ^ i) + 3 * ∑ i ∈ o, 9 ^ i
  (¬ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ 2 ∉ Nat.digits 3 a ∧
      2 ∉ Nat.digits 3 b ∧ n = a * b) →
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n

open Nat

private lemma cb3 (n : ℕ) : n.centralBinom % 3 =
    if 2 ∈ digits 3 n then 0 else if n%2 = 0 then 1 else 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · decide
    have step := ih (n/3) (Nat.div_lt_self hn (by decide))
    have luc : n.centralBinom % 3 =
        (((2*n)%3).choose (n%3) * ((2*n)/3).choose (n/3)) % 3 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [luc, Nat.digits_def' (by decide) hn]
    simp only [List.mem_cons]
    rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with r | r | r
    · have h : (2*n)/3 = 2*(n/3) := by omega
      rw [r,h,show (2*n)%3=0 by omega]
      simp only [Nat.choose_zero_right, one_mul, Nat.reduceEqDiff, false_or]
      exact step.trans (by rw [show n%2=(n/3)%2 by omega])
    · rw [r,show (2*n)/3 = 2*(n/3) by omega, show (2*n)%3=2 by omega]
      change (2*(n/3).centralBinom)%3 = _
      rw [Nat.mul_mod, step]
      by_cases d : 2 ∈ digits 3 (n/3) <;> by_cases e : (n/3)%2=0 <;>
        simp [d,e, show n%2 = (if (n/3)%2=0 then 1 else 0) by split <;> omega]
    · rw [r,show (2*n)%3=1 by omega]
      simp

private lemma twoModThree (k : ℕ) : 2^k%3 = (if k%2=0 then 1 else 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> split <;> first | decide | omega

private lemma support_of_five {k : ℕ} (five : OeisA259667.a (2 ^ k - 1) = 5) :
    0 < k ∧ 2 ∉ digits 3 (2 ^ k) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [OeisA259667.a_0] at five
  refine ⟨hk, ?_⟩
  let n := 2 ^ k - 1
  have pn : 1 < 2 ^ k := one_lt_pow₀ (by decide) hk.ne'
  have e : n + 1 = 2 ^ k := by dsimp [n]; omega
  have p2 : n % 2 = 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    dsimp [n]
    rw [pow_succ]
    omega
  change catalan n % 6 = 5 at five
  have hmod : catalan n % 3 = 2 := by omega
  have eq := congrArg (· % 3) (succ_mul_catalan_eq_centralBinom n)
  change ((n + 1) * catalan n) % 3 = n.centralBinom % 3 at eq
  rw [Nat.mul_mod, e, twoModThree, hmod, cb3, if_neg (by omega : ¬n%2=0)] at eq
  rw [Nat.digits_def' (by decide) (show 0 < 2 ^ k by omega), List.mem_cons, twoModThree]
  have dig := Nat.digits_def' (b := 3) (by decide) (show 0 < n by omega)
  simp only [dig, List.mem_cons] at eq
  have z := twoModThree k
  have q : n / 3 = 2 ^ k / 3 := by split at z <;> omega
  rw [q] at eq
  by_cases ev : k % 2 = 0 <;> by_cases bad : 2 ∈ digits 3 (2 ^ k / 3) <;>
    (simp [ev, bad] at eq ⊢; try split_ifs at eq <;> omega)

private lemma at_eight : OeisA259667.a (2 ^ 8 - 1) = 5 := by
  rw [OeisA259667.a, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide +kernel

private lemma representation (n : ℕ) (h : 2 ∉ Nat.digits 3 n) :
    ∃ e o : Finset ℕ, (∑ i ∈ e, 9 ^ i) + 3 * ∑ i ∈ o, 9 ^ i = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨∅, ∅, by simp⟩
    rw [Nat.digits_def' (by decide) hn, List.mem_cons, not_or] at h
    obtain ⟨e,o,he⟩ := ih (n / 3) (Nat.div_lt_self hn (by decide)) h.2
    let t := o.image Nat.succ
    have hz : 0 ∉ t := by simp [t]
    have hs : (∑ i ∈ t, 9 ^ i) = 9 * ∑ i ∈ o, 9 ^ i := by
      rw [Finset.mul_sum]
      simp [t, Finset.sum_image (fun _ _ _ _ eq => Nat.succ.inj eq), pow_succ, mul_comm]
    have hr := h.1
    rcases (show n % 3 = 0 ∨ n % 3 = 1 by omega) with r | r
    · refine ⟨t,e,?_⟩
      rw [hs]
      omega
    · refine ⟨insert 0 t,e,?_⟩
      simp only [Finset.sum_insert hz, pow_zero, hs]
      omega

private lemma nine_linear (i : ℕ) : 9 ^ i ≡ 1 + 8 * i [MOD 64] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    exact (ih.mul_right 9).trans (by unfold Nat.ModEq; omega)

private lemma sum_nine_mod (s : Finset ℕ) :
    (∑ i ∈ s, 9 ^ i) ≡ s.card + 8 * ∑ i ∈ s, i [MOD 64] := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact ((nine_linear i).add ih).trans (by apply congrArg (· % 64); ring)

private lemma contains_zero (e o : Finset ℕ) (k : ℕ) (h : (∑ i ∈ e, 9 ^ i) + 3 * ∑ i ∈ o, 9 ^ i = 2 ^ k) : 0 ∈ e := by
  by_contra hn
  have hd : 3 ∣ ∑ i ∈ e, 9 ^ i := by
    apply Finset.dvd_sum
    intro i hi
    have hip : i ≠ 0 := fun eq => hn (eq ▸ hi)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hip
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (by decide : 3 ∣ 9) _
  have ha : 3 ∣ 2 ^ k := h ▸ dvd_add hd (dvd_mul_right 3 _)
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ha)

private lemma four_positions {e o : Finset ℕ} (he : e.card = 2) (ho : o.card = 2)
    (hz : 0 ∈ e) : ∃ a b c : ℕ, 0 < a ∧ b < c ∧
    (∑ i ∈ e, 9 ^ i) + 3 * ∑ i ∈ o, 9 ^ i = 1 + 9 ^ a + 3 * (9 ^ b + 9 ^ c) := by
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp he
  obtain ⟨b,c,hbc,rfl⟩ := Finset.card_eq_two.mp ho
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rcases lt_or_gt_of_ne hbc with lt | gt
    · exact ⟨v,b,c,by omega,lt,by simp [huv, hbc]⟩
    · exact ⟨v,c,b,by omega,gt,by simp [huv, hbc, add_comm]⟩
  · rcases lt_or_gt_of_ne hbc with lt | gt
    · exact ⟨u,b,c,by omega,lt,by simp [huv, hbc, add_comm]⟩
    · exact ⟨u,c,b,by omega,gt,by simp [huv, hbc, add_comm]⟩

private lemma no_split_of_minimal {k : ℕ} (hk : 8 < k) (good : 2 ∉ Nat.digits 3 (2 ^ k))
    (ih : ∀ j < k, 2 ∉ Nat.digits 3 (2 ^ j) → j = 0 ∨ j = 2 ∨ j = 8) :
    (¬ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ 2 ∉ Nat.digits 3 a ∧
      2 ∉ Nat.digits 3 b ∧ 2 ^ k = a * b) := by
  rintro ⟨a,b,ha,hb,da,db,eq⟩
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show a ∣ 2 ^ k by rw [eq]; exact dvd_mul_right _ _)
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show b ∣ 2 ^ k by rw [eq]; exact dvd_mul_left _ _)
  rw [← pow_add] at eq
  have hij : k = i + j := (pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide)).mp eq
  have hi : i ≠ 0 := by rintro rfl; simp at ha
  have hj : j ≠ 0 := by rintro rfl; simp at hb
  have ei := ih i (by omega) da
  have ej := ih j (by omega) db
  have : k = 10 ∨ k = 16 := by omega
  rcases this with rfl | rfl <;> exact good (by decide)

private lemma classify (four : H1) (many : H2) (k : ℕ) (good : 2 ∉ Nat.digits 3 (2 ^ k)) :
    k = 0 ∨ k = 2 ∨ k = 8 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k ≤ 8
    · interval_cases k <;> first | decide | exact False.elim (good (by decide))
    have hk : 8 < k := by omega
    obtain ⟨e,o,eq⟩ := representation _ good
    have hz := contains_zero e o k eq
    have h64 : 64 ∣ 2 ^ k := by
      exact pow_dvd_pow 2 (by omega : 6 ≤ k)
    have counts : (∑ i ∈ e, 9 ^ i) + 3 * ∑ i ∈ o, 9 ^ i ≡ e.card + 3 * o.card +
        8 * ((∑ i ∈ e, i) + 3 * ∑ i ∈ o, i) [MOD 64] := by
      exact ((sum_nine_mod e).add ((sum_nine_mod o).mul_left 3)).trans
        (by apply congrArg (· % 64); ring)
    have hcount := (counts.dvd_iff (dvd_refl 64)).mp (eq ▸ h64)
    by_cases large : 6 ≤ e.card + o.card
    · obtain ⟨p,hp,hn,hd⟩ := many e o hz large hcount
          (eq ▸ no_split_of_minimal hk good ih)
      rw [eq] at hd
      exact False.elim (hn (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two hd))
    · have ep := Finset.card_pos.mpr (show e.Nonempty from ⟨0,hz⟩)
      have cards : e.card = 2 ∧ o.card = 2 := by omega
      obtain ⟨a,b,c,ha,hbc,heq⟩ := four_positions cards.1 cards.2 hz
      have form := heq.symm.trans eq
      have modFour := ((nine_linear a).add_left 1).add
        (((nine_linear b).add (nine_linear c)).mul_left 3)
      have div := (modFour.dvd_iff (dvd_refl 64)).mp (form ▸ h64)
      have hc : 8 ∣ 1 + a + 3 * (b + c) := by omega
      exact False.elim (four a b c k ha hbc hc hk form)

theorem main : H1 → H2 → type_of% @OeisA259667.conjecture_2 := by
  intro four many k
  constructor
  · intro five
    obtain ⟨hk,good⟩ := support_of_five five
    have cases := classify four many k good
    omega
  · rintro (rfl | rfl)
    · exact OeisA259667.a_3
    · exact at_eight

end OMA.R_OeisA259667_conjecture_2_R3
