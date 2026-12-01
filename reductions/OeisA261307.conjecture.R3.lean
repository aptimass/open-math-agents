import FormalConjectures.OEIS.«261307»

/-! Reduction of the prime restart conjecture to the spacing of zeros and the
timing of nonunit decrements. Credit: @aptimass. -/

namespace OMA.R_OeisA261307_conjecture_R3

open OeisA261307

set_option maxRecDepth 32768 in
private theorem initial : ∀ i : Fin 32, 2 < i.val → a i.val = 0 → Nat.Prime (7 * i.val + 6) := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem zero23 : a 23 = 0 := by decide +kernel

private theorem unit_step (i : ℕ) (hi : 0 < i) (hx : 0 < a i)
    (hg : Nat.gcd (a i) (7 * i + 6) = 1) : a (i+1) + 1 = a i := by
  cases i with
  | zero => omega
  | succ k =>
    change Int.natAbs ((a (k+1) : ℤ) - (Nat.gcd (a (k+1)) (7*(k+1)+6) : ℤ)) + 1 = a (k+1)
    rw [hg, ← Int.ofNat_sub (by omega : 1 ≤ a (k+1))]
    change a (k+1) - 1 + 1 = a (k+1)
    omega

private theorem countdown (s t : ℕ)
    (hu : ∀ i, s ≤ i → i < s+t → a (i+1) + 1 = a i) :
    a (s+t) + t = a s := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := ih (fun i hi hi' => hu i hi (by omega))
    have h' := hu (s+t) (by omega) (by omega)
    rw [Nat.add_succ s t]
    change a (s+t+1) + (t+1) = a s
    omega

/-- Once the zero at 23 is reached, the next zero after m occurs at or after 4m. -/
def H1 : Prop :=
  ∀ m n : ℕ, 23 ≤ m → m < n → a m = 0 → a n = 0 → 4 * m ≤ n

/-- In a countdown starting after the zero at m, nonunit decrements occur before 2m. -/
def H2 : Prop :=
  ∀ m i : ℕ, 23 ≤ m → a m = 0 → 2 * m ≤ i →
    (∀ j : ℕ, m < j → j ≤ i → 0 < a j) → Nat.gcd (a i) (7 * i + 6) = 1

theorem main : H1 → H2 → type_of% @OeisA261307.conjecture := by
  intro hgap hlate n hn hz
  by_cases hsmall : n < 32
  · exact initial ⟨n,hsmall⟩ hn hz
  let m := Nat.findGreatest (fun j => a j = 0) (n-1)
  have hm : 23 ≤ m := Nat.le_findGreatest (by omega) zero23
  have hzm : a m = 0 := Nat.findGreatest_spec (P := fun j => a j = 0) (by omega) zero23
  have hmn : m < n := by
    have := Nat.findGreatest_le (P := fun j => a j = 0) (n-1)
    dsimp [m]
    omega
  have hpos (i : ℕ) (hmi : m < i) (hin : i < n) : 0 < a i := by
    by_contra! h
    have hle : i ≤ m := Nat.le_findGreatest (by omega) (by omega : a i = 0)
    omega
  have h4 := hgap m n hm hmn hzm hz
  have hg (i : ℕ) (hi : 2*m ≤ i) (hin : i < n) : Nat.gcd (a i) (7*i+6) = 1 :=
    hlate m i hm hzm hi (fun j hmj hji => hpos j hmj (by omega))
  by_contra hcomp
  let p := (7*n+6).minFac
  have hsquare : p^2 ≤ 7*n+6 := Nat.minFac_sq_le_self (by omega) hcomp
  have hp := Nat.minFac_prime (by omega : 7*n+6 ≠ 1)
  have hp2 : 2 ≤ p := hp.two_le
  have hhalf : 2*p ≤ n := by
    by_contra! hf
    have hsq := Nat.mul_self_le_mul_self (show n ≤ 2*p by omega)
    have h32 := Nat.mul_le_mul_right n (show 32 ≤ n by omega)
    nlinarith
  let s := n-p
  have hsn : s+p = n := Nat.sub_add_cancel (by omega)
  have hs : 2*m ≤ s := by omega
  have hval := countdown s p (fun i hi hin =>
    unit_step i (by omega) (hpos i (by omega) (by omega)) (hg i (by omega) (by omega)))
  rw [hsn, hz, Nat.zero_add] at hval
  have hd : p ∣ 7*s+6 := by
    rw [show 7*s+6 = (7*n+6) - 7*p by omega]
    exact Nat.dvd_sub (Nat.minFac_dvd _) (dvd_mul_left p 7)
  have hbad := hg s hs (by omega)
  rw [← hval, Nat.gcd_eq_left hd] at hbad
  omega

end OMA.R_OeisA261307_conjecture_R3
