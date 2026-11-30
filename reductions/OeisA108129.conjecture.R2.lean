import FormalConjectures.OEIS.«108129»

/-! A Lucas trace certificate for primes of the form k * 2^m - 1.
The two residuals ask for exponents and modular seeds on disjoint coefficient sets.
Credit: @aptimass. The endpoint covering argument is due to @kofls. -/

namespace OMA.R_OeisA108129_conjecture_R2

open Polynomial Function

lemma trace_iterate {F : Type*} [Field F] {x y : F} (hxy : x * y = 1) (d : ℕ) :
    (fun z : F => z ^ 2 - 2)^[d] (x + y) = x ^ (2 ^ d) + y ^ (2 ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ (2 : ℕ) d, pow_mul, pow_mul]
    have hprod : x ^ (2 ^ d) * y ^ (2 ^ d) = 1 := by rw [← mul_pow, hxy, one_pow]
    linear_combination 2 * hprod

lemma trace_factor_bound {N p d seed : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hdvd : p ∣ N)
    (hz : (fun z : ZMod N => z ^ 2 - 2)^[d] (seed : ZMod N) = 0) :
    2 ^ (d+2) ≤ p + 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hodd⟩
  let F := AlgebraicClosure (ZMod p)
  let f : ZMod N →+* F := (algebraMap (ZMod p) F).comp (ZMod.castHom hdvd (ZMod p))
  have hmap : Function.Semiconj f (fun z : ZMod N => z^2-2) (fun z : F => z^2-2) := by
    intro z
    simp [map_ofNat]
  have hzero : (fun z : F => z ^ 2 - 2)^[d] (seed : F) = 0 := by
    simpa using ((hmap.iterate_right d).eq (seed : ZMod N)).symm.trans (congrArg f hz)
  let s : F := seed
  let q : F[X] := C 1 * X^2 + C (-s) * X + C 1
  have hdegree : q.natDegree = 2 := Polynomial.natDegree_quadratic one_ne_zero
  have hdeg : q.degree ≠ 0 := by
    intro h
    have h0 : q.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h
    rw [hdegree] at h0
    contradiction
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hdeg
  have heq : x^2 + -s * x + 1 = 0 := by
    simpa only [q, IsRoot.def, eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] using hx
  let y := s - x
  have hxy : x * y = 1 := by dsimp [y]; linear_combination -heq
  have hsum : x + y = s := by dsimp [y]; ring
  have ht : x ^ (2 ^ d) + y ^ (2 ^ d) = 0 :=
    (trace_iterate hxy d).symm.trans (by rw [hsum]; exact hzero)
  have hprod : x ^ (2 ^ d) * y ^ (2 ^ d) = 1 := by rw [← mul_pow, hxy, one_pow]
  have hh : x ^ (2 ^ (d+1)) = -1 := by
    rw [pow_succ, pow_mul]
    linear_combination x ^ (2 ^ d) * ht - hprod
  have horder : orderOf x = 2 ^ (d+2) := by
    apply orderOf_eq_prime_pow (p := 2) (n := d+1)
    · rw [hh]
      exact CharP.neg_one_ne_one F p
    · rw [pow_succ (2 : ℕ) (d+1), pow_mul, hh]
      ring
  have hfs : x^p + y^p = x + y := by
    change (frobenius F p) x + (frobenius F p) y = x + y
    rw [← map_add, hsum]
    exact map_natCast _ _
  have hfp : x^p * y^p = 1 := by rw [← mul_pow, hxy, one_pow]
  have hsplit : (x^p - x) * (x^p - y) = 0 := by
    linear_combination x^p * hfs + hxy - hfp
  rcases mul_eq_zero.mp hsplit with h | h
  · have hx0 : x ≠ 0 := by intro h; simp [h] at hxy
    have hper : x ^ (p - 1) = 1 := by
      apply mul_right_cancel₀ hx0
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact sub_eq_zero.mp h
    have hd := orderOf_dvd_of_pow_eq_one hper
    rw [horder] at hd
    have := Nat.le_of_dvd (by omega : 0 < p - 1) hd
    omega
  · have hper : x ^ (p + 1) = 1 := by rw [pow_succ, sub_eq_zero.mp h, mul_comm, hxy]
    have hd := orderOf_dvd_of_pow_eq_one hper
    rw [horder] at hd
    exact Nat.le_of_dvd (by omega) hd

lemma prime_of_trace {k d seed : ℕ} (hk : 0 < k) (hsize : k + 2 ≤ 2 ^ (d + 2))
    (hz : (fun z : ZMod (k * 2 ^ (d + 2) - 1) => z ^ 2 - 2)^[d] (seed : _) = 0) :
    (k * 2 ^ (d + 2) - 1).Prime := by
  let b := 2 ^ (d + 2)
  let N := k * b - 1
  change N.Prime
  have hb : k + 2 ≤ b := hsize
  have hN : N + 1 = k * b := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by dsimp [b]; positivity))
  have hprod := Nat.mul_le_mul_right b (show 1 ≤ k by omega)
  rw [one_mul] at hprod
  have hgt : 1 < N := by omega
  have hnodd : ¬ 2 ∣ N := by
    have hev : 2 ∣ N + 1 := by
      rw [hN]
      exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega : d+2 ≠ 0)) _
    omega
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hd : p ∣ N := Nat.minFac_dvd N
  have hp2 : p ≠ 2 := by intro he; exact hnodd (he ▸ hd)
  have hpOdd : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hbound : b ≤ p + 1 := trace_factor_bound hp hpOdd hd hz
  by_contra hcomp
  have hs : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have h1 := Nat.mul_le_mul_left k hbound
  have h2 := Nat.mul_le_mul_right (p+1) (show k+1 ≤ p by omega)
  nlinarith only [h1, h2, hs, hN]


lemma trace_of_prime {N k d : ℕ} (hp : N.Prime) (hN : N + 1 = k * 2 ^ (d + 2)) :
    ∃ seed : ℕ, (fun z : ZMod N => z^2 - 2)^[d] (seed : _) = 0 := by
  classical
  let : Fact N.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod N)
  let f := ZMod.castHom (m := N) dvd_rfl F
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) (by positivity : 0 < 2^(d+1))
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hfull : x^(2^(d+2)) = 1 := by
    rw [pow_succ (2 : ℕ) (d+1), pow_mul, hx]
    ring
  have hxN : x^N = x⁻¹ := by
    apply mul_right_cancel₀ hx0
    rw [inv_mul_cancel₀ hx0, ← pow_succ, hN, Nat.mul_comm, pow_mul, hfull, one_pow]
  have hfixed : (x+x⁻¹)^N = x+x⁻¹ := by
    rw [add_pow_char, inv_pow, hxN, inv_inv, add_comm]
  have hbot := (Subfield.mem_bot_iff_pow_eq_self F N).mpr hfixed
  rw [← ZMod.fieldRange_castHom_eq_bot N, RingHom.mem_fieldRange] at hbot
  obtain ⟨z, hz⟩ := hbot
  have hmap : Semiconj f (fun w : ZMod N => w^2-2) (fun w : F => w^2-2) := by
    intro w
    simp [map_ofNat]
  refine ⟨z.val, f.injective ?_⟩
  rw [ZMod.natCast_zmod_val, map_zero, (hmap.iterate_right d).eq, show f z = _ from hz,
    trace_iterate (mul_inv_cancel₀ hx0) d, inv_pow]
  have hhalf : (x^(2^d))^2 = -1 := by
    simpa only [pow_succ (2 : ℕ) d, pow_mul] using hx
  apply mul_right_cancel₀ (pow_ne_zero (2^d) hx0)
  rw [add_mul, inv_mul_cancel₀ (pow_ne_zero _ hx0), zero_mul, ← sq, hhalf]
  ring

set_option maxRecDepth 25000 in
lemma certified_cases (k : ℕ) (hk : k ∈ ([1987, 2263, 2279, 2489, 3329, 3761] : List ℕ)) :
    ∃ m : ℕ, 0 < m ∧ (k * 2 ^ m - 1).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨637, by decide, prime_of_trace (d := 635) (seed :=
      796013366383950445845863700239136106666861767399081098074618564802960481355818472239358101884890956968579984628932674299901763430256450197521156213961333138422233068292944932446237613333095307287) (by decide) (by decide) ?_⟩
    decide +kernel
  · refine ⟨739, by decide, prime_of_trace (d := 737) (seed :=
      5852421394762296429313023982545117705318443661280220444504220174535040084480374330594414161845466575665680475164088141244600974783234100174401971562985609591913614911517034919376893346574740310857233679342425481777424328842942) (by decide) (by decide) ?_⟩
    decide +kernel
  · refine ⟨900, by decide, prime_of_trace (d := 898) (seed :=
      2673464228930720448267793816776696811444709658880965634861146036761185597301505444068387413303508705239257330198247333654865538043975554987457909416491362708789844370978024837263776226411093695689199267593873655029108090675577005254995159357250262373577236724057274600351340) (by decide) (by decide) ?_⟩
    decide +kernel
  · refine ⟨1076, by decide, prime_of_trace (d := 1074) (seed :=
      1928418674035321379262648880902140343034217751717852969727559084212349761611636544518230245680652336565313300281312711467629019886328211731031863325701752592353394250341195202445298179797055987438155712124558548769019411080630984510999124579167961467190106093827393171261803384717134495298082151513111016379676989352462248097983) (by decide) (by decide) ?_⟩
    decide +kernel
  · refine ⟨1244, by decide, prime_of_trace (d := 1242) (seed :=
      633606404883894502920496153195258794813242802918710520039793247826989347129713189672608724417295765404179014728911993689038200048986079624355039583362155542740822047169301354415553799991515211467360662780232769887447191542591682054393906089666185159280000294686581837253564177194211965285785241702574491194476356025239623101595689170942859418794635071570954391196161803347619286) (by decide) (by decide) ?_⟩
    decide +kernel
  · refine ⟨810, by decide, prime_of_trace (d := 808) (seed :=
      23661063577109252704320965634095328745680133175670903125549726472828291644698293997787386973575119274192461826526537733064214589502100555621744799690690951846177490537529391546416865228950196908432547965616407757591233994187419152003035850109029767) (by decide) (by decide) ?_⟩
    decide +kernel

set_option maxRecDepth 100000 in
lemma endpoint : OeisA108129.a 254602 = -1 := by
  show OeisA108129.a 254602 = -1
  rw [OeisA108129.a, if_neg (by norm_num), dif_neg]
  rintro ⟨m, hm, hp⟩
  norm_num at hp
  obtain ⟨p, l, h3, hP, h⟩ := (by decide : ∀ r < 24, ∃ p < 242, 3 ≤ p ∧ p ∣ 5592405 ∧
    509203 * 2 ^ r % 5592405 % p = 1) _ (m.mod_lt (by norm_num : 24 > 0))
  have e : 509203 * 2 ^ m % 5592405 = 509203 * 2 ^ (m % 24) % 5592405 := by
    conv_lhs => rw [← Nat.mod_add_div m 24, pow_add, pow_mul, ← mul_assoc]
    exact ((Nat.ModEq.pow _ (by decide : 2 ^ 24 ≡ 1 [MOD 5592405])).mul_left _).trans (by simp [Nat.ModEq])
  rw [← e, Nat.mod_mod_of_dvd _ hP] at h
  have d := Nat.dvd_sub_mod (n := p) (509203 * 2 ^ m)
  rw [h] at d
  have t : 2 ≤ 2 ^ m := Nat.le_self_pow hm 2
  rcases hp.eq_one_or_self_of_dvd p d with h | h <;> omega


def H1 : Prop := ∀ k : ℕ, k ∈ ([23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889,
      129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561,
      250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847,
      344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539,
      386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557,
      494743] : List ℕ) →
  (∀ m : ℕ, 0 < m → m ≤ 512 → ¬ (k * 2 ^ m - 1).Prime) →
  ∃ d seed : ℕ, 512 < d + 2 ∧
    (fun z : ZMod (k * 2 ^ (d + 2) - 1) => z ^ 2 - 2)^[d] (seed : _) = 0

def H2 : Prop := ∀ k : ℕ, Odd k → k < 509203 → k ∉ ([23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889,
      129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561,
      250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847,
      344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539,
      386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557,
      494743] : List ℕ) →
  k ∉ ([1987, 2263, 2279, 2489, 3329, 3761] : List ℕ) →
  (∀ m : ℕ, 0 < m → m ≤ 512 → ¬ (k * 2 ^ m - 1).Prime) →
  ∃ d seed : ℕ, 512 < d + 2 ∧
    (fun z : ZMod (k * 2 ^ (d + 2) - 1) => z ^ 2 - 2)^[d] (seed : _) = 0

theorem main : H1 → H2 → type_of% @OeisA108129.conjecture := by
  intro hlisted hrest
  refine ⟨endpoint, fun n hn => ?_⟩
  let k := 2 * n - 1
  have hk : 0 < k := by dsimp [k]; omega
  have hlt : k < 509203 := by dsimp [k]; omega
  have ho : Odd k := ⟨n-1, by dsimp [k]; omega⟩
  have hex : ∃ m : ℕ, m ≠ 0 ∧ (k * 2 ^ m - 1).Prime := by
    by_contra hnone
    have hshort : ∀ m : ℕ, 0 < m → m ≤ 512 → ¬ (k * 2 ^ m - 1).Prime :=
      fun m hm _ hp => hnone ⟨m, hm.ne', hp⟩
    have hcert : ∃ d seed : ℕ, 512 < d + 2 ∧
        (fun z : ZMod (k * 2 ^ (d + 2) - 1) => z ^ 2 - 2)^[d] (seed : _) = 0 := by
      by_cases h : k ∈ ([23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889,
      129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561,
      250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847,
      344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539,
      386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557,
      494743] : List ℕ)
      · exact hlisted k h hshort
      · apply hrest k ho hlt h _ hshort
        intro hmem
        obtain ⟨m, hm, hp⟩ := certified_cases k hmem
        exact hnone ⟨m, hm.ne', hp⟩
    obtain ⟨d, seed, hd, hz⟩ := hcert
    have hb : (2 : ℕ)^19 ≤ 2^(d+2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact hnone ⟨d+2, by omega, prime_of_trace hk (by norm_num at hb; omega) hz⟩
  dsimp only [k] at hex
  simp only [OeisA108129.a, if_neg (show n ≠ 0 by omega), dif_pos hex]
  omega

end OMA.R_OeisA108129_conjecture_R2
