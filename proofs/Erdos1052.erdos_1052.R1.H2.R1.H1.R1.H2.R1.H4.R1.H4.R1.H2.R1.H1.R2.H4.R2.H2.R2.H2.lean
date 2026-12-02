import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (o25_exists_prime_two_mod_three)

/-! A divisor of the seed at valuation nineteen has a prime factor equal to
two modulo three. That prime and the given factor eleven both supply a three. -/

private def squareMod (d : ℕ) : ℕ → ℕ
  | 0 => 17 % d
  | k + 1 => (squareMod d k) ^ 2 % d

private theorem squareMod_correct (d k : ℕ) : 17 ^ (2 ^ k) ≡ squareMod d k [MOD d] := by
  induction k with
  | zero => simp [squareMod, Nat.ModEq]
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact (ih.pow 2).trans (by simp [squareMod, Nat.ModEq])

private theorem divisor_of_residue {d k : ℕ} (h : (squareMod d k + 1) % d = 0) :
    d ∣ 17 ^ (2 ^ k) + 1 :=
  Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans ((squareMod_correct d k).add_right 1) h)

private theorem seed_divisor : 796870574081 ∣ 1 + 17 ^ (2 ^ 19) := by
  rw [add_comm 1]
  exact divisor_of_residue (d := 796870574081) (k := 19) rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ h11 _ h19 _
  obtain ⟨r, hr, hd, hmod⟩ := o25_exists_prime_two_mod_three
    (by decide : 796870574081 % 3 = 2)
  have hne2 : r ≠ 2 := by rintro rfl; norm_num at hd
  have hne11 : r ≠ 11 := by rintro rfl; norm_num at hd
  have hne17 : r ≠ 17 := by rintro rfl; norm_num at hd
  obtain ⟨h17, _, h17sq⟩ := (hs 17).mpr rfl
  have h17n : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h17, (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans h17sq, hn.2.ne'⟩
  have hfactor := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h17n
  rw [prod_eq_two_mul hn] at hfactor
  have hr2n := hd.trans (seed_divisor.trans
    ((one_add_pow_dvd_of_odd_mul (z := 17) (e0 := 2 ^ 19) h19).trans hfactor))
  have hrn := ((Nat.coprime_primes hr Nat.prime_two).mpr hne2).dvd_of_dvd_mul_left hr2n
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have h11mem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 11), h11, hn.2.ne'⟩
  have simple {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2) (hp17 : p ≠ 17) :
      n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
    have hlt : ¬ 2 ≤ n.factorization p := fun h => hp17 ((hs p).mp
      ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have hsub : ({r, 11} : Finset ℕ) ⊆ n.primeFactors := by
    simp [Finset.insert_subset_iff, hrmem, h11mem]
  have hv := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rw [Finset.prod_pair hne11, prod_eq_two_mul hn, simple hr hrn hne2 hne17,
    simple (by decide) h11 (by decide) (by decide), pow_one, pow_one] at hv
  have h9 : 3 * 3 ∣ 2 * n :=
    (Nat.mul_dvd_mul (by omega : 3 ∣ 1 + r) (by decide : 3 ∣ 1 + 11)).trans hv
  have h3 := (hs 3).mp ⟨by decide, by decide, by omega⟩
  omega
