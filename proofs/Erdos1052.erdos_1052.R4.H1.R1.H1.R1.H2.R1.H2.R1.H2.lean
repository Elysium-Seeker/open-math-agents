import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1

/-! Large primes of the same order all divide the same Mersenne number. -/

-- Credit: @Elysium-Seeker
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k d hk hd S hs
  have htwo : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hd.ne'
  have hsub : S ⊆ (2 ^ d - 1).primeFactors := by
    intro p hp
    obtain ⟨hpp, ho, _⟩ := hs p hp
    have hpow : (2 : ZMod p) ^ d = 1 := ho ▸ pow_orderOf_eq_one (2 : ZMod p)
    refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, by omega⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub (show 1 ≤ 2 ^ d from htwo.le)]
    rw [hpow, sub_self]
  have hdiv : (∏ p ∈ S, p) ∣ 2 ^ d - 1 :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hprod : (∏ p ∈ S, p) < 2 ^ d := by
    have := Nat.le_of_dvd (by omega : 0 < 2 ^ d - 1) hdiv
    omega
  have hbudget : (2 ^ d) ^ S.card ≤ (∏ p ∈ S, p) ^ k := calc
    (2 ^ d) ^ S.card = ∏ _p ∈ S, 2 ^ d := by simp
    _ ≤ ∏ p ∈ S, p ^ k := Finset.prod_le_prod' (fun p hp => (hs p hp).2.2.le)
    _ = (∏ p ∈ S, p) ^ k := by rw [Finset.prod_pow]
  by_contra! h
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by omega : 0 < 2 ^ d) h.le))
    (lt_of_le_of_lt hbudget (Nat.pow_lt_pow_left hprod hk.ne'))

