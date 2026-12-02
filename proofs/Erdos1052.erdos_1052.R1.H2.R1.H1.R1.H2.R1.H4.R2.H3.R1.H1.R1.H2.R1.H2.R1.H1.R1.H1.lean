import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! The odd divisor listed in FactorDB record 1000000000017213085 for 11^512 + 1
forces a prime congruent to 2 modulo 3. -/

private def squareResidue (d : ℕ) : ℕ → ℕ
  | 0 => 11 % d
  | k + 1 => (squareResidue d k) ^ 2 % d

private lemma squareResidue_correct (d k : ℕ) :
    11 ^ (2 ^ k) ≡ squareResidue d k [MOD d] := by
  induction k with
  | zero => simp [squareResidue, Nat.ModEq]
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact (ih.pow 2).trans (by simp [squareResidue, Nat.ModEq])

private abbrev witness : ℕ := 1578535964835518545627495431146947018052208210150401

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ _ _ _ hprimes _ _ he
  exfalso
  have hd : witness ∣ 11 ^ (2 ^ 9) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    exact Eq.trans ((squareResidue_correct witness 9).add_right 1) (by decide +kernel)
  obtain ⟨q, hq, hqD, hqmod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 witness (by decide)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : ¬ 2 ∣ witness := by decide
    exact this hqD
  let k := n.factorization 11 / 1024
  have hexp : n.factorization 11 = (2 ^ 9) * (2 * k + 1) := by
    dsimp [k]
    clear * - he
    omega
  have hodd := (odd_two_mul_add_one k).nat_add_dvd_pow_add_pow (11 ^ (2 ^ 9)) 1
  have hdiv : 11 ^ (2 ^ 9) + 1 ∣ 1 + 11 ^ n.factorization 11 := by
    rw [hexp, pow_mul, add_comm 1]
    simpa only [one_pow] using hodd
  have hone := hprimes q hq hq2 (hqD.trans (hd.trans hdiv))
  exact (by decide : (1 : ℕ) ≠ 2) (hone.symm.trans hqmod)
