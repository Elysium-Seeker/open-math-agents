import OMAReductions.R_Erdos7_erdos_7_R2_H1_R1
import Mathlib

private lemma four_divisors : (2401 : ℕ).divisors.erase 1 = {7,49,343,2401} := by
  change ((7^4 : ℕ).divisors.erase 1) = _
  rw [Nat.divisors_prime_pow (by decide : Nat.Prime 7)]
  decide

/-- Both auxiliary families have positive size. Their six residues cannot cover seven classes. -/
theorem positive_budgets_cannot_cover
    (u v : Fin 1 → ℤ) (r : ℕ → ℤ) :
    ∃ z : ℤ, (∀ d ∈ (2401 : ℕ).divisors.erase 1, ¬ (d : ℤ) ∣ z - r d) ∧
      (∀ i : Fin 1, ¬ (2401 : ℤ) ∣ z - u i) ∧ (∀ i : Fin 1, ¬ (2401 : ℤ) ∣ z - v i) := by
  classical
  let a : Fin 6 → ℤ := ![r 7, r 49, r 343, r 2401, u 0, v 0]
  let banned := Finset.univ.image (fun j : Fin 6 => a j % 7)
  have hcard : banned.card < (Finset.Ico (0 : ℤ) 7).card := by
    calc
      banned.card ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
      _ < (Finset.Ico (0 : ℤ) 7).card := by decide
  obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have ha (j : Fin 6) : ¬ (7 : ℤ) ∣ z - a j := by
    intro h
    apply hz'
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    have hz0 := Finset.mem_Ico.mp hz
    exact Eq.trans (Int.modEq_iff_dvd.mpr h : a j % 7 = z % 7) (Int.emod_eq_of_lt hz0.1 hz0.2)
  have lift {n : ℤ} (j : Fin 6) (hd : (7 : ℤ) ∣ n) : ¬ n ∣ z - a j :=
    fun h => ha j (hd.trans h)
  refine ⟨z, ?_, ?_⟩
  · intro d hd
    rw [four_divisors] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact lift 0 (by decide)
    · exact lift 1 (by decide)
    · exact lift 2 (by decide)
    · exact lift 3 (by decide)
  · constructor <;> intro i <;> fin_cases i
    · exact lift 4 (by decide)
    · exact lift 5 (by decide)

theorem positive_budget_disproof : ¬ OMA.R_Erdos7_erdos_7_R2_H1_R1.H2 := by
  intro hyp
  obtain ⟨u, v, r, _, cover⟩ :=
    hyp 2401 3 5 1 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [four_divisors]; decide) (by rw [four_divisors]; decide)
  obtain ⟨z, hn, hu, hv⟩ := positive_budgets_cannot_cover u v r
  rcases cover z with ⟨d, hd, hit⟩ | ⟨i, hi⟩ | ⟨j, hj⟩
  · exact hn d hd hit
  · exact hu i hi
  · exact hv j hj

#print axioms positive_budget_disproof
