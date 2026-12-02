import OMAReductions.R_Erdos7_erdos_7_R2_H1_R1

theorem OMA.disproof : ¬ (OMA.R_Erdos7_erdos_7_R2_H1_R1.H2) := by
  intro hyp
  obtain ⟨u, v, r, ⟨z, hz⟩, cover⟩ :=
    hyp 3 5 7 0 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases cover z with ⟨d, hd, hit⟩ | ⟨i, _⟩ | ⟨j, _⟩
  · exact hz d hd hit
  · exact Fin.elim0 i
  · exact Fin.elim0 j
