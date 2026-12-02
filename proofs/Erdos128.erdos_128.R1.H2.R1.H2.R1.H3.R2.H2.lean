import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2

-- Step Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2
-- Credit: @ProprietorIvan
-- H2 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),     (G.neighborSet v).ncard = ((Finset.univ : Finset V).filter (G.Adj v)).card

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro V _ _ G _ v
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext w
  simp

