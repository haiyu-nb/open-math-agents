import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1

/-!
The shifted-index step. A prime in the pronic-open interval `(m (m + 1), (m + 1) ^ 2)` for every
`m ≥ N` is the same statement as a prime in `(x (x - 1), x ^ 2)` for every `x ≥ N + 1`: put
`m = x - 1`, so that `m (m + 1) = x (x - 1)` and `(m + 1) ^ 2 = x ^ 2`. No prime is used, only
the arithmetic of `ℕ`-subtraction at `x ≥ 1`.
-/

theorem OMA.solution :
    OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨N, hN⟩
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with x hx
  have hx1 : 1 ≤ x := by omega
  obtain ⟨p, hp_low, hp_high, hp_prime⟩ := hN (x - 1) (by omega)
  have hlow : (x - 1) * ((x - 1) + 1) = x * (x - 1) := by
    rw [Nat.sub_add_cancel hx1, Nat.mul_comm]
  have hhigh : ((x - 1) + 1) ^ 2 = x ^ 2 := by rw [Nat.sub_add_cancel hx1]
  refine ⟨p, ?_, hp_prime⟩
  simp only [Finset.mem_Ioo]
  exact ⟨by rw [← hlow]; exact hp_low, by rw [← hhigh]; exact hp_high⟩
