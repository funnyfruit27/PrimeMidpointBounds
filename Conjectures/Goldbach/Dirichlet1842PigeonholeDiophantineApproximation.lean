import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic
theorem Conjectures.Goldbach.Dirichlet1842PigeonholeDiophantineApproximation : (letI := Classical.propDecidable;
∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q →
  ∃ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
    |α - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (Q : ℝ))) := by
  intro α Q hQ
  obtain ⟨r, h, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α (n := Q) (by omega)
  have hp : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨r.num, r.den, r.pos, hd, ?_, ?_⟩
  · exact r.reduced
  · rw [← Rat.cast_def]
    apply lt_of_le_of_lt h
    apply one_div_lt_one_div_of_lt (mul_pos hp hQ')
    nlinarith only [hp]