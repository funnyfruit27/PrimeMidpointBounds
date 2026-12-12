import Main
import Midpoint.Transfer

noncomputable section
open Finset Filter
open LiLiuWindowMassNote (mass centralMass)
open LiLiuCentralCorrelation
open scoped Classical
open PrimeWindow
namespace SparseMid

/-- The platform supplies the global theorem, with the exact type used by both arguments. -/
theorem platform_grh : PrimeMid.GRH := LFunction_eq_zero_re

theorem platform_square_root :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ((exceptions X).card:ℝ) ≤ C * (Real.sqrt X * Real.log X ^ 8) ∧
    ∀ N ∈ Ico X (2*X), N ∉ exceptions X → ∀ (p : ℕ) [NeZero p],
      p.Prime → N=2*p →
      (N:ℝ)/(1024*(Real.log N)^2) ≤ ((Midpoint.pairs p).card:ℝ) ∧
      1/640 ≤ centralMass N ∧
      (N:ℝ)^2*(Real.log N)^2/2048 < twistGap N p ∧
      excess N p ≤ (1/16-1/4096)*(N:ℝ)^2 ∧
      LiLiuWindowMassNote.mass/16*(N:ℝ)^2 < twistGap N p ∧ centralTarget N < centralMass N :=
  square_root LFunction_eq_zero_re

theorem platform_intervals :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ Y : ℕ in atTop, ∀ H : ℕ, H < Y → K*spanRate Y ≤ H →
      H/(8*Real.log Y) ≤ ((accepted Y H).card:ℝ) :=
  interval_count LFunction_eq_zero_re

theorem platform_gap :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℕ in atTop, ∃ p : ℕ,
      p.Prime ∧ Y < p ∧ (p:ℝ) ≤ Y + B*(Real.sqrt Y*Real.log Y^9) ∧
      (↑(2*p:ℕ):ℝ)/(1024*(Real.log (↑(2*p:ℕ)))^2) ≤ ((Midpoint.pairs p).card:ℝ) ∧
      ∀ [NeZero p], (↑(2*p:ℕ):ℝ)^2*(Real.log (↑(2*p:ℕ)))^2/2048 < twistGap (2*p) p ∧
        excess (2*p) p ≤ (1/16-1/4096)*(↑(2*p:ℕ):ℝ)^2 ∧
        LiLiuWindowMassNote.mass/16*(↑(2*p:ℕ):ℝ)^2 < twistGap (2*p) p ∧ centralTarget (2*p) < centralMass (2*p) :=
  no_long_gap LFunction_eq_zero_re

end SparseMid
end

#print axioms LFunction_eq_zero_re
#print axioms SparseMid.platform_grh
#print axioms SparseMid.platform_square_root
#print axioms SparseMid.platform_intervals
#print axioms SparseMid.platform_gap
