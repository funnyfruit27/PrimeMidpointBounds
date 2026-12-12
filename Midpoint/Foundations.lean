import Mathlib

/-!
# Elementary inputs

The block covering and the Parseval identity below are adapted from
Conjectures.Goldbach.BulkDensityOne, goldbach-proofs, d58f6d5a (Apache-2.0).
The Parseval lemma is public here. The arithmetic identities are derived
directly from Mathlib for this project.
-/
noncomputable section
open Finset
open scoped ComplexConjugate

namespace ConditionalGoldbach

abbrev Character (q : ℕ) := DirichletCharacter ℂ q

lemma character_conj_unit {q : ℕ} (χ : Character q) {y : ZMod q} (hy : IsUnit y) :
    conj (χ y) = χ y⁻¹ := by
  have h : χ y⁻¹ * χ y = 1 := by rw [←map_mul, ZMod.inv_mul_of_unit y hy, map_one]
  change star (χ y) = _
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  exact (eq_inv_of_mul_eq_one_left h).symm

theorem full_character_orthogonality {q : ℕ} [NeZero q] (x y : ZMod q) (hy : IsUnit y) :
    ∑ χ : Character q, χ x * conj (χ y) = if x=y then (q.totient:ℂ) else 0 := by
  rw [show (if x=y then (q.totient:ℂ) else 0) =
    (if y=x then (q.totient:ℂ) else 0) by by_cases h : x=y <;> simp [h,eq_comm]]
  refine Eq.trans ?_ (DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x)
  exact sum_congr rfl fun χ _ => by rw [character_conj_unit χ hy,mul_comm]

theorem totient_ratio_prod (n : ℕ) (hn : 0 < n) :
    (n:ℝ) / n.totient = ∏ p ∈ n.primeFactors, (p:ℝ) / (p-1) := by
  have ht : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have h (p) (hp : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors hp).one_lt
  have pos : (0:ℝ) < ∏ p ∈ n.primeFactors, ((p:ℝ)-1) :=
    prod_pos fun p hp => sub_pos.mpr (by exact_mod_cast h p hp)
  rw [prod_div_distrib,div_eq_div_iff ht.ne' pos.ne',mul_comm _ (n.totient:ℝ)]
  have cast : ∏ p ∈ n.primeFactors, ((p:ℝ)-1) =
      ((∏ p ∈ n.primeFactors, (p-1):ℕ):ℝ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (h p hp).le, Nat.cast_one]
  rw [cast,←Nat.cast_prod,←Nat.cast_mul,←Nat.cast_mul]
  exact_mod_cast (Nat.totient_mul_prod_primeFactors n).symm

end ConditionalGoldbach

namespace GoldbachEstermann

theorem dyadic_short_block_count (P : ℕ → Prop) [DecidablePred P] {X H : ℕ}
    (hh : 0 < H) (hHX : H ≤ X) (W : ℝ)
    (hbound : ∀ M : ℕ, X ≤ M → M ≤ 3*X →
      (((Ico (M-H) M).filter P).card : ℝ) ≤ W) :
    (((Ico X (2*X)).filter P).card : ℝ) ≤ (X/H+1 : ℕ)*W := by
  classical
  let I := range (X/H+1)
  let M (j : ℕ) := X+(j+1)*H
  let window (j : ℕ) := (Ico (M j-H) (M j)).filter P
  have hsub : (Ico X (2*X)).filter P ⊆ I.biUnion window := by
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    obtain ⟨hnX,h2X⟩ := mem_Ico.mp hn
    let j := (n-X)/H
    have hleft : j*H ≤ n-X := Nat.div_mul_le_self _ _
    have hright : n-X < (j+1)*H := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self j)
    refine mem_biUnion.mpr ⟨j,mem_range.mpr ?_,mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,hp⟩⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · dsimp only [M]; rw [Nat.add_mul,Nat.one_mul]; omega
    · dsimp only [M]; omega
  have hbound' (j : ℕ) (hj : j ∈ I) : ((window j).card : ℝ) ≤ W := by
    have hj' : j ≤ X/H := Nat.le_of_lt_succ (mem_range.mp hj)
    have hlen : j*H ≤ X := (Nat.le_div_iff_mul_le hh).mp hj'
    apply hbound
    · simp [M]
    · dsimp only [M]; rw [Nat.add_mul,Nat.one_mul]; omega
  have hs : (((Ico X (2*X)).filter P).card : ℝ) ≤ ∑ j ∈ I, ((window j).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le ..)
  refine hs.trans ((sum_le_sum hbound').trans_eq ?_)
  simp [I]

end GoldbachEstermann

section
/- The finite Parseval proof below is adapted from Clrs17’s L-goldbach-continuous-parseval,
   PR #138, commit 5ab2bcbb94ec2a8224686cc2cf35f1736f882a64 (Apache-2.0).
   https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/138
   Used here for finite real polynomial coefficients. -/

open scoped BigOperators ComplexConjugate

private noncomputable def parsevalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

namespace WindowBessel

theorem finiteParseval :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); ∀ n w, intervalIntegral (fun t => ‖S n w t‖^2) (0:ℝ) 1 MeasureTheory.volume = Finset.sum (Finset.range (n+1)) (fun k => (w k)^2) := by
  dsimp only
  intro n w
  let T := Finset.range (n + 1)
  let S : ℝ → ℂ := fun t => ∑ k ∈ T, (w k : ℂ) * parsevalPhase ((k : ℝ) * t)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t)
  change intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume = _
  have hphase_mul : ∀ x y : ℝ, parsevalPhase (x + y) = parsevalPhase x * parsevalPhase y := by
    intro x y
    unfold parsevalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous parsevalPhase := by
    unfold parsevalPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, parsevalPhase (m : ℝ) = 1 := by
    intro m
    unfold parsevalPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have hphase_conj : ∀ x : ℝ, conj (parsevalPhase x) = parsevalPhase (-x) := by
    intro x
    unfold parsevalPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have horth : ∀ m : ℤ, intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
        ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold parsevalPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [parsevalPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ),
      IntervalIntegrable (fun t : ℝ => c * parsevalPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = z t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [S, z]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Complex.conj_ofReal, hphase_conj]
    have hmul : parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t) =
        parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc
      ((w k : ℂ) * parsevalPhase (-((k : ℝ) * t))) *
          ((w j : ℂ) * parsevalPhase ((j : ℝ) * t)) =
          ((w k : ℂ) * (w j : ℂ)) *
            (parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t)) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
        rw [hmul]
  have hint_z : IntervalIntegrable z MeasureTheory.volume (0 : ℝ) 1 := by
    dsimp only [z]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop))))).intervalIntegrable (0 : ℝ) 1
  have hmain : intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume =
      ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    have houter (k : ℕ) (hk : k ∈ T) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        MeasureTheory.volume (0 : ℝ) 1 := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        (0 : ℝ) 1 MeasureTheory.volume = ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        hint_single ((w k : ℂ) * (w j : ℂ)) (((j : ℝ) - (k : ℝ))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      simp_rw [hm]
      rw [horth]
    calc
      (∑ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
          ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
          (0 : ℝ) 1 MeasureTheory.volume) =
          ∑ k ∈ T, ∑ j ∈ T, ((w k : ℂ) * (w j : ℂ)) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
        push_cast
        simp only [sub_eq_zero, Int.ofNat_inj]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hk, pow_two]
  have hre : intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume =
      (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
    exact integral_re hint_z.def'
  calc
    intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := hre
    _ = ∑ k ∈ T, (w k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _


end WindowBessel

end
end
