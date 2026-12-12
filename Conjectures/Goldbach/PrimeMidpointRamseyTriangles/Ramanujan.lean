import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic
import Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity

/-!
The Ramanujan sum has a Fourier expansion on reduced residues and a product
formula on squarefree moduli. The latter identifies the two local kernels
used for the model and for its large sieve bound.
-/

noncomputable section

namespace PrimeMid

open Finset ArithmeticFunction

theorem ram_phase {q : ℕ} (hq : 0 < q) (n : ℤ) :
    (ram q n : ℂ) = ∑ b ∈ (range q).filter (Nat.Coprime · q), e ((b : ℝ) * n / q) := by
  unfold ram
  push_cast
  exact Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q n hq

/-- The arithmetic function taking value d on divisors d of m and zero elsewhere. -/
private def divisorWeight (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∣ m then (d : ℝ) else 0, by simp⟩

private theorem divisorWeight_mult (m : ℕ) : IsMultiplicative (divisorWeight m) := by
  refine ⟨by simp [divisorWeight], ?_⟩
  intro x y h
  have hxy : x * y ∣ m ↔ x ∣ m ∧ y ∣ m :=
    ⟨fun h' => ⟨(dvd_mul_right x y).trans h', (dvd_mul_left y x).trans h'⟩,
      fun h' => h.mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩
  by_cases hx : x ∣ m <;> by_cases hy : y ∣ m <;> simp [divisorWeight, hxy, hx, hy]

private theorem ram_convolution {q : ℕ} (hq : q ≠ 0) (n : ℤ) :
    ram q n = (divisorWeight n.natAbs * (moebius : ArithmeticFunction ℝ)) q := by
  have hd : (q.gcd n.natAbs).divisors = q.divisors.filter (fun d => d ∣ n.natAbs) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.gcd_ne_zero_left hq, hq, ne_eq,
      not_false_eq_true, and_true]
    exact ⟨fun h => ⟨h.trans (Nat.gcd_dvd_left ..), h.trans (Nat.gcd_dvd_right ..)⟩,
      fun h => Nat.dvd_gcd h.1 h.2⟩
  rw [ram, hd, sum_filter, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d t => divisorWeight n.natAbs d * (moebius : ArithmeticFunction ℝ) t)]
  simp only [divisorWeight, coe_mk, intCoe_apply, ite_mul, zero_mul]

theorem ram_prod {q : ℕ} (hq : Squarefree q) (n : ℤ) :
    ram q n = ∏ p ∈ q.primeFactors, ((if p ∣ n.natAbs then (p : ℝ) else 0) - 1) := by
  rw [ram_convolution hq.ne_zero,
    ← (divisorWeight_mult _).prodPrimeFactors_add_of_squarefree
      isMultiplicative_moebius.intCast hq, prodPrimeFactors_apply hq.ne_zero]
  refine prod_congr rfl fun p hp => ?_
  change (if p ∣ n.natAbs then (p : ℝ) else 0) + (moebius p : ℝ) = _
  simp [moebius_apply_prime (Nat.prime_of_mem_primeFactors hp), sub_eq_add_neg]

theorem mul_C_eq_ram {l : ℕ} (hl : Squarefree l) (a b : ℕ) :
    (l : ℝ) * kp C l a b = ram l ((a : ℤ) - b) := by
  have hprod : (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hl]
  rw [hprod, kp, ← prod_mul_distrib, ram_prod hl]
  refine prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hd : p ∣ ((a : ℤ) - b).natAbs ↔ a % p = b % p := by
    rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
    exact eq_comm
  simp only [C, hd, mul_sub, mul_one_div_cancel hp0]
  split <;> simp

private theorem model_row {q : ℕ} (hq : Squarefree q) {a b : ℕ} (h : b ≤ 2 * a) :
    (moebius q : ℝ) * ram q ((2 * a - b : ℕ) : ℤ) / (q.totient : ℝ) = kp V q a b := by
  have hm : (moebius q : ℝ) = ∏ _p ∈ q.primeFactors, (-1 : ℝ) := by
    rw [← isMultiplicative_moebius.prod_primeFactors hq, Int.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    simp [moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
  have ht : (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
      Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [hm, ht, ram_prod hq, ← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun p _ => ?_
  have hd : p ∣ 2 * a - b ↔ b % p = (2 * a) % p := (Nat.modEq_iff_dvd' h).symm
  simp only [Int.natAbs_natCast, hd, V]
  split <;> ring

theorem model_eq_sum_V (R : ℕ) {a b : ℕ} (h : b ≤ 2 * a) :
    model R (2 * a - b) = ∑ q ∈ Q R, kp V q a b := by
  rw [model, Q, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : Squarefree q
  · exact (model_row hq h).trans (ite_eq_left hq).symm
  · simp [hq, moebius_eq_zero_of_not_squarefree hq]

end PrimeMid
