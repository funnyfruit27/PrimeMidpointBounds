import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Ramanujan

/-! Fourier transform of the truncated Ramanujan model.

For every reduced fraction in each row, remove the contribution at an
integral frequency. Every other geometric sum is bounded by the product
of the denominators. The number of fractions in the row then cancels
the totient in its coefficient. -/

noncomputable section
namespace PrimeMid
open Finset

namespace ModelFourier

private def block (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (3 * X), e ((n : ℝ) * t)

private theorem e_add (s t : ℝ) : e (s+t) = e s * e t := by
  simp only [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem e_power (t : ℝ) (n : ℕ) : e ((n:ℝ) * t) = (e t) ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem e_period (t : ℝ) (k : ℤ) : e ((k:ℝ) + t) = e t := by
  rw [e_add, show e (k:ℝ) = 1 from ?_, one_mul]
  unfold e
  rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem block_period (X : ℕ) (t : ℝ) (k : ℕ) :
    block X ((k:ℝ)+t) = block X t := by
  unfold block
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [e_power, e_power, ← Int.cast_natCast k, e_period]

private theorem chord (t : ℝ) :
    4 * |t - (round t : ℝ)| ≤ ‖e t - 1‖ := by
  let u := t - (round t : ℝ)
  have h : e t = e u := by
    simpa only [u, add_sub_cancel] using e_period u (round t)
  have hs : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div Real.pi]
    exact mul_le_mul_of_nonneg_left (abs_sub_round t) Real.pi_pos.le
  have hsin := Real.mul_abs_le_abs_sin hs
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
    div_mul_cancel₀ _ Real.pi_pos.ne'] at hsin
  rw [h, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * u / 2 = Real.pi * u by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change 4 * |u| ≤ _
  linarith only [hsin]

private theorem geometric (X : ℕ) (t : ℝ) :
    ‖block X t‖ * (4 * |t - (round t : ℝ)|) ≤ 2 := by
  have hz : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  apply le_trans (mul_le_mul_of_nonneg_left (chord t) (norm_nonneg _))
  rw [← norm_mul, block, ← Ico_succ_right_eq_Icc]
  simp_rw [e_power]
  rw [geom_sum_Ico_mul _ (show 1 ≤ Order.succ (3*X) by exact Nat.succ_pos _)]
  exact (norm_sub_le _ _).trans (by rw [norm_pow, norm_pow, hz, one_pow, one_pow]; norm_num)

/-- An integer numerator with nonzero residue stays at distance at least
one half of a lattice spacing after perturbation. -/
private theorem nonintegral (X : ℕ) {m Q : ℕ} {β : ℝ} (hQ : 0 < Q) (hm : ¬ Q ∣ m)
    (hβ : |β| ≤ 1 / (2*(Q:ℝ))) :
    ‖block X ((m:ℝ)/Q + β)‖ ≤ (Q:ℝ) := by
  let t := (m:ℝ)/Q + β
  let k := round t
  have hp : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hn : (m:ℤ) - (Q:ℤ) * k ≠ 0 := by
    intro he
    exact hm (Int.natCast_dvd_natCast.mp ⟨k, sub_eq_zero.mp he⟩)
  have ha : (1:ℝ) ≤ |(m:ℝ) - (Q:ℝ) * k| := by
    have hi := abs_pos.mpr hn
    exact_mod_cast (show (1:ℤ) ≤ |(m:ℤ) - (Q:ℤ)*k| by omega)
  have he : (m:ℝ) - (Q:ℝ) * k = (t - (k:ℝ) - β) * Q := by
    unfold t
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos hp] at ha
  have hl := ha.trans (mul_le_mul_of_nonneg_right
    (abs_sub _ _) hp.le)
  have hβ' := (le_div_iff₀ (by positivity : 0 < 2*(Q:ℝ))).mp hβ
  have hl' : 2 ≤ (4 * |t - (k:ℝ)|) * Q := by linarith only [hl,hβ']
  have hh := mul_le_mul_of_nonneg_left hl' (norm_nonneg (block X t))
  have hu := mul_le_mul_of_nonneg_right (geometric X t) hp.le
  change ‖block X t‖ ≤ (Q:ℝ)
  unfold k at hh
  linarith only [hh,hu]

private def residues (r : ℕ) : Finset ℕ :=
  (range r).filter (Nat.Coprime · r)

private theorem residues_card (r : ℕ) : (residues r).card = r.totient := by
  rw [residues, Nat.totient_eq_card_coprime]
  congr 1
  exact filter_congr fun _ _ => Nat.coprime_comm

private def opposite (a q : ℕ) := (q - a % q) % q

private theorem opposite_mem {a q : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) :
    opposite a q ∈ residues q := by
  have mod_coprime {n : ℕ} (h : n.Coprime q) : (n % q).Coprime q := by
    rw [Nat.Coprime, ← Nat.gcd_rec]
    exact h.symm
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
    mod_coprime ((Nat.coprime_self_sub_left (Nat.mod_lt a hq).le).mpr (mod_coprime ha))⟩

private theorem opposite_dvd (a : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    q ∣ a + opposite a q := by
  rw [Nat.dvd_iff_mod_eq_zero, opposite, Nat.add_mod_mod, ← Nat.mod_add_mod,
    Nat.add_sub_of_le (Nat.mod_lt a hq).le, Nat.mod_self]

private theorem identify {q a r b : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q)
    (hb : b ∈ residues r) :
    q*r ∣ a*r+b*q ↔ r = q ∧ b = opposite a q := by
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  constructor
  · intro hd
    have hqr : q ∣ r := ha.symm.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left (dvd_mul_left q b)).mpr ((dvd_mul_right q r).trans hd))
    have hrq : r ∣ q := hb'.symm.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_right (dvd_mul_left r a)).mpr ((dvd_mul_left r q).trans hd))
    obtain rfl := Nat.dvd_antisymm hrq hqr
    rw [← add_mul] at hd
    have h := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mul_dvd_mul_right hq hd)
    have h' := Nat.modEq_zero_iff_dvd.mpr (opposite_dvd a hq)
    exact ⟨rfl, (Nat.ModEq.add_left_cancel' a (h.trans h'.symm)).eq_of_lt_of_lt
      (mem_range.mp hb) (Nat.mod_lt _ hq)⟩
  · rintro ⟨rfl,rfl⟩
    rw [← add_mul]
    exact Nat.mul_dvd_mul_right (opposite_dvd a hq) _

private theorem block_bound (X a b : ℕ) {q r Y : ℕ} {β : ℝ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hY : 2*r ≤ Y) (hβ : |β| ≤ 1 / ((q:ℝ)*Y)) :
    ‖block X ((b:ℝ)/r + ((a:ℝ)/q + β)) -
      (if q*r ∣ a*r+b*q then block X β else 0)‖ ≤ (q:ℝ)*r := by
  have hp := Nat.mul_pos hq hr
  have hf : (b:ℝ)/r + ((a:ℝ)/q + β) = ((a*r+b*q:ℕ):ℝ) / ((q*r:ℕ):ℝ) + β := by
    push_cast
    field_simp
    ring
  rw [hf]
  split_ifs with hd
  · obtain ⟨k,hk⟩ := hd
    rw [hk, Nat.cast_mul (q*r), mul_div_cancel_left₀ _ (by positivity),
      block_period, sub_self, norm_zero]
    positivity
  · rw [sub_zero, ← Nat.cast_mul]
    apply nonintegral X hp hd
    apply hβ.trans
    apply one_div_le_one_div_of_le (by positivity)
    rw [Nat.cast_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hY) (Nat.cast_nonneg _)

private def coeff (r : ℕ) : ℂ :=
  (ArithmeticFunction.moebius r : ℂ) / (r.totient : ℂ)

private def row (X r : ℕ) (α : ℝ) : ℂ :=
  coeff r * ∑ b ∈ residues r, block X ((b:ℝ)/r + α)

private theorem row_main (X r : ℕ) (β : ℝ) {q a : ℕ} (hq : 1 ≤ q)
    (ha : a.Coprime q) :
    coeff r * (∑ b ∈ residues r, if q*r ∣ a*r+b*q then block X β else 0) =
      if r = q then resonance X q β else 0 := by
  have he : (∑ b ∈ residues r, if q*r ∣ a*r+b*q then block X β else 0) =
      ∑ b ∈ residues r, if r = q ∧ b = opposite a q then block X β else 0 := by
    refine sum_congr rfl (fun b hb => ?_)
    simp only [identify hq ha hb]
  rw [he]
  by_cases h : r = q
  · subst r
    simp only [true_and, ite_true, sum_ite_eq', opposite_mem hq ha]
    rfl
  · simp [h]

private theorem row_bound (X : ℕ) {q a r Y : ℕ} {β : ℝ} (hq : 1 ≤ q) (ha : a.Coprime q)
    (hr : 1 ≤ r) (hY : 2*r ≤ Y) (hβ : |β| ≤ 1 / ((q:ℝ)*Y)) :
    ‖row X r ((a:ℝ)/q + β) - (if r = q then resonance X q β else 0)‖ ≤ (q:ℝ)*r := by
  rw [← row_main X r β hq ha, row, ← mul_sub, ← sum_sub_distrib, norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_card_nsmul _ _ _ (fun b _ => block_bound X a b hq hr hY hβ)) (norm_nonneg _))
  have ht : 0 < r.totient := Nat.totient_pos.mpr hr
  have hm : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=r)
  rw [residues_card, nsmul_eq_mul, coeff, norm_div, Complex.norm_intCast,
    Complex.norm_natCast, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact mul_le_of_le_one_left (by positivity) hm

private theorem ft_model (X R : ℕ) (α : ℝ) :
    ft X (model R) α = ∑ r ∈ Icc 1 R, row X r α := by
  unfold ft model
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_intCast, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun r hr => ?_)
  unfold row block coeff residues
  rw [sum_comm (s := (range r).filter (Nat.Coprime · r)), Finset.mul_sum]
  refine sum_congr rfl (fun n _ => ?_)
  rw [ram_phase (mem_Icc.mp hr).1, Int.cast_natCast, mul_div_right_comm,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl (fun b _ => ?_)
  rw [mul_assoc, ← e_add]
  congr 2
  ring

end ModelFourier

open ModelFourier

/-- Fourier approximation by the unique integral frequency among the reduced
fractions with denominator at most R. -/
theorem model_fourier {X R Y q a : ℕ} {β : ℝ}
    (hq : 1 ≤ q) (hqY : q ≤ Y) (hRY : 2 * R ≤ Y) (ha : a.Coprime q)
    (hβ : |β| ≤ 1 / ((q:ℝ) * Y)) :
    ‖ft X (model R) ((a:ℝ)/q + β) - (if q ≤ R then resonance X q β else 0)‖ ≤
      (Y:ℝ) * (R:ℝ)^2 := by
  have hm : (if q ≤ R then resonance X q β else 0) =
      ∑ r ∈ Icc 1 R, if r = q then resonance X q β else 0 := by
    simp only [sum_ite_eq', mem_Icc, and_iff_right hq]
  rw [ft_model, hm, ← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  have hr : ∀ r ∈ Icc 1 R, ‖row X r ((a:ℝ)/q + β) -
      (if r = q then resonance X q β else 0)‖ ≤ (Y:ℝ)*R := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hr
    exact (row_bound X hq ha h₁ (by omega : 2*r ≤ Y) hβ).trans (by gcongr)
  apply le_trans (sum_le_card_nsmul _ _ _ hr)
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact le_of_eq (by ring)

end PrimeMid
end
