import Midpoint.Count

/-! # How often does a prime center pass the test? -/

noncomputable section
open Finset Filter PrimeMid PrimeWindow
open scoped Classical
namespace SparseMid
variable {Y H : ℕ} {C : ℝ}

def spanRate (Y : ℕ) := Real.sqrt Y * Real.log Y ^ 9

theorem small_prefix (hc : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, price C Y 1 ≤ spanRate Y := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually_ge_atTop (8*C),lim.eventually_ge_atTop 1,
      eventually_ge_atTop 6] with Y v l hy
  have a : 1 ≤ Real.log Y := l
  have t : (6:ℝ) ≤ Y := by exact_mod_cast hy
  have y : 0 < (Y:ℝ) := by positivity
  have b : 8*C ≤ Real.log Y ^ 7 :=
    (show 8*C ≤ Real.log Y from v).trans (le_self_pow₀ a (by decide))
  have u : Real.log (6*(Y:ℝ)) ≤ 2*Real.log Y := by
    rw [Real.log_mul (by norm_num) y.ne']
    linarith only [Real.log_le_log (by norm_num) t]
  have u0 : 0 ≤ Real.log (6*(Y:ℝ)) := Real.log_nonneg (by linarith)
  rw [PrimeWindow.price,Nat.cast_one,spanRate]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0 u 2)
    (show 0≤C*((1+1)*Real.sqrt Y) by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right b
    (show 0 ≤ Real.sqrt Y * Real.log Y ^ 2 by positivity)]

/-- With denominator 1, the same rational estimate is a bound for theta on intervals. -/
theorem segment_mass (maj : Major C) (hc : 0 < C) (s : price C Y 1 ≤ spanRate Y)
    (hy : 2 ≤ Y) (hl : 1 ≤ Real.log Y) (hs : H < Y) (hh : 12*spanRate Y ≤ H) :
    (H:ℝ)/2 ≤ ∑ n ∈ centers Y H, Real.log n := by
  let a := (Y+2)/3
  let b := (Y+H)/3
  have k : (1:ℝ) ≤ spanRate Y :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ Y)))
      (one_le_pow₀ hl)
  have hb : 12 ≤ H := by exact_mod_cast (show (12:ℝ) ≤ H by linarith only [k,hh])
  have ab : a ≤ b := by unfold a b;omega
  have est (u : ℕ) (hu : 1 ≤ u) (v : u ≤ Y) :
      |blockSum u 1 (3*Y) - 3*(u:ℝ)| ≤ spanRate Y := by
    have z := prefix_error maj hc hu v (Nat.mul_le_mul_left 3 v)
    rw [show series (3*Y) 1 = 1 by simp [series,row_one],mul_one,Nat.cast_one,one_mul] at z
    exact z.trans s
  have l := (abs_le.mp (est a (by unfold a;omega) (by unfold a;omega))).2
  have r := (abs_le.mp (est b (by unfold b;omega) (by unfold b;omega))).1
  have d : (H:ℝ)+3*a ≤ 3*(b:ℝ)+4 := by
    exact_mod_cast (show H+3*a ≤ 3*b+4 by unfold a b;omega)
  calc
    _ ≤ blockSum b 1 (3*Y) - blockSum a 1 (3*Y) := by linarith only [l,r,d,k,hh]
    _ = ∑ n ∈ Ioc (3*a) (3*b), w n := by
      rw [←interval_diff ab]
      simp [model,ram]
    _ ≤ ∑ n ∈ Ioc Y (Y+H), w n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_Ioc] at hn ⊢
        unfold a b at hn
        omega
      · intro n _ _
        unfold w
        split
        · exact Real.log_natCast_nonneg _
        · exact le_rfl
    _ = _ := by rw [centers,sum_filter];rfl

theorem center_lower (g : PrimeMid.GRH) :
    ∀ᶠ Y : ℕ in atTop, ∀ H : ℕ, H < Y → 12*spanRate Y ≤ H →
      (H:ℝ) ≤ 4*((centers Y H).card:ℝ)*Real.log Y := by
  obtain ⟨C,hc,maj⟩ := major_fourier g
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,small_prefix hc,lim.eventually_ge_atTop 1] with Y hy s ly
  intro H hs hh
  have m := segment_mass maj hc s hy ly hs hh
  have p (n) (hn : n ∈ centers Y H) : Real.log n ≤ 2*Real.log Y := by
    have u := mem_Ioc.mp (mem_filter.mp hn).1
    have v : (2:ℝ) ≤ Y := by exact_mod_cast hy
    have a := Real.log_le_log (Nat.cast_pos.mpr (show 0 < n by omega))
      (show (n:ℝ) ≤ 2*Y by exact_mod_cast (by omega : n ≤ 2*Y))
    rw [Real.log_mul (by norm_num) (by positivity)] at a
    linarith only [a,Real.log_le_log (by norm_num) v]
  have t := sum_le_card_nsmul _ _ _ p
  rw [nsmul_eq_mul] at t
  linarith only [m,t]

theorem double_rate (h : 2 ≤ Y) :
    rate (2*Y) ≤ 512 * rate Y := by
  have yp : (2:ℝ) ≤ Y := by exact_mod_cast h
  have v : (2:ℝ)^(1/2:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (1:ℝ)/2 ≤ 1 by norm_num)
  have l := Real.log_le_log (show (0:ℝ)<2 by norm_num) yp
  unfold rate
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
  calc
    _ ≤ 2*(Y:ℝ)^(1/2:ℝ)*(2*Real.log Y)^8 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right v (by positivity)) _ (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith only [l]) _
    _ = _ := by ring

/-- Every sufficiently long interval contains many prime centers passing the same test. -/
theorem interval_count (g : PrimeMid.GRH) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ Y : ℕ in atTop, ∀ H : ℕ, H < Y → K*spanRate Y ≤ H →
      H/(8*Real.log Y) ≤ ((accepted Y H).card:ℝ) := by
  obtain ⟨C,hc,u⟩ := square_count g
  obtain ⟨w,hw⟩ := eventually_atTop.mp u
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨12 + 4096*C,by linarith,?_⟩
  filter_upwards [center_lower g,eventually_ge_atTop w,eventually_ge_atTop 2,lim.eventually_ge_atTop 1]
    with Y f big h ly
  intro H hs hh
  have lp : 0 < Real.log Y := zero_lt_one.trans_le ly
  have z : 0 ≤ spanRate Y := by unfold spanRate;positivity
  have a : 12*spanRate Y ≤ H := by linarith only [hh,mul_nonneg hc.le z]
  have d := (hw (2*Y) (by omega)).trans (mul_le_mul_of_nonneg_left (double_rate h) hc.le)
  have e := mul_le_mul_of_nonneg_right d (Real.log_natCast_nonneg Y)
  have c : ((centers Y H).card:ℝ) ≤ (accepted Y H).card + ((exceptions (2*Y)).card:ℝ) := by
    exact_mod_cast failed_centers hs
  have b := mul_le_mul_of_nonneg_right c (Real.log_natCast_nonneg Y)
  rw [div_le_iff₀ (by positivity)]
  unfold spanRate at hh z
  unfold rate at e
  linarith only [f H hs a, e, b, hh,z]

open private PrimeMid.eventually_log_power from
  Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Exponents in
theorem small_span (K : ℝ) (hk : 1 ≤ K) :
    ∀ᶠ Y : ℕ in atTop, let H := ⌊2*K*spanRate Y⌋₊
      1 ≤ H ∧ H < Y ∧ K*spanRate Y ≤ H ∧ (H:ℝ) ≤ 2*K*spanRate Y := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),lim.eventually_ge_atTop 1,
    PrimeMid.eventually_log_power (4*K) 1 (by norm_num) 9 (by norm_num : (0:ℝ)<1/2)]
    with Y h ly b
  intro H
  have l : 1 ≤ Real.log Y := ly
  have v : (1:ℝ) ≤ Y := by exact_mod_cast h
  have yp : (0:ℝ) < Y := by positivity
  have m : 1 ≤ K*spanRate Y :=
    one_le_mul_of_one_le_of_one_le hk (one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr v) (one_le_pow₀ l))
  have z : 4*K*spanRate Y ≤ Y := by
    rw [one_mul,←Real.sqrt_eq_rpow] at b
    have t := mul_le_mul_of_nonneg_right b (show 0 ≤ Real.sqrt Y by positivity)
    rw [Real.mul_self_sqrt yp.le] at t
    unfold spanRate
    linarith only [t]
  have hf : 2*K*spanRate Y < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (H:ℝ) ≤ 2*K*spanRate Y := Nat.floor_le (by unfold spanRate; positivity)
  have a : K*spanRate Y ≤ H := by linarith only [hf,m]
  exact ⟨by exact_mod_cast (m.trans a),by exact_mod_cast (show (H:ℝ) < Y by linarith only [hu,z,yp]),a,hu⟩


end SparseMid
end
