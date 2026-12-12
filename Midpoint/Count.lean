import Midpoint.Costs

/-! # Dual testing on the failing set and the square-root estimate -/

noncomputable section
open Finset Filter PrimeMid GoldbachProgression
open scoped Classical ComplexConjugate
namespace SparseMid
variable {X q m a V R : ℕ} {B : ℝ}

open PrimeWindow MeasureTheory

/-- Test a signed sum of coefficients against the same finite polynomial. -/
theorem dual (n : ℕ) (f s : ℕ → ℝ) :
    2*∑ i ∈ range (n+1), f i * s i ≤
      ∫ t in (0:ℝ)..1, 2*‖poly n f t‖*‖poly n s t‖ := by
  let g := fun i => f i+s i
  have u : Continuous (fun t => ‖poly n f t‖^2) := (poly_cont n f).norm.pow 2
  have v : Continuous (fun t => ‖poly n s t‖^2) := (poly_cont n s).norm.pow 2
  have w : Continuous (fun t => 2*‖poly n f t‖*‖poly n s t‖) :=
    (continuous_const.mul (poly_cont n f).norm).mul (poly_cont n s).norm
  have h : (∫ t in (0:ℝ)..1, ‖poly n g t‖^2) ≤
      ∫ t in (0:ℝ)..1, (‖poly n f t‖^2+‖poly n s t‖^2)+2*‖poly n f t‖*‖poly n s t‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((poly_cont n g).norm.pow 2).intervalIntegrable _ _)
      (((u.add v).add w).intervalIntegrable _ _) ?_
    intro t _
    have e : poly n g t = poly n f t + poly n s t := by
      simp only [g,poly,Complex.ofReal_add,add_mul,sum_add_distrib]
    rw [e]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring)
  have uv : Continuous (fun t => ‖poly n f t‖^2+‖poly n s t‖^2) := u.add v
  rw [intervalIntegral.integral_add (uv.intervalIntegrable _ _) (w.intervalIntegrable _ _),
      intervalIntegral.integral_add (u.intervalIntegrable _ _) (v.intervalIntegrable _ _),
      parseval,parseval,parseval] at h
  have eq : (∑ i ∈ range (n+1), (g i)^2) = (∑ i ∈ range (n+1), (f i)^2) +
      (∑ i ∈ range (n+1), (s i)^2) + 2*∑ i ∈ range (n+1), f i*s i := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold g;ring
  rw [eq] at h
  exact le_of_add_le_add_left h

theorem split_cost {x l P T z A F w : ℝ}
    (hx : 0<x) (hl : 0<l) (hp : 0≤P) (ht : 0≤T)
    (hz : T ≤ z) (hw : 0 ≤ w) (hf : F ≤ A+Real.sqrt w) :
    2*(P*F)*T ≤ (4096*A^2/x + z/(65536*l))*P^2 + x/4096*T^2 + (65536*z*l)*w := by
  have h1 : 2*P*A*T ≤ 4096*A^2/x*P^2+x/4096*T^2 := by
    field_simp
    nlinarith only [sq_nonneg (4096*A*P-x*T)]
  have h2 : 2*P*Real.sqrt w ≤ 1/(65536*l)*P^2+65536*l*w := by
    field_simp
    nlinarith only [sq_nonneg (P-65536*l*Real.sqrt w),
      congrArg (fun y : ℝ => (65536*l)^2*y) (Real.sq_sqrt hw)]
  have h3 := mul_le_mul_of_nonneg_right h2 (ht.trans hz)
  have h4 := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 2*P*Real.sqrt w by positivity)
  have h5 := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*P*T by positivity)
  rw [show z/(65536*l) = 1/(65536*l)*z by ring]
  linarith only [h1,h3,h4,h5]

theorem dual_estimate {f g s : ℕ → ℝ} {A z : ℝ} (hx : 0<(X:ℝ)) (hl : 0<Real.log X)
    (hz : ∀ t : ℝ, ‖poly (6*X) s t‖ ≤ z)
    (hs : (∑ i ∈ range (6*X+1), s i ^ 2) = z)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖ft X g t‖ ≤ A + Real.sqrt (W X V t)) :
    2*∑ i ∈ range (6*X+1), conv X f g i*s i ≤
      (4096*A^2/X + z/(65536*Real.log X))*(∑ i ∈ range (3*X+1), f i^2) +
      (X:ℝ)/4096*z + (65536*z*Real.log X)*(∫ t in (0:ℝ)..1, W X V t) := by
  apply (dual _ _ _).trans
  let a := 4096*A^2/X + z/(65536*Real.log X)
  let b := (X:ℝ)/4096
  let c := 65536*z*Real.log X
  have i : Continuous (fun t => a*‖poly (3*X) f t‖^2) :=
    continuous_const.mul ((poly_cont _ _).norm.pow 2)
  have j : Continuous (fun t => b*‖poly (6*X) s t‖^2) :=
    continuous_const.mul ((poly_cont _ _).norm.pow 2)
  have k : Continuous (fun t => c*W X V t) := continuous_const.mul (W_cont _ _)
  apply le_trans (b:= ∫ t in (0:ℝ)..1, a*‖poly (3*X) f t‖^2+b*‖poly (6*X) s t‖^2+c*W X V t)
  · refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.mul (poly_cont _ _).norm).mul (poly_cont _ _).norm).intervalIntegrable _ _)
      (((i.add j).add k).intervalIntegrable _ _) ?_
    intro t ht
    rw [poly_conv,norm_mul]
    exact split_cost hx hl (norm_nonneg _) (norm_nonneg _) (hz t) (W_nn _ _ _) (hf t ht)
  · have ij : Continuous (fun t => a*‖poly (3*X) f t‖^2+b*‖poly (6*X) s t‖^2) := i.add j
    rw [intervalIntegral.integral_add (ij.intervalIntegrable _ _) (k.intervalIntegrable _ _),
        intervalIntegral.integral_add (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,parseval,parseval,hs]

end SparseMid
end

noncomputable section
open Finset Filter PrimeMid GoldbachProgression
open scoped Classical ComplexConjugate
namespace SparseMid
variable {X q m a V R : ℕ} {B : ℝ}

open PrimeWindow
variable {M N : ℕ} {A K : ℝ}

theorem deficit (h : WellAt X R A) (hm : X ≤ M) (hu : M ≤ 3*X)
  (hn : N ∈ Ico (M-span X) M) (bad : fails X N) :
    PrimeWindow.residual X M R N ≤ -((X:ℝ)/256) := by
  obtain ⟨l,u,p,hp,eq,t⟩ := bad
  have gap := reflected_lower h hm hu hn l hp eq
  have cap := pair_cap eq h.1 hm hn
  have a : (N:ℝ) < 2*(X:ℝ) := by exact_mod_cast u
  unfold enough at t
  unfold PrimeWindow.residual
  rw [on_window (nested h.1 hm hn).2.2 (by omega : N ≤ 3*X)]
  simp only [mul_sub,sum_sub_distrib]
  linarith only [a,cap,gap,not_le.mp t]

theorem mask_bound (h : WellAt X R A) (hm : X ≤ M) (hu : M ≤ 3*X) :
    ∑ i ∈ range (3*X+1), mask (3*lo M) (3*hi M) i ^ 2 ≤
    24*(X:ℝ)*Real.log X := by
  have hx := h.1
  have xp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨_,_,v,_⟩ := edges hx hm hu
  have p : 3*lo M < 3*hi M := by omega
  apply (mask_loss (X:=X) p).trans
  have l : Real.log (3*X:ℕ) ≤ 2*Real.log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) xp.ne']
    have q := Real.log_le_log (by norm_num : (0:ℝ) < 3)
      (show (3:ℝ) ≤ X by exact_mod_cast (by omega : 3 ≤ X))
    linarith only [q]
  apply (mul_le_mul_of_nonneg_left l
    (show 0 ≤ 4*(↑(3*X:ℕ):ℝ) by positivity)).trans_eq
  push_cast
  ring

theorem absorb {x l z F I D : ℝ} (hx : 0<x) (hl : 0<l) (hz : 0 ≤ z)
    (hm : D ≤ 24*x*l) (hw : 1000000000*l*I ≤ x)
    (hb : z*x/128 ≤ (4096*F^2/x + z/(65536*l))*D + x/4096*z + 65536*z*l*I) :
    z*x ≤ 16777216*F^2*l := by
  have a := hb.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl) le_rfl)
  have b : (4096*F^2/x + z/(65536*l))*(24*x*l) =
      98304*F^2*l + 24*z*x/65536 := by field_simp;ring
  rw [b] at a
  linarith only [a,mul_le_mul_of_nonneg_left hw hz,mul_nonneg hz hx.le]

def test (s : Finset ℕ) (i : ℕ) : ℝ := if i ∈ s then -1 else 0

theorem test_energy {s : Finset ℕ} (hs : s ⊆ range (6*X+1)) :
    (∑ i ∈ range (6*X+1), test s i ^ 2) = (s.card:ℝ) := by
  rw [←sum_subset hs (fun i _ hi => by simp [test,hi])]
  calc
    _ = ∑ _i ∈ s, (1:ℝ) := sum_congr rfl fun i hi => by simp [test,hi]
    _ = _ := by simp

theorem test_sup {s : Finset ℕ} (hs : s ⊆ range (6*X+1)) (t : ℝ) :
    ‖poly (6*X) (test s) t‖ ≤ (s.card:ℝ) := by
  apply (norm_sum_le _ _).trans
  rw [←test_energy hs]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,show ∀ x, ‖e x‖=1 from class_split_aux_norm_abelE,mul_one]
  unfold test
  split <;> norm_num

theorem block (h : WellAt X (level X) A) (p : Params K X)
    (hk : 0<K) (g : Good X (scale K X))
    (wi : 1000000000 * Real.log X * (∫ t in (0:ℝ)..1, W X (limit K X) t) ≤ X)
    (hm : X ≤ M) (hu : M ≤ 3*X) :
    (((Ico (M-span X) M).filter (fails X)).card:ℝ) ≤
      16777216*((size K)^2*rate X) := by
  let F := (Ico (M-span X) M).filter (fails X)
  have sub : F ⊆ range (6*X+1) := by
    intro n hn
    have := (mem_filter.mp hn).2.2.1
    exact mem_range.mpr (by omega)
  have h0 := h.1
  have xp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have l : 0 < Real.log X := zero_lt_one.trans_le p.log1
  have lower : (F.card:ℝ)*X/128 ≤
      2*∑ i ∈ range (6*X+1), PrimeWindow.residual X M (level X) i*test F i := by
    rw [←sum_subset sub (fun i _ hi => by simp [test,hi])]
    calc
      _ = 2*∑ _i ∈ F, (X:ℝ)/256 := by rw [sum_const,nsmul_eq_mul];ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine sum_le_sum fun i hi => ?_
        rw [test,ite_eq_left hi,mul_neg_one]
        linarith only [deficit h hm hu (mem_filter.mp hi).1 (mem_filter.mp hi).2]
  have b := dual_estimate (f:=mask (3*lo M) (3*hi M)) xp l (test_sup sub)
    (test_energy sub) (envelope p hk g)
  apply le_of_mul_le_mul_right _ xp
  apply (absorb xp l (Nat.cast_nonneg _) (mask_bound h hm hu) wi (lower.trans b)).trans_eq
  have e : ((X:ℝ)^(3/4:ℝ))^2 = Real.sqrt X * X := by
    rw [←Real.rpow_mul_natCast xp.le,Real.sqrt_eq_rpow,←Real.rpow_add_one xp.ne']
    norm_num
  rw [budget,rate,mul_pow,Real.sq_sqrt l.le,mul_pow,mul_pow,e]
  ring

theorem square_count (g : PrimeMid.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ((exceptions X).card:ℝ) ≤ C*rate X := by
  obtain ⟨K,hk,u⟩ := good_eventually g
  refine ⟨1073741824*(size K)^2,by unfold size;have := factor_ge K;positivity,?_⟩
  filter_upwards [params K,u,eventual_well_level g] with X p good h
  obtain ⟨A,hw⟩ := h
  have w := small_integral good p
  have hx := p.big
  have hu := p.log1
  have hs : 0 < span X := by unfold span;omega
  have ht : span X ≤ X := by unfold span;omega
  have t := GoldbachEstermann.dyadic_short_block_count (fails X) hs ht
      (16777216*((size K)^2*rate X)) (fun _ hm hv => block hw p hk good w hm hv)
  have v : X / span X < 64 := by
    rw [Nat.div_lt_iff_lt_mul hs];unfold span;omega
  have a : ((X / span X+1:ℕ):ℝ) ≤ 64 := by exact_mod_cast (show X/span X+1 ≤ 64 by omega)
  apply t.trans
  exact (mul_le_mul_of_nonneg_right a (by unfold rate;positivity)).trans_eq (by ring)


theorem pair_count (g : PrimeMid.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ((exceptions X).card:ℝ) ≤ C * (Real.sqrt X * Real.log X ^ 8) ∧
    ∀ N ∈ Ico X (2*X), N ∉ exceptions X → ∀ p : ℕ, p.Prime → N=2*p →
      (N:ℝ)/(1024*(Real.log N)^2) ≤ ((Midpoint.pairs p).card:ℝ) := by
  obtain ⟨C,hc,u⟩ := square_count g
  refine ⟨C,hc,?_⟩
  filter_upwards [u,eventually_ge_atTop 2] with X h k
  refine ⟨h,?_⟩
  intro N hn o p hp eq
  obtain ⟨a,b⟩ := mem_Ico.mp hn
  have en : enough N p := by
    by_contra w
    exact o (mem_filter.mpr ⟨hn,a,b,p,hp,eq,w⟩)
  have l : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [div_le_iff₀ (by positivity)]
  unfold enough at en
  linarith only [en]

end SparseMid
end
