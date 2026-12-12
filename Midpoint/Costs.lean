import Midpoint.Fourier

/-! # Optimized cutoffs and the limitation of this envelope -/

noncomputable section
open Finset Filter PrimeMid GoldbachProgression
open scoped Classical ComplexConjugate
namespace SparseMid
variable {X q m a V R : ℕ} {B : ℝ}

open PrimeWindow
def level (X : ℕ) := ⌊(X:ℝ)^(1/4:ℝ) / Real.log X ^ 2⌋₊
def factor (K : ℝ) := 1 + 1000000000*((2*Real.pi)^2*96*K^2)
theorem factor_ge (K : ℝ) : 1 ≤ factor K := le_add_of_nonneg_right (by positivity)

def limit (K : ℝ) (X : ℕ) := ⌊Real.sqrt X * (factor K * Real.log X ^ 3)⌋₊
def rate (X : ℕ) := Real.sqrt X * Real.log X ^ 8
def size (K : ℝ) := 7*factor K+18+2*K*factor K
def budget (K : ℝ) (X : ℕ) := size K * (X:ℝ)^(3/4:ℝ) * Real.log X ^ 3 * Real.sqrt (Real.log X)

structure Params (K : ℝ) (X : ℕ) : Prop where
  big : 4096 ≤ X
  log1 : 1 ≤ Real.log X
  two : 2 ≤ level X
  low : 8*level X ≤ X
  mid : 2*level X ≤ limit K X
  top : limit K X ≤ X
  floor : Real.sqrt X * (factor K * Real.log X ^ 3) ≤ 2*(limit K X:ℝ)

theorem rt4 {x : ℝ} (h : 0 < x) : (x^(1/4:ℝ))^2 = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast h.le]
  norm_num

theorem lev_up (h : 1 ≤ Real.log X) :
    (level X:ℝ)*Real.log X ^ 2 ≤ (X:ℝ)^(1/4:ℝ) := by
  have l : 0 < Real.log X := by linarith
  exact (le_div_iff₀ (by positivity : 0 < Real.log X ^ 2)).mp (Nat.floor_le (by positivity))

theorem lim_up (K : ℝ) (X : ℕ) : (limit K X:ℝ) ≤ Real.sqrt X * (factor K * Real.log X ^ 3) :=
  Nat.floor_le (by have := factor_ge K;positivity)

open private PrimeMid.eventually_power PrimeMid.eventually_log_power
  from Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Exponents in
theorem params (K : ℝ) : ∀ᶠ X : ℕ in atTop, Params K X := by
  have hd := factor_ge K
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4096,l.eventually_ge_atTop 1,
    PrimeMid.eventually_power 8 (by norm_num : (0:ℝ)<1/4),
    PrimeMid.eventually_log_power 2 1 (by norm_num) 2 (by norm_num : (0:ℝ)<1/4),
    PrimeMid.eventually_log_power (factor K) 1 (by norm_num) 3 (by norm_num : (0:ℝ)<1/2)]
    with X hx hl h8 h2 h4
  have u : 1 ≤ Real.log X := hl
  have v : 0 < Real.log X := by linarith
  simp only [one_mul] at h2 h4
  rw [←Real.sqrt_eq_rpow] at h4
  have xp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have two : 2 ≤ level X := Nat.le_floor (by
    rw [le_div_iff₀ (by positivity)];push_cast;exact h2)
  have low : (level X:ℝ) ≤ (X:ℝ)^(1/4:ℝ) :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ u (n:=2))).trans (lev_up u)
  have low' : 8*(level X:ℝ) ≤ Real.sqrt X := by
    rw [←rt4 xp,sq]
    gcongr
  have l4 := one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ u (n:=3))
  have base := le_mul_of_one_le_right (Real.sqrt_nonneg (X:ℝ)) l4
  have top : Real.sqrt X * (factor K * Real.log X ^ 3) ≤ X :=
    (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg X)).trans_eq (Real.mul_self_sqrt xp.le)
  have b : (2:ℝ) ≤ level X := by exact_mod_cast two
  have d : Real.sqrt X * (factor K * Real.log X ^ 3) ≤ 2*(limit K X:ℝ) := by
    have e := Nat.lt_floor_add_one (Real.sqrt X * (factor K * Real.log X ^ 3))
    change _ < (limit K X:ℝ)+1 at e
    linarith only [e,low',b,base]
  refine ⟨hx,u,two,?_,?_,?_,d⟩
  · exact_mod_cast low'.trans (base.trans top)
  · exact_mod_cast (show 2*(level X:ℝ) ≤ limit K X by linarith only [low',base,d,b])
  · exact_mod_cast (lim_up K X).trans top

theorem eventual_well_level (g : PrimeMid.GRH) :
    ∀ᶠ X : ℕ in atTop, ∃ A, WellAt X (level X) A := by
  obtain ⟨C,hc,maj⟩ := major_fourier g
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [params 0,l.eventually_ge_atTop (8192*C)] with X h he
  have hx := h.big
  have xp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have u := h.log1
  have r : (1:ℝ) ≤ level X := by exact_mod_cast (show 1≤level X by have := h.two;omega)
  have p : (level X:ℝ)*price C X (level X) ≤ X / (1024:ℝ) := by
    have h6 : 0 ≤ Real.log (6*(X:ℝ)) := Real.log_nonneg
      (by have : (4096:ℝ) ≤ X := by exact_mod_cast hx
          linarith)
    have h6' : Real.log (6*(X:ℝ)) ≤ 2*Real.log X := by
      rw [Real.log_mul (by norm_num) xp.ne']
      linarith only [Real.log_le_log (by norm_num : (0:ℝ)<6)
        (show (6:ℝ) ≤ X by exact_mod_cast (by omega : 6 ≤ X))]
    have c : 8192*C ≤ Real.log X ^ 2 :=
      (show 8192*C ≤ Real.log X from he).trans (le_self_pow₀ u (by decide))
    have s : (level X:ℝ)^2 * (Real.log X)^4 ≤ Real.sqrt X := by
      rw [←rt4 xp,show (4:ℕ)=2*2 by decide,pow_mul,←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (lev_up u) _
    have z := mul_le_mul_of_nonneg_right s (Real.sqrt_nonneg X)
    rw [Real.mul_self_sqrt xp.le] at z
    have t := mul_le_mul_of_nonneg_right c
      (show 0 ≤ (level X:ℝ)^2 * Real.sqrt X * Real.log X ^ 2 by positivity)
    unfold price
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h6 h6' 2) (by positivity : 0≤C*(((level X:ℝ)+1)*Real.sqrt X)))
      (Nat.cast_nonneg _)).trans
    have v := mul_le_mul_of_nonneg_left r
      (show 0 ≤ (level X:ℝ)*C*Real.sqrt X*Real.log X^2 by positivity)
    linarith only [v,t,z]
  refine ⟨∑ n ∈ Icc 1 (3*X), ‖((w n-model (level X) n:ℝ):ℂ)‖,hx,h.two,h.low,?_,
    fun _ _ hu hv hw => (prefix_error maj hc hu hv hw).trans p⟩
  intro t _
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => by
      rw [norm_mul,show ∀ x, ‖e x‖=1 from class_split_aux_norm_abelE,mul_one])

theorem resonance_high (hx : 0 < X) (hl : 1 ≤ Real.log X)
    (hr : level X < q) (hq : q ≤ X) (β : ℝ) :
    ‖resonance X q β‖ ≤ 18*(X:ℝ)^(3/4:ℝ)*Real.log X ^ 3 := by
  have hp : 0 < q := by omega
  have tp : 0 < q.totient := Nat.totient_pos.mpr hp
  have xp : 0 < (X:ℝ) := by positivity
  have qp : 0 < (q:ℝ) := by positivity
  have d : (X:ℝ)^(1/4:ℝ) / Real.log X ^ 2 ≤ q := (Nat.lt_of_floor_lt hr).le
  have l : 0 < Real.log X := by linarith
  have div : (X:ℝ)/q ≤ (X:ℝ)^(3/4:ℝ)*Real.log X ^ 2 := by
    rw [div_le_iff₀ qp]
    have e := (div_le_iff₀ (by positivity : 0 < Real.log X ^ 2)).mp d
    rw [mul_assoc,mul_comm (Real.log X ^ 2)]
    apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (X:ℝ)^(3/4:ℝ)))
    rw [←Real.rpow_add xp,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
  have c : |(ArithmeticFunction.moebius q:ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=q)
  have b : ‖∑ n ∈ Icc 1 (3*X), e ((n:ℝ)*β)‖ ≤ 3*(X:ℝ) := by
    apply (norm_sum_le _ _).trans
    simp [e,Complex.norm_exp,Nat.card_Icc]
  rw [resonance,norm_mul,norm_div,Complex.norm_intCast,Complex.norm_natCast]
  apply (mul_le_mul (div_le_div_of_nonneg_right c (by positivity)) b (norm_nonneg _)
    (by positivity)).trans
  calc
    _ = 3*((X:ℝ)/q)*((q:ℝ)/q.totient) := by field_simp
    _ ≤ 3*((X:ℝ)^(3/4:ℝ)*Real.log X ^ 2)*(6*Real.log X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left div (by norm_num)) (ratio_small hp hq hl)
        (by positivity) (by positivity)
    _ = _ := by ring


end SparseMid
end

noncomputable section
open Finset Filter PrimeMid GoldbachProgression
open scoped Classical ComplexConjugate
namespace SparseMid
variable {X q m a V R : ℕ} {B : ℝ}

open PrimeWindow MeasureTheory

variable {K : ℝ}

theorem small_integral (g : Good X (scale K X)) (p : Params K X) :
    1000000000 * Real.log X * (∫ t in (0:ℝ)..1, W X (limit K X) t) ≤ X := by
  have u := p.log1
  have hy : 1 ≤ limit K X := by have := p.mid;have := p.two;omega
  have hx := p.big
  have xp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have l : 0 < Real.log X := by linarith
  have w := W_integral g hy p.top
  have v : 1 + Real.log (limit K X) ≤ 2*Real.log X := by
    linarith only [u,Real.log_le_log (by positivity : (0:ℝ)<limit K X)
      (show (limit K X:ℝ) ≤ X by exact_mod_cast p.top)]
  apply (mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left v (by positivity)))
      (by positivity : 0 ≤ 1000000000 * Real.log X)).trans
  rw [←mul_assoc,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hd := factor_ge K
  have m := pow_le_pow_left₀ (by positivity) p.floor 2
  rw [mul_pow,Real.sq_sqrt xp.le,mul_pow (factor K),←pow_mul,mul_pow] at m
  have hk : 1000000000*((2*Real.pi)^2*96*K^2) ≤ factor K := le_add_of_nonneg_left zero_le_one
  have b := mul_le_mul_of_nonneg_right (hk.trans (le_self_pow₀ hd (show 2 ≠ 0 by decide)))
    (show 0 ≤ (X:ℝ)^2 * Real.log X ^ 6 by positivity)
  rw [scale,mul_pow (K*Real.sqrt X),mul_pow K,Real.sq_sqrt xp.le]
  norm_num at m
  linarith only [b,mul_le_mul_of_nonneg_left m xp.le]

theorem model_cost (p : Params K X) :
    7*(limit K X:ℝ)*level X*Real.log X ≤
      7*factor K*(X:ℝ)^(3/4:ℝ)*Real.log X ^ 3 := by
  have u := p.log1
  have l : 0 < Real.log X := by linarith
  have hx := p.big
  have xp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd := factor_ge K
  have t := mul_le_mul_of_nonneg_left (lev_up u) (Real.sqrt_nonneg X)
  have eq : Real.sqrt X*(X:ℝ)^(1/4:ℝ) = (X:ℝ)^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add xp];norm_num
  rw [eq] at t
  calc
    _ ≤ 7*(Real.sqrt X * (factor K*Real.log X ^ 3))*level X*Real.log X := by
      have := lim_up K X;gcongr
    _ = 7*factor K*(Real.sqrt X * ((level X:ℝ)*Real.log X ^ 2))*Real.log X ^ 2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left t (by positivity))
      (pow_le_pow_right₀ u (show 2 ≤ 3 by decide)) (by positivity) (by positivity)

theorem end_cost (p : Params K X) (hk : 0<K) :
    2*Real.sqrt (limit K X)*scale K X ≤
      2*K*factor K*(X:ℝ)^(3/4:ℝ)*Real.log X ^ 3 * Real.sqrt (Real.log X) := by
  have hx := p.big
  have hd := factor_ge K
  have l := p.log1
  have xp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have r : Real.sqrt (limit K X) ≤ (X:ℝ)^(1/4:ℝ)*factor K*Real.log X*Real.sqrt (Real.log X) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by linarith),
      mul_pow,mul_pow,rt4 xp]
    apply (lim_up K X).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hd (show 2 ≠ 0 by decide)) (by positivity : 0 ≤ Real.log X ^ 3))
      (Real.sqrt_nonneg X)).trans_eq (by ring)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 2))
    (by unfold scale;positivity : 0 ≤ scale K X)).trans_eq
  have eq : (X:ℝ)^(1/4:ℝ)*Real.sqrt X = (X:ℝ)^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add xp];norm_num
  rw [←eq,scale]; ring

theorem envelope (p : Params K X) (hk : 0<K) (g : Good X (scale K X))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖ft X (fun n => w n - model (level X) n) t‖ ≤
      budget K X + Real.sqrt (W X (limit K X) t) := by
  have hv : 1≤limit K X := by have := p.two;have := p.mid;omega
  obtain ⟨a,q,β,hq,hv',ha,hb,rfl⟩ := PrimeMid.find_fraction ht.1 hv
  let z := (a:ℝ)/q+β
  let m := if q ≤ level X then resonance X q β else 0
  have x := ModelFourier.separated_model X p.log1 hq hv' p.mid p.top ha hb
  have y := at_arc g hq hv' p.top ha hb
  have l := p.log1
  have k : ‖resonance X q β - m‖ ≤ 18*(X:ℝ)^(3/4:ℝ)*Real.log X ^ 3 := by
    unfold m
    split
    · rw [sub_self,norm_zero]; positivity
    · rename_i h
      rw [sub_zero]
      exact resonance_high (by have := p.big;omega) p.log1 (not_le.mp h) (hv'.trans p.top) β
  rw [Arc.ft_sub]
  calc
    ‖ft X w z-ft X (model (level X)) z‖ ≤ ‖ft X w z-resonance X q β‖+
        ‖resonance X q β-m‖+‖m-ft X (model (level X)) z‖ := by
      have e := norm_add_le (ft X w z-resonance X q β+(resonance X q β-m))
        (m-ft X (model (level X)) z)
      simpa only [sub_add_sub_cancel] using e.trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_sub_rev m]
      have hd := factor_ge K
      have r := le_mul_of_one_le_right (show 0 ≤ (7*factor K+18)*(X:ℝ)^(3/4:ℝ)*Real.log X^3 by positivity) (Real.one_le_sqrt.mpr l)
      apply (add_le_add (add_le_add (y.trans (add_le_add (end_cost p hk) le_rfl)) k)
        (x.trans (model_cost p))).trans
      unfold budget size
      linarith only [r]

end SparseMid
end

noncomputable section
namespace SparseMid

/-- A lower bound on the cost of this sufficient test, not on the exception count.
Here v may be any real cutoff at least one. -/
theorem budget_floor {X : ℕ} {K v A : ℝ}
    (hx : 0 < (X:ℝ)) (hl : 1 ≤ Real.log X) (hv : 1 ≤ v)
    (hk : 0 < K) (hb : 1 ≤ K * Real.log X ^ 2)
    (hw : 1000000000 * Real.log X *
      ((2*Real.pi)^2*12*X*(scale K X)^2/v^2*(1+Real.log v)) ≤ X)
    (ha : Real.sqrt v * scale K X ≤ A) :
    K^3*rate X ≤ A^2 * Real.log X / X := by
  have hL : 0 < Real.log X := by linarith
  have vp : 0 < v := by linarith
  have vl := Real.log_nonneg hv
  have bp : 0 < scale K X := by unfold scale;positivity
  have c : (2:ℝ) ≤ 1000000000 * (2*Real.pi)^2 * 12 := by
    nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have charge : 2 * Real.log X * (scale K X)^2 * (1+Real.log v) ≤ v^2 := by
    rw [←mul_assoc,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hw
    apply le_of_mul_le_mul_left _ hx
    have t := mul_le_mul_of_nonneg_right c
      (show 0 ≤ (X:ℝ)*Real.log X*(scale K X)^2*(1+Real.log v) by positivity)
    linarith only [hw,t]
  have b : Real.sqrt X ≤ scale K X := by
    unfold scale
    linarith only [mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg X)]
  have y : Real.sqrt X ≤ v := by
    have d : 1 ≤ 2*Real.log X*(1+Real.log v) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have e := mul_le_mul_of_nonneg_right d (sq_nonneg (scale K X))
    have t : (scale K X)^2 ≤ v^2 := by linarith only [charge,e]
    exact b.trans (le_of_sq_le_sq t vp.le)
  have ylog := Real.log_le_log (Real.sqrt_pos.mpr hx) y
  rw [Real.log_sqrt hx.le] at ylog
  have q : K*Real.sqrt X*Real.log X ^ 3 ≤ v := by
    apply le_of_sq_le_sq _ vp.le
    have d : Real.log X ≤ 2*(1+Real.log v) := by linarith
    have e := mul_le_mul_of_nonneg_right d
      (show 0 ≤ Real.log X*(scale K X)^2 by positivity)
    unfold scale at e charge
    linarith only [charge,e]
  rw [le_div_iff₀ hx]
  have z := mul_le_mul_of_nonneg_right q (sq_nonneg (scale K X))
  have t := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow,Real.sq_sqrt vp.le] at t
  apply le_trans _ (mul_le_mul_of_nonneg_right (z.trans t) hL.le)
  rw [rate,scale,mul_pow (K*Real.sqrt X),mul_pow K,Real.sq_sqrt hx.le]
  exact le_of_eq (by ring)

end SparseMid
end
