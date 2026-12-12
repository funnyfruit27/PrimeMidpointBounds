import Midpoint.Windows

/-! # Character orthogonality and the integrated Abel remainder -/

noncomputable section
open Finset Filter PrimeMid GoldbachProgression ArithmeticFunction
open scoped Classical ComplexConjugate
namespace SparseMid

/- The unsmoothed step inside the platform proof of GrhProgressionError,
retaining the character estimate before taking the triangle inequality over characters.
Adapted from GoldbachProgression.progressionBound_of_smoothedTwistedBound, 232c7273. -/
open GoldbachSmoothing in
theorem psi_twist (g : PrimeMid.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
        C * Real.sqrt X * (Real.log (2 * (q:ℝ) * X)) ^ 2 := by
  obtain ⟨D, hD, hEstimate⟩ := Goldbach.uniform_smoothed_dirichlet_estimate g
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :=
  (∑ k ∈ range (m+1), χ (k:ZMod q) * (w k:ℂ)) - principalMainTerm χ m

def scale (K : ℝ) (X : ℕ) := K * Real.sqrt X * Real.log X ^ 2

def Good (X : ℕ) (B : ℝ) : Prop :=
  6 ≤ X ∧ 1 ≤ Real.log X ∧ Real.log X ≤ B ∧
  ∀ (q : ℕ) [NeZero q], q ≤ X → ∀ (χ : DirichletCharacter ℂ q) (m : ℕ), m ≤ 3*X →
    ‖twist χ m‖ ≤ B

open private PrimeMid.excess_nonneg PrimeMid.excess_le from
  Conjectures.Goldbach.PrimeMidpointRamseyTriangles.MajorFourier in
theorem remove_powers {q X : ℕ} (χ : DirichletCharacter ℂ q) {m : ℕ}
    (hx : 1 ≤ X) (hm : m ≤ 3*X) :
    ‖twist χ m - (twistedVonMangoldt χ m - principalMainTerm χ m)‖ ≤
      2*Real.sqrt (3*X:ℕ)*Real.log (3*X:ℕ) := by
  rw [twist,sub_sub_sub_cancel_right,twistedVonMangoldt,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (PrimeMid.excess_le (N:=3*X) (by omega)
    (s:=range (m+1)) (by intro i hi;have := mem_range.mp hi;exact mem_Icc.mpr (by omega)))
  refine sum_le_sum fun k _ => ?_
  rw [←mul_sub,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    abs_of_nonneg (PrimeMid.excess_nonneg _)]
  exact mul_le_of_le_one_left (PrimeMid.excess_nonneg _) (χ.norm_le_one _)

theorem good_eventually (g : PrimeMid.GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Good X (scale K X) := by
  obtain ⟨C,hc,h⟩ := psi_twist g
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨18*C+9,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 6,l.eventually_ge_atTop 1] with X hx hl
  have u : 1 ≤ Real.log X := hl
  have x : (6:ℝ) ≤ X := by exact_mod_cast hx
  have xs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have ls : Real.log X ≤ Real.log X ^ 2 := le_self_pow₀ u (by decide)
  have b : Real.log X ≤ scale (18*C+9) X := by
    exact ls.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
      (by linarith) xs))
  refine ⟨hx,u,b,?_⟩
  intro q _ hq χ m hm
  by_cases z : 2 ≤ m
  · have y : (q:ℝ) ≤ X := by exact_mod_cast hq
    have v : (m:ℝ) ≤ 3*X := by exact_mod_cast hm
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    have m1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have lg : 0 ≤ Real.log (2*(q:ℝ)*m) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) q1) m1)
    have lg' : Real.log (2*(q:ℝ)*m) ≤ 3*Real.log X := by
      rw [show (3:ℝ)*Real.log X = Real.log ((X:ℝ)^3) by rw [Real.log_pow];norm_num]
      apply Real.log_le_log (by positivity)
      calc
        _ ≤ 2*(X:ℝ)*(3*X) := by gcongr
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right x (sq_nonneg (X:ℝ))]
    have rt : Real.sqrt (3*(X:ℝ)) ≤ 2*Real.sqrt X := by
      rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
      linarith
    have lg3 : Real.log (3*(X:ℝ)) ≤ 2*Real.log X := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith only [Real.log_le_log (show (0:ℝ)<3 by norm_num) (show (3:ℝ) ≤ X by linarith)]
    have l3 : 0 ≤ Real.log (3*(X:ℝ)) := Real.log_nonneg (by linarith)
    have rem := remove_powers χ (by omega : 1 ≤ X) hm
    push_cast at rem
    have a := (norm_sub_le_norm_sub_add_norm_sub (twist χ m)
      (twistedVonMangoldt χ m - principalMainTerm χ m) 0)
    rw [sub_zero,sub_zero] at a
    apply (a.trans (add_le_add rem (h q χ m z))).trans
    have rm := (Real.sqrt_le_sqrt v).trans rt
    calc
      _ ≤ 2*(2*Real.sqrt X)*(2*Real.log X) + C*(2*Real.sqrt X)*(3*Real.log X)^2 := by gcongr
      _ ≤ _ := by unfold scale;linarith only [mul_le_mul_of_nonneg_left ls (Real.sqrt_nonneg X),
                      mul_nonneg (Real.sqrt_nonneg X) (sq_nonneg (Real.log X))]
  · have r : m=0 ∨ m=1 := by omega
    rcases r with rfl|rfl
    · simp [twist,w,principalMainTerm];linarith only [b,u]
    · apply le_trans _ (u.trans b)
      by_cases k : χ=1 <;> simp [twist,w,principalMainTerm,k,sum_range_succ]

end SparseMid
end

noncomputable section
open Finset Filter PrimeMid GoldbachProgression
open scoped Classical ComplexConjugate
namespace SparseMid
variable {X q m a V R : ℕ} {B : ℝ}

theorem matrix_energy {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ) (f : ι → ℂ)
    (U : ι → κ → ℂ) (c : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∑ a ∈ t, U i a * conj (U j a) =
      if i=j then (c:ℂ) else 0) :
    ∑ a ∈ t, ‖∑ i ∈ s, f i * U i a‖^2 = c * ∑ i ∈ s, ‖f i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj']
  simp only [map_sum, map_mul,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [Finset.mul_sum]
  rw [sum_comm]
  have b (j) (hj : j ∈ s) :
      ∑ a ∈ t, f i * U i a * (conj (f j) * conj (U j a)) =
        f i * conj (f j) * (if i=j then (c:ℂ) else 0) := by
    rw [←h i hi j hj,Finset.mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  rw [sum_eq_single_of_mem i hi]
  · rw [b _ hi,ite_eq_left rfl,mul_comm]
  · intro j hj hn
    rw [b _ hj,ite_eq_right hn.symm,mul_zero]

def mass (q m r : ℕ) := ∑ k ∈ (range (m+1)).filter (fun k => k%q=r), w k
def delta (q m r : ℕ) := mass q m r - if r.Coprime q then (m:ℝ)/q.totient else 0
def phase (q r a : ℕ) := abelE ((r:ℝ)*a/q)
def S (q m a : ℕ) := ∑ r ∈ range q, (delta q m r:ℂ)*phase q r a

theorem fiber (hq : 1 ≤ q) (m : ℕ) (f : ℕ → ℂ) :
    ∑ r ∈ range q, (mass q m r:ℂ)*f r =
    ∑ k ∈ range (m+1), (w k:ℂ)*f (k%q) := by
  symm
  rw [← sum_fiberwise_of_maps_to (s := range (m+1)) (t := range q)
    (g := fun k => k%q) (fun k _ => mem_range.mpr (Nat.mod_lt k hq))]
  apply sum_congr rfl
  intro r _
  rw [mass,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2])

theorem unit_sum (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (m : ℕ) :
    (∑ r ∈ (range q).filter (fun r => r.Coprime q), (delta q m r:ℂ)*χ (r:ZMod q)) =
      twist χ m := by
  have eq : (∑ r ∈ range q, χ (r:ZMod q)) = ∑ x : ZMod q, χ x := by
    exact sum_bij' (fun n _ => (n:ZMod q)) (fun x _ => x.val)
      (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt)
      (fun n h => ZMod.val_natCast_of_lt (mem_range.mp h))
      (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
  have z : (∑ r ∈ range q, ((m:ℂ)/q.totient)*χ (r:ZMod q)) = principalMainTerm χ m := by
    rw [←mul_sum,eq]
    by_cases c : χ=1
    · rw [c,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient,
        div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne')]
      simp [principalMainTerm]
    · rw [MulChar.sum_eq_zero_of_ne_one c];simp [principalMainTerm,c]
  calc
    _ = ∑ r ∈ range q, ((mass q m r:ℂ)-(m:ℂ)/q.totient)*χ (r:ZMod q) := by
      rw [sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases u : r.Coprime q
      · rw [ite_eq_left u,delta,ite_eq_left u];push_cast;rfl
      · rw [ite_eq_right u,MulCharClass.map_nonunit χ (mt (ZMod.isUnit_iff_coprime r q).mp u),mul_zero]
    _ = _ := by
      simp only [sub_mul,sum_sub_distrib,z,twist]
      rw [fiber (NeZero.pos q) m (fun r => χ (r:ZMod q))]
      exact congrArg (· - principalMainTerm χ m)
        (sum_congr rfl (fun k _ => by rw [ZMod.natCast_mod,mul_comm]))

theorem unit_energy (u : Good X B) (hq : 1≤q) (hqx : q≤X) (hm : m≤3*X) :
    ∑ r ∈ (range q).filter (fun r => r.Coprime q), ‖(delta q m r:ℂ)‖^2 ≤ B^2 := by
  let _ : NeZero q := ⟨by omega⟩
  let s := (range q).filter (fun r => r.Coprime q)
  let U := fun (r : ℕ) (χ : DirichletCharacter ℂ q) => χ (r:ZMod q)
  have h : ∀ i ∈ s, ∀ j ∈ s, ∑ χ, U i χ * conj (U j χ) =
      if i=j then ((q.totient:ℝ):ℂ) else 0 := by
    intro i hi j hj
    have b := ConditionalGoldbach.full_character_orthogonality (i:ZMod q) (j:ZMod q)
      ((ZMod.isUnit_iff_coprime j q).mpr (mem_filter.mp hj).2)
    have e : (i:ZMod q) = j ↔ i=j := by
      refine ⟨fun d => ?_,fun d => by rw [d]⟩
      have t := congrArg ZMod.val d
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] at t
    simpa only [U, e,Complex.ofReal_natCast] using b
  have eq := matrix_energy s univ (fun r => (delta q m r:ℂ)) U (q.totient:ℝ) h
  have t : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply le_of_mul_le_mul_left _ t
  rw [←eq]
  have c : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, B^2 := by
      apply sum_le_sum
      intro χ _
      dsimp [s,U]
      rw [unit_sum];exact pow_le_pow_left₀ (norm_nonneg _) (u.2.2.2 q hqx χ m hm) _
    _ = _ := by rw [sum_const,card_univ,c,nsmul_eq_mul]

theorem add_ortho (hq : 1≤q) (i j : ℕ) (hi : i<q) (hj : j<q) :
    ∑ a ∈ range q, phase q i a * conj (phase q j a) =
    if i=j then ((q:ℝ):ℂ) else 0 := by
  have one (r a : ℕ) : phase q r a * conj (phase q r a) = 1 := by
    rw [Complex.mul_conj',phase,class_split_aux_norm_abelE];norm_num
  have base (r s : ℕ) (h : s<r) (hr : r<q) :
      ∑ a ∈ range q, phase q r a * conj (phase q s a) = 0 := by
    have hn : ¬ q ∣ r-s := fun d => by have := Nat.le_of_dvd (show 0<r-s by omega) d;omega
    have b := class_split_aux_complete_phase_sum q (r-s) hq
    rw [ite_eq_right hn] at b
    apply Eq.trans _ b
    refine sum_congr rfl fun a _ => ?_
    have e : phase q r a = abelE (((r-s:ℕ):ℝ)*a/q)*phase q s a := by
      unfold phase
      rw [←class_split_aux_abelE_add,Nat.cast_sub h.le];congr 1;ring
    rw [e,mul_assoc,one,mul_one]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right h.ne,←map_zero (starRingEnd ℂ),←base j i h hj,map_sum]
    exact sum_congr rfl fun a _ => by rw [map_mul,Complex.conj_conj,mul_comm]
  · simp [one]
  · rw [ite_eq_right h.ne'];exact base i j h hi

theorem rationals (u : Good X B) (hq : 1≤q) (hqx : q≤X) (hm : m≤3*X) :
    ∑ a ∈ range q, ‖S q m a‖^2 ≤ 2*(q:ℝ)*B^2 := by
  unfold S
  rw [matrix_energy (range q) (range q) (fun r => (delta q m r:ℂ)) (phase q) (q:ℝ)
    (fun i hi j hj => add_ortho hq i j (mem_range.mp hi) (mem_range.mp hj))]
  rw [←sum_filter_add_sum_filter_not (range q) (fun r => r.Coprime q)]
  have h : (∑ r ∈ (range q).filter (fun r => ¬r.Coprime q), mass q m r) ≤ B :=
    (noncoprime_weight m q hq).trans
      ((Real.log_le_log (by positivity) (by exact_mod_cast hqx)).trans u.2.2.1)
  have n (r : ℕ) : 0 ≤ mass q m r := sum_nonneg fun k _ => class_split_aux_w_nonneg k
  have h' : (∑ r ∈ (range q).filter (fun r => ¬r.Coprime q), ‖(delta q m r:ℂ)‖^2) ≤ B^2 := by
    apply le_trans _ (pow_le_pow_left₀ (sum_nonneg (fun r _ => n r)) h 2)
    rw [sq (∑ r ∈ _, mass q m r),sum_mul]
    refine sum_le_sum fun r hr => ?_
    rw [delta,ite_eq_right (mem_filter.mp hr).2,sub_zero,Complex.norm_real,Real.norm_of_nonneg (n r),sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => n i) hr) (n r)
  calc
    _ ≤ (q:ℝ)*(B^2+B^2) := mul_le_mul_of_nonneg_left
      (add_le_add (unit_energy u hq hqx hm) h') (Nat.cast_nonneg q)
    _ = _ := by ring
end SparseMid
end

noncomputable section
open Finset Filter PrimeMid GoldbachProgression
open scoped Classical ComplexConjugate
namespace SparseMid
variable {X q m a V R : ℕ} {B : ℝ}

def coeff (q : ℕ) : ℂ := (ArithmeticFunction.moebius q:ℂ) / q.totient
def d (q a k : ℕ) := (w k:ℂ)*phase q k a - coeff q

theorem prefix_eq (hq : 1 ≤ q) (ha : a.Coprime q) (m : ℕ) :
    ∑ k ∈ Icc 1 m, d q a k = S q m (a%q) := by
  have eq : S q m (a%q) = S q m a := by
    exact sum_congr rfl fun i _ => by
      unfold phase
      rw [mul_comm (i:ℝ),mul_comm (i:ℝ) (a:ℝ),←class_split_aux_phase_mod a q i hq]
  have main :
      (∑ r ∈ range q, ((if r.Coprime q then (m:ℝ)/q.totient else 0:ℝ):ℂ)*phase q r a) =
      (m:ℂ)*coeff q := by
    calc
      _ = ((m:ℂ)/q.totient)* ∑ r ∈ (range q).filter (fun r => r.Coprime q),phase q r a := by
        rw [mul_sum,sum_filter]
        refine sum_congr rfl fun r _ => ?_
        by_cases t : r.Coprime q
        · rw [ite_eq_left t,ite_eq_left t];push_cast;rfl
        · rw [ite_eq_right t,ite_eq_right t,Complex.ofReal_zero,zero_mul]
      _ = _ := by unfold phase coeff;rw [class_split_aux_ramanujan q a hq ha];ring
  rw [eq,S]
  simp only [delta,Complex.ofReal_sub,d,sub_mul,sum_sub_distrib,main]
  rw [fiber hq m (fun r => phase q r a),sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  refine congrArg (· - ((m:ℂ)*coeff q)) ?_
  have e : range (m+1) = insert 0 (Icc 1 m) := by ext i;simp;omega
  rw [e,sum_insert (by simp)]
  simp only [w,Nat.not_prime_zero,ite_false,Complex.ofReal_zero,zero_mul,zero_add]
  exact sum_congr rfl fun k _ => by unfold phase; rw [class_split_aux_phase_mod k q a hq]

def amp (X q a : ℕ) (t : ℝ) :=
  ∑ m ∈ range (3*X), S q m a * e ((m:ℝ)*(t-(a:ℝ)/q))

theorem amp_at (hq : 1 ≤ q) (a X : ℕ) (β : ℝ) :
    amp X q (a%q) ((a:ℝ)/q+β) =
    ∑ m ∈ range (3*X), S q m (a%q)*abelE ((m:ℝ)*β) := by
  refine sum_congr rfl fun i _ => ?_
  have eq (r : ℕ) : abelE ((i:ℝ)*(((a:ℝ)/q+β) - (r:ℝ)/q)) *
      abelE ((r:ℝ)*i/q) = abelE ((a:ℝ)*i/q)*abelE ((i:ℝ)*β) := by
    rw [←class_split_aux_abelE_add,←class_split_aux_abelE_add];congr 1;ring
  have b := eq (a%q)
  rw [←class_split_aux_phase_mod a q i hq,mul_comm (abelE ((a:ℝ)*i/q))] at b
  have nz : abelE ((a:ℝ)*i/q) ≠ 0 := Complex.exp_ne_zero _
  exact congrArg (S q i (a%q) * ·) (mul_right_cancel₀ nz b)

theorem abel (hq : 1 ≤ q) (ha : a.Coprime q) (X : ℕ) (β : ℝ) :
    ft X w ((a:ℝ)/q+β) - resonance X q β =
      S q (3*X) (a%q)*abelE (((3*X:ℕ):ℝ)*β) -
      (abelE β-1)*amp X q (a%q) ((a:ℝ)/q+β) := by
  have u := abel_class_aux_summation (d q a) (fun m => abelE ((m:ℝ)*β)) (3*X)
  simp_rw [prefix_eq hq ha] at u
  refine Eq.trans ?_ (u.trans ?_)
  · rw [ft,resonance,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    change (w k:ℂ)*abelE ((k:ℝ)*(a/q+β)) - coeff q*abelE ((k:ℝ)*β) =
      ((w k:ℂ)*abelE ((k:ℝ)*a/q)-coeff q)*abelE ((k:ℝ)*β)
    rw [mul_add,←mul_div_assoc,class_split_aux_abelE_add];ring
  · rw [amp_at hq,mul_sum]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,class_split_aux_abelE_add];ring

def W (X V : ℕ) (t : ℝ) :=
  ∑ q ∈ Icc 1 V, (2*Real.pi/((q:ℝ)*V))^2 * ∑ a ∈ range q, ‖amp X q a t‖^2

theorem W_nn (X V : ℕ) (t : ℝ) : 0 ≤ W X V t :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem at_arc {β : ℝ} (u : Good X B) (hq : 1≤q) (hy : q≤V) (hx : V≤X)
    (ha : a.Coprime q) (hb : |β| ≤ 1/((q:ℝ)*V)) :
    ‖ft X w ((a:ℝ)/q+β) - resonance X q β‖ ≤
    2*Real.sqrt V*B + Real.sqrt (W X V ((a:ℝ)/q+β)) := by
  let t := (a:ℝ)/q+β
  have hB : 0 ≤ B := le_trans zero_le_one (u.2.1.trans u.2.2.1)
  have hmem := mem_range.mpr (Nat.mod_lt a hq)
  rw [abel hq ha]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,class_split_aux_norm_abelE,mul_one,norm_mul]
  apply add_le_add
  · rw [←Real.sqrt_sq (norm_nonneg _),Real.sqrt_le_left (by positivity),mul_pow,mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    apply (single_le_sum (f:=fun i => ‖S q (3*X) i‖^2) (fun _ _ => sq_nonneg _) hmem).trans
    apply (rationals u hq (hy.trans hx) le_rfl).trans
    gcongr;linarith only [Nat.cast_le (α:=ℝ) |>.mpr hy,Nat.cast_nonneg (α:=ℝ) q]
  · have hEsub : ‖abelE β - 1‖ ≤ 2 * Real.pi * |β| := by
      have h2 : abelE β - 1
          = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1 := by
        rw [abelE, mul_comm]
      have h3 : |2 * Real.pi * β| = 2 * Real.pi * |β| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      calc ‖abelE β - 1‖
          = ‖Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1‖ := by rw [h2]
        _ ≤ ‖(2 * Real.pi * β : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = 2 * Real.pi * |β| := by rw [Real.norm_eq_abs, h3]
    have h : ‖abelE β - 1‖ ≤ 2*Real.pi/((q:ℝ)*V) := by
      apply hEsub.trans
      rw [div_eq_mul_one_div (2*Real.pi)]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    apply le_trans _ (single_le_sum (f:=fun i : ℕ => (2*Real.pi/((i:ℝ)*V))^2 *
      ∑ b ∈ range i, ‖amp X i b t‖^2) (fun _ _ => mul_nonneg (sq_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _)) (mem_Icc.mpr ⟨hq,hy⟩))
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (single_le_sum (f:=fun b : ℕ => ‖amp X q b t‖^2) (fun _ _ => sq_nonneg _) hmem) (sq_nonneg _) (sq_nonneg _)

end SparseMid
end

noncomputable section
open Finset Filter PrimeMid GoldbachProgression
open scoped Classical ComplexConjugate
namespace SparseMid
variable {X q m a V R : ℕ} {B : ℝ}

open PrimeWindow MeasureTheory

theorem poly_cont (m : ℕ) (f : ℕ → ℝ) : Continuous (poly m f) := by
  unfold poly e;fun_prop

theorem amp_cont (X q a : ℕ) : Continuous (amp X q a) := by
  unfold amp e;fun_prop

theorem W_cont (X V : ℕ) : Continuous (W X V) := by
  unfold W amp e;fun_prop

theorem integr_energy (n : ℕ) (f : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, ‖∑ m ∈ range (n+1), f m * e ((m:ℝ)*t)‖^2) ≤
    2*∑ i ∈ range (n+1), ‖f i‖^2 := by
  let r (i : ℕ) := (f i).re
  let s (i : ℕ) := (f i).im
  have a (t : ℝ) : ∑ m ∈ range (n+1), f m * e ((m:ℝ)*t) =
      poly n r t + Complex.I * poly n s t := by
    rw [poly,poly,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = ((r i:ℂ) + (s i:ℂ)*Complex.I)*e ((i:ℝ)*t) := by rw [Complex.re_add_im]
      _ = _ := by ring
  simp_rw [a]
  have cr : Continuous (fun t => ‖poly n r t‖^2) := (poly_cont n r).norm.pow 2
  have cs : Continuous (fun t => ‖poly n s t‖^2) := (poly_cont n s).norm.pow 2
  apply le_trans (b := ∫ t in (0:ℝ)..1, 2*(‖poly n r t‖^2+‖poly n s t‖^2))
  · refine intervalIntegral.integral_mono_on zero_le_one
      (((poly_cont n r).add (continuous_const.mul (poly_cont n s))).norm.pow 2
        |>.intervalIntegrable _ _) ((continuous_const.mul (cr.add cs)).intervalIntegrable _ _) ?_
    intro t _
    have h := norm_add_le (poly n r t) (Complex.I * poly n s t)
    rw [norm_mul,Complex.norm_I,one_mul] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith only [sq_nonneg (‖poly n r t‖-‖poly n s t‖)])
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        (cr.intervalIntegrable _ _) (cs.intervalIntegrable _ _),parseval,parseval,
        ←sum_add_distrib]
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun i _ => by rw [Complex.sq_norm,Complex.normSq_apply];unfold r s;ring

theorem amp_energy (hx : 0<X) (q a : ℕ) :
    (∫ t in (0:ℝ)..1, ‖amp X q a t‖^2) ≤ 2*∑ m ∈ range (3*X), ‖S q m a‖^2 := by
  let f (m : ℕ) := S q m a * e (-((m:ℝ)*(a/q:ℝ)))
  have t := integr_energy (3*X-1) f
  rw [show 3*X-1+1=3*X by omega] at t
  have n (m : ℕ) : ‖f m‖ = ‖S q m a‖ := by
    unfold f;rw [norm_mul,show ∀ x, ‖e x‖=1 from class_split_aux_norm_abelE,mul_one]
  have z (t : ℝ) : amp X q a t = ∑ m ∈ range (3*X), f m * e ((m:ℝ)*t) := by
    refine sum_congr rfl fun m _ => ?_
    unfold f
    rw [mul_assoc,←show ∀ x y, e (x+y) = e x * e y from class_split_aux_abelE_add]
    congr 2;ring
  simp_rw [n] at t
  simp_rw [z]
  exact t

theorem W_integral (u : Good X B) (hy : 1≤V) (hx : V≤X) :
    (∫ t in (0:ℝ)..1, W X V t) ≤
     (2*Real.pi)^2*12*X*B^2/(V:ℝ)^2 * (1+Real.log V) := by
  have h : 0<X := by omega
  have e (q : ℕ) : Continuous (fun t => ∑ a ∈ range q, ‖amp X q a t‖^2) :=
    continuous_finsetSum _ fun a _ => (amp_cont X q a).norm.pow 2
  unfold W
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro q _;exact (continuous_const.mul (e q)).intervalIntegrable _ _
  have l : (∑ q ∈ Icc 1 V, (q:ℝ)⁻¹) ≤ 1+Real.log V := by
    simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log V
  apply le_trans _ (mul_le_mul_of_nonneg_left l (by positivity :
    0 ≤ (2*Real.pi)^2*12*X*B^2/(V:ℝ)^2))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨ql,qu⟩ := mem_Icc.mp hq
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  swap
  · intro a _; exact ((amp_cont X q a).norm.pow 2).intervalIntegrable _ _
  have b : (∑ a ∈ range q, ∫ t in (0:ℝ)..1, ‖amp X q a t‖^2) ≤ 2*∑ m ∈ range (3*X),
      2*(q:ℝ)*B^2 := by
    apply (sum_le_sum fun a _ => amp_energy h q a).trans
    rw [←mul_sum,sum_comm]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun m hm =>
      rationals u ql (qu.trans hx) (mem_range.mp hm).le) (by norm_num)
  apply (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  field_simp
  ring

end SparseMid
end
