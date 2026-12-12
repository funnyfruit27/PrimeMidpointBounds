import Midpoint.Foundations

/-! The central mass, parity trace and mixed character correlations. -/

noncomputable section
open Finset Filter ConditionalGoldbach
namespace LiLiuWindowMassNote

def k (N : ℕ) : ℕ := max 1 ⌊(Real.log N)^2⌋₊

def twin (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1

def sigma (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, twin p) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2))

def rho (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1-u))) else 0

def mass : ℝ := ∫ u : ℝ, rho u ^ 2

def theta (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

def centralMass (N : ℕ) : ℝ :=
  (∑ m ∈ (Ico 1 N).filter (fun m : ℕ => (m : ℝ)/N ∈ Set.Icc (3/8:ℝ) (5/8)),
    theta m * theta (N-m)) / N

end LiLiuWindowMassNote

open LiLiuWindowMassNote (theta centralMass sigma mass k)
namespace LiLiuCentralCorrelation

def centralTarget (N : ℕ) : ℝ := mass * sigma N / (32 * (k N : ℝ))

def lo (N : ℕ) := 3*N/8
def hi (N : ℕ) := 5*N/8
def band (N : ℕ) := Ioc (lo N) (hi N)
def reduced (N d : ℕ) := (band N).filter (fun p => p.Coprime d)
def singleMass (N d : ℕ) : ℝ := ∑ p ∈ reduced N d, theta p
def amplitude {d : ℕ} (N : ℕ) (χ : Character d) : ℂ :=
  ∑ p ∈ reduced N d, (theta p : ℂ)*χ p
def pairSum (N d : ℕ) : ℝ :=
  ∑ p ∈ reduced N d, ∑ q ∈ reduced N d,
    if d ∣ p+q then theta p*theta q else 0

theorem mem_band {N p : ℕ} : p ∈ band N ↔ 3*N < 8*p ∧ 8*p ≤ 5*N := by
  simp only [band,lo,hi,mem_Ioc]
  omega

theorem theta_nonneg (n : ℕ) : 0 ≤ theta n := by
  unfold theta
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · rfl

theorem singleMass_nonneg (N d : ℕ) : 0 ≤ singleMass N d :=
  sum_nonneg (fun _ _ => theta_nonneg _)

theorem amplitude_one (N d : ℕ) : amplitude N (1 : Character d) = (singleMass N d : ℂ) := by
  simp only [amplitude,singleMass,Complex.ofReal_sum]
  apply sum_congr rfl
  intro p hp
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p d).mpr (mem_filter.mp hp).2),mul_one]

/-- For N=2d, every pair in the band passing the congruence has sum exactly N. -/
theorem half_exact {d p q : ℕ} (hp : p ∈ band (2*d)) (hq : q ∈ band (2*d)) :
    d ∣ p+q ↔ p+q=2*d := by
  obtain ⟨pl,pu⟩ := mem_band.mp hp
  obtain ⟨ql,qu⟩ := mem_band.mp hq
  constructor
  · rintro ⟨j,hj⟩
    have jl : 1 < j := by
      by_contra! h
      have b := Nat.mul_le_mul_left d h
      omega
    have ju : j < 3 := by
      by_contra! h
      have b := Nat.mul_le_mul_left d h
      omega
    have : j=2 := by omega
    rw [hj,this,Nat.mul_comm]
  · rintro h
    rw [h]
    exact dvd_mul_left ..

/-- Discarding the left endpoint and nonunits can only decrease true mass. -/
theorem half_le_central {d : ℕ} (hd : 0<d) :
    pairSum (2*d) d ≤ centralMass (2*d)*(2*d:ℕ) := by
  classical
  let N := 2*d
  have hn : 0<N := by dsimp [N]; omega
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  let C := (Ico 1 N).filter (fun p : ℕ => (p:ℝ)/N ∈ Set.Icc (3/8:ℝ) (5/8))
  have inc : reduced N d ⊆ C := by
    intro p h
    obtain ⟨a,b⟩ := mem_band.mp (mem_filter.mp h).1
    have ar : (3:ℝ)*N < 8*p := by exact_mod_cast a
    have br : (8:ℝ)*p ≤ 5*N := by exact_mod_cast b
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
      (le_div_iff₀ nr).mpr (by linarith),(div_le_iff₀ nr).mpr (by linarith)⟩
  have term (p : ℕ) (hp : p ∈ reduced N d) :
      (∑ q ∈ reduced N d, if d ∣ p+q then theta p*theta q else 0) ≤ theta p*theta (N-p) := by
    calc _ = ∑ q ∈ reduced N d, if N-p=q then theta p*theta q else 0 := by
               apply sum_congr rfl
               intro q hq
               have hpN := (mem_Ico.mp (mem_filter.mp (inc hp)).1).2
               have iff : d ∣ p+q ↔ N-p=q :=
                 (half_exact (mem_filter.mp hp).1 (mem_filter.mp hq).1).trans (by change (p+q=N) ↔ _; omega)
               simp only [iff]
         _ ≤ _ := by
               classical
               rw [sum_ite_eq]
               split_ifs <;> simp_all only [le_refl,mul_nonneg (theta_nonneg _) (theta_nonneg _)]
  change pairSum N d ≤ centralMass N*N
  rw [centralMass,div_mul_cancel₀ _ nr.ne']
  exact (sum_le_sum term).trans (sum_le_sum_of_subset_of_nonneg inc
    (fun i _ _ => mul_nonneg (theta_nonneg _) (theta_nonneg _)))

open Complex
open scoped ComplexConjugate

def signedEnergy {d : ℕ} (N : ℕ) (χ : Character d) : ℝ :=
  (χ (-1)).re * ‖amplitude N χ‖^2

/-- Excess of odd energy over the nonprincipal even energy. -/
def excess (N d : ℕ) [NeZero d] : ℝ :=
  -(∑ χ ∈ (univ : Finset (Character d)).erase 1, signedEnergy N χ)

private theorem kernel {d p q : ℕ} [NeZero d] (hq : q.Coprime d) :
    (∑ χ : Character d, χ (-1)*χ p*conj (χ q)) =
      if d ∣ p+q then (d.totient:ℂ) else 0 := by
  have h : -(p:ZMod d)=(q:ZMod d) ↔ d ∣ p+q := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add]
    constructor <;> intro eq <;> linear_combination -eq
  simp_rw [←map_mul,neg_one_mul]
  rw [full_character_orthogonality _ _ ((ZMod.isUnit_iff_coprime _ _).mpr hq)]
  simp only [h]

private theorem expand {N d : ℕ} (χ : Character d) :
    χ (-1)*(amplitude N χ * conj (amplitude N χ)) =
      ∑ p ∈ reduced N d, ∑ q ∈ reduced N d,
        ((theta p*theta q:ℝ):ℂ)*(χ (-1)*χ p*conj (χ q)) := by
  simp only [amplitude,map_sum,map_mul,conj_ofReal,Complex.ofReal_mul]
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  ring

theorem reflection_trace (N d : ℕ) [NeZero d] :
    (∑ χ : Character d, signedEnergy N χ) = (d.totient:ℝ)*pairSum N d := by
  classical
  have eq : (∑ χ : Character d, χ (-1)*(amplitude N χ*conj (amplitude N χ))) =
      (d.totient:ℂ)*(pairSum N d:ℂ) := by
    simp_rw [expand]
    rw [sum_comm]
    simp only [pairSum,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [←mul_sum,kernel (mem_filter.mp hq).2]
    split_ifs <;> push_cast <;> ring
  have r := congrArg Complex.re eq
  simpa only [Complex.re_sum,Complex.mul_conj,←Complex.sq_norm,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.natCast_re,Complex.natCast_im,zero_mul, signedEnergy] using r

theorem trace_principal (N d : ℕ) [NeZero d] :
    (d.totient:ℝ)*pairSum N d = singleMass N d ^ 2-excess N d := by
  rw [←reflection_trace,←sum_erase_add _ _ (mem_univ (1:Character d)),excess]
  have h : signedEnergy N (1:Character d) = singleMass N d ^ 2 := by
    rw [signedEnergy,amplitude_one,MulChar.one_apply (by simp),Complex.one_re,one_mul,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [h]
  ring

private theorem distinct_band {N d p q : ℕ} (eq : N = 2*d)
    (hp : p ∈ reduced N d) (hq : q ∈ reduced N d) :
    ((p : ZMod d) = (q : ZMod d)) ↔ p = q := by
  rw [ZMod.natCast_eq_natCast_iff]
  obtain ⟨pl,pu⟩ := mem_band.mp (mem_filter.mp hp).1
  obtain ⟨ql,qu⟩ := mem_band.mp (mem_filter.mp hq).1
  constructor
  · intro h
    rcases le_total p q with le | le
    · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' le).mp h) (by omega)
      omega
    · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' le).mp h.symm) (by omega)
      omega
  · rintro rfl
    rfl

open Classical in
def oddPart {d : ℕ} (S : Finset (Character d)) : Finset (Character d) :=
  S.filter (fun χ => χ (-1) = -1)

def transform {d : ℕ} (N : ℕ) (f : ℕ → ℝ) (χ : Character d) : ℂ :=
  ∑ n ∈ reduced N d, (f n : ℂ)*χ n

def weightedDiagonal (N d : ℕ) (f : ℕ → ℝ) : ℝ :=
  (d.totient:ℝ)*(∑ n ∈ reduced N d, (f n)^2)

def weightedReflection (N d : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ reduced N d, ∑ m ∈ reduced N d,
    if d ∣ n+m then f n*f m else 0

private theorem transform_norm (f : ℕ → ℝ) {N d : ℕ} (χ : Character d) :
    transform N f χ * conj (transform N f χ) =
      ∑ p ∈ reduced N d, ∑ q ∈ reduced N d,
        ((f p*f q:ℝ):ℂ)*(χ p*conj (χ q)) := by
  simp only [transform,map_sum,map_mul,conj_ofReal,Complex.ofReal_mul]
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  ring

/- There are no nontrivial positive congruences between band indices at N/2. -/
theorem transform_parseval (f : ℕ → ℝ) {N d : ℕ} [NeZero d] (eq : N=2*d) :
    (∑ χ : Character d, ‖transform N f χ‖^2) = weightedDiagonal N d f := by
  classical
  have eqn : (∑ χ : Character d, transform N f χ*conj (transform N f χ)) =
      (weightedDiagonal N d f:ℂ) := by
    simp_rw [transform_norm]
    rw [sum_comm]
    simp only [weightedDiagonal,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [sum_comm]
    have term (q : ℕ) (hq : q ∈ reduced N d) :
        (∑ χ : Character d, (f p:ℂ)*f q*(χ p*conj (χ q))) =
          if p=q then ((d.totient:ℝ):ℂ)*((f p^2:ℝ):ℂ) else 0 := by
      rw [←mul_sum,full_character_orthogonality _ _
        ((ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp hq).2)]
      simp only [distinct_band eq hp hq]
      split_ifs with h
      · subst q
        push_cast
        ring
      · simp
    rw [sum_congr rfl term,sum_ite_eq,ite_eq_left hp]
  have r := congrArg Complex.re eqn
  simpa only [Complex.re_sum,Complex.mul_conj,←Complex.sq_norm,Complex.ofReal_re] using r

private theorem transform_expand (f : ℕ → ℝ) {N d : ℕ} (χ : Character d) :
    χ (-1)*(transform N f χ * conj (transform N f χ)) =
      ∑ p ∈ reduced N d, ∑ q ∈ reduced N d,
        ((f p*f q:ℝ):ℂ)*(χ (-1)*χ p*conj (χ q)) := by
  simp only [transform,map_sum,map_mul,conj_ofReal,Complex.ofReal_mul]
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  ring

theorem transform_trace (f : ℕ → ℝ) (N d : ℕ) [NeZero d] :
    (∑ χ : Character d, (χ (-1)).re * ‖transform N f χ‖^2) = (d.totient:ℝ)*weightedReflection N d f := by
  classical
  have eq : (∑ χ : Character d, χ (-1)*(transform N f χ*conj (transform N f χ))) =
      (d.totient:ℂ)*(weightedReflection N d f:ℂ) := by
    simp_rw [transform_expand]
    rw [sum_comm]
    simp only [weightedReflection,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [←mul_sum,kernel (mem_filter.mp hq).2]
    split_ifs <;> push_cast <;> ring
  have r := congrArg Complex.re eq
  simpa only [Complex.re_sum,Complex.mul_conj,←Complex.sq_norm,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.natCast_re,Complex.natCast_im,zero_mul] using r


theorem transform_odd_gap (f : ℕ → ℝ) {N d : ℕ} [NeZero d] (eq : N=2*d) :
    weightedDiagonal N d f -
      2 * (∑ η ∈ oddPart (univ : Finset (Character d)), ‖transform N f η‖^2) =
    (d.totient:ℝ)*weightedReflection N d f := by
  classical
  rw [←transform_parseval f eq,←transform_trace,oddPart,sum_filter,mul_sum,
    ←sum_sub_distrib]
  apply sum_congr rfl
  intro χ _
  rcases χ.even_or_odd with e | o
  · norm_num [(show χ (-1)=1 from e)]
  · norm_num [(show χ (-1) = -1 from o)]
    ring

open Classical in
def pairFamily {p : ℕ} [NeZero p] (η : Character p) :=
  ((univ : Finset (Character p)).erase 1).erase η⁻¹

def offset (N p : ℕ) := 2 * singleMass N p / (p.totient:ℝ)
def centered (N p n : ℕ) := theta n * (Real.log n - offset N p)

/-- Both orders of primitive even-odd pairs with prescribed odd ratio η. -/
def mixed {p : ℕ} [NeZero p] (N : ℕ) (η : Character p) : ℂ :=
  (∑ χ ∈ pairFamily η, amplitude N (χ*η) * conj (amplitude N χ)) / (p.totient:ℂ)

theorem prime_primitive {p : ℕ} [NeZero p] (hp : p.Prime) {χ : Character p} (hχ : χ ≠ 1) :
    χ.IsPrimitive := by
  exact ((Nat.dvd_prime hp).mp χ.conductor_dvd_level).resolve_left
    (fun h => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))

theorem paired_primitive {p : ℕ} [NeZero p] (hp : p.Prime) {η χ : Character p}
    (ho : η (-1) = -1) (h : χ ∈ pairFamily η) :
    χ.IsPrimitive ∧ (χ*η).IsPrimitive ∧ (χ*η) (-1) = -χ (-1) := by
  classical
  obtain ⟨ne,mem⟩ := mem_erase.mp h
  refine ⟨prime_primitive hp (ne_of_mem_erase mem),prime_primitive hp ?_,?_⟩
  · intro h'
    exact ne (eq_inv_of_mul_eq_one_left h')
  · rw [MulChar.mul_apply,ho,mul_neg_one]

theorem odd_nonprincipal {p : ℕ} {η : Character p} (ho : η (-1) = -1) : η ≠ 1 := by
  rintro rfl
  rw [MulChar.one_apply (by simp)] at ho
  norm_num at ho

theorem conjugate_inverse (f : ℕ → ℝ) {p : ℕ} (N : ℕ) (η : Character p) :
    conj (transform N f η⁻¹) = transform N f η := by
  simp only [transform, map_sum, map_mul, conj_ofReal]
  apply sum_congr rfl
  intro n _
  congr 1
  change star (η⁻¹ n) = _
  rw [MulChar.star_apply',inv_inv]

private theorem mix_expand (f : ℕ → ℝ) {N p : ℕ} (χ η : Character p) :
    transform N f (χ*η) * conj (transform N f χ) =
      ∑ n ∈ reduced N p, ∑ m ∈ reduced N p,
        ((f n*f m:ℝ):ℂ)*η n*(χ n*conj (χ m)) := by
  simp only [transform,map_sum,map_mul,conj_ofReal,Complex.ofReal_mul,MulChar.mul_apply]
  rw [sum_mul]
  apply sum_congr rfl
  intro n _
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  ring

theorem all_shifted (f : ℕ → ℝ) {N p : ℕ} [NeZero p] (eq : N=2*p) (η : Character p) :
    (∑ χ : Character p, transform N f (χ*η) * conj (transform N f χ)) =
      (p.totient:ℂ)*(∑ n ∈ reduced N p, (f n:ℂ)^2 * η n) := by
  classical
  simp_rw [mix_expand]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [sum_comm]
  have term (m : ℕ) (hm : m ∈ reduced N p) :
      (∑ χ : Character p, ((f n*f m:ℝ):ℂ)*η n*(χ n*conj (χ m))) =
        if n=m then (p.totient:ℂ)*((f n:ℂ)^2 * η n) else 0 := by
    rw [←mul_sum,full_character_orthogonality _ _
      ((ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp hm).2)]
    simp only [distinct_band eq hn hm]
    split_ifs with h
    · subst m
      push_cast
      ring
    · simp
  rw [sum_congr rfl term,sum_ite_eq,ite_eq_left hn]

theorem shifted_primitive (f : ℕ → ℝ) {N p : ℕ} [NeZero p] (eq : N=2*p)
    (massEq : transform N f (1:Character p) = (singleMass N p:ℂ))
    {η : Character p} (h : η ≠ 1) :
    (∑ χ ∈ pairFamily η, transform N f (χ*η) * conj (transform N f χ)) =
      (p.totient:ℂ)*(∑ n ∈ reduced N p, (f n:ℂ)^2 * η n) -
        2 * singleMass N p * transform N f η := by
  classical
  have e := all_shifted f eq η
  have h' : η⁻¹ ∈ (univ : Finset (Character p)).erase 1 := by simp [h]
  rw [←sum_erase_add _ _ (mem_univ (1:Character p)),←sum_erase_add _ _ h',
      inv_mul_cancel,one_mul,massEq,conjugate_inverse,conj_ofReal] at e
  unfold pairFamily
  linear_combination e

def modelMixed {p : ℕ} [NeZero p] (N : ℕ) (f : ℕ → ℝ) (η : Character p) : ℂ :=
  (∑ χ ∈ pairFamily η, transform N f (χ*η) * conj (transform N f χ)) / (p.totient:ℂ)

theorem model_mixed_formula {N p : ℕ} [NeZero p] (eq : N=2*p) (f : ℕ → ℝ)
    (massEq : transform N f (1:Character p) = (singleMass N p:ℂ))
    {η : Character p} (h : η ≠ 1) :
    modelMixed N f η =
      transform N (fun n => (f n)^2) η - (offset N p:ℂ) * transform N f η := by
  have pp : (p.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos p)).ne'
  rw [modelMixed,shifted_primitive f eq massEq h,div_eq_iff pp]
  simp only [transform,offset]
  push_cast
  field_simp

theorem mixed_eq {N p : ℕ} [NeZero p] (eq : N=2*p)
    {η : Character p} (h : η ≠ 1) :
    mixed N η = transform N (centered N p) η := by
  change modelMixed N theta η = _
  rw [model_mixed_formula eq theta (amplitude_one N p) h]
  simp only [transform,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  unfold centered theta
  split_ifs <;> push_cast <;> ring

/-- The deficit in the sum of squared primitive correlations. -/
def twistGap (N p : ℕ) [NeZero p] : ℝ :=
  weightedDiagonal N p (centered N p) -
  2 * (∑ η ∈ oddPart (univ : Finset (Character p)), ‖mixed N η‖^2)

theorem twist_gap_exact {N p : ℕ} [NeZero p] (eq : N=2*p) :
    twistGap N p = (p.totient:ℝ)*weightedReflection N p (centered N p) := by
  rw [twistGap,←transform_odd_gap _ eq]
  congr 2
  apply sum_congr rfl
  intro η hη
  rw [mixed_eq eq (odd_nonprincipal (mem_filter.mp hη).2)]

def width : ℝ := Real.log 4 + 5

theorem width_pos : 0 < width :=
  add_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem band_logs {N n : ℕ} (hn : 0 < N) (h : n ∈ band N) :
    Real.log N - Real.log 4 ≤ Real.log n ∧ Real.log n ≤ Real.log N := by
  obtain ⟨a,b⟩ := mem_band.mp h
  have pl : (N:ℝ) ≤ 4*n := by exact_mod_cast (show N ≤ 4*n by omega)
  have pu : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have pp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have l := Real.log_le_log (by exact_mod_cast hn) pl
  rw [Real.log_mul (by norm_num) pp.ne'] at l
  exact ⟨by linarith only [l],Real.log_le_log pp pu⟩

theorem offset_bounds {N p : ℕ} (hp : p.Prime) (eq : N=2*p) (big : 16 ≤ N)
    (cap : (singleMass N p)^2 ≤ (N:ℝ)^2) : 0 ≤ offset N p ∧ offset N p ≤ 5 := by
  have t : 0 < (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have nn := singleMass_nonneg N p
  have sub : (singleMass N p) ≤ N := by nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have a : 2*(N:ℝ) ≤ 5*p.totient := by
    exact_mod_cast (show 2*N ≤ 5*p.totient by rw [Nat.totient_prime hp]; omega)
  unfold offset
  exact ⟨by positivity,(div_le_iff₀ t).mpr (by linarith only [a,sub])⟩

theorem gap_bounds {N p : ℕ} [NeZero p] (hp : p.Prime) (eq : N=2*p)
    (big : 16 ≤ N) (cap : (singleMass N p)^2 ≤ (N:ℝ)^2) (lg : width ≤ Real.log N) :
    (Real.log N - width)^2 * (singleMass N p ^ 2 - excess N p) ≤ twistGap N p ∧
    twistGap N p ≤ (Real.log N)^2 * (singleMass N p ^ 2 - excess N p) := by
  obtain ⟨o,u⟩ := offset_bounds hp eq big cap
  have term (n : ℕ) (h : n ∈ reduced N p) :
      (Real.log N-width) * theta n ≤ centered N p n ∧
      centered N p n ≤ Real.log N * theta n := by
    obtain ⟨a,b⟩ := band_logs (by omega : 0 < N) (mem_filter.mp h).1
    rw [centered,mul_comm (theta n)]
    constructor <;> apply mul_le_mul_of_nonneg_right _ (theta_nonneg n)
    · unfold width
      linarith only [u,a]
    · linarith only [o,b]
  have nn (n : ℕ) (h : n ∈ reduced N p) : 0 ≤ centered N p n :=
    (mul_nonneg (sub_nonneg.mpr lg) (theta_nonneg n)).trans (term n h).1
  have ln := width_pos.le.trans lg
  rw [twist_gap_exact eq,←trace_principal,mul_left_comm _ (p.totient:ℝ),
    mul_left_comm ((Real.log N)^2) (p.totient:ℝ)]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _) <;>
    simp only [weightedReflection,pairSum,mul_sum] <;>
    apply sum_le_sum <;> intro n hn <;> apply sum_le_sum <;> intro m hm <;>
    split_ifs with h
  · rw [sq_mul_pair]
    exact mul_le_mul (term n hn).1 (term m hm).1
      (mul_nonneg (sub_nonneg.mpr lg) (theta_nonneg m)) (nn n hn)
  · simp
  · rw [sq_mul_pair]
    exact mul_le_mul (term n hn).2 (term m hm).2
      (nn m hm) (mul_nonneg ln (theta_nonneg n))
  · simp
where
  sq_mul_pair (x y z : ℝ) : x^2 * (y*z) = x*y*(x*z) := by ring

end LiLiuCentralCorrelation
end
