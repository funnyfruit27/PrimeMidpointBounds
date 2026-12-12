import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/-!
# The parameter choices for the prime-pair estimate

The Fourier estimates have largest exponent 23/24 before logarithmic losses.
The pair estimate uses the saving left at exponent 39/40, together with the
square-root saving from the cutoff in the large sieve bound.
-/

noncomputable section
namespace PrimeMid

open Filter Finset

theorem sum_four_le (D : ℕ) :
    (∑ d ∈ Q D, (4:ℝ)^d.primeFactors.card) ≤ (D:ℝ)^3 := by
  have hc : (Q D).card ≤ D := by
    have h := card_le_card (filter_subset Squarefree (Icc 1 D))
    simpa only [Q, Nat.card_Icc, Nat.add_sub_cancel] using h
  have hb (d : ℕ) (hd : d ∈ Q D) : (4:ℝ)^d.primeFactors.card ≤ (D:ℝ)^2 := by
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have h : 2^d.primeFactors.card ≤ D := calc
      2^d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ d.primeFactors, p :=
        prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ d := Nat.le_of_dvd hd1 d.prod_primeFactors_dvd
      _ ≤ D := hd2
    have h' : (2:ℝ)^d.primeFactors.card ≤ D := by exact_mod_cast h
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
    gcongr
  calc
    _ ≤ (Q D).card • ((D:ℝ)^2) := sum_le_card_nsmul _ _ _ hb
    _ = ((Q D).card:ℝ) * D^2 := nsmul_eq_mul _ _
    _ ≤ (D:ℝ) * D^2 := by gcongr
    _ = (D:ℝ)^3 := by ring

private theorem eventually_power (c : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, c ≤ (X:ℝ)^s :=
  ((tendsto_rpow_atTop hs).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop c)

private theorem eventually_log_power (c a : ℝ) (ha : 0 < a) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, c * Real.log (a * X)^k ≤ (X:ℝ)^s := by
  have ht : Tendsto (fun X : ℕ => a * (X:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  have hl := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).const_mul_left (a^s * c)).eventuallyLE
  filter_upwards [ht.eventually hl] with X h
  change ‖a^s * c * Real.log (a * (X:ℝ))^(k:ℝ)‖ ≤ ‖(a * (X:ℝ))^s‖ at h
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity : 0 ≤ (a * (X:ℝ))^s),
    Real.mul_rpow ha.le (by positivity), mul_assoc] at h
  exact le_of_mul_le_mul_left ((Real.le_norm_self _).trans h) (by positivity : 0 < a^s)

private theorem floor_bounds {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) :
    1 ≤ ⌊x^t⌋₊ ∧ x^t ≤ 2 * (⌊x^t⌋₊:ℝ) ∧ (⌊x^t⌋₊:ℝ) ≤ x^t := by
  have h : 1 ≤ ⌊x^t⌋₊ := Nat.floor_pos.mpr (Real.one_le_rpow hx ht)
  have h' : (1:ℝ) ≤ ⌊x^t⌋₊ := by exact_mod_cast h
  exact ⟨h, by linarith [Nat.lt_floor_add_one (x^t)], Nat.floor_le (by positivity)⟩

private theorem sqrt_lower {x y t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x^t ≤ 2*y) :
    x^(t/2) ≤ 2 * Real.sqrt y := by
  have he : x^(t/2) = Real.sqrt (x^t) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [he, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hy]
  linarith

private theorem radius_bounds {X : ℕ} (hx : (1:ℝ) ≤ X) :
    1 ≤ radius X ∧ (X:ℝ)^(1/12:ℝ) ≤ 2 * radius X ∧ (radius X:ℝ) ≤ (X:ℝ)^(1/12:ℝ) :=
  floor_bounds hx (by norm_num)

private theorem height_bounds {X : ℕ} (hx : (1:ℝ) ≤ X) :
    1 ≤ height X ∧ (X:ℝ)^(2/3:ℝ) ≤ 2 * height X ∧ (height X:ℝ) ≤ (X:ℝ)^(2/3:ℝ) :=
  floor_bounds hx (by norm_num)

theorem eventually_fourier_params :
    ∀ᶠ X : ℕ in atTop, 1 ≤ radius X ∧ 2*radius X ≤ height X ∧ height X ≤ X := by
  filter_upwards [eventually_ge_atTop 1, eventually_power 4 (by norm_num : (0:ℝ) < 7/12)]
    with X hX hg
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have xp : 0 < (X:ℝ) := by positivity
  obtain ⟨hR, _, hRu⟩ := radius_bounds hx
  obtain ⟨_, hYl, hYu⟩ := height_bounds hx
  have h1 : (4:ℝ) * radius X ≤ (X:ℝ)^(2/3:ℝ) := calc
    _ ≤ (X:ℝ)^(7/12:ℝ) * (X:ℝ)^(1/12:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add xp]; norm_num
  have h2 : (2:ℝ) * radius X ≤ height X := by linarith
  have h3 : (height X:ℝ) ≤ X := hYu.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (2:ℝ)/3 ≤ 1 by norm_num))
  exact ⟨hR, by exact_mod_cast h2, by exact_mod_cast h3⟩

private theorem size_params {X : ℕ} {τ : ℝ} (hx : (1:ℝ) ≤ X) (ht : 0 < τ)
    (ht' : τ ≤ 1/400) :
    1 ≤ cutoff X τ ∧ cutoff X τ ≤ radius X ∧ radius X ≤ X ∧
      (radius X * cutoff X τ)^2 ≤ X := by
  have xp : 0 < (X:ℝ) := by linarith
  obtain ⟨hD, _, hDu⟩ := floor_bounds hx ht.le
  have hRu := (radius_bounds hx).2.2
  have h1 : cutoff X τ ≤ radius X :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx (by linarith : τ ≤ 1/12))
  have h2 : (radius X:ℝ) ≤ X := hRu.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (1:ℝ)/12 ≤ 1 by norm_num))
  have h3 : ((radius X:ℝ) * (cutoff X τ:ℝ))^2 ≤ X := calc
    _ ≤ ((X:ℝ)^(1/12:ℝ) * (X:ℝ)^τ)^2 := by
      have : (cutoff X τ:ℝ) ≤ (X:ℝ)^τ := hDu
      gcongr
    _ = (X:ℝ)^(((1:ℝ)/12+τ) * 2) := by
      rw [← Real.rpow_add xp, ← Real.rpow_mul_natCast xp.le]
      norm_num
    _ ≤ (X:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = _ := Real.rpow_one _
  exact ⟨hD, h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

private theorem tail_quarter {x D Z τ c : ℝ} (hx : 0 < x) (hD : 0 < D)
    (hl : x^τ ≤ 2*D) (hz : x^(1-τ/4) ≤ Z) (hc : 8*c ≤ x^(τ/4)) :
    c*x*Z / Real.sqrt D ≤ Z^2 / 4 := by
  have hz0 : 0 ≤ Z := le_trans (by positivity : 0 ≤ x^(1-τ/4)) hz
  have h : 8*c*x ≤ Z * (2 * Real.sqrt D) := calc
    _ ≤ x^(τ/4) * x := mul_le_mul_of_nonneg_right hc hx.le
    _ = x^(1-τ/4) * x^(τ/2) := by
      rw [← Real.rpow_add hx, show (1-τ/4)+(τ/2) = τ/4+1 by ring,
        Real.rpow_add hx, Real.rpow_one]
    _ ≤ _ := mul_le_mul hz (sqrt_lower hx hD.le hl) (by positivity) hz0
  rw [div_le_iff₀ (by positivity : 0 < Real.sqrt D)]
  linarith [mul_le_mul_of_nonneg_right h hz0]

private theorem error_quarter {x D Z τ : ℝ} (hx : 0 < x) (hD : 0 ≤ D)
    (hu : D ≤ x^τ) (hz : x^(1-τ/4) ≤ Z) (hc : 4 ≤ x^(1/40 - 13*τ/4)) :
    x^(39/40:ℝ) * D^3 * Z ≤ Z^2/4 := by
  have hz0 : 0 ≤ Z := le_trans (by positivity : 0 ≤ x^(1-τ/4)) hz
  have h : 4 * x^(39/40:ℝ) * D^3 ≤ Z := calc
    _ ≤ x^(1/40-13*τ/4) * x^(39/40:ℝ) * (x^τ)^3 := by gcongr
    _ = x^(1-τ/4) := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      push_cast
      ring
    _ ≤ _ := hz
  linarith [mul_le_mul_of_nonneg_right h hz0]

theorem eventually_params {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/400) (C₀ : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      1 ≤ cutoff X τ ∧ cutoff X τ ≤ radius X ∧ radius X ≤ X ∧
      (radius X * cutoff X τ)^2 ≤ X ∧
      (∀ Z : ℝ, (X:ℝ)^(1-τ/4) ≤ Z →
        C₀ * X * Z / Real.sqrt (cutoff X τ) ≤ Z^2 / 4 ∧
        (X:ℝ)^(39/40:ℝ) * (cutoff X τ:ℝ)^3 * Z ≤ Z^2 / 4) ∧
      2 * Real.log (3 * X) * (cutoff X τ:ℝ)^3 ≤ (X:ℝ)^(4*τ) := by
  have hgap : 0 < 1/40-13*τ/4 := by linarith
  filter_upwards [eventually_ge_atTop 1, eventually_power (8*C₀) (by positivity : 0 < τ/4),
    eventually_power 4 hgap, eventually_log_power 2 3 (by norm_num) 1 ht] with X hX h1 h2 h3
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have xp : 0 < (X:ℝ) := by positivity
  obtain ⟨hd, hdr, hrx, hrd⟩ := size_params hx ht ht'
  have dp : 0 < (cutoff X τ:ℝ) := by exact_mod_cast hd
  have hd1 : (X:ℝ)^τ ≤ 2 * cutoff X τ := (floor_bounds hx ht.le).2.1
  have hd2 : (cutoff X τ:ℝ) ≤ (X:ℝ)^τ := (floor_bounds hx ht.le).2.2
  refine ⟨hd,hdr,hrx,hrd,fun _ hz => ⟨tail_quarter xp dp hd1 hz h1,
    error_quarter xp dp.le hd2 hz h2⟩,?_⟩
  rw [pow_one] at h3
  calc
    _ ≤ (X:ℝ)^τ * ((X:ℝ)^τ)^3 :=
      mul_le_mul h3 (pow_le_pow_left₀ dp.le hd2 3) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast xp.le, ← Real.rpow_add xp]
      congr 1
      push_cast
      ring

private theorem fourier_powers {x r y : ℝ} (hx : 1 ≤ x) (hr : 0 < r) (hy : 0 < y)
    (hrl : x^(1/12:ℝ) ≤ 2*r) (hru : r ≤ x^(1/12:ℝ))
    (hyl : x^(2/3:ℝ) ≤ 2*y) (hyu : y ≤ x^(2/3:ℝ)) :
    y*r^2 ≤ x^(23/24:ℝ) ∧
      r * Real.sqrt x + x * Real.sqrt x / y + x / Real.sqrt r +
        x^(4/5:ℝ) + Real.sqrt (x*y) ≤ 7 * x^(23/24:ℝ) := by
  have xp : 0 < x := by linarith
  have h₀ : y*r^2 ≤ x^(23/24:ℝ) := calc
    _ ≤ x^(2/3:ℝ) * (x^(1/12:ℝ))^2 := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast xp.le, ← Real.rpow_add xp]
      apply Real.rpow_le_rpow_of_exponent_le hx
      norm_num
  have h₁ : r * Real.sqrt x ≤ x^(23/24:ℝ) := calc
    _ ≤ x^(1/12:ℝ) * Real.sqrt x := by gcongr
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add xp]
      apply Real.rpow_le_rpow_of_exponent_le hx
      norm_num
  have h₂ : x * Real.sqrt x / y ≤ 2 * x^(23/24:ℝ) := by
    rw [div_le_iff₀ hy]
    calc
      _ = x^(5/6:ℝ) * x^(2/3:ℝ) := by
        rw [← Real.rpow_add xp, show (5/6:ℝ)+2/3=1+1/2 by norm_num,
          Real.rpow_add xp, Real.rpow_one, Real.sqrt_eq_rpow]
      _ ≤ x^(23/24:ℝ) * (2*y) := by
        apply mul_le_mul _ hyl (by positivity) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = _ := by ring
  have h₃ : x / Real.sqrt r ≤ 2 * x^(23/24:ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt r)]
    calc
      _ = x^(23/24:ℝ) * x^((1/12:ℝ)/2) := by
        rw [← Real.rpow_add xp, show (23/24:ℝ)+(1/12)/2=1 by norm_num, Real.rpow_one]
      _ ≤ x^(23/24:ℝ) * (2*Real.sqrt r) :=
        mul_le_mul_of_nonneg_left (sqrt_lower xp hr.le hrl) (by positivity)
      _ = _ := by ring
  have h₄ : x^(4/5:ℝ) ≤ x^(23/24:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h₅ : Real.sqrt (x*y) ≤ x^(23/24:ℝ) := calc
    _ ≤ Real.sqrt (x*x^(2/3:ℝ)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hyu xp.le)
    _ = x^((1+2/3:ℝ)*(1/2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_mul xp.le, Real.rpow_add xp, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  exact ⟨h₀, by linarith⟩

theorem eventually_fourier_error (B : ℝ) (hB : 0 < B) :
    ∀ᶠ X : ℕ in atTop,
      (height X : ℝ) * (radius X : ℝ)^2 +
        B * ((radius X : ℝ) * Real.sqrt X + (X:ℝ) * Real.sqrt X / height X +
          (X:ℝ)/Real.sqrt (radius X) + (X:ℝ)^(4/5:ℝ) + Real.sqrt ((X:ℝ) * height X)) *
          (Real.log (6*X))^4 ≤ (X:ℝ)^(39/40:ℝ) := by
  have he : (0:ℝ) < 1/60 := by norm_num
  filter_upwards [eventually_ge_atTop 1, eventually_power 2 he,
    eventually_log_power (14*B) 6 (by norm_num) 4 he] with X hX hc hl
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have xp : 0 < (X:ℝ) := by positivity
  obtain ⟨hr,hrl,hru⟩ := radius_bounds hx
  obtain ⟨hy,hyl,hyu⟩ := height_bounds hx
  have hr' : (0:ℝ) < radius X := by exact_mod_cast hr
  have hy' : (0:ℝ) < height X := by exact_mod_cast hy
  obtain ⟨h₁,h₂⟩ := fourier_powers hx hr' hy' hrl hru hyl hyu
  calc
    _ ≤ (X:ℝ)^(23/24:ℝ) + B * (7 * (X:ℝ)^(23/24:ℝ)) * (Real.log (6*X))^4 := by
      exact add_le_add h₁ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₂ hB.le) (by positivity))
    _ = (1 + 7*B * (Real.log (6*X))^4) * (X:ℝ)^(23/24:ℝ) := by ring
    _ ≤ (X:ℝ)^(1/60:ℝ) * (X:ℝ)^(23/24:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [← Real.rpow_add xp]; norm_num

end PrimeMid
