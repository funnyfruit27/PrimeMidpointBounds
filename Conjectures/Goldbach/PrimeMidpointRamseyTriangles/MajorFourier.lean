import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.MajorArcAbelApproximation

/-! Prime powers in residue classes and in exponential sums. -/

noncomputable section
namespace PrimeMid

open Finset ArithmeticFunction

private theorem excess_nonneg (n : ℕ) : 0 ≤ vonMangoldt n - w n := by
  unfold w
  split_ifs with h
  · rw [vonMangoldt_apply_prime h, sub_self]
  · rw [sub_zero]
    exact vonMangoldt_nonneg

private theorem excess_le {N : ℕ} (hN : 1 ≤ N) {s : Finset ℕ} (hs : s ⊆ Icc 0 N) :
    (∑ n ∈ s, (vonMangoldt n - w n)) ≤ 2 * Real.sqrt N * Real.log N := by
  calc
    _ ≤ ∑ n ∈ Icc 0 N, (vonMangoldt n - w n) :=
      sum_le_sum_of_subset_of_nonneg hs fun n _ _ ↦ excess_nonneg n
    _ = Chebyshev.psi N - Chebyshev.theta N := by
      rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
        sum_filter, sum_sub_distrib]
      rfl
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

/-- Removing all higher prime powers costs at most the Chebyshev excess, uniformly in
the frequency. The exponential on the left matches the minor arc estimate. -/
theorem prime_powers_fourier {X : ℕ} (hX : 1 ≤ X) (α : ℝ) :
    ‖ft X w α - (∑ n ∈ Icc 1 (3 * X), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ)))‖ ≤
      2 * Real.sqrt (3 * (X : ℝ)) * Real.log (3 * (X : ℝ)) := by
  have hx := excess_le (N := 3 * X) (by omega) (s := Icc 1 (3 * X))
    (Icc_subset_Icc (by omega) le_rfl)
  push_cast at hx
  rw [norm_sub_rev, ft, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hx)
  intro n _
  have hphase :
      (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ)) =
        ((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hn : ‖e (n * α)‖ = 1 := by simp [e, Complex.norm_exp]
  rw [hphase]
  change ‖((vonMangoldt n : ℝ) : ℂ) * e (n * α) - _‖ ≤ _
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, hn, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (excess_nonneg n)]

private theorem big_log {X : ℕ} (hX : 1 ≤ X) : 1 ≤ Real.log (6 * (X : ℝ)) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have h : Real.exp 1 ≤ 6 * (X : ℝ) := Real.exp_one_lt_three.le.trans (by linarith)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h

/-- The error is uniform in the summation endpoint for Abel summation. -/
private theorem major_ap {C : ℝ} (hC : 0 < C)
    (hap : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (range (X + 1)).filter (fun k => k % q = a % q), vonMangoldt k) -
          (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt X * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {X q : ℕ} (hX : 1 ≤ X) (hq : 1 ≤ q) (hqx : q ≤ X)
    (m : ℕ) (hm : 1 ≤ m) (hmx : m ≤ 3 * X) (r : ℕ) (hr : r < q) (hcop : r.Coprime q) :
    |(∑ k ∈ (range (m + 1)).filter (fun k => k % q = r), w k) -
         (m : ℝ) / (q.totient : ℝ)| ≤
      (8 * C + 5) * Real.sqrt X * Real.log (6 * (X : ℝ)) ^ 2 := by
  let L := Real.log (6 * (X : ℝ))
  have hL : 1 ≤ L := big_log hX
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsx := Real.one_le_sqrt.mpr hx
  rcases hm.eq_or_lt with meq | hm2
  · subst m
    have hw : (∑ k ∈ (range (1 + 1)).filter (fun k => k % q = r), w k) = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hk2 := mem_range.mp (mem_filter.mp hk).1
      exact ite_eq_right (show ¬ k.Prime from fun hp ↦ (not_le.mpr hk2) hp.two_le)
    have ht : (1 : ℝ) ≤ q.totient := by
      exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr hq)
    rw [hw, zero_sub, abs_neg, Nat.cast_one, abs_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le zero_lt_one ht).trans (by
      rw [div_one]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) hsx) (one_le_pow₀ hL))
  have hqX : (q : ℝ) ≤ X := by exact_mod_cast hqx
  have hmX : (m : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hmx
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : Real.sqrt (3 * (X : ℝ)) ≤ 2 * Real.sqrt X := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hl0 : 0 ≤ Real.log (2 * (q : ℝ) * (m : ℝ)) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hqr) hmr)
  have hl : Real.log (2 * (q : ℝ) * (m : ℝ)) ≤ 2 * L := by
    calc
      _ ≤ Real.log ((6 * (X : ℝ)) ^ 2) := by
        apply Real.log_le_log (by positivity)
        calc
          _ ≤ 2 * (X : ℝ) * (3 * (X : ℝ)) := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (X : ℝ)]
      _ = 2 * L := by rw [Real.log_pow]; norm_num [L]
  let s := (range (m + 1)).filter (fun k => k % q = r)
  have hs' : s ⊆ Icc 0 (3 * X) := by
    intro k hk
    exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.lt_succ_iff.mp (mem_range.mp
      (mem_filter.mp hk).1)).trans hmx⟩
  have hb := excess_le (show 1 ≤ 3 * X by omega) hs'
  push_cast at hb
  have hgap : |(∑ k ∈ s, w k) - (∑ k ∈ s, vonMangoldt k)| ≤
      4 * Real.sqrt X * L ^ 2 := by
    have hl3 : Real.log (3 * (X : ℝ)) ≤ L ^ 2 :=
      (Real.log_le_log (by positivity) (show 3 * (X : ℝ) ≤ 6 * (X : ℝ) by linarith)).trans
        (show L ≤ L ^ 2 by nlinarith)
    have hl3' : 0 ≤ Real.log (3 * (X : ℝ)) := Real.log_nonneg (by linarith)
    rw [abs_sub_comm, ← sum_sub_distrib, abs_of_nonneg (sum_nonneg fun k _ ↦ excess_nonneg k)]
    calc
      _ ≤ _ := hb
      _ ≤ 2 * (2 * Real.sqrt X) * L ^ 2 := by gcongr
      _ = _ := by ring
  have hclass := hap q r m hq hcop hm2
  rw [Nat.mod_eq_of_lt hr] at hclass
  refine (abs_sub_le _ (∑ k ∈ s, vonMangoldt k) _).trans ?_
  calc
    _ ≤ 4 * Real.sqrt X * L ^ 2 + C * Real.sqrt m *
        Real.log (2 * (q : ℝ) * (m : ℝ)) ^ 2 := add_le_add hgap hclass
    _ ≤ 4 * Real.sqrt X * L ^ 2 + C * (2 * Real.sqrt X) * (2 * L) ^ 2 := by
      have hsm := (Real.sqrt_le_sqrt hmX).trans hs
      gcongr
    _ ≤ (8 * C + 5) * Real.sqrt X * L ^ 2 := by
      linarith [mul_nonneg (Real.sqrt_nonneg (X : ℝ)) (sq_nonneg L)]

private theorem major_scale {C : ℝ} (hC : 0 < C)
    {X q R Y : ℕ} (hX : 1 ≤ X) (hq : 1 ≤ q) (hqr : q ≤ R) (hry : R ≤ Y) (hyx : Y ≤ X)
    {β : ℝ} (hb : |β| ≤ 1 / ((q : ℝ) * Y)) :
    Real.log (q : ℝ) + (q.totient : ℝ) *
        ((8 * C + 5) * Real.sqrt X * Real.log (6 * (X : ℝ)) ^ 2) *
        (1 + 2 * Real.pi * ((3 * X : ℕ) : ℝ) * |β|) ≤
      (1 + (8 * C + 5) * (1 + 6 * Real.pi)) *
        ((R : ℝ) * Real.sqrt X + (X : ℝ) * Real.sqrt X / Y) *
        Real.log (6 * (X : ℝ)) ^ 2 := by
  let L := Real.log (6 * (X : ℝ))
  let M := (R : ℝ) * Real.sqrt X + (X : ℝ) * Real.sqrt X / Y
  have hL : 1 ≤ L := big_log hX
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqr' : (q : ℝ) ≤ R := by exact_mod_cast hqr
  have hy : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hqX : (q : ℝ) ≤ X := by exact_mod_cast (hqr.trans (hry.trans hyx))
  have hM : 1 ≤ M :=
    (one_le_mul_of_one_le_of_one_le (hq'.trans hqr') (Real.one_le_sqrt.mpr hx)).trans
      (le_add_of_nonneg_right (by positivity))
  have hlog : Real.log (q : ℝ) ≤ M * L ^ 2 := by
    calc
      _ ≤ L := Real.log_le_log (by positivity) (by linarith)
      _ ≤ L ^ 2 := by nlinarith
      _ ≤ M * L ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hM
  have hfac : (q.totient : ℝ) * (1 + 2 * Real.pi * ((3 * X : ℕ) : ℝ) * |β|) ≤
      (1 + 6 * Real.pi) * ((R : ℝ) + (X : ℝ) / Y) := by
    have ht : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    push_cast
    calc
      _ ≤ (q : ℝ) * (1 + 2 * Real.pi * (3 * (X : ℝ)) * (1 / ((q : ℝ) * Y))) := by
        gcongr
      _ = (q : ℝ) + 6 * Real.pi * ((X : ℝ) / Y) := by field_simp; ring
      _ ≤ _ := by linarith [show 0 ≤ Real.pi * (R : ℝ) by positivity,
        show 0 ≤ (X : ℝ) / Y by positivity]
  let E := (8 * C + 5) * Real.sqrt X * L ^ 2
  have he : 0 ≤ E := by dsimp [E]; positivity
  calc
    _ = Real.log (q : ℝ) + (q.totient : ℝ) *
        (1 + 2 * Real.pi * ((3 * X : ℕ) : ℝ) * |β|) * E := by dsimp [E,L]; ring
    _ ≤ M * L ^ 2 + (1 + 6 * Real.pi) * ((R : ℝ) + (X : ℝ) / Y) * E :=
      by exact add_le_add hlog (mul_le_mul_of_nonneg_right hfac he)
    _ = _ := by dsimp [M,E,L]; ring

private theorem range_ft (X : ℕ) (α : ℝ) :
    (∑ n ∈ range (3 * X + 1), (w n : ℂ) * e ((n : ℝ) * α)) = ft X w α := by
  have hI : Ioc 0 (3 * X) = Icc 1 (3 * X) := by
    ext n
    simp only [mem_Ioc, mem_Icc, Nat.lt_iff_add_one_le, zero_add]
  rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), hI]
  simp [w, ft]

/-- On a major arc the prime sum has one resonant term. The factor from Abel
summation is bounded before replacing the denominator by the arc radius. -/
theorem major_fourier (hgrh : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X R Y a q : ℕ) (β : ℝ), 1 ≤ X → 1 ≤ q → q ≤ R →
      R ≤ Y → Y ≤ X → a.Coprime q → |β| ≤ 1 / ((q : ℝ) * Y) →
        ‖ft X w ((a : ℝ) / q + β) - resonance X q β‖ ≤
          C * ((R : ℝ) * Real.sqrt X + (X : ℝ) * Real.sqrt X / Y) *
            Real.log (6 * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hap⟩ := Conjectures.Goldbach.GrhProgressionError hgrh
  refine ⟨1 + (8 * C + 5) * (1 + 6 * Real.pi), by positivity, ?_⟩
  intro X R Y a q β hX hq hqr hry hyx ha hb
  rw [← range_ft]
  refine le_trans ?_ (major_scale hC hX hq hqr hry hyx hb)
  exact Conjectures.Goldbach.MajorArcAbelApproximation (3 * X) q a β
    ((8 * C + 5) * Real.sqrt X * Real.log (6 * (X : ℝ)) ^ 2) hq ha (by positivity)
    (major_ap hC hap hX hq (hqr.trans (hry.trans hyx)))

end PrimeMid
