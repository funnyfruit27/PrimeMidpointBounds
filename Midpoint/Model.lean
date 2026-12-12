import Midpoint.Foundations
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.PrimeFourierCore
import Conjectures.Goldbach.Dirichlet1842PigeonholeDiophantineApproximation
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.ModelFourier
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.MajorFourier
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Exponents

/-!
# Rational model for twice a prime

The Dirichlet approximation step is adapted from PrimeMidpointRamseyTriangles.PrimeFourier
(232c7273, Apache-2.0). No prime minor-arc estimate is imported.
-/


noncomputable section
namespace PrimeMid

open Filter Finset Arc

theorem find_fraction {Y : ℕ} {α : ℝ} (hα : 0 ≤ α) (hY : 1 ≤ Y) :
    ∃ (a q : ℕ) (β : ℝ), 1 ≤ q ∧ q ≤ Y ∧ a.Coprime q ∧
      |β| ≤ 1 / ((q : ℝ) * Y) ∧ α = (a : ℝ) / q + β := by
  obtain ⟨a, q, hq, hqY, hc, hd⟩ :=
    Conjectures.Goldbach.Dirichlet1842PigeonholeDiophantineApproximation α Y hY
  have ha := numerator_nonneg hα hq hqY hd
  have hap : (a.natAbs : ℝ) = (a : ℝ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha]
  refine ⟨a.natAbs, q, α - (a : ℝ) / q, hq, hqY, ?_, hd.le, by rw [hap]; ring⟩
  change Nat.gcd a.natAbs (Int.natAbs (q : ℤ)) = 1 at hc
  simpa only [Int.natAbs_natCast, Nat.Coprime] using hc


end PrimeMid
end

noncomputable section
open Finset Filter PrimeMid
open scoped Classical
namespace PrimeWindow


def factor (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)^2

theorem factor_nonneg (p : ℕ) : 0 ≤ factor p := by unfold factor; positivity

private theorem step (m : ℕ) (hm : 1 ≤ m) :
    (3/2-1/(2*(m:ℝ))) * (1+factor (2*m+1)) ≤ 3/2-1/(2*((m:ℝ)+1)) := by
  have t : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  unfold factor
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  nlinarith [sq_nonneg ((m:ℝ)-1)]

theorem odd_bound (k : ℕ) :
    (∏ m ∈ Icc 1 k, (1+factor (2*m+1))) ≤ 3/2 - 1/(2*((k:ℝ)+1)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext x
      simp only [mem_Icc,mem_insert]
      omega
    rw [h,prod_insert (by simp),mul_comm]
    apply (mul_le_mul_of_nonneg_right ih (by have := factor_nonneg (2*(k+1)+1);linarith)).trans
    simpa only [Nat.cast_add,Nat.cast_one] using step (k+1) (by omega)

theorem product_bound (R : ℕ) :
    (∏ q ∈ (Icc 1 R).filter Nat.Prime, (1+factor q)) ≤ 3 := by
  let f := fun m : ℕ => 2*m+1
  have s : (Icc 1 R).filter Nat.Prime ⊆ insert 2 ((Icc 1 R).image f) := by
    intro q h
    obtain ⟨a,b⟩ := mem_filter.mp h
    rcases b.eq_two_or_odd with e|e
    · exact mem_insert.mpr (Or.inl e)
    · have t := b.two_le
      have u := (mem_Icc.mp a).2
      exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨q/2,mem_Icc.mpr (by omega),by unfold f;omega⟩))
  have v : 2 ∉ (Icc 1 R).image f := by
    intro y
    obtain ⟨m,_,e⟩ := mem_image.mp y
    unfold f at e
    omega
  calc
    _ ≤ ∏ q ∈ insert 2 ((Icc 1 R).image f), (1+factor q) := by
      apply prod_le_prod_of_subset_of_one_le₀ s (fun q _ => add_nonneg zero_le_one (factor_nonneg q))
      intro q _ _
      exact le_add_of_nonneg_right (factor_nonneg q)
    _ ≤ 3 := by
      have inj : Set.InjOn f ↑(Icc 1 R) := by
        intro i _ j _ e
        unfold f at e
        omega
      rw [prod_insert v,prod_image inj,show factor 2 = 1 by norm_num [factor]]
      unfold f
      linarith only [odd_bound R,show (0:ℝ) ≤ 1/(2*((R:ℝ)+1)) by positivity]

def budget (q : ℕ) : ℝ := if Squarefree q then (∏ p ∈ q.primeFactors, factor p) else 0

theorem budget_bound (R : ℕ) : (∑ q ∈ Icc 1 R, budget q) ≤ 3 := by
  let S := (Icc 1 R).filter Nat.Prime
  let A := (Icc 1 R).filter Squarefree
  have inj : Set.InjOn Nat.primeFactors ↑A := by
    intro i hi j hj e
    rw [←Nat.prod_primeFactors_of_squarefree (mem_filter.mp hi).2,
        ←Nat.prod_primeFactors_of_squarefree (mem_filter.mp hj).2,e]
  have hs : A.image Nat.primeFactors ⊆ S.powerset := by
    intro b hb
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    apply mem_powerset.mpr
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have a := mem_Icc.mp (mem_filter.mp hq).1
    have b := Nat.le_of_dvd a.1 (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.one_le,b.trans a.2⟩,pr⟩
  unfold budget
  rw [←sum_filter]
  change (∑ q ∈ A, ∏ p ∈ q.primeFactors, factor p) ≤ 3
  calc
    _ = ∑ s ∈ A.image Nat.primeFactors, ∏ p ∈ s, factor p := by rw [sum_image inj]
    _ ≤ ∑ s ∈ S.powerset, ∏ p ∈ s, factor p :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg (fun p _ => factor_nonneg p))
    _ = ∏ p ∈ S, (1+factor p) := by
      exact (prod_one_add (f:=factor) S).symm
    _ ≤ 3 := product_bound R

end PrimeWindow
end

noncomputable section
open Finset Filter PrimeMid
open scoped Classical
namespace PrimeWindow

open ArithmeticFunction (moebius)

def coeff (q : ℕ) : ℝ := (moebius q:ℝ) / (q.totient:ℝ)
def row (N q : ℕ) : ℝ := (coeff q)^2 * ram q (N:ℤ)
def series (N R : ℕ) : ℝ := ∑ q ∈ Icc 1 R, row N q

theorem ram_abs {p q : ℕ} (hp : p.Prime) (h : q < p) (sf : Squarefree q) :
    |ram q ((2*p:ℕ):ℤ)| = 1 := by
  rw [ram_prod sf, Finset.abs_prod]
  apply prod_eq_one
  intro d hd
  have pr := Nat.prime_of_mem_primeFactors hd
  have dv := Nat.dvd_of_mem_primeFactors hd
  rw [Int.natAbs_natCast]
  by_cases e : d ∣ 2*p
  · have v : d=2 := by
      rcases pr.dvd_mul.mp e with a|a
      · exact (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp a
      have b := (Nat.prime_dvd_prime_iff_eq pr hp).mp a
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero) dv
      omega
    subst d
    norm_num
  · rw [ite_eq_right e]
    norm_num

theorem row_abs {p q : ℕ} (hp : p.Prime) (h : q < p) :
    |row (2*p) q| = budget q := by
  by_cases sf : Squarefree q
  · have ht : (q.totient : ℝ) = ∏ d ∈ q.primeFactors, ((d:ℝ)-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sf,
        Nat.div_self (Nat.pos_of_ne_zero sf.ne_zero),one_mul,Nat.cast_prod]
      refine prod_congr rfl fun d hd => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hd).one_le,Nat.cast_one]
    have hm : (moebius q:ℝ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree sf
    rw [row,abs_mul,ram_abs hp h sf,mul_one,abs_of_nonneg (sq_nonneg _),coeff,
      div_pow,hm,ht,←Finset.prod_pow,budget,ite_eq_left sf]
    simp only [factor, Finset.prod_div_distrib, prod_const_one]
  · simp [row,coeff,budget,sf,ArithmeticFunction.moebius_eq_zero_of_not_squarefree sf]

theorem coeff_le {q : ℕ} (hq : 1 ≤ q) : |coeff q| * q.totient ≤ 1 := by
  have h : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [coeff,abs_div,abs_of_pos h,div_mul_cancel₀ _ h.ne']
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=q)

theorem row_one (N : ℕ) : row N 1 = 1 := by
  simp [row,coeff,ram]

theorem row_two (p : ℕ) : row (2*p) 2 = 1 := by
  rw [row,ram_prod Nat.prime_two.squarefree, Nat.Prime.primeFactors Nat.prime_two,
    prod_singleton,Int.natAbs_natCast,ite_eq_left (dvd_mul_right 2 p)]
  norm_num [coeff,ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    Nat.totient_prime Nat.prime_two]

/-- For targets 2p only the first two rows have to be kept with their sign. -/
theorem series_pos {p R : ℕ} (hp : p.Prime) (h : R < p) (r : 2 ≤ R) :
    1 ≤ series (2*p) R := by
  have a : ({1,2} : Finset ℕ) ⊆ Icc 1 R := by
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    exact mem_Icc.mpr (by omega)
  have b : 4 ≤ ∑ q ∈ Icc 1 R, (row (2*p) q + |row (2*p) q|) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg a (fun i _ _ => by linarith [neg_le_abs (row (2*p) i)]))
    norm_num [row_one,row_two]
  rw [sum_add_distrib] at b
  have c : (∑ q ∈ Icc 1 R, |row (2*p) q|) ≤ 3 := by
    apply le_trans _ (budget_bound R)
    exact le_of_eq (sum_congr rfl fun _ k => row_abs hp ((mem_Icc.mp k).2.trans_lt h))
  unfold series
  linarith only [b,c]

end PrimeWindow
end

noncomputable section
open Finset Filter PrimeMid
open scoped Classical
namespace PrimeWindow


variable {X U R N q : ℕ} {C : ℝ}

def blockSum (U R N : ℕ) : ℝ := ∑ n ∈ Icc 1 (3*U), w n * model R (N-n)
def raw (U N q : ℕ) : ℝ := ∑ n ∈ Icc 1 (3*U), w n * ram q ((n:ℤ)-N)
def phase (b N q : ℕ) := e ((b:ℝ)*(-(N:ℝ))/q)

theorem ram_swap (q N n : ℕ) (hn : n ≤ N) :
    ram q ((N-n:ℕ):ℤ) = ram q ((n:ℤ)-N) := by
  rw [Int.ofNat_sub hn,←neg_sub (n:ℤ) N]
  simp only [ram,Int.natAbs_neg]

theorem prefix_sum (U R N : ℕ) (h : 3*U ≤ N) :
    blockSum U R N = ∑ q ∈ Icc 1 R, coeff q * raw U N q := by
  unfold blockSum model raw
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun n hn => ?_
  rw [ram_swap q N n ((mem_Icc.mp hn).2.trans h)]
  unfold coeff
  ring

theorem twist (hq : 1 ≤ q) (U N : ℕ) (t : ℝ) :
    ((raw U N q - ram q (N:ℤ)*t : ℝ):ℂ) =
    ∑ b ∈ (range q).filter (Nat.Coprime · q), phase b N q *
      (ft U w ((b:ℝ)/q) - (t:ℂ)) := by
  have a : (ram q (N:ℤ):ℂ) = ∑ b ∈ (range q).filter (Nat.Coprime · q), phase b N q := by
    rw [show ram q (N:ℤ) = ram q (-(N:ℤ)) by simp [ram],ram_phase hq]
    simp [phase]
  rw [Complex.ofReal_sub,Complex.ofReal_mul,a,sum_mul]
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  rw [raw,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,ram_phase hq,ft,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun n _ => ?_
  have z : e ((b:ℝ) * (((n:ℤ)-N:ℤ):ℝ) / q) = phase b N q * e ((n:ℝ)*(b/q)) := by
    rw [phase,e,e,e,←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [z]
  ring

theorem resonance_zero (U q : ℕ) :
    resonance U q 0 = (((3*(U:ℝ))*coeff q:ℝ):ℂ) := by
  simp [resonance,e,coeff,Nat.card_Icc]
  ring

def Major (C : ℝ) := ∀ (X R Y a q : ℕ) (β : ℝ), 1 ≤ X → 1 ≤ q → q ≤ R →
      R ≤ Y → Y ≤ X → a.Coprime q → |β| ≤ 1 / ((q : ℝ) * Y) →
        ‖ft X w ((a : ℝ) / q + β) - resonance X q β‖ ≤
          C * ((R : ℝ) * Real.sqrt X + (X : ℝ) * Real.sqrt X / Y) *
            Real.log (6 * (X : ℝ)) ^ 2

def price (C : ℝ) (X R : ℕ) : ℝ :=
  C * (((R:ℝ)+1) * Real.sqrt X) * Real.log (6 * (X:ℝ))^2

theorem row_error (maj : Major C) (hc : 0 < C) (hq : 1 ≤ q) (hr : q ≤ R)
    (hu : R ≤ U) (hx : U ≤ X) (N : ℕ) :
    |coeff q * raw U N q - 3*(U:ℝ)*row N q| ≤ price C X R := by
  have u1 : 1 ≤ U := hq.trans (hr.trans hu)
  have up : (0:ℝ) < U := Nat.cast_pos.mpr u1
  have lp : 0 ≤ Real.log (6*(U:ℝ)) := Real.log_nonneg (by
    have : (1:ℝ) ≤ U := by exact_mod_cast u1
    linarith)
  have per (b : ℕ) (hb : b ∈ (range q).filter (Nat.Coprime · q)) :
      ‖phase b N q * (ft U w ((b:ℝ)/q) - ((3*(U:ℝ)*coeff q:ℝ):ℂ))‖ ≤ price C X R := by
    rw [norm_mul,show ‖phase b N q‖ = 1 by simp [phase,e,Complex.norm_exp],one_mul,
        ←resonance_zero]
    have a := maj U R U b q 0 u1 hq hr hu le_rfl (mem_filter.mp hb).2
        (by rw [abs_zero];positivity)
    rw [add_zero,show (R:ℝ)*Real.sqrt U+(U:ℝ)*Real.sqrt U/U =
        ((R:ℝ)+1)*Real.sqrt U by field_simp] at a
    apply a.trans
    unfold price
    have l := Real.log_le_log (show 0 < 6*(U:ℝ) by positivity)
      (show 6*(U:ℝ) ≤ 6*X by gcongr)
    gcongr
  have z := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ per)
  have num : ((range q).filter (Nat.Coprime · q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact filter_congr (fun _ _ => Nat.coprime_comm)
  rw [←twist hq U N,num,nsmul_eq_mul,Complex.norm_real,Real.norm_eq_abs] at z
  rw [show coeff q * raw U N q - 3*(U:ℝ)*row N q =
      coeff q*(raw U N q-ram q (N:ℤ)*(3*(U:ℝ)*coeff q)) by unfold row;ring,abs_mul]
  apply (mul_le_mul_of_nonneg_left z (abs_nonneg _)).trans
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (by unfold price;positivity) (coeff_le hq)

theorem prefix_error (maj : Major C) (hc : 0 < C) (hu : R ≤ U)
    (hx : U ≤ X) (h : 3*U ≤ N) :
    |blockSum U R N - 3*(U:ℝ)*series N R| ≤ R * price C X R := by
  rw [prefix_sum U R N h,series,Finset.mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_card_nsmul _ _ _ (fun q hq =>
    row_error maj hc (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hu hx N)).trans
  simp [Nat.card_Icc]

end PrimeWindow
end

noncomputable section
open Finset Filter PrimeMid
open scoped Classical
namespace PrimeWindow

variable {q n : ℕ}

/-- Expand the product over squarefree divisors and embed them into the harmonic sum. -/
theorem divisor_harmonic (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, (1+(p:ℝ)⁻¹)) ≤ 1+Real.log n := by
  let S := n.primeFactors.powerset
  let v : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
  have inv (s) (hs : s ∈ S) : (v s).primeFactors = s :=
    Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors ((mem_powerset.mp hs) h))
  have inj : Set.InjOn v ↑S := by
    intro a ha b hb he
    rw [←inv a ha,←inv b hb,he]
  have sub : S.image v ⊆ Icc 1 n := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    have h : v s ∣ n :=
      (Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p => p) (mem_powerset.mp hs)).trans n.prod_primeFactors_dvd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h hn,Nat.le_of_dvd hn h⟩
  apply le_trans _ (harmonic_le_one_add_log n)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  rw [sum_image inj,prod_one_add]
  simp only [S,v,Nat.cast_prod,prod_inv_distrib,le_refl]

theorem ratio_log (hn : 0 < n) :
    (n:ℝ)/n.totient ≤ 3*(1+Real.log n) := by
  rw [ConditionalGoldbach.totient_ratio_prod n hn]
  have h : n.primeFactors ⊆ (Icc 1 n).filter Nat.Prime := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.one_le,Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)⟩,pr⟩
  have f : (∏ p ∈ n.primeFactors, (1+factor p)) ≤ 3 := by
    apply le_trans _ (product_bound n)
    apply prod_le_prod_of_subset_of_one_le₀ h
    · exact fun p _ => by linarith only [factor_nonneg p]
    · intro p _ _
      exact le_add_of_nonneg_right (factor_nonneg p)
  apply le_trans _ (mul_le_mul f (divisor_harmonic hn) (prod_nonneg (fun _ _ => by positivity)) (by norm_num))
  rw [←prod_mul_distrib]
  apply prod_le_prod₀
  · intro p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (by positivity) (by linarith)
  intro p hp
  have b : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have bp : (0:ℝ) < p := by linarith
  have bs : (0:ℝ) < (p:ℝ)-1 := by linarith
  unfold factor
  field_simp
  linarith

theorem ratio_small (hn : 0 < n) (hq : n ≤ q) (hl : 1 ≤ Real.log q) :
    (n:ℝ)/n.totient ≤ 6*Real.log q := by
  have le := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hq)
  linarith only [ratio_log hn,hl,le]

end PrimeWindow
end

noncomputable section
open Finset Filter
open scoped Classical
namespace PrimeMid.ModelFourier

open private PrimeMid.ModelFourier.block PrimeMid.ModelFourier.geometric
  PrimeMid.ModelFourier.block_period PrimeMid.ModelFourier.block_bound
  PrimeMid.ModelFourier.residues PrimeMid.ModelFourier.residues_card
  PrimeMid.ModelFourier.coeff PrimeMid.ModelFourier.row PrimeMid.ModelFourier.row_main
  PrimeMid.ModelFourier.ft_model
  from Conjectures.Goldbach.PrimeMidpointRamseyTriangles.ModelFourier

variable {X a q b c r R Y : ℕ} {α β : ℝ}

private theorem near (hr : 0 < r) (h : (r:ℝ) < ‖PrimeMid.ModelFourier.block X ((b:ℝ)/r+α)‖) :
    ∃ k : ℤ, |((b:ℤ)-(r:ℤ)*k:ℤ) + (r:ℝ)*α| < (1:ℝ)/2 := by
  let t := (b:ℝ)/r+α
  let k := round t
  have rp : (0:ℝ) < r := by positivity
  have z : (r:ℝ) * |t - (k:ℝ)| < 1/2 := by
    by_contra! hn
    have p : 0 < |t - (k:ℝ)| := pos_of_mul_pos_right
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hn) rp.le
    change (r:ℝ) < ‖PrimeMid.ModelFourier.block X t‖ at h
    have g : ‖PrimeMid.ModelFourier.block X t‖ * (4 * |t - (k:ℝ)|) ≤ 2 := PrimeMid.ModelFourier.geometric X t
    linarith only [hn,g,mul_lt_mul_of_pos_right h p]
  refine ⟨k,?_⟩
  push_cast
  rw [show (b:ℝ)-r*k+r*α = r*(t-(k:ℝ)) by dsimp [t];field_simp;ring,abs_mul,abs_of_pos rp]
  exact z

/-- At fixed denominator, at most one residue exceeds the elementary cutoff r. -/
private theorem unique_peak (hr : 0 < r) (hb : b < r) (hc : c < r)
    (s : (r:ℝ) < ‖PrimeMid.ModelFourier.block X ((b:ℝ)/r+α)‖)
    (t : (r:ℝ) < ‖PrimeMid.ModelFourier.block X ((c:ℝ)/r+α)‖) : b=c := by
  obtain ⟨k,hk⟩ := near hr s
  obtain ⟨j,hj⟩ := near hr t
  have v := abs_lt.mp hk
  have w := abs_lt.mp hj
  have u : |(((b:ℤ)-r*k:ℤ):ℝ) - (((c:ℤ)-r*j:ℤ):ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [v.1,v.2,w.1,w.2]
  have e : |((b:ℤ)-r*k) - ((c:ℤ)-r*j)| < 1 := by exact_mod_cast u
  rw [abs_lt] at e
  have d : (b:ℤ) - c = r*(k-j) := by rw [mul_sub];omega
  rcases lt_trichotomy k j with h|h|h
  · have z := mul_le_mul_of_nonneg_left (show k-j ≤ -1 by omega) (Int.natCast_nonneg r)
    omega
  · rw [h,sub_self,mul_zero] at d;omega
  · have z := mul_le_mul_of_nonneg_left (show 1 ≤ k-j by omega) (Int.natCast_nonneg r)
    omega

private def leakage (X a q r : ℕ) (β : ℝ) (b : ℕ) : ℝ :=
  ‖PrimeMid.ModelFourier.block X ((b:ℝ)/r+((a:ℝ)/q+β)) -
      (if q*r ∣ a*r+b*q then PrimeMid.ModelFourier.block X β else 0)‖

private theorem leakage_le (hq : 1 ≤ q) (hr : 1 ≤ r) :
    leakage X a q r β b ≤ ‖PrimeMid.ModelFourier.block X ((b:ℝ)/r+((a:ℝ)/q+β))‖ := by
  unfold leakage
  split_ifs with h
  · obtain ⟨k,hk⟩ := h
    have f : (b:ℝ)/r+((a:ℝ)/q+β) = (k:ℝ)+β := by
      have z := congrArg (fun i : ℕ => (i:ℝ)) hk
      push_cast at z
      field_simp
      linarith only [z]
    rw [f,PrimeMid.ModelFourier.block_period,sub_self,norm_zero]
    exact norm_nonneg _
  · rw [sub_zero]

private theorem leakage_sum (X a : ℕ) (hq : 1 ≤ q) (hr : 1 ≤ r) (hy : 2*r ≤ Y)
    (hβ : |β| ≤ 1/((q:ℝ)*Y)) :
    ∑ b ∈ PrimeMid.ModelFourier.residues r, leakage X a q r β b ≤ r.totient*(r:ℝ) + q*(r:ℝ) := by
  let f := leakage X a q r β
  let B := (PrimeMid.ModelFourier.residues r).filter (fun b => (r:ℝ) < f b)
  have h : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨y,z⟩ := mem_filter.mp hj
    exact unique_peak hr (mem_range.mp (mem_filter.mp u).1) (mem_range.mp (mem_filter.mp y).1)
      (v.trans_le (leakage_le hq hr)) (z.trans_le (leakage_le hq hr))
  calc
    _ ≤ ∑ b ∈ PrimeMid.ModelFourier.residues r, ((r:ℝ) + if (r:ℝ) < f b then q*(r:ℝ) else 0) := by
      refine sum_le_sum fun b _ => ?_
      change f b ≤ _
      split
      · exact (PrimeMid.ModelFourier.block_bound X a b hq hr hy hβ).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
      · rename_i v;simpa using le_of_not_gt v
    _ = (r.totient:ℝ)*r + (B.card:ℝ)*(q*r:ℝ) := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,PrimeMid.ModelFourier.residues_card,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (by exact_mod_cast h))

private theorem sharp_row (X : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q)
    (hr : 1 ≤ r) (hy : 2*r ≤ Y) (hβ : |β| ≤ 1/((q:ℝ)*Y)) :
    ‖PrimeMid.ModelFourier.row X r ((a:ℝ)/q+β) - (if r=q then resonance X q β else 0)‖ ≤
    (r:ℝ) + q*((r:ℝ)/r.totient) := by
  rw [←PrimeMid.ModelFourier.row_main X r β hq ha,PrimeMid.ModelFourier.row,←mul_sub,←sum_sub_distrib,norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left (leakage_sum X a hq hr hy hβ) (norm_nonneg _))
  have hp : 0 < r.totient := Nat.totient_pos.mpr hr
  have m : |(ArithmeticFunction.moebius r:ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=r)
  rw [PrimeMid.ModelFourier.coeff,norm_div,Complex.norm_intCast,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right m (by positivity))
    (by positivity : (0:ℝ) ≤ r.totient*r+q*(r:ℝ))).trans_eq
  field_simp

/-- All rows together cost at most 7*Y*R*log X. -/
theorem separated_model (X : ℕ) (hx : 1 ≤ Real.log X) (hq : 1 ≤ q) (hqy : q ≤ Y)
    (hry : 2*R ≤ Y) (hyx : Y ≤ X) (ha : a.Coprime q) (hβ : |β| ≤ 1/((q:ℝ)*Y)) :
    ‖ft X (model R) ((a:ℝ)/q+β) - (if q ≤ R then resonance X q β else 0)‖ ≤
    7*(Y:ℝ)*R*Real.log X := by
  have main : (if q ≤ R then resonance X q β else 0) =
      ∑ r ∈ Icc 1 R, if r=q then resonance X q β else 0 := by
    simp only [sum_ite_eq',mem_Icc,and_iff_right hq]
  rw [PrimeMid.ModelFourier.ft_model,main,←sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  have h (r : ℕ) (h : r ∈ Icc 1 R) :
      ‖PrimeMid.ModelFourier.row X r ((a:ℝ)/q+β) - (if r=q then resonance X q β else 0)‖ ≤
      7*(Y:ℝ)*Real.log X := by
    obtain ⟨l,u⟩ := mem_Icc.mp h
    have t : (r:ℝ) ≤ (Y:ℝ)*Real.log X :=
      (Nat.cast_le.mpr (show r ≤ Y by omega)).trans (le_mul_of_one_le_right (by positivity) hx)
    apply (sharp_row X hq ha l (by omega : 2*r ≤ Y) hβ).trans
    have b := mul_le_mul (Nat.cast_le.mpr hqy) (PrimeWindow.ratio_small l (by omega) hx)
      (by positivity) (by positivity)
    linarith only [t,b]
  apply le_trans (sum_le_card_nsmul _ _ _ h)
  rw [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  exact le_of_eq (by ring)

end PrimeMid.ModelFourier
end
