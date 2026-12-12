import Midpoint.Reflection
import Midpoint.Fourier

/-! # From prime centers to the central band

Only the bound for a single sum over the band uses the global GRH input here.
The estimate for the singular factor uses N = 2p.
-/

noncomputable section
open Finset Filter
open LiLiuWindowMassNote (theta centralMass sigma mass k twin)
namespace LiLiuCentralCorrelation

open private PrimeMid.eventually_log_power from
  Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Exponents in
theorem band_upper (g : PrimeMid.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, singleMass N p ≤ (1/4+1/4096)*(N:ℝ) := by
  obtain ⟨K,_,u⟩ := SparseMid.good_eventually g
  filter_upwards [u,eventually_ge_atTop 16384,
    PrimeMid.eventually_log_power (16384*K) 1 (by norm_num) 2 (by norm_num : (0:ℝ)<1/2)]
    with N h hn b
  intro p
  have bn : (16384:ℝ) ≤ N := by exact_mod_cast hn
  have cap : 16384 * SparseMid.scale K N ≤ N := by
    rw [one_mul,←Real.sqrt_eq_rpow] at b
    have t := mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg (N:ℝ))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at t
    unfold SparseMid.scale
    linarith only [t]
  have est (m : ℕ) (hm : m ≤ 3*N) :
      |(∑ i ∈ range (m+1), theta i) - m| ≤ SparseMid.scale K N := by
    have v := h.2.2.2 1 (by omega) (1:DirichletCharacter ℂ 1) m hm
    have one (i : ℕ) : (1:DirichletCharacter ℂ 1) (i:ZMod 1) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime i 1).mpr (by simp))
    simp only [SparseMid.twist,one,one_mul,GoldbachProgression.principalMainTerm,
      ite_true,←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] at v
    exact v
  have l := (abs_le.mp (est (lo N) (by unfold lo;omega))).1
  have r := (abs_le.mp (est (hi N) (by unfold hi;omega))).2
  have split : range (hi N+1) = range (lo N+1) ∪ band N := by
    ext i
    simp only [mem_range,mem_union,band,mem_Ioc,lo,hi]
    omega
  have d : Disjoint (range (lo N+1)) (band N) := by
    simp only [disjoint_left,mem_range,band,mem_Ioc]
    omega
  rw [split,sum_union d] at r
  have e : 4*(hi N:ℝ) ≤ 4*(lo N:ℝ)+N+4 := by
    exact_mod_cast (show 4*hi N ≤ 4*lo N+N+4 by unfold hi lo; omega)
  have m : singleMass N p ≤ ∑ i ∈ band N, theta i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => theta_nonneg i)
  linarith only [l,r,e,m,cap,bn]

theorem central_target_small :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, p.Prime → N=2*p → centralTarget N < 1/640 := by
  let A := |mass * (2 * (∏' q : ℕ, twin q))|
  have ha : 0 ≤ A := abs_nonneg _
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 6,lim.eventually_ge_atTop (42*A+2)] with N h l
  intro p hp eq
  have a : 42*A+2 ≤ Real.log N := l
  have big : 40*A < (k N:ℝ) := by
    have u : (⌊(Real.log N)^2⌋₊:ℝ) ≤ (k N:ℝ) := by
      exact Nat.cast_le.mpr (le_max_right _ _)
    have v := Nat.lt_floor_add_one ((Real.log N)^2)
    have t := le_self_pow₀ (show 1 ≤ Real.log N by linarith) (show 2 ≠ (0:ℕ) by decide)
    linarith only [u,v,a,t,ha]
  have fac : N.primeFactors.filter (2 < ·) = {p} := by
    ext q
    rw [mem_filter,mem_singleton,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hq,d,_⟩,b⟩
      rw [eq,hq.dvd_mul] at d
      exact ((Nat.dvd_prime hp).mp
        (d.resolve_left (by intro e; have := Nat.le_of_dvd (by decide : 0<2) e;omega))).resolve_left hq.ne_one
    · rintro rfl
      exact ⟨⟨hp,by rw [eq];exact dvd_mul_left ..,by omega⟩,by omega⟩
  have pr : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have pc : 0 < (p:ℝ)-2 := by linarith
  have r : 0 ≤ ((p:ℝ)-1)/((p:ℝ)-2) := div_nonneg (by linarith) pc.le
  have t : ((p:ℝ)-1)/((p:ℝ)-2) ≤ 2 := (div_le_iff₀ pc).mpr (by linarith)
  have kp : 0 < (k N:ℝ) := by linarith
  rw [centralTarget,sigma,fac,prod_singleton,←mul_assoc,div_lt_iff₀ (by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self _) r)
  change A * _ < _
  linarith only [mul_le_mul_of_nonneg_left t ha,big]

end LiLiuCentralCorrelation

open LiLiuCentralCorrelation
open scoped Classical
namespace PrimeWindow

def orderedHits (N p : ℕ) :=
  (reduced N p ×ˢ reduced N p).filter fun u =>
    u.1.Prime ∧ u.2.Prime ∧ u.1+u.2=N

variable {N p : ℕ}

theorem ordered_lower (hp : p.Prime) (eq : N=2*p) :
    2*(Midpoint.pairs p).card ≤ (orderedHits N p).card := by
  let A := (Midpoint.pairs p).image fun h => (p-h,p+h)
  let B := (Midpoint.pairs p).image fun h => (p+h,p-h)
  have r (h) (hh : h ∈ Midpoint.pairs p) :
      (p-h,p+h) ∈ orderedHits N p ∧ (p+h,p-h) ∈ orderedHits N p := by
    obtain ⟨k,x,y⟩ := mem_filter.mp hh
    obtain ⟨a,b,_,d⟩ := Midpoint.bounds k
    have unit {n : ℕ} (hn : n.Prime) (ne : n ≠ p) : n.Coprime p := by
      rw [hn.coprime_iff_not_dvd,Nat.dvd_prime hp]
      exact fun z => z.elim hn.ne_one ne
    have l : p-h ∈ reduced N p :=
      mem_filter.mpr ⟨mem_band.mpr ⟨by omega,by omega⟩,unit x (by omega)⟩
    have u : p+h ∈ reduced N p :=
      mem_filter.mpr ⟨mem_band.mpr ⟨by omega,by omega⟩,unit y (by omega)⟩
    simp only [orderedHits,mem_filter,mem_product]
    exact ⟨⟨⟨l,u⟩,x,y,by omega⟩,⟨⟨u,l⟩,y,x,by omega⟩⟩
  have ca : A.card = (Midpoint.pairs p).card :=
    card_image_of_injective _ (by intro i j e; exact Nat.add_left_cancel (congrArg Prod.snd e))
  have cb : B.card = (Midpoint.pairs p).card :=
    card_image_of_injective _ (by intro i j e; exact Nat.add_left_cancel (congrArg Prod.fst e))
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro q l u
    obtain ⟨i,hi,rfl⟩ := mem_image.mp l
    obtain ⟨j,_,e⟩ := mem_image.mp u
    have a := (Midpoint.bounds (mem_filter.mp hi).1).1
    simp only [Prod.mk.injEq] at e
    omega
  have sub : A ∪ B ⊆ orderedHits N p := by
    intro q h
    rcases mem_union.mp h with u|u
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      exact (r i hi).1
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      exact (r i hi).2
  have k := card_le_card sub
  rw [card_union_of_disjoint d,ca,cb] at k
  omega

theorem pair_floor (hp : p.Prime) (eq : N=2*p) (en : enough N p)
    (lg : 16*width ≤ Real.log N) : (N:ℝ)/640 ≤ pairSum N p := by
  have hn : 0 < N := by have := hp.pos;omega
  have l : 0 < Real.log N := by linarith only [lg,width_pos]
  let f (u : ℕ × ℕ) := if p ∣ u.1+u.2 then theta u.1 * theta u.2 else 0
  have a : ((orderedHits N p).card:ℝ) * (15/16 * Real.log N)^2 ≤ pairSum N p := by
    have ff : pairSum N p = ∑ u ∈ reduced N p ×ˢ reduced N p, f u := by
      rw [sum_product]
      rfl
    rw [ff]
    have logb (n : ℕ) (hn' : n ∈ reduced N p) (pr : n.Prime) :
        15/16 * Real.log N ≤ theta n := by
      rw [theta,ite_eq_left pr]
      unfold width at lg
      linarith only [lg,(band_logs hn (mem_filter.mp hn').1).1]
    calc
      _ = ∑ _u ∈ orderedHits N p, (15/16 * Real.log N)^2 := by simp
      _ ≤ ∑ u ∈ orderedHits N p, f u := by
        apply sum_le_sum
        rintro ⟨x,y⟩ e
        obtain ⟨v,hx,hy,s⟩ := mem_filter.mp e
        obtain ⟨ix,iy⟩ := mem_product.mp v
        have dv : p ∣ x+y := by
          change x+y=N at s
          rw [s,eq]
          exact dvd_mul_left ..
        simp only [f,ite_eq_left dv,pow_two]
        exact mul_le_mul (logb x ix hx) (logb y iy hy) (by positivity) (theta_nonneg x)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro u _ _
        simp only [f]
        split_ifs
        · exact mul_nonneg (theta_nonneg _) (theta_nonneg _)
        · exact le_rfl)
  have cnt : 2*((Midpoint.pairs p).card:ℝ) ≤ (orderedHits N p).card := by
    exact_mod_cast ordered_lower hp eq
  unfold enough at en
  linarith only [a,en,mul_le_mul_of_nonneg_right cnt (sq_nonneg (15/16 * Real.log N)),
    Nat.cast_nonneg (α:=ℝ) N]

end PrimeWindow
end
