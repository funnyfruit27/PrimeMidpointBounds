import Midpoint.Mass
import Midpoint.Intervals

/-! # The exceptional set and the Li–Liu central mass test -/

noncomputable section
open Finset Filter
open LiLiuWindowMassNote (mass centralMass)
open LiLiuCentralCorrelation
open scoped Classical

namespace PrimeWindow

/-- The central mass implication alone needs no GRH. -/
theorem central_of_enough :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, p.Prime → N=2*p → enough N p →
      1/640 ≤ centralMass N ∧ centralTarget N < centralMass N := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually_ge_atTop (16*width),central_target_small] with N l c
  intro p hp eq en
  have pos : 0 < (N:ℝ) := Nat.cast_pos.mpr (by have := hp.pos;omega)
  have u := half_le_central hp.pos
  rw [←eq] at u
  have low : 1/640 ≤ centralMass N := by
    rw [←mul_le_mul_iff_left₀ pos]
    linarith only [u,pair_floor hp eq en l]
  exact ⟨low,lt_of_lt_of_le (c p hp eq) low⟩

theorem twist_of_enough (g : PrimeMid.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.Prime → N=2*p → enough N p →
      (N:ℝ)^2*(Real.log N)^2/2048 < twistGap N p ∧
      excess N p ≤ (1/16-1/4096)*(N:ℝ)^2 ∧
      mass/16*(N:ℝ)^2 < twistGap N p ∧ centralTarget N < centralMass N := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [band_upper g,central_of_enough,eventually_ge_atTop 16,
      lim.eventually_ge_atTop (64*width),lim.eventually_ge_atTop (128*mass)]
    with N upper central big lg lm
  intro p _ hp eq en
  have a : 64*width ≤ Real.log N := lg
  have lp : 0 < Real.log N := by linarith only [a,width_pos]
  have nr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have nn := singleMass_nonneg N p
  have cap := pow_le_pow_left₀ nn (show singleMass N p ≤ N by linarith only [upper p,nr]) 2
  have f : (N:ℝ)/3 ≤ p.totient := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show N ≤ p.totient * 3 by rw [Nat.totient_prime hp]; omega)
  have bound := pair_floor hp eq en (by linarith only [a,width_pos])
  have v := mul_le_mul f bound (by positivity) (Nat.cast_nonneg (α:=ℝ) _)
  rw [trace_principal] at v
  have saved : excess N p ≤ (1/16-1/4096)*(N:ℝ)^2 := by
    linarith only [v,pow_le_pow_left₀ nn (upper p) 2,sq_nonneg (N:ℝ)]
  have b := (gap_bounds hp eq big cap (by linarith only [a,width_pos])).1
  have u := pow_le_pow_left₀ (show 0 ≤ 63/64 * Real.log N by positivity)
    (show 63/64 * Real.log N ≤ Real.log N - width by linarith only [a]) 2
  have w := mul_le_mul u v (by positivity) (sq_nonneg _)
  have pos : 0 < (N:ℝ)^2*(Real.log N)^2 := by positivity
  have low : (N:ℝ)^2*(Real.log N)^2/2048 < twistGap N p := by
    linarith only [pos,w,b]
  have mm : 128*mass ≤ Real.log N := lm
  have le : 128*mass ≤ (Real.log N)^2 := mm.trans
    (le_self_pow₀ (by unfold width at a;linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])
      (show 2 ≠ (0:ℕ) by decide))
  exact ⟨low,saved,by linarith only [low,mul_le_mul_of_nonneg_right le (sq_nonneg (N:ℝ))],
    (central p hp eq en).2⟩

end PrimeWindow

open PrimeWindow
namespace SparseMid

theorem square_root (g : PrimeMid.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ((exceptions X).card:ℝ) ≤ C * (Real.sqrt X * Real.log X ^ 8) ∧
    ∀ N ∈ Ico X (2*X), N ∉ exceptions X → ∀ (p : ℕ) [NeZero p],
      p.Prime → N=2*p →
      (N:ℝ)/(1024*(Real.log N)^2) ≤ ((Midpoint.pairs p).card:ℝ) ∧
      1/640 ≤ centralMass N ∧
      (N:ℝ)^2*(Real.log N)^2/2048 < twistGap N p ∧
      excess N p ≤ (1/16-1/4096)*(N:ℝ)^2 ∧
      LiLiuWindowMassNote.mass/16*(N:ℝ)^2 < twistGap N p ∧ centralTarget N < centralMass N := by
  obtain ⟨C,hc,u⟩ := pair_count g
  refine ⟨C,hc,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp (central_of_enough.and (twist_of_enough g))
  filter_upwards [u,eventually_ge_atTop K] with X h k
  refine ⟨h.1,?_⟩
  intro N hn o p _ hp eq
  obtain ⟨a,b⟩ := mem_Ico.mp hn
  have en : enough N p := by
    by_contra w
    exact o (mem_filter.mpr ⟨hn,a,b,p,hp,eq,w⟩)
  obtain ⟨l,r⟩ := hK N (k.trans a)
  exact ⟨h.2 N hn o p hp eq,(l p hp eq en).1,r p hp eq en⟩

theorem no_long_gap (g : PrimeMid.GRH) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℕ in atTop, ∃ p : ℕ,
      p.Prime ∧ Y < p ∧ (p:ℝ) ≤ Y + B*(Real.sqrt Y*Real.log Y^9) ∧
      (↑(2*p:ℕ):ℝ)/(1024*(Real.log (↑(2*p:ℕ)))^2) ≤ ((Midpoint.pairs p).card:ℝ) ∧
      ∀ [NeZero p], (↑(2*p:ℕ):ℝ)^2*(Real.log (↑(2*p:ℕ)))^2/2048 < twistGap (2*p) p ∧
        excess (2*p) p ≤ (1/16-1/4096)*(↑(2*p:ℕ):ℝ)^2 ∧
        LiLiuWindowMassNote.mass/16*(↑(2*p:ℕ):ℝ)^2 < twistGap (2*p) p ∧ centralTarget (2*p) < centralMass (2*p) := by
  obtain ⟨K,hk,u⟩ := interval_count g
  obtain ⟨w,hw⟩ := eventually_atTop.mp (twist_of_enough g)
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [u,small_span K hk,eventually_ge_atTop w,eventually_ge_atTop 2]
    with Y f b h t
  let H := ⌊2*K*spanRate Y⌋₊
  obtain ⟨hp,hs,hl,hu⟩ := b
  have l : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have x : (0:ℝ) < H := Nat.cast_pos.mpr hp
  have v : 0 < ((accepted Y H).card:ℝ) :=
    lt_of_lt_of_le (by positivity) (f H hs hl)
  obtain ⟨p,e⟩ := card_pos.mp (Nat.cast_pos.mp v)
  obtain ⟨c,en⟩ := mem_filter.mp e
  obtain ⟨d,pr⟩ := mem_filter.mp c
  obtain ⟨lo,hi⟩ := mem_Ioc.mp d
  have hi' : (p:ℝ) ≤ Y+(H:ℝ) := by exact_mod_cast hi
  refine ⟨p,pr,lo,hi'.trans (add_le_add le_rfl hu),?_,?_⟩
  · have ln : 0 < Real.log (↑(2*p:ℕ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2*p))
    rw [div_le_iff₀ (by positivity)]
    unfold enough at en
    linarith only [en]
  · intro _
    exact hw (2*p) (by omega) p pr rfl en

end SparseMid
end
