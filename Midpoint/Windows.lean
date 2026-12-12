import Midpoint.Model

/-! # Short positive offsets and a common test window for each target block -/

namespace Midpoint
open Finset

def short (p : ℕ) := (range p).filter fun h => p < 16*h ∧ 8*h < p
def pairs (p : ℕ) := (short p).filter fun h => (p-h).Prime ∧ (p+h).Prime

theorem bounds {p h : ℕ} (hh : h ∈ short p) :
    0 < h ∧ h < p ∧ p < 16*h ∧ 8*h < p := by
  unfold short at hh
  simp only [mem_range, mem_filter] at hh
  omega

end Midpoint

noncomputable section
open Finset Filter PrimeMid
open scoped Classical
namespace PrimeWindow

open MeasureTheory

def poly (m : ℕ) (f : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range (m+1), (f i:ℂ) * e ((i:ℝ)*t)

def conv (X : ℕ) (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (3*X+1), f i * (if i < n ∧ n-i ≤ 3*X then g (n-i) else 0)

theorem conv_eq (X n : ℕ) (f g : ℕ → ℝ) :
    conv X f g n = ∑ i ∈ range (3*X+1), ∑ j ∈ Icc 1 (3*X),
      if n=i+j then f i * g j else 0 := by
  apply sum_congr rfl
  intro i _
  by_cases h : i < n ∧ n-i ≤ 3*X
  · rw [ite_eq_left h,sum_eq_single_of_mem (n-i) (mem_Icc.mpr (by omega)),
        ite_eq_left (show n=i+(n-i) by omega)]
    intro j _ ne
    exact ite_eq_right (by omega)
  · rw [ite_eq_right h,mul_zero]
    symm
    exact sum_eq_zero (fun j hj => ite_eq_right (by have := mem_Icc.mp hj;omega))

theorem poly_conv (X : ℕ) (f g : ℕ → ℝ) (t : ℝ) :
    poly (6*X) (conv X f g) t = poly (3*X) f t * ft X g t := by
  unfold poly ft
  simp only [conv_eq,Complex.ofReal_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hm : i+j ∈ range (6*X+1) := by
    have := mem_range.mp hi
    have := mem_Icc.mp hj
    apply mem_range.mpr
    omega
  rw [sum_eq_single_of_mem (i+j) hm,ite_eq_left rfl, Complex.ofReal_mul,Nat.cast_add,add_mul]
  · have a (x y : ℝ) : e (x+y) = e x*e y := by
      simp only [e,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    rw [a]
    ring
  · intro b _ hb
    rw [ite_eq_right hb,Complex.ofReal_zero,zero_mul]

theorem parseval (m : ℕ) (f : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, ‖poly m f t‖^2) = ∑ i ∈ range (m+1), (f i)^2 :=
  WindowBessel.finiteParseval m f

def mask (l u n : ℕ) : ℝ := if l < n ∧ n ≤ u then w n else 0

theorem mask_loss {X l u : ℕ} (_h : l < u) :
    ∑ i ∈ range (3*X+1), (mask l u i)^2 ≤ 4*(↑(3*X:ℕ):ℝ)*Real.log (3*X:ℕ) := by
  let x := 3*X
  have a : (∑ i ∈ range (x+1), w i) = Chebyshev.theta x := by
    rw [Chebyshev.theta,Nat.floor_natCast,sum_filter,
        show range (x+1)=insert 0 (Ioc 0 x) by ext j; simp,
        sum_insert (by simp),show w 0=0 by simp [w],zero_add]
    rfl
  have lx := Real.log_natCast_nonneg x
  calc
    _ ≤ ∑ k ∈ range (x+1), w k*Real.log x := by
      apply sum_le_sum
      intro k hk
      have hn : 0 ≤ w k := class_split_aux_w_nonneg k
      have b : w k ≤ Real.log x := by
        unfold w
        split
        · rename_i hp
          exact Real.log_le_log (by exact_mod_cast hp.pos)
            (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))
        · exact lx
      unfold mask
      split
      · rw [sq]; exact mul_le_mul_of_nonneg_left b hn
      · simpa only [zero_pow (by decide : 2 ≠ (0:ℕ))] using mul_nonneg hn lx
    _ ≤ _ := by
      rw [←sum_mul,a]
      have l4 : Real.log 4 ≤ 4 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
      exact mul_le_mul_of_nonneg_right ((Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right l4 (Nat.cast_nonneg _))) lx

theorem on_window {X l u N : ℕ} (hu : u < N) (hn : N ≤ 3*X) (g : ℕ → ℝ) :
    conv X (mask l u) g N = ∑ i ∈ Ioc l u, w i*g (N-i) := by
  have q : (range (3*X+1)).filter (fun i => l < i ∧ i ≤ u) = Ioc l u := by
    ext i
    simp only [mem_range,mem_filter,mem_Ioc]
    omega
  unfold conv
  simp only [mask,ite_mul,zero_mul]
  rw [←sum_filter,q]
  refine sum_congr rfl fun i hi => ?_
  have a := mem_Ioc.mp hi
  rw [ite_eq_left (by omega : i<N ∧ N-i ≤ 3*X)]

end PrimeWindow
end

noncomputable section
open Finset Filter PrimeMid
open scoped Classical
namespace PrimeWindow


def lo (M : ℕ) := (4*M)/27
def hi (M : ℕ) := (5*M)/33
def span (X : ℕ) := X/64+1

variable {X M N p : ℕ}

theorem edges (hx : 4096 ≤ X) (hm : X ≤ M) (hu : M ≤ 3*X) :
    X ≤ 8 * lo M ∧ hi M ≤ X ∧ lo M < hi M ∧ X + 384*lo M ≤ 384*hi M := by
  unfold lo hi
  omega

theorem nested (hx : 4096 ≤ X) (hm : X ≤ M)
    (hn : N ∈ Ico (M-span X) M) :
    7*N ≤ 16*(3*lo M) ∧ 32*(3*hi M) < 15*N ∧ 3*hi M < N := by
  rw [mem_Ico] at hn
  unfold span at hn
  unfold lo hi
  omega

theorem left_count (eq : N=2*p) (hx : 4096 ≤ X) (hm : X ≤ M)
    (hn : N ∈ Ico (M-span X) M) :
    ((Ioc (3*lo M) (3*hi M)).filter (fun n => n.Prime ∧ (N-n).Prime)).card ≤
      (Midpoint.pairs p).card := by
  have b := nested hx hm hn
  apply card_le_card_of_injOn (fun n => p-n)
  · intro n h
    obtain ⟨u,r,s⟩ := mem_filter.mp h
    rw [mem_Ioc] at u
    change p-n ∈ Midpoint.pairs p
    apply mem_filter.mpr
    rw [show p-(p-n) = n by omega,show p+(p-n) = N-n by omega]
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩,r,s⟩
  · intro i a j d h
    have u := mem_Ioc.mp (mem_filter.mp a).1
    have v := mem_Ioc.mp (mem_filter.mp d).1
    change p-i=p-j at h
    omega

theorem pair_cap (eq : N=2*p) (hx : 4096 ≤ X) (hm : X ≤ M)
    (hn : N ∈ Ico (M-span X) M) :
    ∑ n ∈ Ioc (3*lo M) (3*hi M), w n*w (N-n) ≤
      ((Midpoint.pairs p).card:ℝ)*(Real.log N)^2 := by
  have b := nested hx hm hn
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (left_count eq hx hm hn)) (sq_nonneg _))
  rw [←nsmul_eq_mul,←sum_const,sum_filter]
  apply sum_le_sum
  intro n t
  have a := mem_Ioc.mp t
  by_cases h : n.Prime ∧ (N-n).Prime
  · rw [ite_eq_left h,w,w,ite_eq_left h.1,ite_eq_left h.2,sq]
    exact mul_le_mul
      (Real.log_le_log (Nat.cast_pos.mpr h.1.pos) (Nat.cast_le.mpr (by omega)))
      (Real.log_le_log (Nat.cast_pos.mpr h.2.pos) (Nat.cast_le.mpr (Nat.sub_le N n)))
      (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  · rw [ite_eq_right h]
    unfold w
    by_cases r : n.Prime
    · rw [ite_eq_right (show ¬(N-n).Prime from fun s => h ⟨r,s⟩),mul_zero]
    · rw [ite_eq_right r,zero_mul]

end PrimeWindow
end

noncomputable section
open Finset Filter PrimeMid
open scoped Classical
namespace PrimeWindow


variable {X M N p R : ℕ} {C : ℝ}

theorem interval_diff {a b : ℕ} (h : a ≤ b) (N R : ℕ) :
    (∑ n ∈ Ioc (3*a) (3*b), w n * model R (N-n)) =
      blockSum b R N - blockSum a R N := by
  have d : Disjoint (Icc 1 (3*a)) (Ioc (3*a) (3*b)) := by
    rw [disjoint_left]
    intro i hi hj
    have := mem_Icc.mp hi
    have := mem_Ioc.mp hj
    omega
  have v : Icc 1 (3*a) ∪ Ioc (3*a) (3*b) = Icc 1 (3*b) := by
    ext n
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  unfold blockSum
  rw [← v,sum_union d,add_sub_cancel_left]

def WellAt (X R : ℕ) (A : ℝ) : Prop :=
  4096 ≤ X ∧ 2 ≤ R ∧ 8*R ≤ X ∧
  (∀ t ∈ Set.Icc (0:ℝ) 1, ‖ft X (fun n => w n-model R n) t‖ ≤
    A) ∧
  ∀ U N : ℕ, R ≤ U → U ≤ X → 3*U ≤ N →
    |blockSum U R N - 3*(U:ℝ)*series N R| ≤ X / (1024:ℝ)

variable {A : ℝ}

theorem reflected_lower (h : WellAt X R A) (hm : X ≤ M) (hu : M ≤ 3*X)
    (hn : N ∈ Ico (M-span X) M) (hx : X ≤ N) (hp : p.Prime) (eq : N=2*p) :
    (X:ℝ)/1024 * 6 ≤ ∑ n ∈ Ioc (3*lo M) (3*hi M), w n*model R (N-n) := by
  obtain ⟨hx0,hr,hs,_,he⟩ := h
  obtain ⟨u,b,v,z⟩ := edges hx0 hm hu
  have t := (nested hx0 hm hn).2.2
  have loe := (abs_le.mp (he (lo M) N (by omega) (by omega) (by omega))).2
  have hie := (abs_le.mp (he (hi M) N (by omega) b t.le)).1
  have pos := series_pos hp (by omega : R < p) hr
  rw [← eq] at pos
  have q : (X:ℝ) + 384 * (lo M:ℝ) ≤ 384 * (hi M:ℝ) := by exact_mod_cast z
  have w : (0:ℝ) ≤ (hi M:ℝ)-lo M := sub_nonneg.mpr (Nat.cast_le.mpr v.le)
  rw [interval_diff v.le]
  linarith only [mul_le_mul_of_nonneg_left pos w,q,loe,hie]

/-- Count a positive offset once. -/
def enough (N p : ℕ) : Prop :=
    (N:ℝ) ≤ 1024*((Midpoint.pairs p).card:ℝ)*(Real.log N)^2

def fails (X N : ℕ) : Prop :=
  X ≤ N ∧ N < 2*X ∧ ∃ p : ℕ, p.Prime ∧ N=2*p ∧ ¬enough N p

def residual (X M R : ℕ) := conv X (mask (3*lo M) (3*hi M))
  (fun k => w k - model R k)

def exceptions (X : ℕ) := (Ico X (2*X)).filter (fails X)

def centers (Y H : ℕ) := (Ioc Y (Y+H)).filter Nat.Prime
def accepted (Y H : ℕ) := (centers Y H).filter (fun p => enough (2*p) p)

variable {Y H : ℕ}

theorem failed_centers (hs : H < Y) :
    (centers Y H).card ≤ (accepted Y H).card + (exceptions (2*Y)).card := by
  let B := (centers Y H).filter fun p => ¬enough (2*p) p
  have sub : B.image (fun p => 2*p) ⊆ exceptions (2*Y) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨u,v⟩ := mem_filter.mp hp
    obtain ⟨t,w⟩ := mem_filter.mp u
    have a := mem_Ioc.mp t
    have b : 2*p ∈ Ico (2*Y) (2*(2*Y)) := mem_Ico.mpr ⟨by omega,by omega⟩
    exact mem_filter.mpr ⟨b,(mem_Ico.mp b).1,(mem_Ico.mp b).2,p,w,rfl,v⟩
  have card := card_le_card sub
  rw [card_image_of_injective B (show Function.Injective (fun p : ℕ => 2*p) by
      intro p q k;dsimp at k;omega)] at card
  have eq : (accepted Y H).card + B.card = (centers Y H).card :=
    card_filter_add_card_filter_not (s:=centers Y H) (fun p => enough (2*p) p)
  omega


end PrimeWindow
end
