import Mathlib

noncomputable section
namespace PrimeMid

open Finset

/-- Primes in one class modulo six. -/
structure Good (X : ℕ) (A : Finset ℕ) : Prop where
  mem : ∀ a ∈ A, a.Prime ∧ X < a ∧ a ≤ 2 * X
  same : ∀ a ∈ A, ∀ b ∈ A, a % 6 = b % 6

def pairCount (A : Finset ℕ) : ℕ :=
  ((A.product A).filter (fun z => (2 * z.1 - z.2).Prime)).card

def Q (T : ℕ) : Finset ℕ := (Icc 1 T).filter Squarefree

abbrev Ker := ℕ → ℕ → ℝ

def B (A : Finset ℕ) (H : Ker) (f g : ℕ → ℝ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, f a * g b * H a b

def Pos (A : Finset ℕ) (H : Ker) : Prop :=
  ∀ f, 0 ≤ B A H f f

def Dom (A : Finset ℕ) (H J : Ker) : Prop :=
  ∀ f g, 2 * |B A H f g| ≤ B A J f f + B A J g g

def diag (a b : ℕ) : ℝ := if a = b then 1 else 0

def C (p a b : ℕ) : ℝ := (if a % p = b % p then 1 else 0) - 1 / (p : ℝ)

def V (p a b : ℕ) : ℝ :=
  (1 - (p : ℝ) * (if b % p = (2 * a) % p then 1 else 0)) / ((p : ℝ) - 1)

def U (p a b : ℕ) : ℝ :=
  if p ≤ 3 then 0 else
  (1 - 1 / (p : ℝ)) * (2 * (if a % p = b % p then 1 else 0) -
    (if a % p = (2 * b) % p then 1 else 0)) - 1 / (p : ℝ) +
    (if b % p = (2 * a) % p then 1 else 0) / (p : ℝ)

def K (p a b : ℕ) : ℝ :=
  if p ≤ 3 then 1 / ((p : ℝ) - 1) else
  2 * (if a % p = b % p then 1 else 0) - (if b % p = (2 * a) % p then 1 else 0) -
    (if a % p = (2 * b) % p then 1 else 0)

def kp (F : ℕ → Ker) (d a b : ℕ) : ℝ := ∏ p ∈ d.primeFactors, F p a b

def W (D a b : ℕ) : ℝ := ∑ d ∈ Q D, kp U d a b

def ram (q : ℕ) (n : ℤ) : ℝ :=
  ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)

def model (R n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R, (ArithmeticFunction.moebius q : ℝ) * ram q (n : ℤ) / (q.totient : ℝ)

def w (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

def ft (X : ℕ) (H : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (3 * X), (H n : ℂ) * e ((n : ℝ) * α)

def radius (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / 12 : ℝ)⌋₊

def cutoff (X : ℕ) (τ : ℝ) : ℕ := ⌊(X : ℝ) ^ τ⌋₊

def height (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (2 / 3 : ℝ)⌋₊

def PairBound (τ : ℝ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ A : Finset ℕ, Good X A →
    (X : ℝ) ^ (1 - τ / 4) ≤ (A.card : ℝ) →
      (A.card : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * τ)) ≤ (pairCount A : ℝ)

def resonance (X q : ℕ) (β : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
    ∑ n ∈ Icc 1 (3 * X), e ((n : ℝ) * β)

def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

end PrimeMid
