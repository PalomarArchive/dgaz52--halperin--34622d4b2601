module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial
variable {σ k : Type} [Field k]

def Lowers (w : σ → ℕ) (s : ℕ) (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) : Prop :=
  ∀ (p : MvPolynomial σ k) (d : ℕ), IsWeightedHomogeneous w p d →
    IsWeightedHomogeneous w (D p) (d - s) ∧ (d < s → D p = 0)

def Negative (w : σ → ℕ) (s : ℕ) (I : Ideal (MvPolynomial σ k))
    (δ : Derivation k (MvPolynomial σ k ⧸ I) (MvPolynomial σ k ⧸ I)) : Prop :=
  ∀ j, ∃ p : MvPolynomial σ k, IsWeightedHomogeneous w p (w j - s) ∧
    (w j < s → p = 0) ∧ δ (Ideal.Quotient.mk I (X j)) = Ideal.Quotient.mk I p

end Halperin
