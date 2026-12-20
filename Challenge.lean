module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial
variable {σ ι k : Type} [Field k] {w : σ → ℕ} {s W : ℕ}
    {d : ι → ℕ} {f : ι → MvPolynomial σ k}

/-- Test the degree shift on the classes of variables. See weightCriterion below. -/
def Negative (w : σ → ℕ) (s : ℕ) (I : Ideal (MvPolynomial σ k))
    (δ : Derivation k (MvPolynomial σ k ⧸ I) (MvPolynomial σ k ⧸ I)) : Prop :=
  ∀ j, ∃ p : MvPolynomial σ k, IsWeightedHomogeneous w p (w j - s) ∧
    (w j < s → p = 0) ∧ δ (Ideal.Quotient.mk I (X j)) = Ideal.Quotient.mk I p

/-- The variable test is equivalent to shifting every homogeneous piece. -/
theorem weightCriterion {I : Ideal (MvPolynomial σ k)}
    (δ : Derivation k (MvPolynomial σ k ⧸ I) (MvPolynomial σ k ⧸ I)) :
    Negative w s I δ ↔ ∀ p n, IsWeightedHomogeneous w p n →
      ∃ q : MvPolynomial σ k, IsWeightedHomogeneous w q (n - s) ∧
        (n < s → q = 0) ∧ δ (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I q := by
  sorry

variable [Fintype ι]

/-- Each degree in an irredundant presentation occurs in every homogeneous presentation. -/
theorem intrinsicDegrees {κ : Type} [Fintype κ] {g : κ → MvPolynomial σ k} {e : κ → ℕ}
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (hg : ∀ j, IsWeightedHomogeneous w (g j) (e j))
    (hirr : ∀ i, f i ∉ Ideal.span (f '' {j | j ≠ i}))
    (heq : Ideal.span (Set.range f) = Ideal.span (Set.range g)) :
    Finset.univ.image d ⊆ Finset.univ.image e := by
  sorry

/-- The generator threshold bounds all nonzero homogeneous elements of the ideal. -/
theorem initialDegree (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    {p : MvPolynomial σ k} {n : ℕ} (hp : IsWeightedHomogeneous w p n)
    (hne : p ≠ 0) (hm : p ∈ Ideal.span (Set.range f)) : ∃ i, d i ≤ n := by
  sorry

section
variable [Fintype σ] [CharZero k]
    [IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range f))]
    {δ : Derivation k (MvPolynomial σ k ⧸ Ideal.span (Set.range f))
      (MvPolynomial σ k ⧸ Ideal.span (Set.range f))}

/-- Theorem B, part 1. The count is of distinct degrees, even for a redundant family. -/
theorem theoremBWeight (hw : ∀ i, 0 < w i) (hW : ∀ i, w i ≤ W)
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (hs : 0 < s)
    (hδ : Negative w s (Ideal.span (Set.range f)) δ)
    (hd : ∀ i, ((Finset.univ.image d).card - 1) * (W - s) < d i) : δ = 0 := by
  sorry

/-- Theorem B, part 2. One bound works for every positive shift. -/
theorem theoremBGcd (hw : ∀ i, 0 < w i) (hW : ∀ i, w i ≤ W)
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (hs : 0 < s)
    (hδ : Negative w s (Ideal.span (Set.range f)) δ)
    (hd : ∀ i, ((Finset.univ.image d).card - 1) * (W - Finset.univ.gcd w) < d i) :
    δ = 0 := by
  sorry

/-- Theorem A. The optimal generalized Halperin conjecture of Chen and Yau. -/
theorem theoremA (hw : ∀ i, 0 < w i) (hW : ∀ i, w i ≤ W)
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (hs : 0 < s)
    (hδ : Negative w s (Ideal.span (Set.range f)) δ)
    (hd : ∀ i, (Fintype.card ι - 1) * (W - 1) < d i) : δ = 0 := by
  sorry

/-- The exceptional small presentations in Theorem D. -/
theorem atMostTwo (hw : ∀ i, 0 < w i) (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (hne : ∀ i, f i ≠ 0) (hc : Fintype.card ι ≤ 2) (hs : 0 < s)
    (hδ : Negative w s (Ideal.span (Set.range f)) δ) : δ = 0 := by
  sorry

/-- Equal weights exclude every negative shift. -/
theorem equalWeights (hw : 0 < W) (hconst : ∀ i, w i = W)
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (hd : ∀ i, 0 < d i)
    (hs : 0 < s) (hδ : Negative w s (Ideal.span (Set.range f)) δ) : δ = 0 := by
  sorry

end

/-- Equality in the degree bound. Set w = 1 and e = W - s for shift s. -/
theorem optimality (k : Type) [Field k]
    {r e w W : ℕ} (hr : 2 ≤ r) (he : 0 < e) (hw : 0 < w) (hlt : e*w < W) :
    let v : Bool → ℕ := (fun b : Bool => if b then W else w)
    let d : Fin (r+1) → ℕ := (fun i : Fin (r+1) => (r-i.val)*W + i.val*e*w)
    (Finset.univ.gcd v = Nat.gcd W w ∧ IsGreatest (Set.range v) W) ∧
    ((Finset.univ.image d).card = r+1 ∧
      IsLeast (Set.range d) (r*e*w) ∧ IsGreatest (Set.range d) (r*W)) ∧
    ∃ f : Fin (r+1) → MvPolynomial Bool k,
      (∀ i, IsWeightedHomogeneous v (f i) (d i)) ∧
      (∀ i, f i ∉ Ideal.span (f '' {j | j ≠ i})) ∧
      IsArtinianRing (MvPolynomial Bool k ⧸ Ideal.span (Set.range f)) ∧
      ∃ δ : Derivation k (MvPolynomial Bool k ⧸ Ideal.span (Set.range f))
        (MvPolynomial Bool k ⧸ Ideal.span (Set.range f)),
        Negative v (W-e*w) (Ideal.span (Set.range f)) δ ∧ δ ≠ 0 := by
  sorry

/-- Equality in the degree bound. Set w = 1 and e = W - s for shift s. -/
theorem optimalityAll (k : Type) [Field k] (τ : Type) [Fintype τ] [DecidableEq τ]
    {r e w W : ℕ} (hr : 2 ≤ r) (he : 0 < e) (hw : 0 < w) (hlt : e*w < W) :
    let v : (Bool ⊕ τ) → ℕ := Sum.elim (fun b : Bool => if b then W else w) (fun _ => w)
    let d : (Fin (r+1) ⊕ τ) → ℕ := Sum.elim (fun i : Fin (r+1) => (r-i.val)*W + i.val*e*w) (fun _ => r*e*w)
    (Finset.univ.gcd v = Nat.gcd W w ∧ IsGreatest (Set.range v) W) ∧
    ((Finset.univ.image d).card = r+1 ∧
      IsLeast (Set.range d) (r*e*w) ∧ IsGreatest (Set.range d) (r*W)) ∧
    ∃ f : (Fin (r+1) ⊕ τ) → MvPolynomial (Bool ⊕ τ) k,
      (∀ i, IsWeightedHomogeneous v (f i) (d i)) ∧
      (∀ i, f i ∉ Ideal.span (f '' {j | j ≠ i})) ∧
      IsArtinianRing (MvPolynomial (Bool ⊕ τ) k ⧸ Ideal.span (Set.range f)) ∧
      ∃ δ : Derivation k (MvPolynomial (Bool ⊕ τ) k ⧸ Ideal.span (Set.range f))
        (MvPolynomial (Bool ⊕ τ) k ⧸ Ideal.span (Set.range f)),
        Negative v (W-e*w) (Ideal.span (Set.range f)) δ ∧ δ ≠ 0 := by
  sorry

/-- Exact attainment of the gcd threshold. Taking g = 1 gives equality in Theorem A. -/
theorem optimalityGcd (k : Type) [Field k] {r g W : ℕ}
    (hr : 2 ≤ r) (hg : 0 < g) (hdiv : g ∣ W) (hlt : g < W) :
    let v := fun b : Bool => if b then W else g
    ∃ (d : Fin (r+1) → ℕ) (f : Fin (r+1) → MvPolynomial Bool k),
      Finset.univ.gcd v = g ∧ (Finset.univ.image d).card = r+1 ∧
      IsLeast (Set.range d) (r * (W - g)) ∧
      (∀ i, IsWeightedHomogeneous v (f i) (d i)) ∧
      (∀ i, f i ∉ Ideal.span (f '' {j | j ≠ i})) ∧
      IsArtinianRing (MvPolynomial Bool k ⧸ Ideal.span (Set.range f)) ∧
      ∃ δ : Derivation k (MvPolynomial Bool k ⧸ Ideal.span (Set.range f))
        (MvPolynomial Bool k ⧸ Ideal.span (Set.range f)),
        Negative v g (Ideal.span (Set.range f)) δ ∧ δ ≠ 0 := by
  sorry

end Halperin
