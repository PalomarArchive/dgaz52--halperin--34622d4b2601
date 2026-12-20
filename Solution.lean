module

public import Halperin.Small
public import Halperin.ExtraDegrees
public import Halperin.Invariants

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial
variable {σ ι k : Type} [Field k] {w : σ → ℕ} {s W : ℕ}
    {d : ι → ℕ} {f : ι → MvPolynomial σ k}
/-- The variable test is equivalent to shifting every homogeneous piece. -/
theorem weightCriterion {I : Ideal (MvPolynomial σ k)}
    (δ : Derivation k (MvPolynomial σ k ⧸ I) (MvPolynomial σ k ⧸ I)) :
    Negative w s I δ ↔ ∀ p n, IsWeightedHomogeneous w p n →
      ∃ q : MvPolynomial σ k, IsWeightedHomogeneous w q (n - s) ∧
        (n < s → q = 0) ∧ δ (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I q := by
  exact ⟨fun h _ _ hp => negative_on_homogeneous h hp,
    fun h i => h _ _ (isWeightedHomogeneous_X k w i)⟩

variable [Fintype ι]

/-- Each degree in an irredundant presentation occurs in every homogeneous presentation. -/
theorem intrinsicDegrees {κ : Type} [Fintype κ] {g : κ → MvPolynomial σ k} {e : κ → ℕ}
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (hg : ∀ j, IsWeightedHomogeneous w (g j) (e j))
    (hirr : ∀ i, f i ∉ Ideal.span (f '' {j | j ≠ i}))
    (heq : Ideal.span (Set.range f) = Ideal.span (Set.range g)) :
    Finset.univ.image d ⊆ Finset.univ.image e := by
  exact levels_subset hf hg hirr heq

/-- The generator threshold bounds all nonzero homogeneous elements of the ideal. -/
theorem initialDegree (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    {p : MvPolynomial σ k} {n : ℕ} (hp : IsWeightedHomogeneous w p n)
    (hne : p ≠ 0) (hm : p ∈ Ideal.span (Set.range f)) : ∃ i, d i ≤ n := by
  exact min_le hf hp hne hm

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
  by_contra hn
  obtain ⟨i,hi⟩ := bound hw hW hf hs hδ hn
  exact (hd i).not_ge hi

/-- Theorem B, part 2. One bound works for every positive shift. -/
theorem theoremBGcd (hw : ∀ i, 0 < w i) (hW : ∀ i, w i ≤ W)
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (hs : 0 < s)
    (hδ : Negative w s (Ideal.span (Set.range f)) δ)
    (hd : ∀ i, ((Finset.univ.image d).card - 1) * (W - Finset.univ.gcd w) < d i) :
    δ = 0 := by
  by_contra hn
  obtain ⟨D,hD,_,j,hj⟩ := lift_derivation hδ hn
  have hg : Finset.univ.gcd w ∣ s :=
    dvd_shift (fun i => Finset.gcd_dvd (Finset.mem_univ i)) hD
      (j := j) (fun e => hj (e.symm ▸ Ideal.zero_mem _))
  exact hn (theoremBWeight hw hW hf hs hδ fun i =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.le_of_dvd hs hg) W)) (hd i))

/-- Theorem A. The optimal generalized Halperin conjecture of Chen and Yau. -/
theorem theoremA (hw : ∀ i, 0 < w i) (hW : ∀ i, w i ≤ W)
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (hs : 0 < s)
    (hδ : Negative w s (Ideal.span (Set.range f)) δ)
    (hd : ∀ i, (Fintype.card ι - 1) * (W - 1) < d i) : δ = 0 := by
  apply theoremBWeight hw hW hf hs hδ
  intro i
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.sub_le_sub_right
    (Finset.card_image_le.trans Finset.card_univ.le) 1) (Nat.sub_le_sub_left hs W)) (hd i)

/-- The exceptional small presentations in Theorem D. -/
theorem atMostTwo (hw : ∀ i, 0 < w i) (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (hne : ∀ i, f i ≠ 0) (hc : Fintype.card ι ≤ 2) (hs : 0 < s)
    (hδ : Negative w s (Ideal.span (Set.range f)) δ) : δ = 0 := by
  exact small hw hf hne hc hs hδ

/-- Equal weights exclude every negative shift. -/
theorem equalWeights (hw : 0 < W) (hconst : ∀ i, w i = W)
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (hd : ∀ i, 0 < d i)
    (hs : 0 < s) (hδ : Negative w s (Ideal.span (Set.range f)) δ) : δ = 0 := by
  by_contra hn
  obtain ⟨D,hD,_,j,hj⟩ := lift_derivation hδ hn
  have hg : W ∣ s := dvd_shift (fun i => (hconst i).symm ▸ dvd_refl W) hD
    (j := j) (fun e => hj (e.symm ▸ Ideal.zero_mem _))
  apply hn (theoremBWeight (fun i => by rw [hconst]; exact hw)
    (fun i => (hconst i).le) hf hs hδ _)
  intro i
  simpa [Nat.sub_eq_zero_of_le (Nat.le_of_dvd hs hg)] using hd i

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
  have hwW : w ≤ W := (by simpa using Nat.mul_le_mul_right w he : w ≤ e*w).trans hlt.le
  exact ⟨sharp_weights_bool hwW, sharp_degrees_bool hlt,
    sharp (k := k) hr he hw hlt⟩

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
  have hwW : w ≤ W := (by simpa using Nat.mul_le_mul_right w he : w ≤ e*w).trans hlt.le
  exact ⟨sharp_weights τ hwW, sharp_degrees τ hlt,
    sharp_extra k τ hr he hw hlt⟩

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
  have h : g ∣ W - g := Nat.dvd_sub hdiv (dvd_refl _)
  obtain ⟨e,he⟩ := h
  rw [mul_comm] at he
  have he' : 0 < e := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at he; omega
  obtain ⟨⟨hgc,_⟩,⟨hc,hl,_⟩,f,hf,hi,ha,δ,hδ,hn⟩ :=
    optimality k hr he' hg (show e*g < W by omega)
  refine ⟨fun i => (r-i.val)*W + i.val*e*g, f, hgc.trans (Nat.gcd_eq_right hdiv), hc,
    ?_, hf, hi, ha, δ, ?_, hn⟩
  · rwa [he, ← mul_assoc]
  · rwa [show W - e*g = g by omega] at hδ

end Halperin
