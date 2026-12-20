module

public import Halperin.Base

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial
variable {σ k : Type} [Field k] {w : σ → ℕ} {s g : ℕ}
  {D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
  {I : Ideal (MvPolynomial σ k)}
  {δ : Derivation k (MvPolynomial σ k ⧸ I) (MvPolynomial σ k ⧸ I)}

theorem weighted_induction {P : MvPolynomial σ k → ℕ → Prop}
    (hz : ∀ d, P 0 d) (hc : ∀ c, P (C c) 0)
    (ha : ∀ p q d, P p d → P q d → P (p + q) d)
    (hm : ∀ p d i, IsWeightedHomogeneous w p d → P p d → P (p * X i) (d + w i))
    {p d} (hp : IsWeightedHomogeneous w p d) : P p d := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact hz d
  | add p q _ _ ih jh => exact ha p q d ih jh
  | monomial e c he =>
    subst d
    induction e using Finsupp.induction₂ with
    | zero => simpa using hc c
    | add_single i n e _ hn ih =>
      clear hn
      induction n with
      | zero => simpa using ih
      | succ n jh =>
        rw [Finsupp.single_add, ← add_assoc,
          map_add, Finsupp.weight_single, one_smul, monomial_add_single]
        simpa using hm _ _ i (isWeightedHomogeneous_monomial w _ c rfl) jh

theorem lowers_of_X
    (hx : ∀ j, IsWeightedHomogeneous w (D (X j)) (w j - s) ∧ (w j < s → D (X j) = 0)) :
    Lowers w s D := by
  intro p d hp
  refine weighted_induction (P := fun p d => IsWeightedHomogeneous w (D p) (d - s) ∧ (d < s → D p = 0)) ?_ ?_ ?_ ?_ hp
  · intro d; simp [isWeightedHomogeneous_zero]
  · intro c; simp [isWeightedHomogeneous_zero]
  · intro p q d ih jh
    rw [map_add]
    exact ⟨ih.1.add jh.1, fun h => by rw [ih.2 h, jh.2 h, add_zero]⟩
  · intro p d i hp ih
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    constructor
    · apply IsWeightedHomogeneous.add
      · by_cases h : w i < s
        · rw [(hx i).2 h, mul_zero]
          exact isWeightedHomogeneous_zero _ _ _
        · rw [show d + w i - s = d + (w i - s) by omega]
          exact hp.mul (hx i).1
      · by_cases h : d < s
        · rw [ih.2 h, mul_zero]
          exact isWeightedHomogeneous_zero _ _ _
        · rw [show d + w i - s = w i + (d - s) by omega]
          exact (isWeightedHomogeneous_X k w i).mul ih.1
    · intro h
      rw [(hx i).2 (by omega), ih.2 (by omega), mul_zero, mul_zero, add_zero]


theorem lift_commuting (hδ : Negative w s I δ) :
    ∃ D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k),
      Lowers w s D ∧ ∀ p, δ (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I (D p) := by
  choose f hf using hδ
  let D := mkDerivation k f
  refine ⟨D, lowers_of_X (fun i => ?_), ?_⟩
  · rw [show D = mkDerivation k f from rfl, mkDerivation_X]
    exact ⟨(hf i).1, (hf i).2.1⟩
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [derivation_C, map_zero, ← algebraMap_eq, Ideal.Quotient.mk_algebraMap,
        Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, (hf i).2.2, map_add, D, mkDerivation_X]

theorem negative_on_homogeneous (hδ : Negative w s I δ) {p d}
    (hp : IsWeightedHomogeneous w p d) :
    ∃ q : MvPolynomial σ k, IsWeightedHomogeneous w q (d - s) ∧
      (d < s → q = 0) ∧ δ (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I q := by
  obtain ⟨D, hD, h⟩ := lift_commuting hδ
  exact ⟨D p, (hD p d hp).1, (hD p d hp).2, h p⟩

theorem lift_derivation (hδ : Negative w s I δ) (hne : δ ≠ 0) :
    ∃ D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k),
      Lowers w s D ∧ (∀ p ∈ I, D p ∈ I) ∧ ∃ j, D (X j) ∉ I := by
  obtain ⟨D, hD, h⟩ := lift_commuting hδ
  refine ⟨D, hD, ?_, ?_⟩
  · intro p hp
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  by_contra! hx
  apply hne
  apply Derivation.ext
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [h]
  change Ideal.Quotient.mk I (D p) = 0
  induction p using MvPolynomial.induction_on with
  | C c => rw [derivation_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (hx i), hp, mul_zero, mul_zero, add_zero]

theorem dvd_shift (hg : ∀ i, g ∣ w i) (hD : Lowers w s D) {j : σ} (hj : D (X j) ≠ 0) :
    g ∣ s := by
  have h := hD (X j) _ (isWeightedHomogeneous_X k w j)
  have hs := not_lt.mp (mt h.2 hj)
  obtain ⟨e, he⟩ := support_nonempty.mpr hj
  have heq : Finsupp.weight w e = w j - s := h.1 (mem_support_iff.mp he)
  have he' : g ∣ Finsupp.weight w e := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.dvd_sum fun i _ => by rw [smul_eq_mul]; exact dvd_mul_of_dvd_right (hg i) _
  rw [heq] at he'
  simpa only [Nat.sub_sub_self hs] using Nat.dvd_sub (hg j) he'

end Halperin
