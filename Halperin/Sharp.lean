module

public import Halperin.Base
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial
variable {k : Type} [Field k]

theorem finite_quot {σ : Type} [Finite σ] {I : Ideal (MvPolynomial σ k)}
    (h : ∀ j : σ, ∃ n : ℕ, (X j)^n ∈ I) : IsArtinianRing (MvPolynomial σ k ⧸ I) := by
  let π := Ideal.Quotient.mkₐ k I
  let S := Set.range (X : σ → MvPolynomial σ k)
  have ht : Algebra.adjoin k (π '' S) = ⊤ := by
    rw [← AlgHom.map_adjoin, show S = _ from rfl, MvPolynomial.adjoin_range_X,
      Algebra.map_top, (AlgHom.range_eq_top π).mpr (Ideal.Quotient.mkₐ_surjective k I)]
  have hi : ∀ z ∈ π '' S, IsIntegral k z := by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨n, hn⟩ := h j
    refine ⟨Polynomial.X ^ n, Polynomial.monic_X_pow _, ?_⟩
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  have hf := Algebra.finite_adjoin_of_finite_of_isIntegral ((Set.finite_range _).image π) hi
  rw [ht] at hf
  have : Module.Finite k (MvPolynomial σ k ⧸ I) :=
    Module.Finite.of_surjective (Subalgebra.topEquiv (R := k) (A := MvPolynomial σ k ⧸ I)).toLinearEquiv.toLinearMap
      Subalgebra.topEquiv.surjective
  exact IsArtinianRing.of_finite k _

theorem descend {σ : Type} {I : Ideal (MvPolynomial σ k)}
    (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) (h : ∀ p ∈ I, D p ∈ I) :
    ∃ δ : Derivation k (MvPolynomial σ k ⧸ I) (MvPolynomial σ k ⧸ I),
      ∀ p, δ (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I (D p) := by
  let L := (Ideal.Quotient.mkₐ k I).toLinearMap.comp D.toLinearMap
  have hk : I.restrictScalars k ≤ LinearMap.ker L :=
    fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr (h p hp)
  let F : (MvPolynomial σ k ⧸ I) →ₗ[k] (MvPolynomial σ k ⧸ I) :=
    (I.restrictScalars k).liftQ L hk
  have app (p) : F (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I (D p) := rfl
  refine ⟨⟨F, ?_, ?_⟩, app⟩
  · simpa using app 1
  · intro a b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, app, app, app, D.leibniz]
    simp [smul_eq_mul]

private def stair (r e : ℕ) (i : Fin (r+1)) : MvPolynomial Bool k :=
  X true ^ (r-i.val) * X false ^ (i.val*e)

private theorem stair_divides {r e : ℕ} {T : Set (Fin (r+1))} {a b : ℕ}
    (h : (X true ^ a * X false ^ b : MvPolynomial Bool k) ∈ Ideal.span (stair r e '' T)) :
    ∃ i ∈ T, r-i.val ≤ a ∧ i.val*e ≤ b := by
  let v : ℕ → ℕ → Bool →₀ ℕ := fun x y => Finsupp.single true x + Finsupp.single false y
  have eq (x y : ℕ) : (X true ^ x * X false ^ y : MvPolynomial Bool k) = monomial (v x y) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  let f := fun i : Fin (r+1) => v (r-i.val) (i.val*e)
  have hh : (stair r e '' T : Set (MvPolynomial Bool k)) =
      (fun d => monomial d (1 : k)) '' (f '' T) := by
    rw [Set.image_image]
    exact congrArg (fun g => g '' T) (funext fun i => eq _ _)
  rw [hh, eq, mem_ideal_span_monomial_image] at h
  obtain ⟨_, ⟨i, hi, rfl⟩, hv⟩ := h (v a b) (by simp)
  exact ⟨i, hi, by simpa [f, v] using hv true, by simpa [f, v] using hv false⟩

private theorem stair_preserved (r e : ℕ)
    (D : Derivation k (MvPolynomial Bool k) (MvPolynomial Bool k))
    (hx : D (X true) = X false ^ e) (hy : D (X false) = 0) :
    ∀ p ∈ Ideal.span (Set.range (stair (k := k) r e)),
      D p ∈ Ideal.span (Set.range (stair (k := k) r e)) := by
  intro p hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul a b hb ih =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hb)
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    rw [stair, D.leibniz, D.leibniz_pow, D.leibniz_pow, hy, hx]
    simp only [smul_eq_mul, mul_smul_comm]
    by_cases hi : i.val = r
    · simp [hi]
    let j : Fin (r+1) := ⟨i.val+1, by omega⟩
    have hj : stair (k := k) r e j ∈ Ideal.span (Set.range (stair r e)) :=
      Ideal.subset_span (Set.mem_range_self j)
    rw [stair, show j.val = i.val+1 by rfl, Nat.add_mul, one_mul, pow_add,
      show r - (i.val+1) = r-i.val-1 by omega] at hj
    convert Ideal.mul_mem_left _ ((r-i.val : ℕ) : MvPolynomial Bool k) hj using 1
    simp only [nsmul_eq_mul]
    ring

theorem sharp {r e w W : ℕ} (hr : 2 ≤ r) (he : 0 < e) (_hw : 0 < w) (hlt : e*w < W) :
    ∃ f : Fin (r+1) → MvPolynomial Bool k,
      (∀ i, IsWeightedHomogeneous (fun b : Bool => if b then W else w) (f i)
        ((r-i.val)*W + i.val*e*w)) ∧
      (∀ i, f i ∉ Ideal.span (f '' {j | j ≠ i})) ∧
      IsArtinianRing (MvPolynomial Bool k ⧸ Ideal.span (Set.range f)) ∧
      ∃ δ : Derivation k (MvPolynomial Bool k ⧸ Ideal.span (Set.range f))
        (MvPolynomial Bool k ⧸ Ideal.span (Set.range f)),
        Negative (fun b : Bool => if b then W else w) (W-e*w) (Ideal.span (Set.range f)) δ ∧
        δ ≠ 0 := by
  let f := stair (k := k) r e
  let I := Ideal.span (Set.range f)
  let v := fun b : Bool => if b then W else w
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa [f, stair, v, smul_eq_mul] using
      ((isWeightedHomogeneous_X k v true).pow (r-i.val)).mul
        ((isWeightedHomogeneous_X k v false).pow (i.val*e))
  · intro i hi
    obtain ⟨j, hj, ha, hb⟩ := stair_divides hi
    have hji := Nat.le_of_mul_le_mul_right hb he
    exact hj (Fin.ext (by omega))
  · apply finite_quot
    intro j
    cases j
    · refine ⟨r*e, ?_⟩
      apply Ideal.subset_span
      exact ⟨⟨r, by omega⟩, by simp [f, stair]⟩
    · refine ⟨r, ?_⟩
      apply Ideal.subset_span
      exact ⟨0, by simp [f, stair]⟩
  · let D := mkDerivation k (fun b : Bool => if b then (X false ^ e : MvPolynomial Bool k) else 0)
    have hx : D (X true) = X false ^ e := by simp [D]
    have hy : D (X false) = 0 := by simp [D]
    obtain ⟨δ, hδ⟩ := descend D (stair_preserved r e D hx hy)
    refine ⟨δ, ?_, ?_⟩
    · intro j
      cases j
      · exact ⟨0, isWeightedHomogeneous_zero _ _ _, fun _ => rfl, by rw [hδ, hy]⟩
      · refine ⟨X false ^ e, ?_, ?_, by rw [hδ, hx]⟩
        · simpa [v, smul_eq_mul, Nat.sub_sub_self hlt.le] using
            (isWeightedHomogeneous_X k v false).pow e
        · simp
    · intro h
      have hz := hδ (X true)
      rw [h, hx, zero_apply, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hz
      have ht : (X true ^ 0 * X false ^ e : MvPolynomial Bool k) ∈
          Ideal.span (stair r e '' Set.univ) := by simpa [f] using hz
      obtain ⟨j, _, ha, hb⟩ := stair_divides ht
      have hj : j.val ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using hb : j.val*e ≤ 1*e) he
      omega
end Halperin
