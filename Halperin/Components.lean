module
public import Halperin.Base

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial
variable {σ k ι : Type} [Field k] [Fintype ι] {w : σ → ℕ}
  {d : ι → ℕ} {f : ι → MvPolynomial σ k}

attribute [local instance] MvPolynomial.weightedGradedAlgebra

lemma component_low {p q : MvPolynomial σ k} {i n : ℕ} (hq : IsWeightedHomogeneous w q i)
    (hi : ¬ i ≤ n) : weightedHomogeneousComponent w n (p * q) = 0 := by
  rw [← weightedDecomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le (weightedHomogeneousSubmodule k w) hq hi

lemma component_sum (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    {p : MvPolynomial σ k} (hp : p ∈ Ideal.span (Set.range f)) (n : ℕ) :
    ∃ c : ι → MvPolynomial σ k, (∀ i, IsWeightedHomogeneous w (c i) (n - d i)) ∧
      ∑ i ∈ Finset.univ.filter (fun i => d i ≤ n), c i * f i = weightedHomogeneousComponent w n p := by
  obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  refine ⟨fun i => weightedHomogeneousComponent w (n - d i) (a i),
    fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  rw [Finset.sum_filter, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact (weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (hf i) ‹_›).symm
  · exact (component_low (hf i) ‹_›).symm

lemma variable_power (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    [IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range f))]
    (j : σ) (hj : 0 < w j) :
    ∃ n : ℕ, (X j : MvPolynomial σ k) ^ n ∈ Ideal.span (Set.range f) := by
  let I := Ideal.span (Set.range f)
  let π := Ideal.Quotient.mk I
  obtain ⟨n,y,hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (π (X j)) (1 : MvPolynomial σ k ⧸ I)
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [smul_eq_mul, mul_one] at hy
  have hm : (X j : MvPolynomial σ k) ^ n - p * X j ^ n.succ ∈ I := by
    apply Ideal.Quotient.eq.mp
    rw [map_pow, map_mul, map_pow, mul_comm (Ideal.Quotient.mk I p)]
    exact hy.symm
  have hx (t : ℕ) : IsWeightedHomogeneous w ((X j : MvPolynomial σ k) ^ t) (t * w j) := by
    simpa using (isWeightedHomogeneous_X k w j).pow t
  obtain ⟨c,_,e⟩ := component_sum hf hm (n * w j)
  rw [map_sub, (hx n).weightedHomogeneousComponent_same, component_low (hx n.succ)
    (by rw [Nat.succ_mul]; omega), sub_zero] at e
  refine ⟨n, ?_⟩
  rw [← e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

end Halperin
