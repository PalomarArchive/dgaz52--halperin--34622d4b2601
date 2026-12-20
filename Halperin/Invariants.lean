module

public import Halperin.Components

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial

variable {σ k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] {w : σ → ℕ}
    {d : ι → ℕ} {e : κ → ℕ} {f : ι → MvPolynomial σ k} {g : κ → MvPolynomial σ k}

private lemma mem_of_low_generators (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    {p : MvPolynomial σ k} {n : ℕ} (hp : IsWeightedHomogeneous w p n)
    (hm : p ∈ Ideal.span (Set.range f)) {J : Ideal (MvPolynomial σ k)}
    (hl : ∀ i, d i ≤ n → f i ∈ J) : p ∈ J := by
  obtain ⟨c, _, hc⟩ := component_sum hf hm n
  rw [hp.weightedHomogeneousComponent_same] at hc
  rw [← hc]
  exact Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (hl i (Finset.mem_filter.mp hi).2)

lemma min_le (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    {p : MvPolynomial σ k} {n : ℕ} (hp : IsWeightedHomogeneous w p n)
    (hne : p ≠ 0) (hm : p ∈ Ideal.span (Set.range f)) : ∃ i, d i ≤ n := by
  by_contra h
  exact hne (Ideal.mem_bot.mp (mem_of_low_generators hf hp hm fun i hi => (h ⟨i,hi⟩).elim))

/-- Every homogeneous generating family has all the degrees of any irredundant
homogeneous generating family of the same ideal. -/
lemma levels_subset (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (hg : ∀ j, IsWeightedHomogeneous w (g j) (e j))
    (hirr : ∀ i, f i ∉ Ideal.span (f '' {j | j ≠ i}))
    (heq : Ideal.span (Set.range f) = Ideal.span (Set.range g)) :
    Finset.univ.image d ⊆ Finset.univ.image e := by
  intro n hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  by_contra h
  apply hirr i
  apply mem_of_low_generators hg (hf i) (by rw [← heq]; exact Ideal.subset_span (Set.mem_range_self i))
  intro j hj
  apply mem_of_low_generators hf (hg j) (by rw [heq]; exact Ideal.subset_span (Set.mem_range_self j))
  intro l hl
  apply Ideal.subset_span
  refine ⟨l, ?_, rfl⟩
  change l ≠ i
  rintro rfl
  exact h (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, le_antisymm hj hl⟩)

end Halperin
