module
public import Halperin.Components
public import Halperin.Slope
public import Halperin.Lift

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial
variable {σ k ι : Type} [Field k] [Fintype ι] {w : σ → ℕ}
  {d : ι → ℕ} {f : ι → MvPolynomial σ k}

variable {D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}

omit [Fintype ι] in
private lemma large_term (h : LN D) (a : ι → MvPolynomial σ k) (t : Finset ι)
    (hne : ∑ i ∈ t, a i ≠ 0) : ∃ i ∈ t, b D (∑ i ∈ t, a i) ≤ b D (a i) := by
  classical
  obtain ⟨i, hi, hmax⟩ := t.exists_max_image (fun i => b D (a i))
    (Finset.nonempty_iff_ne_empty.mpr (by intro e; simp [e] at hne))
  refine ⟨i, hi, ?_⟩
  clear hi hne
  induction t using Finset.induction_on with
  | empty => simp [b_zero]
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact (b_add_le h _ _).trans (max_le (hmax _ (Finset.mem_insert_self _ _))
      (ih fun l hl => hmax l (Finset.mem_insert_of_mem hl)))

private lemma select_generator (h : LN D) (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    {a u : ℕ} (hbound : ∀ p n, IsWeightedHomogeneous w p n → u * b D p ≤ n * a)
    {p : MvPolynomial σ k} {n : ℕ} (hp : IsWeightedHomogeneous w p n)
    (hne : p ≠ 0) (hm : p ∈ Ideal.span (Set.range f)) :
    ∃ i, d i ≤ n ∧ d i * a + u * b D p ≤ n * a + u * b D (f i) := by
  obtain ⟨c,hc,e⟩ := component_sum hf hm n
  rw [hp.weightedHomogeneousComponent_same] at e
  obtain ⟨i,hi,hle⟩ := large_term h (fun i => c i * f i) _ (e ▸ hne : ∑ i ∈
      Finset.univ.filter (fun i => d i ≤ n), c i * f i ≠ 0)
  rw [e] at hle
  have hd := (Finset.mem_filter.mp hi).2
  refine ⟨i,hd,?_⟩
  have hb := Nat.mul_le_mul_left u (hle.trans (b_mul_le h _ _))
  rw [Nat.mul_add] at hb
  have eq := congrArg (· * a) (Nat.sub_add_cancel hd)
  rw [Nat.add_mul] at eq
  exact by have := hbound _ _ (hc i); omega

variable {s W : ℕ}

def levels (d : ι → ℕ) := Finset.univ.image d

private lemma descend_degrees (h : LN D) (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (hs : 0 < s) (hD : Lowers w s D)
    (hI : ∀ p ∈ Ideal.span (Set.range f), D p ∈ Ideal.span (Set.range f))
    {a u : ℕ} (ha : 0 < a) (hu : u ≤ W)
    (hbound : ∀ p n, IsWeightedHomogeneous w p n → u * b D p ≤ n * a)
    (i : ι) :
    ∃ l, d l * a + u * b D (f i) ≤ d i * a +
      ((levels d).filter (· < d i)).card * (W - s) * a := by
  by_cases hz : D (f i) = 0
  · exact ⟨i, by simp [b_eq_zero hz]⟩
  obtain ⟨hp,hzero⟩ := hD (f i) (d i) (hf i)
  have hsi : s ≤ d i := le_of_not_gt (fun hlt => hz (hzero hlt))
  obtain ⟨j,hj,hstep⟩ := select_generator h hf hbound hp hz
    (hI _ (Ideal.subset_span (Set.mem_range_self i)))
  have hji : d j < d i := by omega
  obtain ⟨l,hl⟩ := descend_degrees h hf hs hD hI ha hu hbound j
  refine ⟨l, ?_⟩
  have hc : ((levels d).filter (· < d j)).card < ((levels d).filter (· < d i)).card := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun x _ hx => lt_trans hx hji), ?_⟩
    intro hsub
    have := hsub (show d j ∈ (levels d).filter (· < d i) from
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem d (Finset.mem_univ j), hji⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp this).2
  have hc' := Nat.mul_le_mul_right a (Nat.mul_le_mul_right (W - s) hc)
  rw [Nat.succ_mul, Nat.add_mul] at hc'
  have eq := congrArg (· * a) (Nat.sub_add_cancel hsi)
  rw [Nat.add_mul] at eq
  have he : u ≤ (W - s) * a + s * a := by
    rw [← Nat.add_mul]
    exact hu.trans (by simpa using Nat.mul_le_mul (show W ≤ W - s + s by omega) ha)
  rw [b_step h hz, Nat.mul_add, Nat.mul_one]
  omega
termination_by d i

variable [Fintype σ] [CharZero k]
    [IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range f))]

theorem bound (hw : ∀ i, 0 < w i) (hW : ∀ i, w i ≤ W)
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (hs : 0 < s)
    {δ : Derivation k (MvPolynomial σ k ⧸ Ideal.span (Set.range f))
      (MvPolynomial σ k ⧸ Ideal.span (Set.range f))}
    (hδ : Negative w s (Ideal.span (Set.range f)) δ) (hne : δ ≠ 0) :
    ∃ i, d i ≤ ((levels d).card - 1) * (W - s) := by
  obtain ⟨D,hD,hI,t,ht⟩ := lift_derivation hδ hne
  have h := ln_of_lowers hs hD
  obtain ⟨j,ha,hmax⟩ := slope_max h hw ⟨t, fun e => ht (e.symm ▸ Ideal.zero_mem _)⟩
  have hb : ∀ p n, IsWeightedHomogeneous w p n → w j * b D p ≤ n * b D (X j) :=
    fun _ _ hp => slope h hmax hp
  obtain ⟨n,hn⟩ := variable_power hf j (hw j)
  obtain ⟨i,_,hi⟩ := select_generator h hf hb ((isWeightedHomogeneous_X k w j).pow n)
    (pow_ne_zero n (X_ne_zero j)) hn
  rw [b_pow h, smul_eq_mul, Nat.mul_assoc n, Nat.mul_left_comm (w j) n] at hi
  obtain ⟨l,hl⟩ := descend_degrees h hf hs hD hI ha (hW j) hb i
  have hc : ((levels d).filter (· < d i)).card < (levels d).card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp
      (hsub (Finset.mem_image_of_mem d (Finset.mem_univ i)))).2
  refine ⟨l, le_trans ?_ (Nat.mul_le_mul_right (W - s) (Nat.le_sub_one_of_lt hc))⟩
  apply Nat.le_of_mul_le_mul_right _ ha
  omega

end Halperin
