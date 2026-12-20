module

public import Halperin.Order
public import Halperin.Lift

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial

variable {k σ : Type} [Field k] [CharZero k]
variable {D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
variable {w : σ → ℕ}

omit [CharZero k] in
private lemma b_prod_le (h : LN D) (f : σ → MvPolynomial σ k) (t : Finset σ) :
    b D (∏ i ∈ t, f i) ≤ ∑ i ∈ t, b D (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [b_eq_zero D.map_one_eq_zero]
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (b_mul_le h _ _).trans (Nat.add_le_add_left ih _)

private lemma slope_aux (h : LN D) {A L : ℕ} (hx : ∀ i, L * b D (X i) ≤ A * w i)
    {p : MvPolynomial σ k} {d : ℕ} (hp : IsWeightedHomogeneous w p d) :
    L * b D p ≤ A * d := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp [b_zero]
  | add p q _ _ ihp ihq =>
    apply (Nat.mul_le_mul_left L (b_add_le h p q)).trans
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
    exact max_le ihp ihq
  | monomial u c hu =>
    rw [monomial_eq, ← hu, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
    apply (Nat.mul_le_mul_left L (b_mul_le h _ _)).trans
    rw [b_C, zero_add]
    apply (Nat.mul_le_mul_left L (b_prod_le h _ _)).trans
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [b_pow h, smul_eq_mul, mul_left_comm, mul_left_comm A]
    exact Nat.mul_le_mul_left _ (hx i)

lemma slope (h : LN D) {j : σ} (hmax : ∀ i, w j * b D (X i) ≤ w i * b D (X j))
    {p : MvPolynomial σ k} {d : ℕ} (hp : IsWeightedHomogeneous w p d) :
    w j * b D p ≤ d * b D (X j) := by
  rw [Nat.mul_comm d]
  exact slope_aux h (fun i => by rw [Nat.mul_comm _ (w i)]; exact hmax i) hp

omit [CharZero k] in
lemma slope_max [Fintype σ] (h : LN D) (hw : ∀ i, 0 < w i) (hne : ∃ i, D (X i) ≠ 0) :
    ∃ j, 0 < b D (X j) ∧ ∀ i, w j * b D (X i) ≤ w i * b D (X j) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => (b D (X i) : ℚ) / w i) ⟨a, Finset.mem_univ a⟩
  have bound (i : σ) : w j * b D (X i) ≤ w i * b D (X j) := by
    have hb := (div_le_div_iff₀ (Nat.cast_pos.mpr (hw i) : (0 : ℚ) < w i)
      (Nat.cast_pos.mpr (hw j))).mp (hj i (Finset.mem_univ i))
    rw [Nat.mul_comm, Nat.mul_comm (w i)]
    exact_mod_cast hb
  refine ⟨j, ?_, bound⟩
  by_contra! he
  have hm := (Nat.mul_pos (hw j) (one_le_b h ha)).trans_le (bound a)
  rw [Nat.eq_zero_of_le_zero he, mul_zero] at hm
  exact lt_irrefl _ hm

end Halperin
