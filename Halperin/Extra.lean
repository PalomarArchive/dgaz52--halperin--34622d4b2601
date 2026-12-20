module

public import Halperin.Sharp

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial Sum
namespace Extra
variable {τ k : Type} [Field k]

def exponent (r e : ℕ) : Fin (r+1) ⊕ τ → (Bool ⊕ τ) →₀ ℕ
  | inl i => Finsupp.single (inl true) (r-i.val) + Finsupp.single (inl false) (i.val*e)
  | inr a => Finsupp.single (inr a) (r*e)

def rel (r e : ℕ) (i : Fin (r+1) ⊕ τ) : MvPolynomial (Bool ⊕ τ) k :=
  monomial (exponent r e i) 1

theorem rel_left (r e : ℕ) (i : Fin (r+1)) :
    rel (τ := τ) (k := k) r e (inl i) =
      X (inl true) ^ (r-i.val) * X (inl false) ^ (i.val*e) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rfl

theorem rel_right (r e : ℕ) (a : τ) :
    rel (k := k) r e (inr a) = X (inr a) ^ (r*e) := by
  rw [X_pow_eq_monomial]
  rfl

theorem divides {r e : ℕ} {T : Set (Fin (r+1) ⊕ τ)} {m : (Bool ⊕ τ) →₀ ℕ}
    (h : monomial m (1 : k) ∈ Ideal.span (rel r e '' T)) :
    ∃ i ∈ T, exponent r e i ≤ m := by
  classical
  have hh : (rel r e '' T : Set (MvPolynomial (Bool ⊕ τ) k)) =
      (fun d => monomial d (1 : k)) '' (exponent r e '' T) := by
    rw [Set.image_image]
    rfl
  rw [hh, mem_ideal_span_monomial_image] at h
  obtain ⟨_, ⟨i, hi, rfl⟩, hv⟩ := h m (by simp)
  exact ⟨i, hi, hv⟩

theorem irredundant {r e : ℕ} (hr : 2 ≤ r) (he : 0 < e) (i : Fin (r+1) ⊕ τ) :
    rel (k := k) r e i ∉ Ideal.span (rel r e '' {j | j ≠ i}) := by
  classical
  intro h
  obtain ⟨j, hj, hv⟩ := divides h
  apply hj
  have hre := Nat.mul_pos (show 0 < r by omega) he
  cases j with
  | inl j =>
    have hx := hv (inl true)
    have hy := hv (inl false)
    cases i with
    | inl i =>
      simp [exponent] at hx hy
      have := Nat.le_of_mul_le_mul_right hy he
      exact congrArg inl (Fin.ext (by omega))
    | inr a =>
      simp [exponent, he.ne'] at hx hy
      simp_all
  | inr a =>
    by_contra hn
    have h := hv (inr a)
    cases i with
    | inl i => simp [exponent, hre.ne'] at h
    | inr b =>
      have hab : b ≠ a := fun e => hn (congrArg inr e.symm)
      simp [exponent, hab, hre.ne'] at h

theorem preserved (r e : ℕ)
    (D : Derivation k (MvPolynomial (Bool ⊕ τ) k) (MvPolynomial (Bool ⊕ τ) k))
    (hx : D (X (inl true)) = X (inl false) ^ e) (hy : D (X (inl false)) = 0)
    (hz : ∀ a, D (X (inr a)) = 0) :
    ∀ p ∈ Ideal.span (Set.range (rel (k := k) r e)),
      D p ∈ Ideal.span (Set.range (rel (k := k) r e)) := by
  intro p hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul a b hb ih =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hb)
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    rcases i with i | a
    · rw [rel_left, D.leibniz, D.leibniz_pow, D.leibniz_pow, hy, hx]
      simp only [smul_eq_mul, mul_smul_comm]
      by_cases hi : i.val = r
      · simp [hi]
      let j : Fin (r+1) := ⟨i.val+1, by omega⟩
      have hj : rel (τ := τ) (k := k) r e (inl j) ∈ Ideal.span (Set.range (rel r e)) :=
        Ideal.subset_span (Set.mem_range_self _)
      rw [rel_left, show j.val = i.val+1 by rfl, Nat.add_mul, one_mul, pow_add,
        show r - (i.val+1) = r-i.val-1 by omega] at hj
      convert Ideal.mul_mem_left _ ((r-i.val : ℕ) : MvPolynomial (Bool ⊕ τ) k) hj using 1
      simp only [nsmul_eq_mul]
      ring
    · simp [rel_right, D.leibniz_pow, hz]

end Extra
open Extra

theorem sharp_extra (k : Type) [Field k] (τ : Type) [Finite τ] [DecidableEq τ]
    {r e w W : ℕ} (hr : 2 ≤ r) (he : 0 < e) (_hw : 0 < w) (hlt : e*w < W) :
    ∃ f : Fin (r+1) ⊕ τ → MvPolynomial (Bool ⊕ τ) k,
      (∀ i, IsWeightedHomogeneous (Sum.elim (fun b : Bool => if b then W else w) (fun _ => w))
        (f i) (Sum.elim (fun i : Fin (r+1) => (r-i.val)*W + i.val*e*w) (fun _ => r*e*w) i)) ∧
      (∀ i, f i ∉ Ideal.span (f '' {j | j ≠ i})) ∧
      IsArtinianRing (MvPolynomial (Bool ⊕ τ) k ⧸ Ideal.span (Set.range f)) ∧
      ∃ δ : Derivation k (MvPolynomial (Bool ⊕ τ) k ⧸ Ideal.span (Set.range f))
        (MvPolynomial (Bool ⊕ τ) k ⧸ Ideal.span (Set.range f)),
        Negative (Sum.elim (fun b : Bool => if b then W else w) (fun _ => w)) (W-e*w)
          (Ideal.span (Set.range f)) δ ∧ δ ≠ 0 := by
  let f := rel (τ := τ) (k := k) r e
  let v : Bool ⊕ τ → ℕ := Sum.elim (fun b : Bool => if b then W else w) (fun _ => w)
  refine ⟨f, ?_, irredundant hr he, ?_, ?_⟩
  · rintro (i | a)
    · simpa [f, rel_left, v, smul_eq_mul] using
        ((isWeightedHomogeneous_X k v (inl true)).pow (r-i.val)).mul
          ((isWeightedHomogeneous_X k v (inl false)).pow (i.val*e))
    · simpa [f, rel_right, v, smul_eq_mul] using (isWeightedHomogeneous_X k v (inr a)).pow (r*e)
  · apply finite_quot
    rintro (b | a)
    · cases b
      · exact ⟨r*e, Ideal.subset_span ⟨inl ⟨r, by omega⟩, by simp [f, rel_left]⟩⟩
      · exact ⟨r, Ideal.subset_span ⟨inl 0, by simp [f, rel_left]⟩⟩
    · exact ⟨r*e, Ideal.subset_span ⟨inr a, rel_right _ _ _⟩⟩
  · let D := mkDerivation k (fun i : Bool ⊕ τ =>
      if i = inl true then (X (inl false) ^ e : MvPolynomial (Bool ⊕ τ) k) else 0)
    have hx : D (X (inl true)) = X (inl false) ^ e := by simp [D]
    have hy : D (X (inl false)) = 0 := by simp [D]
    have hz (a : τ) : D (X (inr a)) = 0 := by simp [D]
    obtain ⟨δ, hδ⟩ := descend D (preserved r e D hx hy hz)
    refine ⟨δ, ?_, ?_⟩
    · rintro (b | a)
      · cases b
        · exact ⟨0, isWeightedHomogeneous_zero _ _ _, fun _ => rfl, by rw [hδ, hy]⟩
        · refine ⟨X (inl false) ^ e, ?_, ?_, by rw [hδ, hx]⟩
          · simpa [v, smul_eq_mul, Nat.sub_sub_self hlt.le] using
              (isWeightedHomogeneous_X k v (inl false)).pow e
          · simp
      · exact ⟨0, isWeightedHomogeneous_zero _ _ _, fun _ => rfl, by rw [hδ, hz]⟩
    · intro h
      have hzero := hδ (X (inl true))
      rw [h, hx, zero_apply, eq_comm, Ideal.Quotient.eq_zero_iff_mem, X_pow_eq_monomial] at hzero
      rw [← Set.image_univ] at hzero
      obtain ⟨j, _, hv⟩ := divides hzero
      cases j with
      | inl j =>
        have ha := hv (inl true)
        have hb := hv (inl false)
        simp [exponent] at ha hb
        have hj := Nat.le_of_mul_le_mul_right (by simpa using hb : j.val*e ≤ 1*e) he
        omega
      | inr a =>
        have hre := Nat.mul_pos (show 0 < r by omega) he
        have hh := hv (inr a)
        simp [exponent, hre.ne'] at hh

end Halperin
