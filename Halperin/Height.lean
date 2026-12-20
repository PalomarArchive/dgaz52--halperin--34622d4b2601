module
public import Halperin.Base
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial

variable {k σ ι : Type} [Field k]

private def kill [DecidableEq σ] (s : Finset σ) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => if i ∈ s then 0 else X i

private lemma kill_X [DecidableEq σ] (s : Finset σ) (i : σ) :
    kill (k := k) s (X i) = if i ∈ s then 0 else X i := by simp [kill]

private lemma kill_le [DecidableEq σ] (s : Finset σ) {R : Type} [CommRing R] [Algebra k R]
    (f : MvPolynomial σ k →ₐ[k] R) (hf : ∀ i ∈ s, f (X i) = 0) :
    RingHom.ker (kill (k := k) s) ≤ RingHom.ker f := by
  have he : f.comp (kill s) = f := by
    ext i
    by_cases hi : i ∈ s
    · simp [kill_X, hi, hf i hi]
    · simp [kill_X, hi]
  intro p hp
  rw [RingHom.mem_ker] at *
  rw [← he, AlgHom.comp_apply, hp, map_zero]

private lemma kill_height [DecidableEq σ] (s : Finset σ) :
    s.card ≤ (RingHom.ker (kill (k := k) s)).height := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    apply (add_le_add_left ih 1).trans
    have hs := RingHom.ker_isPrime (kill (k := k) s)
    have hi' := RingHom.ker_isPrime (kill (k := k) (insert i s))
    apply Ideal.height_add_one_le_of_lt_of_isPrime
    refine lt_of_le_not_ge (kill_le _ _ ?_) ?_
    · intro j hj
      simp [kill_X, hj]
    · intro he
      have hx := he (show X i ∈ RingHom.ker (kill (k := k) (insert i s)) by
        simp [RingHom.mem_ker, kill_X])
      simp [RingHom.mem_ker, kill_X, hi, X_ne_zero] at hx

lemma card_le_of_primary [Fintype σ] [Fintype ι] (f : ι → MvPolynomial σ k)
    (h : ∀ j, ∃ n : ℕ, X j ^ n ∈ Ideal.span (Set.range f))
    (hproper : Ideal.span (Set.range f) ≠ ⊤) : Fintype.card σ ≤ Fintype.card ι := by
  classical
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hproper
  have hp' := hp.1.1
  have hle := kill_le (Finset.univ : Finset σ) (Ideal.Quotient.mkₐ k p) (by
    intro i _
    obtain ⟨n, hn⟩ := h i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp'.mem_of_pow_mem n (hp.1.2 hn)))
  change _ ≤ RingHom.ker (Ideal.Quotient.mk p) at hle
  rw [show RingHom.ker (Ideal.Quotient.mk p) = p by ext; simp] at hle
  have hlo := (kill_height _).trans (Ideal.height_mono hle)
  rw [Finset.card_univ] at hlo
  have he : Set.range f = ↑(Finset.univ.image f) := by simp
  rw [he] at hp
  have hhi := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp
  exact le_trans (by exact_mod_cast hlo.trans hhi : Fintype.card σ ≤ (Finset.univ.image f).card)
    Finset.card_image_le

end Halperin
