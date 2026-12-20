module

public import Halperin.Descent
public import Halperin.Height

@[expose] public section
noncomputable section
namespace Halperin
open MvPolynomial
variable {σ k ι : Type} [Field k] {w : σ → ℕ} {s : ℕ}
  {D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
  {I : Ideal (MvPolynomial σ k)}

private theorem low_mono {i j : σ} (hi : 0 < w i)
    (hu : ∀ t, w t < w j → t = i)
    {p : MvPolynomial σ k} {d : ℕ} (hp : IsWeightedHomogeneous w p d)
    (hl : d < w j) (hne : p ≠ 0) :
    ∃ (a : k) (n : ℕ), p = C a * X i ^ n ∧ d = n * w i := by
  revert hl hne
  refine weighted_induction (P := fun p d => d < w j → p ≠ 0 →
    ∃ (a : k) (n : ℕ), p = C a * X i ^ n ∧ d = n * w i) ?_ ?_ ?_ ?_ hp
  · intros; contradiction
  · intro a _ _; exact ⟨a, 0, by simp⟩
  · intro p q d hp hq hl hn
    by_cases h : p = 0
    · subst p; simp only [zero_add] at *; exact hq hl hn
    by_cases h' : q = 0
    · subst q; simp only [add_zero] at *; exact hp hl hn
    obtain ⟨a,n,rfl,en⟩ := hp hl h
    obtain ⟨b,m,rfl,em⟩ := hq hl h'
    have hnm := Nat.eq_of_mul_eq_mul_right hi (en.symm.trans em)
    subst m
    exact ⟨a+b,n, by rw [map_add, add_mul], en⟩
  · intro p d t _ ih hl hn
    obtain ⟨a,n,rfl,en⟩ := ih (by omega) (left_ne_zero_of_mul hn)
    have := hu t (by omega)
    subst t
    exact ⟨a, n+1, by rw [pow_succ, mul_assoc], by rw [en, Nat.add_mul, one_mul]⟩

private theorem no_constant [CharZero k] (hI : ∀ p ∈ I, D p ∈ I)
    {j : σ} (hm : D (X j) ∉ I) {a : k} (ha : D (X j) = C a)
    {n : ℕ} (hn : (X j : MvPolynomial σ k)^n ∈ I) : False := by
  have h₁ : a ≠ 0 := by
    intro he
    exact hm (by rw [ha, he, map_zero]; exact I.zero_mem)
  induction n with
  | zero =>
    rw [pow_zero] at hn
    exact hm (by simpa using I.mul_mem_left (D (X j)) hn)
  | succ n ih =>
    have h := hI _ hn
    rw [D.leibniz_pow, ha, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at h
    have hg := I.mul_mem_left (C (((n+1 : ℕ) : k)*a)⁻¹) h
    apply ih
    convert hg using 1
    have hh : ((n+1 : ℕ) : k)*a ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) h₁
    conv_lhs => rw [← one_mul (X j ^ n : MvPolynomial σ k), ← map_one (C : k →+* _),
      ← inv_mul_cancel₀ hh]
    rw [map_mul, map_mul, map_natCast]
    ring

private theorem moved_max [Fintype σ] [CharZero k] (hcard : Fintype.card σ ≤ 2)
    (hw : ∀ j, 0 < w j) (hs : 0 < s) (hD : Lowers w s D) (hI : ∀ p ∈ I, D p ∈ I)
    {j : σ} (hm : D (X j) ∉ I) (hn : ∃ n : ℕ, (X j : MvPolynomial σ k)^n ∈ I) :
    ∃ i, w i < w j ∧ (∀ t, t = i ∨ t = j) := by
  classical
  have hex : ∃ i, w i < w j := by
    by_contra h
    have hh := (hD _ _ (isWeightedHomogeneous_X k w j)).1
    obtain ⟨a,n,ha,en⟩ := low_mono (hw j) (j := j) (fun i hi => (h ⟨i, hi⟩).elim)
      hh (by have := hw j; omega) (by intro hz; exact hm (hz ▸ I.zero_mem))
    have hn' : n = 0 := by
      by_contra! hne
      have := Nat.le_mul_of_pos_left (w j) (Nat.pos_of_ne_zero hne)
      have := hw j
      omega
    rw [hn', pow_zero, mul_one] at ha
    exact no_constant hI hm ha hn.choose_spec
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, ?_⟩
  intro t
  by_contra! ht
  have hij : i ≠ j := by intro he; subst i; omega
  have h := Finset.card_le_univ ({t,i,j} : Finset σ)
  simp [ht.1, ht.2, hij] at h
  omega

variable [Fintype σ] [Fintype ι] [CharZero k]
    {f : ι → MvPolynomial σ k} {d : ι → ℕ}
    [IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range f))]

theorem small (hw : ∀ j, 0 < w j) (hf : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (hne : ∀ i, f i ≠ 0) (hc : Fintype.card ι ≤ 2) (hs : 0 < s)
    {δ : Derivation k (MvPolynomial σ k ⧸ Ideal.span (Set.range f))
      (MvPolynomial σ k ⧸ Ideal.span (Set.range f))}
    (hδ : Negative w s (Ideal.span (Set.range f)) δ) : δ = 0 := by
  by_contra h
  obtain ⟨D, hD, hI, j, hj⟩ := lift_derivation hδ h
  have hn := fun t => variable_power hf t (hw t)
  have hproper : Ideal.span (Set.range f) ≠ ⊤ := by intro he; rw [he] at hj; exact hj trivial
  have hcard := (card_le_of_primary f hn hproper).trans hc
  obtain ⟨i, hi, hσ⟩ := moved_max hcard hw hs hD hI hj (hn j)
  have hW : ∀ t, w t ≤ w j := by
    intro t
    rcases hσ t with rfl | rfl <;> omega
  have hu : ∀ t, w t < w j → t = i := by
    intro t ht
    rcases hσ t with rfl | rfl <;> first | rfl | omega
  obtain ⟨u, hu'⟩ := bound hw hW hf hs hδ h
  have hlev : (levels d).card ≤ 2 := Finset.card_image_le.trans (by simpa using hc)
  have hd : d u ≤ w j - s :=
    hu'.trans ((Nat.mul_le_mul_right _ (show (levels d).card - 1 ≤ 1 by omega)).trans
      (one_mul _).le)
  obtain ⟨a,m,ha,em⟩ := low_mono (hw i) hu (hf u) (by omega) (hne u)
  obtain ⟨b,n,hb,en⟩ := low_mono (hw i) hu (hD _ _ (isWeightedHomogeneous_X k w j)).1
    (by omega) (by intro hz; exact hj (hz ▸ Ideal.zero_mem _))
  have ha' : a ≠ 0 := by intro h₀; apply hne u; rw [ha, h₀, map_zero, zero_mul]
  have hmn : m ≤ n := Nat.le_of_mul_le_mul_right (em ▸ en ▸ hd) (hw i)
  apply hj
  have hf' : f u ∈ Ideal.span (Set.range f) := Ideal.subset_span (Set.mem_range_self u)
  have hx := Ideal.mul_mem_left _ (C a⁻¹) hf'
  rw [ha, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha', map_one, one_mul] at hx
  rw [hb, ← Nat.sub_add_cancel hmn, pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hx)
end Halperin
