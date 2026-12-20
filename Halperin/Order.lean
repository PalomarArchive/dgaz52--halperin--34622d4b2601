module

public import Halperin.Base

@[expose] public section
noncomputable section

namespace Halperin

open MvPolynomial Function

variable {k σ : Type} [Field k]
variable {D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
variable {p q : MvPolynomial σ k}

/-- Local nilpotence on the polynomial ring. -/
def LN (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) : Prop :=
  ∀ p, ∃ n : ℕ, D^[n] p = 0

/-- Order along a locally nilpotent derivation, with the zero polynomial assigned order zero. -/
def b (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) (p : MvPolynomial σ k) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, D^[n + 1] p = 0 then Nat.find h else 0

private lemma vanish {m n : ℕ} (hp : D^[m] p = 0) (hle : m ≤ n) : D^[n] p = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, iterate_add_apply, hp, iterate_fixed (map_zero D)]

private lemma iter_add (n : ℕ) (p q : MvPolynomial σ k) :
    D^[n] (p + q) = D^[n] p + D^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', ih, map_add]

private lemma b_le {n : ℕ} (hz : D^[n + 1] p = 0) : b D p ≤ n := by
  classical
  have h : ∃ m : ℕ, D^[m + 1] p = 0 := ⟨n, hz⟩
  rw [b, dite_eq_left h]
  exact Nat.find_min' h hz

private lemma b_end (h : LN D) (p : MvPolynomial σ k) : D^[b D p + 1] p = 0 := by
  classical
  obtain ⟨n, hn⟩ := h p
  have he : ∃ m : ℕ, D^[m + 1] p = 0 := ⟨n, vanish hn n.le_succ⟩
  rw [b, dite_eq_left he]
  exact Nat.find_spec he

private lemma b_top (_h : LN D) (hp : p ≠ 0) : D^[b D p] p ≠ 0 := by
  cases he : b D p with
  | zero => exact hp
  | succ m =>
    intro hz
    have := b_le hz
    omega

private lemma b_eq {n : ℕ} (h : LN D) (hn : D^[n] p ≠ 0) (hz : D^[n + 1] p = 0) :
    b D p = n :=
  le_antisymm (b_le hz) (le_of_not_gt fun hgt => hn (vanish (b_end h p) hgt))

lemma b_C (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) (c : k) : b D (C c) = 0 :=
  Nat.eq_zero_of_le_zero (b_le (D.map_algebraMap c))

lemma b_zero (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) : b D 0 = 0 :=
  Nat.eq_zero_of_le_zero (b_le (map_zero D))

lemma b_add_le (h : LN D) (p q : MvPolynomial σ k) :
    b D (p + q) ≤ max (b D p) (b D q) := by
  apply b_le
  rw [iter_add, vanish (b_end h p) (Nat.succ_le_succ (le_max_left _ (b D q))),
      vanish (b_end h q) (Nat.succ_le_succ (le_max_right (b D p) _)), add_zero]

lemma b_step (h : LN D) (hDp : D p ≠ 0) : b D p = b D (D p) + 1 := by
  apply b_eq h
  · rw [iterate_succ_apply]
    exact b_top h hDp
  · rw [iterate_succ_apply]
    exact b_end h (D p)

lemma one_le_b (h : LN D) (hDp : D p ≠ 0) : 1 ≤ b D p := by
  rw [b_step h hDp]
  omega

/-- Only the leading term of the iterated Leibniz rule is needed. -/
private lemma iter_mul_top {m n : ℕ} (hp : D^[m + 1] p = 0) (hq : D^[n + 1] q = 0) :
    D^[m + n] (p * q) = ((m + n).choose m : MvPolynomial σ k) * (D^[m] p * D^[n] q) := by
  induction m generalizing p n q with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, iterate_zero_apply]
    change D p = 0 at hp
    clear hq
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, D.leibniz, hp,
        smul_zero, add_zero, smul_eq_mul, iterate_succ_apply']
  | succ m ihm =>
    induction n generalizing q with
    | zero =>
      change D q = 0 at hq
      rw [Nat.add_zero, iterate_succ_apply, D.leibniz, hq, smul_zero, zero_add, smul_eq_mul,
        mul_comm q, ← Nat.add_zero m, ihm (p := D p) (n := 0) (by rwa [← iterate_succ_apply]) hq]
      simp [iterate_succ_apply]
    | succ n ihn =>
      rw [Nat.add_succ, iterate_succ_apply, D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm q, iter_add,
        ihn (q := D q) (by rwa [← iterate_succ_apply]), Nat.succ_add m n, ← Nat.add_succ m n,
        ihm (p := D p) (n := n+1) (by rwa [← iterate_succ_apply]) hq]
      rw [Nat.add_succ m n, Nat.choose_succ_succ (m+n+1) m, Nat.cast_add, add_mul, add_comm]
      simp only [iterate_succ_apply]

lemma b_eq_zero (hp : D p = 0) : b D p = 0 :=
  Nat.eq_zero_of_le_zero (b_le hp)

lemma b_mul_le (h : LN D) (p q : MvPolynomial σ k) : b D (p * q) ≤ b D p + b D q := by
  apply b_le
  rw [Nat.add_assoc, iter_mul_top (b_end h p) (vanish (b_end h q) (Nat.le_succ _)),
      b_end h q, mul_zero, mul_zero]

lemma b_mul [CharZero k] (h : LN D) (hp : p ≠ 0) (hq : q ≠ 0) :
    b D (p * q) = b D p + b D q := by
  refine le_antisymm (b_mul_le h p q) (le_of_not_gt fun hgt => ?_)
  have hz := vanish (b_end h (p * q)) (show b D (p * q) + 1 ≤ b D p + b D q from hgt)
  rw [iter_mul_top (b_end h p) (b_end h q)] at hz
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne')
    (mul_ne_zero (b_top h hp) (b_top h hq)) hz

lemma b_pow [CharZero k] (h : LN D) (p : MvPolynomial σ k) (n : ℕ) :
    b D (p ^ n) = n * b D p := by
  induction n with
  | zero => rw [pow_zero, b_eq_zero D.map_one_eq_zero, zero_mul]
  | succ n ih =>
    by_cases hp : p = 0
    · simp [hp, b_zero]
    rw [pow_succ, b_mul h (pow_ne_zero n hp) hp, ih, Nat.succ_mul]

variable {w : σ → ℕ} {s : ℕ}

private lemma ln_hom (hs : 0 < s) (hD : Lowers w s D) {d : ℕ}
    (hp : IsWeightedHomogeneous w p d) : ∃ n : ℕ, D^[n] p = 0 := by
  induction d using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    obtain ⟨hd, hl⟩ := hD p d hp
    by_cases h : d < s
    · exact ⟨1, hl h⟩
    obtain ⟨m, hm⟩ := ih (d - s) (by omega) hd
    exact ⟨m + 1, by rwa [iterate_succ_apply]⟩

lemma ln_of_lowers (hs : 0 < s) (hD : Lowers w s D) : LN D := by
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    exact ln_hom hs hD (isWeightedHomogeneous_monomial w u a rfl)
  | add p q ihp ihq =>
    obtain ⟨m, hm⟩ := ihp
    obtain ⟨n, hn⟩ := ihq
    exact ⟨max m n, by rw [iter_add, vanish hm (le_max_left m n),
      vanish hn (le_max_right m n), add_zero]⟩

end Halperin
