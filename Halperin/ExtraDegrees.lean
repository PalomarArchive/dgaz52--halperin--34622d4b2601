module

public import Halperin.Extra
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section
noncomputable section
namespace Halperin

theorem sharp_degrees (τ : Type) [Fintype τ] {r e w W : ℕ} (hlt : e*w < W) :
    let d : Fin (r+1) ⊕ τ → ℕ :=
      Sum.elim (fun i : Fin (r+1) => (r-i.val)*W + i.val*e*w) (fun _ => r*e*w)
    (Finset.univ.image d).card = r+1 ∧
      IsLeast (Set.range d) (r*e*w) ∧ IsGreatest (Set.range d) (r*W) := by
  classical
  let a := fun i : Fin (r+1) => (r-i.val)*W + i.val*e*w
  have ha : StrictAnti a := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have h₁ := Nat.mul_lt_mul_of_pos_left hlt (Nat.sub_pos_of_lt hij')
    rw [Nat.sub_mul, Nat.sub_mul] at h₁
    have h₂ := Nat.mul_le_mul_right (e*w) hij'.le
    have h₃ := Nat.mul_le_mul_right W hij'.le
    have h₄ := Nat.mul_le_mul_right W (show j.val ≤ r by omega)
    simp only [a, Nat.sub_mul, Nat.mul_assoc]
    omega
  let l : Fin (r+1) := ⟨r, by omega⟩
  have hl : a l = r*e*w := by simp [a, l]
  have hz : a 0 = r*W := by simp [a]
  intro d
  have hr : Set.range d = Set.range a := by
    ext n
    constructor
    · rintro ⟨i | b, rfl⟩
      · exact ⟨i, rfl⟩
      · exact ⟨l, hl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
  have hf : Finset.univ.image d = Finset.univ.image a := by
    apply Finset.coe_injective
    simpa using hr
  rw [hr, hf, Finset.card_image_of_injective _ ha.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨rfl, ⟨⟨l, hl⟩, ?_⟩, ⟨⟨0, hz⟩, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    rw [← hl]
    exact ha.antitone (show i.val ≤ r by omega)
  · rintro _ ⟨i, rfl⟩
    rw [← hz]
    exact ha.antitone (Fin.zero_le i)


theorem sharp_degrees_bool {r e w W : ℕ} (hlt : e*w < W) :
    let d := fun i : Fin (r+1) => (r-i.val)*W + i.val*e*w
    (Finset.univ.image d).card = r+1 ∧
      IsLeast (Set.range d) (r*e*w) ∧ IsGreatest (Set.range d) (r*W) := by
  classical
  intro d
  let d' : Fin (r+1) ⊕ Empty → ℕ := Sum.elim d (fun _ => r*e*w)
  have hr : Set.range d' = Set.range d := by
    ext n
    constructor
    · rintro ⟨i | b, rfl⟩
      · exact ⟨i, rfl⟩
      · cases b
    · rintro ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
  have hf : Finset.univ.image d' = Finset.univ.image d := by
    apply Finset.coe_injective
    simpa using hr
  rw [← hf, ← hr]
  exact sharp_degrees Empty hlt

theorem sharp_weights_bool {w W : ℕ} (hw : w ≤ W) :
    let v := fun b : Bool => if b then W else w
    Finset.univ.gcd v = Nat.gcd W w ∧ IsGreatest (Set.range v) W := by
  intro v
  constructor
  · apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Finset.gcd_dvd (f := v) (Finset.mem_univ true))
        (Finset.gcd_dvd (f := v) (Finset.mem_univ false))
    · apply Finset.dvd_gcd
      rintro (_ | _) _
      · exact Nat.gcd_dvd_right _ _
      · exact Nat.gcd_dvd_left _ _
  · refine ⟨⟨true, rfl⟩, ?_⟩
    rintro _ ⟨(_ | _), rfl⟩
    · exact hw
    · exact le_rfl

theorem sharp_weights (τ : Type) [Fintype τ] {w W : ℕ} (hw : w ≤ W) :
    let v : Bool ⊕ τ → ℕ := Sum.elim (fun b : Bool => if b then W else w) (fun _ => w)
    Finset.univ.gcd v = Nat.gcd W w ∧ IsGreatest (Set.range v) W := by
  intro v
  constructor
  · apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Finset.gcd_dvd (f := v) (Finset.mem_univ (Sum.inl true)))
        (Finset.gcd_dvd (f := v) (Finset.mem_univ (Sum.inl false)))
    · apply Finset.dvd_gcd
      rintro ((_ | _) | _) _
      · exact Nat.gcd_dvd_right _ _
      · exact Nat.gcd_dvd_left _ _
      · exact Nat.gcd_dvd_right _ _
  · refine ⟨⟨Sum.inl true, rfl⟩, ?_⟩
    rintro _ ⟨((_ | _) | _), rfl⟩
    · exact hw
    · exact le_rfl
    · exact hw

end Halperin
