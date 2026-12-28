module

public import DehnSPF.Area
public import DehnSPF.Push
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Coset.Basic

/-!
# From fillings in `D` to relators of `S`

Choose representatives of the cosets `S g`. Then an edge in `D` gives an element of `S`, a path
gives a word in generators of `S`, and a rectangle gives a relator.
-/

@[expose] public section

namespace DehnSPF

variable {D Λ : Type*} [Group D] (S : Subgroup D) (el : Λ → D)

open Classical in
/-- The representative of the coset `S g`. It is `1` for the coset `S`. -/
noncomputable def rep (g : D) : D :=
  if g ∈ S then 1 else (Quotient.mk (QuotientGroup.rightRel S) g).out

variable {S} in
lemma rep_mul {s : D} (hs : s ∈ S) (g : D) : rep S (s * g) = rep S g := by
  have h : Quotient.mk (QuotientGroup.rightRel S) (s * g) = Quotient.mk _ g :=
    Quotient.sound (by
      change QuotientGroup.rightRel S _ _
      rw [QuotientGroup.rightRel_apply]; simpa using hs)
  by_cases hg : g ∈ S
  · simp [rep, hg, S.mul_mem hs hg]
  · have : s * g ∉ S := by rwa [S.mul_mem_cancel_left hs]
    simp only [rep, hg, this, ite_false, h]

variable {S} in
lemma rep_of_mem {g : D} (hg : g ∈ S) : rep S g = 1 := ite_eq_left hg

lemma mul_rep_inv_mem (g : D) : g * (rep S g)⁻¹ ∈ S := by
  unfold rep
  split_ifs with h
  · simpa using h
  · have := Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel S) g))
    change QuotientGroup.rightRel S _ _ at this
    rwa [QuotientGroup.rightRel_apply] at this

/-- The part of `g` in `S`. -/
noncomputable def part (g : D) : S := ⟨g * (rep S g)⁻¹, mul_rep_inv_mem S g⟩

lemma part_mul_rep (g : D) : (part S g : D) * rep S g = g := by simp [part]

variable {S} in
lemma part_mul (s : S) (g : D) : part S (s * g) = s * part S g := by
  ext; simp [part, rep_mul s.2, mul_assoc]

variable {S} in
lemma part_coe (s : S) : part S s = s := by ext; simp [part, rep_of_mem s.2]

/-- The element of `S` of the edge from `g` with letter `x`. -/
noncomputable def edgeVal (g : D) (x : Letter Λ) : S := (part S g)⁻¹ * part S (g * x.val el)

variable {α : Type*} (θ : S → FreeGroup α)

/-- The word of the edge from `g` with letter `x`. -/
noncomputable def edgeWord (g : D) (x : Letter Λ) : FreeGroup α :=
  if 0 ≤ x.exp then θ (edgeVal S el g x) else (θ (edgeVal S el (g * x.val el) x⁻¹))⁻¹

/-- The word of a path. -/
noncomputable def pathWord : D → List (Letter Λ) → FreeGroup α
  | _, [] => 1
  | g, x :: w => edgeWord S el θ g x * pathWord (g * x.val el) w

variable {S el θ}

lemma edgeVal_mul (s : S) (g : D) (x : Letter Λ) :
    edgeVal S el (s * g) x = edgeVal S el g x := by
  rw [edgeVal, mul_assoc, part_mul, part_mul, edgeVal]
  group

lemma edgeVal_inv (g : D) (x : Letter Λ) :
    edgeVal S el (g * x.val el) x⁻¹ = (edgeVal S el g x)⁻¹ := by
  simp [edgeVal]

lemma edgeWord_mul (s : S) (g : D) (x : Letter Λ) :
    edgeWord S el θ (s * g) x = edgeWord S el θ g x := by
  rw [edgeWord, edgeVal_mul, mul_assoc, edgeVal_mul, edgeWord]

lemma edgeWord_inv (h1 : θ 1 = 1) (g : D) (x : Letter Λ) :
    edgeWord S el θ (g * x.val el) x⁻¹ = (edgeWord S el θ g x)⁻¹ := by
  unfold edgeWord
  rcases lt_trichotomy x.exp 0 with h | h | h
  · simp [h.le, not_le.2 h]
  · have : x.val el = 1 := by simp [Letter.val, h]
    have h₁ : ∀ g, edgeVal S el g x = 1 := fun g ↦ by simp [edgeVal, this]
    have h₂ : ∀ g, edgeVal S el g x⁻¹ = 1 := fun g ↦ by simp [edgeVal, this]
    simp [h, h₁, h₂, h1]
  · simp [h.le, not_le.2 h]

@[simp] lemma pathWord_append (g : D) (u w : List (Letter Λ)) :
    pathWord S el θ g (u ++ w) = pathWord S el θ g u * pathWord S el θ (g * pathVal el u) w := by
  induction u generalizing g with
  | nil => simp [pathWord]
  | cons x u ih => simp [pathWord, ih, mul_assoc]

lemma pathWord_mul (s : S) (g : D) (w : List (Letter Λ)) :
    pathWord S el θ (s * g) w = pathWord S el θ g w := by
  induction w generalizing g with
  | nil => rfl
  | cons x w ih => rw [pathWord, pathWord, edgeWord_mul, mul_assoc, ih]

lemma pathWord_coe (s : S) (w : List (Letter Λ)) :
    pathWord S el θ s w = pathWord S el θ 1 w := by
  simpa using pathWord_mul (el := el) (θ := θ) s 1 w

lemma pathWord_invPath (h1 : θ 1 = 1) (g : D) (w : List (Letter Λ)) :
    pathWord S el θ (g * pathVal el w) (invPath w) = (pathWord S el θ g w)⁻¹ := by
  induction w generalizing g with
  | nil => simp [pathWord]
  | cons x w ih =>
    have := ih (g * x.val el)
    simp only [invPath_cons, pathWord_append, pathWord, pathVal_cons, pathVal_invPath]
    rw [← mul_assoc g, this]
    simp [edgeWord_inv h1]

variable (φ : FreeGroup α →* S)

lemma map_edgeWord (hθ : ∀ s, φ (θ s) = s) (g : D) (x : Letter Λ) :
    φ (edgeWord S el θ g x) = (part S g)⁻¹ * part S (g * x.val el) := by
  unfold edgeWord
  split_ifs
  · rw [hθ, edgeVal]
  · rw [map_inv, hθ, edgeVal_inv, inv_inv, edgeVal]

lemma map_pathWord (hθ : ∀ s, φ (θ s) = s) (g : D) (w : List (Letter Λ)) :
    φ (pathWord S el θ g w) = (part S g)⁻¹ * part S (g * pathVal el w) := by
  induction w generalizing g with
  | nil => simp [pathWord]
  | cons x w ih => rw [pathWord, map_mul, ih, map_edgeWord φ hθ]; simp [mul_assoc]

variable (S el θ) in
/-- The relators that come from rectangles. -/
def squareRel (A : D → Letter Λ → Letter Λ → Prop) : Set (FreeGroup α) :=
  {r | ∃ v x y, A v x y ∧ r = pathWord S el θ v [x, y] * (pathWord S el θ v [y, x])⁻¹}

/-- A filling gives a product of conjugates of relators. -/
theorem Homot.areaLE {A : D → Letter Λ → Letter Λ → Prop} (h1 : θ 1 = 1)
    (hA : ∀ v x y, A v x y → Commute (x.val el) (y.val el)) {n : ℕ} {g : D}
    {u w : List (Letter Λ)} (h : Homot el A n g u w) :
    AreaLE (squareRel S el θ A) n (pathWord S el θ g u * (pathWord S el θ g w)⁻¹) := by
  induction h with
  | refl => simpa using AreaLE.one
  | cancel g x w => simpa [pathWord, edgeWord_inv h1] using AreaLE.one
  | swap g x y w hxy =>
    have e : pathWord S el θ g (x :: y :: w) * (pathWord S el θ g (y :: x :: w))⁻¹ =
        pathWord S el θ g [x, y] * (pathWord S el θ g [y, x])⁻¹ := by
      have : g * y.val el * x.val el = g * x.val el * y.val el := by
        rw [mul_assoc, ← (hA _ _ _ hxy).eq, mul_assoc]
      simp only [pathWord, this]
      group
    rw [e]
    exact .of_mem ⟨g, x, y, hxy, rfl⟩
  | @cons n g x v w _ ih =>
    have := ih.conj (edgeWord S el θ g x)
    convert this using 1
    simp only [pathWord]; group
  | symm _ ih => simpa using ih.inv
  | trans _ _ ih₁ ih₂ => simpa using ih₁.mul ih₂

end DehnSPF
