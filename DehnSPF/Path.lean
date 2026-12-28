module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Commute.Basic

/-!
# Paths of long letters and fillings

A long letter is a power `a ^ k` of a label `a`. A path is a list of long letters. Two paths are
homotopic with at most `n` swaps if one gets from one to the other by cancelling or inserting
inverse pairs, and by at most `n` swaps of adjacent letters that are allowed where they happen.
This replaces disc diagrams made of rectangles.
-/

@[expose] public section

namespace DehnSPF

/-- A power of a label, taken as one letter. -/
@[ext]
structure Letter (Λ : Type*) where
  /-- The label. -/
  label : Λ
  /-- The exponent. -/
  exp : ℤ

namespace Letter

variable {Λ : Type*}

instance : Inv (Letter Λ) := ⟨fun x ↦ ⟨x.label, -x.exp⟩⟩

@[simp] lemma label_inv (x : Letter Λ) : x⁻¹.label = x.label := rfl

@[simp] lemma exp_inv (x : Letter Λ) : x⁻¹.exp = -x.exp := rfl

@[simp] lemma inv_inv' (x : Letter Λ) : x⁻¹⁻¹ = x := by
  ext <;> simp

end Letter

variable {D Λ : Type*} [Group D] (el : Λ → D)

/-- The group element of a letter. -/
def Letter.val (x : Letter Λ) : D := el x.label ^ x.exp

@[simp] lemma Letter.val_inv (x : Letter Λ) : x⁻¹.val el = (x.val el)⁻¹ := by
  simp [Letter.val]

/-- The group element of a path. -/
def pathVal (w : List (Letter Λ)) : D := (w.map (Letter.val el)).prod

@[simp] lemma pathVal_nil : pathVal el [] = 1 := rfl

@[simp] lemma pathVal_cons (x : Letter Λ) (w : List (Letter Λ)) :
    pathVal el (x :: w) = x.val el * pathVal el w := by simp [pathVal]

@[simp] lemma pathVal_append (v w : List (Letter Λ)) :
    pathVal el (v ++ w) = pathVal el v * pathVal el w := by simp [pathVal]

/-- The path read backwards. -/
def invPath (w : List (Letter Λ)) : List (Letter Λ) := (w.map (·⁻¹)).reverse

@[simp] lemma invPath_nil : invPath ([] : List (Letter Λ)) = [] := rfl

@[simp] lemma invPath_cons (x : Letter Λ) (w : List (Letter Λ)) :
    invPath (x :: w) = invPath w ++ [x⁻¹] := by simp [invPath]

@[simp] lemma invPath_append (v w : List (Letter Λ)) :
    invPath (v ++ w) = invPath w ++ invPath v := by simp [invPath]

@[simp] lemma invPath_invPath (w : List (Letter Λ)) : invPath (invPath w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [ih]

@[simp] lemma pathVal_invPath (w : List (Letter Λ)) :
    pathVal el (invPath w) = (pathVal el w)⁻¹ := by
  induction w with
  | nil => simp
  | cons x w ih => simp [ih]

/-- The paths `v` and `w` from `g` differ by cancelling or inserting inverse pairs, and by at most
`n` swaps of adjacent letters. A swap of `x` and `y` at the vertex `h` needs `A h x y`. -/
inductive Homot (A : D → Letter Λ → Letter Λ → Prop) :
    ℕ → D → List (Letter Λ) → List (Letter Λ) → Prop
  | refl (n g w) : Homot A n g w w
  | cancel (g x w) : Homot A 0 g (x :: x⁻¹ :: w) w
  | swap (g x y w) : A g x y → Homot A 1 g (x :: y :: w) (y :: x :: w)
  | cons {n g} (x) {v w} : Homot A n (g * x.val el) v w → Homot A n g (x :: v) (x :: w)
  | symm {n g v w} : Homot A n g v w → Homot A n g w v
  | trans {m n g u v w} : Homot A m g u v → Homot A n g v w → Homot A (m + n) g u w

namespace Homot

variable {el} {A A' : D → Letter Λ → Letter Λ → Prop} {m n : ℕ} {g : D}
  {u v w : List (Letter Λ)}

lemma weaken (h : Homot el A m g v w) (hmn : m ≤ n) : Homot el A n g v w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact h.trans (.refl k g w)

lemma mono (hA : ∀ g x y, A g x y → A' g x y) (h : Homot el A n g v w) :
    Homot el A' n g v w := by
  induction h with
  | refl n g w => exact .refl n g w
  | cancel g x w => exact .cancel g x w
  | swap g x y w hxy => exact .swap g x y w (hA _ _ _ hxy)
  | cons x _ ih => exact .cons x ih
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma append_right (h : Homot el A n g v w) (u : List (Letter Λ)) :
    Homot el A n g (v ++ u) (w ++ u) := by
  induction h with
  | refl n g w => exact .refl n g _
  | cancel g x w => exact .cancel g x _
  | swap g x y w hxy => exact .swap g x y _ hxy
  | cons x _ ih => exact .cons x ih
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma append_left (u : List (Letter Λ)) (h : Homot el A n (g * pathVal el u) v w) :
    Homot el A n g (u ++ v) (u ++ w) := by
  induction u generalizing g with
  | nil => simpa using h
  | cons x u ih => exact .cons x (ih (by simpa [mul_assoc] using h))

/-- Homotopic paths have the same end, if only commuting letters are swapped. -/
lemma pathVal_eq (hA : ∀ g x y, A g x y → Commute (x.val el) (y.val el))
    (h : Homot el A n g v w) : pathVal el v = pathVal el w := by
  induction h with
  | refl => rfl
  | cancel => simp
  | swap g x y w hxy => simp [← mul_assoc, (hA _ _ _ hxy).eq]
  | cons x _ ih => simp [ih]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma cancel_inv (g : D) (w u : List (Letter Λ)) : Homot el A 0 g (w ++ (invPath w ++ u)) u := by
  induction w generalizing g u with
  | nil => exact .refl 0 g u
  | cons x w ih =>
    have h : Homot el A 0 g (x :: (w ++ (invPath w ++ (x⁻¹ :: u)))) (x :: x⁻¹ :: u) :=
      .cons x (ih _ _)
    simpa using h.trans (.cancel g x u)

lemma inv_cancel (g : D) (w u : List (Letter Λ)) : Homot el A 0 g (invPath w ++ (w ++ u)) u := by
  simpa using cancel_inv (el := el) (A := A) g (invPath w) u

/-- Move one letter through a path. -/
lemma swap_path (x : Letter Λ) (w : List (Letter Λ))
    (h : ∀ w₁ y w₂, w = w₁ ++ y :: w₂ → A (g * pathVal el w₁) x y) :
    Homot el A w.length g (x :: w) (w ++ [x]) := by
  induction w generalizing g with
  | nil => exact .refl _ _ _
  | cons y w ih =>
    have h₁ : Homot el A 1 g (x :: y :: w) (y :: x :: w) :=
      .swap g x y w (by simpa using h [] y w rfl)
    have h₂ : Homot el A w.length g (y :: x :: w) (y :: (w ++ [x])) := by
      refine .cons y (ih fun w₁ z w₂ hw ↦ ?_)
      simpa [mul_assoc] using h (y :: w₁) z w₂ (by simp [hw])
    simpa [add_comm] using h₁.trans h₂

/-- Move two paths past each other. -/
lemma swap_paths (v w : List (Letter Λ))
    (h : ∀ v₁ x v₂ w₁ y w₂, v = v₁ ++ x :: v₂ → w = w₁ ++ y :: w₂ →
      A (g * pathVal el v₁ * pathVal el w₁) x y) :
    Homot el A (v.length * w.length) g (v ++ w) (w ++ v) := by
  induction v generalizing g with
  | nil => simpa using Homot.refl (el := el) (A := A) 0 g w
  | cons x v ih =>
    have h₁ : Homot el A (v.length * w.length) g (x :: (v ++ w)) (x :: (w ++ v)) := by
      refine .cons x (ih fun v₁ z v₂ w₁ y w₂ hv hw ↦ ?_)
      simpa [mul_assoc] using h (x :: v₁) z v₂ w₁ y w₂ (by simp [hv]) hw
    have h₂ : Homot el A w.length g (x :: w ++ v) (w ++ [x] ++ v) :=
      (swap_path x w fun w₁ y w₂ hw ↦ by simpa using h [] x v w₁ y w₂ rfl hw).append_right v
    have h₃ := h₁.trans h₂
    simpa [Nat.add_mul] using h₃

end Homot

/-- Replace each letter of a path by a path. The replacement may depend on the vertex. -/
def substPath (φ : D → Letter Λ → List (Letter Λ)) : D → List (Letter Λ) → List (Letter Λ)
  | _, [] => []
  | g, x :: w => φ g x ++ substPath φ (g * x.val el) w

/-- Substitution: if every allowed swap can be done after the replacement with at most `B` allowed
swaps, then a homotopy with `n` swaps becomes one with `n * B`. -/
theorem Homot.subst {el : Λ → D} {A A' : D → Letter Λ → Letter Λ → Prop} {B : ℕ}
    (φ : D → Letter Λ → List (Letter Λ)) (ψ : D → D)
    (hφ : ∀ g x, ψ g * pathVal el (φ g x) = ψ (g * x.val el))
    (hinv : ∀ g x, φ (g * x.val el) x⁻¹ = invPath (φ g x))
    (hA : ∀ g x y, A g x y → Commute (x.val el) (y.val el))
    (hswap : ∀ g x y, A g x y → Homot el A' B (ψ g)
      (φ g x ++ φ (g * x.val el) y) (φ g y ++ φ (g * y.val el) x))
    {n : ℕ} {g : D} {v w : List (Letter Λ)} (h : Homot el A n g v w) :
    Homot el A' (n * B) (ψ g) (substPath el φ g v) (substPath el φ g w) := by
  induction h with
  | refl => exact .refl _ _ _
  | cancel g x w =>
    simp only [substPath, hinv, Letter.val_inv, mul_inv_cancel_right, Nat.zero_mul]
    exact .cancel_inv _ _ _
  | swap g x y w hxy =>
    have h := (hswap g x y hxy).append_right (substPath el φ (g * x.val el * y.val el) w)
    have e : g * y.val el * x.val el = g * x.val el * y.val el := by
      rw [mul_assoc, mul_assoc, (hA _ _ _ hxy).eq]
    simpa [substPath, e, List.append_assoc] using h
  | cons x _ ih =>
    refine .append_left _ ?_
    rwa [hφ]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => rw [Nat.add_mul]; exact ih₁.trans ih₂

end DehnSPF
