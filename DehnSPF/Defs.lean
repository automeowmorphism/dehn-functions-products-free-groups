module

public import Mathlib.GroupTheory.Presentation
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index

/-!
# Polynomial Dehn functions and subgroups of products

The definitions used in the statements of the main theorems.
-/

@[expose] public section

open scoped Pointwise

namespace DehnSPF

/-- The word `w` is a product of at most `k` conjugates of relators of `P` or their inverses. -/
def FillsWithin {G : Type*} [Group G] {α : Type*} (P : Group.Presentation G α)
    (w : FreeGroup α) (k : ℕ) : Prop :=
  ∃ l : List (FreeGroup α), l.length ≤ k ∧
    (∀ r ∈ l, r ∈ Group.conjugatesOfSet (P.rel ∪ P.rel⁻¹)) ∧ l.prod = w

/-- `G` has a finite presentation with polynomially bounded Dehn function. By
`HasPolynomialDehnFunction.presentation`, the choice of the presentation does not matter. -/
def HasPolynomialDehnFunction (G : Type*) [Group G] : Prop :=
  ∃ (m : ℕ) (P : Group.Presentation G (Fin m)), P.rel.Finite ∧
    ∃ C d : ℕ, ∀ w : FreeGroup (Fin m), P.lift w = 1 → FillsWithin P w (C * w.norm ^ d + C)

/-- The image of `S` in each pair of distinct factors has finite index. -/
def PairwiseFiniteIndex {n : ℕ} {F : Fin n → Type*} [∀ i, Group (F i)]
    (S : Subgroup (∀ i, F i)) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    (S.map ((Pi.evalMonoidHom F i).prod (Pi.evalMonoidHom F j))).FiniteIndex

end DehnSPF
