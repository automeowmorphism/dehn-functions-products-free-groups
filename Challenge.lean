module

public import Mathlib.GroupTheory.Presentation
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Index

@[expose] public section

open scoped Pointwise

namespace DehnSPF

/-- The word `w` is a product of at most `k` conjugates of relators of `P` or their inverses. -/
def FillsWithin {G : Type*} [Group G] {α : Type*} (P : Group.Presentation G α)
    (w : FreeGroup α) (k : ℕ) : Prop :=
  ∃ l : List (FreeGroup α), l.length ≤ k ∧
    (∀ r ∈ l, r ∈ Group.conjugatesOfSet (P.rel ∪ P.rel⁻¹)) ∧ l.prod = w

/-- `G` has a finite presentation with polynomially bounded Dehn function. -/
def HasPolynomialDehnFunction (G : Type*) [Group G] : Prop :=
  ∃ (m : ℕ) (P : Group.Presentation G (Fin m)), P.rel.Finite ∧
    ∃ C d : ℕ, ∀ w : FreeGroup (Fin m), P.lift w = 1 → FillsWithin P w (C * w.norm ^ d + C)

/-- The image of `S` in each pair of distinct factors has finite index. -/
def PairwiseFiniteIndex {n : ℕ} {F : Fin n → Type*} [∀ i, Group (F i)]
    (S : Subgroup (∀ i, F i)) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    (S.map ((Pi.evalMonoidHom F i).prod (Pi.evalMonoidHom F j))).FiniteIndex

/-- A finitely generated subgroup of a finite product of free groups whose image in each pair of
distinct factors has finite index is finitely presented and has polynomially bounded Dehn
function. -/
theorem theoremB {n : ℕ} {F : Fin n → Type*} [∀ i, Group (F i)] [∀ i, IsFreeGroup (F i)]
    (S : Subgroup (∀ i, F i)) (hfg : Group.FG S) (hpairs : PairwiseFiniteIndex S) :
    Group.IsFinitelyPresented S ∧ HasPolynomialDehnFunction S := by
  sorry

/-- Every finitely presented subgroup of a finite product of free groups has polynomially bounded
Dehn function. -/
theorem hasPolynomialDehnFunction {n : ℕ} {F : Fin n → Type*} [∀ i, Group (F i)]
    [∀ i, IsFreeGroup (F i)] (S : Subgroup (∀ i, F i)) (hfp : Group.IsFinitelyPresented S) :
    HasPolynomialDehnFunction S := by
  sorry

/-- If one finite presentation of `G` has a polynomially bounded Dehn function, then so does every
presentation with finitely many generators. -/
theorem HasPolynomialDehnFunction.presentation {G : Type*} [Group G]
    (h : HasPolynomialDehnFunction G) {m : ℕ} (Q : Group.Presentation G (Fin m)) :
    ∃ C d : ℕ, ∀ w : FreeGroup (Fin m), Q.lift w = 1 → FillsWithin Q w (C * w.norm ^ d + C) := by
  sorry

end DehnSPF
