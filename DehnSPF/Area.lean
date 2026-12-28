module

public import DehnSPF.Defs
public import Mathlib.Tactic

/-!
# Products of conjugates of relators

The rules for counting relators in a free group.
-/

@[expose] public section

open scoped Pointwise

namespace DehnSPF

variable {α : Type*} {R R' : Set (FreeGroup α)} {m n : ℕ} {a b g : FreeGroup α}

/-- `a` is a product of at most `n` conjugates of elements of `R` or their inverses. -/
def AreaLE (R : Set (FreeGroup α)) (n : ℕ) (a : FreeGroup α) : Prop :=
  ∃ l : List (FreeGroup α), l.length ≤ n ∧ (∀ r ∈ l, r ∈ Group.conjugatesOfSet (R ∪ R⁻¹)) ∧
    l.prod = a

namespace AreaLE

lemma one : AreaLE R n 1 := ⟨[], by simp⟩

lemma of_mem (h : a ∈ R) : AreaLE R 1 a :=
  ⟨[a], by simp, by
    simpa using Group.subset_conjugatesOfSet (Set.mem_union_left _ h), by simp⟩

lemma weaken (h : AreaLE R m a) (hmn : m ≤ n) : AreaLE R n a := by
  obtain ⟨l, h₁, h₂⟩ := h
  exact ⟨l, h₁.trans hmn, h₂⟩

lemma mono (h : AreaLE R n a) (hR : R ⊆ R') : AreaLE R' n a := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h
  exact ⟨l, h₁, fun r hr ↦ Group.conjugatesOfSet_mono
    (Set.union_subset_union hR (Set.inv_subset_inv.2 hR)) (h₂ r hr), h₃⟩

lemma mul (ha : AreaLE R m a) (hb : AreaLE R n b) : AreaLE R (m + n) (a * b) := by
  obtain ⟨l, h₁, h₂, rfl⟩ := ha
  obtain ⟨l', h₁', h₂', rfl⟩ := hb
  exact ⟨l ++ l', by simp only [List.length_append]; omega,
    fun r hr ↦ (List.mem_append.1 hr).elim (h₂ r) (h₂' r), by simp⟩

lemma conj (ha : AreaLE R n a) (g : FreeGroup α) : AreaLE R n (g * a * g⁻¹) := by
  obtain ⟨l, h₁, h₂, rfl⟩ := ha
  refine ⟨l.map (MulAut.conj g), by simpa using h₁, fun r hr ↦ ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    exact Group.conj_mem_conjugatesOfSet (h₂ s hs)
  · rw [← map_list_prod, MulAut.conj_apply]

lemma inv (ha : AreaLE R n a) : AreaLE R n a⁻¹ := by
  obtain ⟨l, h₁, h₂, rfl⟩ := ha
  refine ⟨(l.map (·⁻¹)).reverse, by simpa using h₁, fun r hr ↦ ?_, (List.prod_inv_reverse l).symm⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ l, t⁻¹ = r := by simpa using hr
  obtain ⟨s, hs, h⟩ := Group.mem_conjugatesOfSet_iff.1 (h₂ t ht)
  refine Group.mem_conjugatesOfSet_iff.2 ⟨s⁻¹, ?_, ?_⟩
  · rcases hs with hs | hs
    · exact .inr (by simpa using hs)
    · exact .inl hs
  · obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact isConj_iff.2 ⟨c, by group⟩

lemma mem_normalClosure (h : AreaLE R n a) : a ∈ Subgroup.normalClosure R := by
  obtain ⟨l, -, h₂, rfl⟩ := h
  refine Subgroup.list_prod_mem _ fun r hr ↦ ?_
  obtain ⟨s, hs, h⟩ := Group.mem_conjugatesOfSet_iff.1 (h₂ r hr)
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  refine Subgroup.normalClosure_normal.conj_mem _ ?_ _
  rcases hs with hs | hs
  · exact Subgroup.subset_normalClosure hs
  · exact inv_mem_iff.1 (Subgroup.subset_normalClosure hs)

end AreaLE

end DehnSPF
