module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Tactic

/-!
# Finitely generated normal subgroups of free groups

A nontrivial finitely generated normal subgroup of a free group has finite index.
-/

@[expose] public section

namespace DehnSPF.Pairs

open FreeGroup

variable {α : Type*}

/-- The elements that a word passes on its way from `1`, read from the right. -/
def path (L : List (α × Bool)) : Set (FreeGroup α) := {g | ∃ K, K <:+ L ∧ mk K = g}

lemma suffix_append {β : Type*} {K L L' : List β} (h : K <:+ L ++ L') :
    K <:+ L' ∨ ∃ K', K = K' ++ L' ∧ K' <:+ L := by
  obtain ⟨J, hJ⟩ := h
  rcases List.append_eq_append_iff.1 hJ with ⟨J', rfl, rfl⟩ | ⟨J', rfl, rfl⟩
  · exact .inr ⟨J', rfl, J, rfl⟩
  · exact .inl ⟨J', rfl⟩

lemma path_subset_of_red {L L' : List (α × Bool)} (h : Red L L') : path L' ⊆ path L := by
  induction h with
  | refl => exact subset_rfl
  | tail _ h ih =>
    refine subset_trans ?_ ih
    obtain @⟨L₁, L₂, x, b⟩ := h
    rintro _ ⟨K, hK, rfl⟩
    rcases suffix_append hK with hK | ⟨K', rfl, hK'⟩
    · exact ⟨K, hK.trans ⟨L₁ ++ [(x, b), (x, !b)], by simp⟩, rfl⟩
    · obtain ⟨J, rfl⟩ := hK'
      refine ⟨K' ++ (x, b) :: (x, !b) :: L₂, ⟨J, by simp⟩, ?_⟩
      exact Quot.sound Red.Step.not

/-- Words of elements of a finitely generated normal subgroup pass only finitely many cosets. -/
lemma exists_finite_cosets (M : Subgroup (FreeGroup α)) [M.Normal] (hM : M.FG) :
    ∃ V : Set (FreeGroup α ⧸ M), V.Finite ∧
      ∀ m ∈ M, ∃ L, mk L = m ∧ ∀ g ∈ path L, (g : FreeGroup α ⧸ M) ∈ V := by
  classical
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff M).1 hM
  let p (g : FreeGroup α) : FreeGroup α ⧸ Subgroup.closure s := g
  let W : Set (List (α × Bool)) := ⋃ g ∈ s, {K | K ∈ (toWord g).tails}
  have hW : W.Finite := hs.biUnion fun g _ ↦ List.finite_toSet _
  refine ⟨insert 1 ((fun K ↦ p (mk K)) '' W), (hW.image _).insert 1, fun m hm ↦ ?_⟩
  induction hm using Subgroup.closure_induction with
  | mem g hg =>
    refine ⟨toWord g, mk_toWord, ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    exact .inr ⟨K, Set.mem_biUnion hg ((List.mem_tails _ _).2 hK), rfl⟩
  | one =>
    refine ⟨[], one_eq_mk.symm, ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    rw [List.suffix_nil.1 hK]
    exact .inl rfl
  | mul g h _ hh ihg ihh =>
    obtain ⟨L, rfl, hL⟩ := ihg
    obtain ⟨L', rfl, hL'⟩ := ihh
    refine ⟨L ++ L', mul_mk.symm, ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    rcases suffix_append hK with hK | ⟨K', rfl, hK'⟩
    · exact hL' _ ⟨K, hK, rfl⟩
    · have := hL _ ⟨K', hK', rfl⟩
      rwa [← mul_mk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hh, mul_one]
  | inv g hg ih =>
    obtain ⟨L, rfl, hL⟩ := ih
    refine ⟨invRev L, inv_mk.symm, ?_⟩
    rintro _ ⟨K, ⟨J, hJ⟩, rfl⟩
    have hL₁ : L = invRev K ++ invRev J := by
      rw [← invRev_append, hJ, invRev_invRev]
    have h := hL _ ⟨invRev J, ⟨invRev K, hL₁.symm⟩, rfl⟩
    have e : (mk K : FreeGroup α) = mk (invRev J) * (mk L)⁻¹ := by
      rw [hL₁, ← mul_mk, ← inv_mk, ← inv_mk]; group
    rwa [e, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (inv_mem hg), mul_one]

/-- What cancels in a product of two reduced words. -/
lemma exists_cancel : ∀ U W : List (α × Bool), IsReduced U → IsReduced W →
    ∃ P U' W', U = P ++ U' ∧ W = P ++ W' ∧ IsReduced (invRev U' ++ W')
  | [], W, _, hW => ⟨[], [], W, rfl, rfl, by simpa [invRev] using hW⟩
  | a :: U, [], hU, _ => ⟨[], a :: U, [], rfl, rfl, by simpa using hU.invRev⟩
  | a :: U, b :: W, hU, hW => by
    by_cases h : a = b
    · subst h
      obtain ⟨P, U', W', rfl, rfl, h⟩ := exists_cancel U W hU.tail hW.tail
      exact ⟨a :: P, U', W', rfl, rfl, h⟩
    · refine ⟨[], a :: U, b :: W, rfl, rfl, ?_⟩
      refine List.IsChain.append hU.invRev hW ?_
      intro x hx y hy
      simp only [invRev, List.map_cons, List.reverse_cons, List.getLast?_append,
        List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq,
        List.head?_cons] at hx hy
      subst hx hy
      intro h₁
      rcases a with ⟨a, _ | _⟩ <;> rcases b with ⟨b, _ | _⟩ <;> simp_all

/-- The right factor `U` of a reduced word `T ++ U` survives in `U⁻¹ * T * U`, unless `U` starts
with `T`. -/
lemma mem_path_of_reduced {T U : List (α × Bool)} (hU : IsReduced U) (hTU : IsReduced (T ++ U))
    (h : ¬ T <+: U) {L : List (α × Bool)} (hL : mk L = (mk U)⁻¹ * mk T * mk U) :
    mk U ∈ path L := by
  classical
  obtain ⟨P, U', W', h₁, h₂, h₃⟩ := exists_cancel U (T ++ U) hU hTU
  have hred : Red L (invRev U' ++ W') := by
    have : mk L = mk (invRev U' ++ W') := by
      rw [hL, mul_assoc, mul_mk, h₂]
      nth_rw 1 [h₁]
      rw [inv_mk, mul_mk, invRev_append, ← mul_mk, ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, ← inv_mk]
      group
    rw [← h₃.reduce_eq, ← toWord_mk, ← this, toWord_mk]
    exact reduce.red
  refine path_subset_of_red hred ⟨U, ?_, rfl⟩
  rcases List.append_eq_append_iff.1 h₂ with ⟨J, rfl, hJ⟩ | ⟨J, rfl, rfl⟩
  · exact absurd ⟨J ++ U', by rw [h₁]; simp⟩ h
  · exact ⟨invRev U' ++ J, by simp⟩

/-- A nontrivial normal subgroup contains a nonempty cyclically reduced word. -/
lemma exists_cyclicallyReduced (M : Subgroup (FreeGroup α)) [M.Normal] (h : M ≠ ⊥) :
    ∃ T, IsCyclicallyReduced T ∧ T ≠ [] ∧ mk T ∈ M := by
  classical
  obtain ⟨m, hm, h1⟩ := M.bot_or_exists_ne_one.resolve_left h
  refine ⟨reduceCyclically (toWord m), reduceCyclically.isCyclicallyReduced isReduced_toWord,
    fun h ↦ h1 (reduceCyclically_toWord_eq_nil_iff.1 h), ?_⟩
  have e := congrArg mk (reduceCyclically.conj_conjugator_reduceCyclically (toWord m))
  rw [mk_toWord, ← mul_mk, ← mul_mk, ← inv_mk] at e
  rw [← e] at hm
  convert (inferInstance : M.Normal).conj_mem _ hm (mk (reduceCyclically.conjugator (toWord m)))⁻¹
    using 1
  group

/-- A nontrivial finitely generated normal subgroup of a free group has finite index. -/
theorem finiteIndex_of_fg_normal_freeGroup (M : Subgroup (FreeGroup α)) [M.Normal] (hM : M.FG)
    (h : M ≠ ⊥) : M.FiniteIndex := by
  classical
  obtain ⟨V, hV, hVM⟩ := exists_finite_cosets M hM
  obtain ⟨T, hT, hT0, hTM⟩ := exists_cyclicallyReduced M h
  suffices hall : ∀ q : FreeGroup α ⧸ M, q ∈ V by
    have : Finite (FreeGroup α ⧸ M) := Set.finite_univ_iff.1 (hV.subset fun q _ ↦ hall q)
    exact Subgroup.finiteIndex_of_finite_quotient
  intro q
  -- a shortest element of the coset
  obtain ⟨u, rfl, hu⟩ : ∃ u : FreeGroup α, (u : FreeGroup α ⧸ M) = q ∧
      ∀ v : FreeGroup α, (v : FreeGroup α ⧸ M) = q → u.norm ≤ v.norm := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, hu, h⟩ := exists_minimalFor_of_wellFoundedLT
      (fun u : FreeGroup α ↦ (u : FreeGroup α ⧸ M) = q) FreeGroup.norm ⟨u, hu⟩
    exact ⟨u, hu, fun v hv ↦ (le_total _ _).elim id fun h' ↦ h hv h'⟩
  -- `T` or its inverse can be put in front of `u`
  obtain ⟨T, hT0, hTM, hTu⟩ : ∃ T, T ≠ [] ∧ mk T ∈ M ∧ IsReduced (T ++ u.toWord) := by
    by_cases hc : ∀ a ∈ T.getLast?, ∀ b ∈ u.toWord.head?, a.1 = b.1 → a.2 = b.2
    · exact ⟨T, hT0, hTM, List.IsChain.append hT.isReduced isReduced_toWord hc⟩
    · refine ⟨invRev T, by simpa [invRev] using hT0, by rw [← inv_mk]; exact inv_mem hTM,
        List.IsChain.append hT.isReduced.invRev isReduced_toWord ?_⟩
      push Not at hc
      obtain ⟨a, ha, b, hb, hab, hab'⟩ := hc
      intro x hx y hy
      obtain rfl : b = y := Option.some_injective _ (hb.symm.trans hy)
      obtain ⟨c, hc⟩ : ∃ c, c ∈ T.head? := by
        cases T with
        | nil => exact absurd rfl hT0
        | cons c T => exact ⟨c, rfl⟩
      have hac := hT.2 a ha c hc
      have hxc : x = (c.1, !c.2) := by
        cases T with
        | nil => exact absurd rfl hT0
        | cons d T =>
          obtain rfl : d = c := by simpa using hc
          simpa [invRev] using hx.symm
      subst hxc
      intro h₁
      simp only at h₁ ⊢
      have := hac (hab.trans h₁.symm)
      rw [← this]
      exact (Bool.eq_not_of_ne hab').symm ▸ (by simp)
  obtain ⟨L, hL, hLV⟩ := hVM ((mk u.toWord)⁻¹ * mk T * mk u.toWord) (by
    simpa using (inferInstance : M.Normal).conj_mem _ hTM (mk u.toWord)⁻¹)
  have := hLV _ (mem_path_of_reduced isReduced_toWord hTu ?_ hL)
  · rwa [mk_toWord] at this
  rintro ⟨J, hJ⟩
  have h₁ : u = mk T * mk J := by rw [mul_mk, hJ, mk_toWord]
  have h₂ := hu (mk J) (by
    rw [h₁, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hTM, one_mul])
  have h₃ : u.norm = T.length + J.length := by rw [FreeGroup.norm, ← hJ, List.length_append]
  have h₄ := norm_mk_le (L₁ := J)
  have := List.length_pos_iff.2 hT0
  omega

/-- A nontrivial finitely generated normal subgroup of a free group has finite index. -/
theorem finiteIndex_of_fg_normal {F : Type*} [Group F] [IsFreeGroup F] (M : Subgroup F) [M.Normal]
    (hM : M.FG) (h : M ≠ ⊥) : M.FiniteIndex := by
  let e := IsFreeGroup.toFreeGroup F
  have : (M.map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have := hM
  have := finiteIndex_of_fg_normal_freeGroup (M.map e.toMonoidHom) inferInstance (by
    rwa [ne_eq, Subgroup.map_eq_bot_iff_of_injective _ e.injective])
  have h₁ : (M.map e.toMonoidHom).comap e.toMonoidHom = M :=
    Subgroup.comap_map_eq_self_of_injective e.injective M
  rw [← h₁]
  infer_instance

end DehnSPF.Pairs
