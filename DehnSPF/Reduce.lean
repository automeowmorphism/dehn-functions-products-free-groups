module

public import DehnSPF.FiniteIndex
public import TauCeti.GroupTheory.FreeGroup.Rank
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Subgroups with a term of the lower central series

Let `S` be a subgroup of a product of groups `F i`, with image of finite index in each pair of
factors. Each `F i` has a subgroup of finite index with a term of its lower central series in `S`.
-/

@[expose] public section

open Function

namespace DehnSPF

/-- A finitely generated free group. -/
lemma HasPolynomialDehnFunction.of_isFreeGroup (G : Type*) [Group G] [IsFreeGroup G]
    (hG : Group.FG G) : HasPolynomialDehnFunction G := by
  have := (IsFreeGroup.basis G).finite_of_fg
  exact (HasPolynomialDehnFunction.freeGroup _).congr (IsFreeGroup.mulEquiv G)

variable {n : ℕ} {F : Fin n → Type*} [∀ i, Group (F i)] (S : Subgroup (∀ i, F i))

/-- The `i`-th coordinates of the elements of `S` that are trivial in the coordinates in `J`. -/
def slice (i : Fin n) (J : Set (Fin n)) : Subgroup (F i) :=
  (S ⊓ ⨅ j ∈ J, (Pi.evalMonoidHom F j).ker).map (Pi.evalMonoidHom F i)

variable {S}

lemma mem_slice {i : Fin n} {J : Set (Fin n)} {x : F i} :
    x ∈ slice S i J ↔ ∃ s ∈ S, (∀ j ∈ J, s j = 1) ∧ s i = x := by
  simp [slice, Subgroup.mem_iInf, and_assoc, MonoidHom.mem_ker]

lemma commutator_slice (i : Fin n) (J J' : Set (Fin n)) :
    ⁅slice S i J, slice S i J'⁆ ≤ slice S i (J ∪ J') := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨s, hs, hJ, rfl⟩ := mem_slice.1 hx
  obtain ⟨t, ht, hJ', rfl⟩ := mem_slice.1 hy
  refine mem_slice.2 ⟨s * t * s⁻¹ * t⁻¹, ?_, ?_, rfl⟩
  · exact S.mul_mem (S.mul_mem (S.mul_mem hs ht) (S.inv_mem hs)) (S.inv_mem ht)
  · rintro j (hj | hj)
    · simp [hJ j hj]
    · simp [hJ' j hj]

/-- The elements of `F i` that `S` separates from every other single factor. -/
def core (S : Subgroup (∀ i, F i)) (i : Fin n) : Subgroup (F i) :=
  ⨅ j : {j // j ≠ i}, slice S i {j.1}

lemma lowerCentralSeries_core_le (i : Fin n) (k : ℕ) (J : Finset (Fin n)) (hJ : J.card = k + 1)
    (hi : i ∉ J) : (core S i).lowerCentralSeries k ≤ slice S i J := by
  induction k generalizing J with
  | zero =>
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hJ
    simp only [Finset.mem_singleton] at hi
    rw [Finset.coe_singleton]
    exact iInf_le (fun j : {j // j ≠ i} ↦ slice S i {j.1}) ⟨j, Ne.symm hi⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
    have h₁ := ih (J.erase j) (by rw [Finset.card_erase_of_mem hj]; omega)
      fun h ↦ hi (Finset.mem_of_mem_erase h)
    have h₂ : core S i ≤ slice S i {j} :=
      iInf_le (fun j : {j // j ≠ i} ↦ slice S i {j.1}) ⟨j, fun h ↦ hi (h ▸ hj)⟩
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono h₁ h₂).trans ((commutator_slice _ _ _).trans ?_)
    refine le_of_eq (congrArg _ ?_)
    ext x
    by_cases h : x = j <;> simp [h, hj]

/-- A term of the lower central series of each core lies in `S`. -/
lemma mulSingle_mem_of_core (hn : 2 ≤ n) (i : Fin n) {x : F i}
    (hx : x ∈ (core S i).lowerCentralSeries (n - 2)) : Pi.mulSingle i x ∈ S := by
  obtain ⟨s, hs, h, rfl⟩ := mem_slice.1 (lowerCentralSeries_core_le i (n - 2)
    (Finset.univ.erase i) (by simp [Finset.card_erase_of_mem]; omega) (by simp) hx)
  convert hs
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Pi.mulSingle_eq_of_ne hj, h j (by simpa using hj)]

lemma finiteIndex_core (hp : PairwiseFiniteIndex S) (i : Fin n) : (core S i).FiniteIndex := by
  refine Subgroup.finiteIndex_iInf fun j ↦ ?_
  have := hp i j j.2.symm
  convert (inferInstance : ((S.map ((Pi.evalMonoidHom F i).prod (Pi.evalMonoidHom F j))).comap
    (MonoidHom.inl (F i) (F j))).FiniteIndex) using 1
  ext x
  simp [mem_slice, and_comm]

lemma core_le_map (hn : 2 ≤ n) (i : Fin n) : core S i ≤ S.map (Pi.evalMonoidHom F i) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    have := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne i
  refine (iInf_le (fun j : {j // j ≠ i} ↦ slice S i {j.1}) ⟨j, hj⟩).trans ?_
  exact Subgroup.map_mono inf_le_left

lemma finiteIndex_pi (N : ∀ i, Subgroup (F i)) (hN : ∀ i, (N i).FiniteIndex) :
    (Subgroup.pi Set.univ N).FiniteIndex := by
  have : Subgroup.pi Set.univ N = ⨅ i, (N i).comap (Pi.evalMonoidHom F i) := by
    ext x; simp [Subgroup.mem_pi, Subgroup.mem_iInf]
  rw [this]
  exact Subgroup.finiteIndex_iInf fun i ↦ inferInstance

/-- Restrict `S` to subgroups of finite index in the factors. -/
lemma finiteIndex_pairs (N : ∀ i, Subgroup (F i)) (hN : ∀ i, (N i).FiniteIndex)
    (hp : PairwiseFiniteIndex S) {i j : Fin n} (hij : i ≠ j) :
    ((S ⊓ Subgroup.pi Set.univ N).map
      ((Pi.evalMonoidHom F i).prod (Pi.evalMonoidHom F j))).FiniteIndex := by
  have h₁ := finiteIndex_pi N hN
  set f := (Pi.evalMonoidHom F i).prod (Pi.evalMonoidHom F j)
  have h₂ : ((S ⊓ Subgroup.pi Set.univ N).map f).relIndex (S.map f) ≠ 0 := by
    rw [← Subgroup.relIndex_comap]
    refine ne_zero_of_dvd_ne_zero ?_
      (Subgroup.relIndex_dvd_of_le_left S (Subgroup.le_comap_map f _))
    rw [Subgroup.inf_relIndex_left]
    exact Subgroup.FiniteIndex.index_ne_zero (H := (Subgroup.pi Set.univ N).subgroupOf S)
  have := hp i j hij
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index (Subgroup.map_mono (f := f) inf_le_left)]
  exact mul_ne_zero h₂ this.index_ne_zero

/-- The reduction to products of free groups of finite rank and subgroups that contain a term of the
lower central series of each factor. -/
theorem hasPolynomialDehnFunction_of_nilpotent.{u} {n : ℕ} (hn : 2 ≤ n) {F : Fin n → Type u}
    [∀ i, Group (F i)] [∀ i, IsFreeGroup (F i)]
    (main : ∀ (β : Fin n → Type u) [∀ i, Fintype (β i)] (S : Subgroup (∀ i, FreeGroup (β i)))
      (c : ℕ), Group.FG S →
      (∀ i, ∀ x ∈ (⊤ : Subgroup (FreeGroup (β i))).lowerCentralSeries c, Pi.mulSingle i x ∈ S) →
      PairwiseFiniteIndex S → HasPolynomialDehnFunction S)
    (S : Subgroup (∀ i, F i)) (hfg : Group.FG S) (hp : PairwiseFiniteIndex S) :
    HasPolynomialDehnFunction S := by
  classical
  let N := core S
  have hN : ∀ i, (N i).FiniteIndex := finiteIndex_core hp
  have hNfg : ∀ i, Group.FG (N i) := fun i ↦ by
    let T := S.map (Pi.evalMonoidHom F i)
    have : Group.FG T := Group.fg_of_surjective ((Pi.evalMonoidHom F i).subgroupMap_surjective S)
    have : Group.FG ((N i).subgroupOf T) := inferInstance
    let ε : (N i).subgroupOf T ≃* N i := Subgroup.subgroupOfEquivOfLe (core_le_map hn i)
    exact Group.fg_of_surjective (f := ε.toMonoidHom) ε.surjective
  have hfin : ∀ i, Finite (IsFreeGroup.Generators (N i)) := fun i ↦
    have := hNfg i
    (IsFreeGroup.basis (N i)).finite_of_fg
  have := fun i ↦ Fintype.ofFinite (IsFreeGroup.Generators (N i))
  let e : ∀ i, FreeGroup (IsFreeGroup.Generators (N i)) →* F i := fun i ↦
    (N i).subtype.comp (IsFreeGroup.mulEquiv (N i)).toMonoidHom
  have he : ∀ i, Injective (e i) := fun i ↦
    Subtype.val_injective.comp (IsFreeGroup.mulEquiv (N i)).injective
  have her : ∀ i, (e i).range = N i := fun i ↦ by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (IsFreeGroup.mulEquiv (N i)).surjective,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  let E := MonoidHom.piMap e
  have hE : Injective E := fun x y h ↦ funext fun i ↦ he i (congrFun h i)
  have hEr : E.range = Subgroup.pi Set.univ N := by
    ext x
    simp only [Subgroup.mem_pi, Set.mem_univ, true_imp_iff, ← her, MonoidHom.mem_range]
    constructor
    · rintro ⟨y, rfl⟩ i; exact ⟨y i, rfl⟩
    · intro h
      choose y hy using h
      exact ⟨y, funext hy⟩
  have hmap : (S.comap E).map E = S ⊓ Subgroup.pi Set.univ N := by
    rw [Subgroup.map_comap_eq, hEr, inf_comm]
  let H := (Subgroup.pi Set.univ N).subgroupOf S
  have hHfin : H.FiniteIndex := by
    have : (Subgroup.pi Set.univ N).FiniteIndex := finiteIndex_pi N hN
    infer_instance
  let ε : S.comap E ≃* H := (Subgroup.equivMapOfInjective _ E hE).trans
    ((MulEquiv.subgroupCongr (hmap.trans (inf_comm _ _))).trans
      (Subgroup.subgroupOfEquivOfLe (H := Subgroup.pi Set.univ N ⊓ S) inf_le_right).symm |>.trans
        (MulEquiv.subgroupCongr (Subgroup.inf_subgroupOf_right _ _)))
  have hHfg : Group.FG H := inferInstance
  have key := main _ (S.comap E) (n - 2)
    (Group.fg_of_surjective (f := ε.symm.toMonoidHom) ε.symm.surjective) (fun i x hx ↦ ?_)
    fun i j hij ↦ ?_
  · exact .of_finiteIndex H (key.congr ε)
  · have : e i x ∈ (N i).lowerCentralSeries (n - 2) := by
      have := Subgroup.mem_map_of_mem (e i) hx
      rwa [Subgroup.map_lowerCentralSeries, ← MonoidHom.range_eq_map, her] at this
    have := mulSingle_mem_of_core hn i this
    rw [Subgroup.mem_comap]
    convert this
    ext j
    by_cases h : j = i
    · subst h; simp [E]
    · simp [E, Pi.mulSingle_eq_of_ne h]
  · have := finiteIndex_pairs N hN hp hij
    convert (inferInstance : ((((S ⊓ Subgroup.pi Set.univ N).map ((Pi.evalMonoidHom F i).prod
      (Pi.evalMonoidHom F j))).comap ((e i).prodMap (e j))).FiniteIndex)) using 1
    rw [← hmap]
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_comap]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨E s, ⟨s, hs, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩
      exact ⟨s, hs, Prod.ext (he i (congrArg Prod.fst h)) (he j (congrArg Prod.snd h))⟩

/-- The same without a condition on the number of factors. -/
theorem hasPolynomialDehnFunction_of_nilpotent'.{u} {n : ℕ} {F : Fin n → Type u}
    [∀ i, Group (F i)] [∀ i, IsFreeGroup (F i)]
    (main : 2 ≤ n → ∀ (β : Fin n → Type u) [∀ i, Fintype (β i)]
      (S : Subgroup (∀ i, FreeGroup (β i))) (c : ℕ), Group.FG S →
      (∀ i, ∀ x ∈ (⊤ : Subgroup (FreeGroup (β i))).lowerCentralSeries c, Pi.mulSingle i x ∈ S) →
      PairwiseFiniteIndex S → HasPolynomialDehnFunction S)
    (S : Subgroup (∀ i, F i)) (hfg : Group.FG S) (hp : PairwiseFiniteIndex S) :
    HasPolynomialDehnFunction S := by
  rcases n with _ | _ | n
  · exact (HasPolynomialDehnFunction.freeGroup Empty).congr
      { toFun := 1, invFun := 1, left_inv := fun _ ↦ Subsingleton.elim _ _,
        right_inv := fun _ ↦ Subsingleton.elim _ _, map_mul' := by simp }
  · let f : S →* F 0 := (Pi.evalMonoidHom F 0).comp S.subtype
    have hf : Injective f := fun x y h ↦ Subtype.ext (funext fun i ↦ by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact h)
    let ε := MonoidHom.ofInjective hf
    have : Group.FG f.range := Group.fg_of_surjective (f := ε.toMonoidHom) ε.surjective
    exact (HasPolynomialDehnFunction.of_isFreeGroup f.range this).congr ε.symm
  · exact hasPolynomialDehnFunction_of_nilpotent (by omega) (main (by omega)) S hfg hp

end DehnSPF
