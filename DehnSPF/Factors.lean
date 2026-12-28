module

public import DehnSPF.Reduce
public import TauCeti.GroupTheory.FreeGroup.Rank
public import TauCeti.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Removing factors

From finitely presented subgroups of products of free groups to full subdirect products of
non-abelian free groups.
-/

@[expose] public section

open Function

/-- A subgroup of finite index in a finitely presented group is finitely presented. -/
theorem Group.IsFinitelyPresented.of_finiteIndex {G : Type*} [Group G]
    [h : Group.IsFinitelyPresented G] (H : Subgroup G) [H.FiniteIndex] :
    Group.IsFinitelyPresented H := by
  classical
  obtain ⟨n, φ, hφ, s, hs, hker⟩ := h
  let K := H.comap φ
  have : Group.FG K := inferInstance
  have := (IsFreeGroup.basis K).finite_of_fg
  have hK : Group.IsFinitelyPresented K := .equiv (IsFreeGroup.mulEquiv K)
  let f : K →* H := φ.subgroupComap H
  have hf : Surjective f := fun ⟨x, hx⟩ ↦ by
    obtain ⟨y, rfl⟩ := hφ x
    exact ⟨⟨y, hx⟩, rfl⟩
  refine .of_surjective f hf ?_
  -- the conjugates of the relators by representatives of the cosets
  have hsK : ∀ r ∈ s, φ r = 1 := fun r hr ↦ by
    have : r ∈ φ.ker := hker ▸ Subgroup.subset_normalClosure hr
    exact this
  let rel : FreeGroup (Fin n) ⧸ K → FreeGroup (Fin n) → K := fun q r ↦
    if h : φ r = 1 then ⟨q.out⁻¹ * r * q.out, by simp [K, h, H.one_mem]⟩ else 1
  refine ⟨Set.image2 rel Set.univ s, Set.finite_univ.image2 _ hs, ?_⟩
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨q, -, r, hr, rfl⟩
    refine Subtype.ext ?_
    change φ (rel q r).1 = 1
    simp [rel, hsK r hr]
  · intro x hx
    have hx' : (x : FreeGroup (Fin n)) ∈ Subgroup.normalClosure s := by
      rw [hker]; exact congrArg Subtype.val hx
    have key : Subgroup.normalClosure s ≤
        (Subgroup.normalClosure (Set.image2 rel Set.univ s)).map K.subtype := by
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro y hy
      obtain ⟨r, hr, h⟩ := Group.mem_conjugatesOfSet_iff.1 hy
      obtain ⟨g, rfl⟩ := isConj_iff.1 h
      -- write `g⁻¹ = q.out * k`
      let q : FreeGroup (Fin n) ⧸ K := (g⁻¹ : FreeGroup (Fin n))
      have hk : q.out⁻¹ * g⁻¹ ∈ K := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
      let k : K := ⟨_, hk⟩
      refine ⟨k⁻¹ * rel q r * k⁻¹⁻¹, Subgroup.normalClosure_normal.conj_mem _
        (Subgroup.subset_normalClosure (Set.mem_image2_of_mem (Set.mem_univ q) hr)) _, ?_⟩
      simp only [rel, hsK r hr, dite_true, k, Subgroup.coe_subtype, Subgroup.coe_mul,
        Subgroup.coe_inv]
      group
    obtain ⟨y, hy, h⟩ := key hx'
    rwa [Subtype.ext h] at hy

namespace DehnSPF

lemma fg_of_isFinitelyPresented {G : Type*} [Group G] (h : Group.IsFinitelyPresented G) :
    Group.FG G := by
  obtain ⟨n, φ, hφ, -⟩ := h
  exact Group.fg_of_surjective hφ

/-- A nontrivial subgroup of a commutative free group has finite index. -/
lemma finiteIndex_of_commute {G : Type*} [Group G] [IsFreeGroup G] (hG : ∀ x y : G, Commute x y)
    (H : Subgroup G) (hH : H ≠ ⊥) : H.FiniteIndex := by
  classical
  let e := IsFreeGroup.mulEquiv G
  have h1 : Subsingleton (IsFreeGroup.Generators G) := ⟨fun a b ↦ by
    by_contra hab
    have h := hG (e (.of a)) (e (.of b))
    have h' : (FreeGroup.of a * FreeGroup.of b) = FreeGroup.of b * FreeGroup.of a :=
      e.injective (by simpa using h.eq)
    have := congrArg FreeGroup.toWord h'
    simp [FreeGroup.toWord_mul, FreeGroup.toWord_of, FreeGroup.reduce, hab, Ne.symm hab] at this⟩
  obtain ⟨x, hx, hx1⟩ := H.bot_or_exists_ne_one.resolve_left hH
  have h2 : Nonempty (IsFreeGroup.Generators G) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx1 (by simpa using congrArg e (Subsingleton.elim (e.symm x) 1))
  have := Classical.choice (nonempty_unique (IsFreeGroup.Generators G))
  let ε : G ≃* Multiplicative ℤ := e.symm.trans FreeGroup.mulEquivIntOfUnique
  have hm : (ε x).toAdd ≠ 0 := fun h ↦ hx1 (ε.injective (by simpa using h))
  let P := Subgroup.zpowers (ε x)
  have hP : P.FiniteIndex := by
    have h3 : (AddSubgroup.zmultiples (ε x).toAdd).index ≠ 0 := by
      rw [Int.index_zmultiples]; simpa using hm
    exact ⟨h3⟩
  have : (P.comap ε.toMonoidHom).FiniteIndex := inferInstance
  refine Subgroup.finiteIndex_of_le (H := P.comap ε.toMonoidHom) ?_
  rintro y ⟨k, hk⟩
  have : y = x ^ k := ε.injective (by simpa using hk.symm)
  exact this ▸ H.zpow_mem hx k

variable {n : ℕ} {F : Fin n → Type*} [∀ i, Group (F i)]

/-- The subgroup `S` maps onto every factor and meets every factor nontrivially. -/
def FullSubdirect (S : Subgroup (∀ i, F i)) : Prop :=
  (∀ i, S.map (Pi.evalMonoidHom F i) = ⊤) ∧
    ∀ i, ∃ s ∈ S, s i ≠ 1 ∧ ∀ j, j ≠ i → s j = 1

/-- If the coordinate `i` is commutative on `S` and `S` meets the factor `i`, then `S` has, up to
finite index, the kernel `T` of this coordinate as a factor. -/
lemma split_factor (S : Subgroup (∀ i, F i)) (hS : Group.IsFinitelyPresented S) (i : Fin n)
    [IsFreeGroup (F i)] (hcomm : ∀ x y : F i, Commute x y)
    (hsur : ∀ x : F i, ∃ s ∈ S, s i = x) (hi : ∃ s ∈ S, s i ≠ 1 ∧ ∀ j, j ≠ i → s j = 1)
    (T : Subgroup (∀ i, F i)) (hT : ∀ x, x ∈ T ↔ x ∈ S ∧ x i = 1) :
    Group.IsFinitelyPresented T ∧
      (HasPolynomialDehnFunction T → HasPolynomialDehnFunction S) := by
  -- the intersection of `S` with the factor `i`
  let Z : Subgroup (F i) := S.comap (MonoidHom.mulSingle F i)
  have hZ : ∀ {x : F i}, x ∈ Z ↔ Pi.mulSingle i x ∈ S := Iff.rfl
  have hZ1 : Z ≠ ⊥ := by
    obtain ⟨s, hs, h1, h⟩ := hi
    have : s = Pi.mulSingle i (s i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Pi.mulSingle_eq_of_ne hj, h j hj]
    intro hbot
    have : s i ∈ Z := hZ.2 (this ▸ hs)
    rw [hbot, Subgroup.mem_bot] at this
    exact h1 this
  have hZfin := finiteIndex_of_commute hcomm Z hZ1
  let p : S →* F i := (Pi.evalMonoidHom F i).comp S.subtype
  have hp : Surjective p := fun x ↦ by
    obtain ⟨s, hs, rfl⟩ := hsur x
    exact ⟨⟨s, hs⟩, rfl⟩
  have hSfg := fg_of_isFinitelyPresented hS
  have hFfg : Group.FG (F i) := Group.fg_of_surjective hp
  have hZfg : Group.FG Z := inferInstance
  let H := Z.comap p
  -- `H` is the product of `T` and `Z`
  let ε : T × Z ≃* H :=
    { toFun := fun x ↦ ⟨⟨x.1.1 * Pi.mulSingle i x.2.1,
          S.mul_mem ((hT _).1 x.1.2).1 (hZ.1 x.2.2)⟩, by
            change (x.1.1 * Pi.mulSingle i x.2.1) i ∈ Z
            rw [Pi.mul_apply, ((hT _).1 x.1.2).2, one_mul, Pi.mulSingle_eq_same]
            exact x.2.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1 * (Pi.mulSingle i (y.1.1 i))⁻¹, (hT _).2
          ⟨S.mul_mem y.1.2 (S.inv_mem (hZ.1 y.2)), by simp⟩⟩, ⟨y.1.1 i, y.2⟩⟩
      left_inv := fun x ↦ by
        have := ((hT _).1 x.1.2).2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp [this]
        · simp [this]
      right_inv := fun y ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        simp
      map_mul' := fun x y ↦ by
        refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
        by_cases hj : j = i
        · subst hj
          simp [((hT _).1 x.1.2).2, ((hT _).1 y.1.2).2]
        · simp [Pi.mulSingle_eq_of_ne hj] }
  have hHfin : H.FiniteIndex := inferInstance
  constructor
  · have hH : Group.IsFinitelyPresented H := .of_finiteIndex H
    have hTZ : Group.IsFinitelyPresented (T × Z) := .equiv ε.symm
    refine .of_surjective (MonoidHom.fst T Z) Prod.fst_surjective (.of_FG _ (h := ?_))
    let f : Z →* (MonoidHom.fst T Z).ker := (MonoidHom.inr T Z).codRestrict _ fun z ↦ rfl
    refine Group.fg_of_surjective (f := f) ?_
    rintro ⟨⟨t, z⟩, h⟩
    obtain rfl : t = 1 := h
    exact ⟨z, rfl⟩
  · intro h
    have hZpoly : HasPolynomialDehnFunction Z := .of_isFreeGroup Z hZfg
    exact .of_finiteIndex H ((h.prod hZpoly).congr ε)

/-- The reduction to full subdirect products of non-abelian free groups. -/
theorem hasPolynomialDehnFunction_of_fullSubdirect.{u}
    (main : ∀ (n : ℕ) (F : Fin n → Type u) [∀ i, Group (F i)] [∀ i, IsFreeGroup (F i)]
      [∀ i, Group.FG (F i)], (∀ i, ∃ x y : F i, ¬ Commute x y) →
      ∀ S : Subgroup (∀ i, F i), Group.IsFinitelyPresented S → FullSubdirect S →
        HasPolynomialDehnFunction S)
    (n : ℕ) (F : Fin n → Type u) [∀ i, Group (F i)] [∀ i, IsFreeGroup (F i)]
    (S : Subgroup (∀ i, F i)) (hS : Group.IsFinitelyPresented S) :
    HasPolynomialDehnFunction S := by
  classical
  induction n with
  | zero =>
    have : ∀ i, Group.FG (F i) := fun i ↦ i.elim0
    exact main 0 F (fun i ↦ i.elim0) S hS ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    -- a factor can be left out if `S` meets it trivially
    have drop : ∀ (F : Fin (n + 1) → Type u) [∀ i, Group (F i)] [∀ i, IsFreeGroup (F i)]
        (T : Subgroup (∀ i, F i)) (i : Fin (n + 1)), Group.IsFinitelyPresented T →
        (∀ s ∈ T, (∀ j, j ≠ i → s j = 1) → s i = 1) → HasPolynomialDehnFunction T := by
      intro F _ _ T i hT h
      let q : (∀ j, F j) →* ∀ j, F (i.succAbove j) :=
        MonoidHom.pi fun j ↦ Pi.evalMonoidHom F (i.succAbove j)
      let f := q.comp T.subtype
      have hf : Injective f := by
        rw [injective_iff_map_eq_one]
        rintro ⟨s, hs⟩ h1
        have h2 : ∀ j, j ≠ i → s j = 1 := fun j hj ↦ by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          exact congrFun h1 k
        refine Subtype.ext (funext fun j ↦ ?_)
        by_cases hj : j = i
        · subst hj; exact h s hs h2
        · exact h2 j hj
      let ε := MonoidHom.ofInjective hf
      exact (ih (fun j ↦ F (i.succAbove j)) f.range (.equiv ε)).congr ε.symm
    -- replace the factors by the images of `S`
    let F' : Fin (n + 1) → Type u := fun i ↦ S.map (Pi.evalMonoidHom F i)
    let g : S →* ∀ i, F' i := MonoidHom.pi fun i ↦ (Pi.evalMonoidHom F i).subgroupMap S
    have hg : Injective g := fun x y h ↦ Subtype.ext (funext fun i ↦
      congrArg Subtype.val (congrFun h i))
    let ε := MonoidHom.ofInjective hg
    have hS' : Group.IsFinitelyPresented g.range := .equiv ε
    have hfg := fg_of_isFinitelyPresented hS
    have hF' : ∀ i, Group.FG (F' i) := fun i ↦
      Group.fg_of_surjective ((Pi.evalMonoidHom F i).subgroupMap_surjective S)
    have hsur : ∀ i (x : F' i), ∃ s ∈ g.range, s i = x := fun i x ↦ by
      obtain ⟨s, rfl⟩ := (Pi.evalMonoidHom F i).subgroupMap_surjective S x
      exact ⟨g s, ⟨s, rfl⟩, rfl⟩
    refine HasPolynomialDehnFunction.congr ε.symm ?_
    by_cases hfull : ∀ i, ∃ s ∈ g.range, s i ≠ 1 ∧ ∀ j, j ≠ i → s j = 1
    · by_cases hab : ∀ i, ∃ x y : F' i, ¬ Commute x y
      · refine main _ F' hab g.range hS' ⟨fun i ↦ ?_, hfull⟩
        rw [eq_top_iff]
        exact fun x _ ↦ hsur i x
      · push Not at hab
        obtain ⟨i, hi⟩ := hab
        let T : Subgroup (∀ i, F' i) := g.range ⊓ (Pi.evalMonoidHom F' i).ker
        obtain ⟨hT, h⟩ := split_factor g.range hS' i hi (hsur i) (hfull i) T fun x ↦ Iff.rfl
        exact h (drop F' T i hT fun s hs _ ↦ hs.2)
    · push Not at hfull
      obtain ⟨i, hi⟩ := hfull
      refine drop F' g.range i hS' fun s hs h ↦ ?_
      by_contra h1
      obtain ⟨j, hj, hj'⟩ := hi s hs h1
      exact hj' (h j hj)

end DehnSPF
