module

public import DehnSPF.Iterate
public import DehnSPF.Rewrite
public import DehnSPF.Defs

/-!
# A height model gives a polynomial Dehn function

The bounded fillings of `exists_bounded_fill` become relators of `S`, finitely many.
-/

@[expose] public section

namespace DehnSPF

variable {D Λ ι : Type*} [Group D] {S : Subgroup D} {el : Λ → D}

/-- Representatives of the cosets of a set that meets finitely many cosets. -/
lemma finite_rep {X : Set D} {T : Set D} (hT : T.Finite)
    (h : ∀ g ∈ X, ∃ t ∈ T, ∃ s ∈ S, g = s * t) : (rep S '' X).Finite := by
  refine (hT.image (rep S)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨t, ht, s, hs, rfl⟩ := h g hg
  exact ⟨t, ht, (rep_mul hs t).symm⟩

/-- Finitely many labels have finitely many letters of bounded size. -/
lemma finite_letters [Finite Λ] (L : ℝ) : {x : Letter Λ | |(x.exp : ℝ)| ≤ L}.Finite := by
  have h : ((fun p : Λ × ℤ ↦ (⟨p.1, p.2⟩ : Letter Λ)) ''
      (Set.univ ×ˢ Set.Icc (-⌈L⌉) ⌈L⌉)).Finite :=
    (Set.finite_univ.prod (Set.finite_Icc _ _)).image _
  refine h.subset fun x hx ↦ ⟨(x.label, x.exp), ⟨trivial, ?_⟩, rfl⟩
  have := abs_le.1 (hx.out.trans (Int.le_ceil L))
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

variable {α : Type*} {θ : S → FreeGroup α}

/-- Only finitely many relators come from bounded rectangles. -/
lemma finite_squareRel [Finite Λ] {factor : Λ → ι} {L : ℝ} {X : Set D}
    (hX : (rep S '' X).Finite) :
    (squareRel S el θ (Allowed el factor (fun x ↦ |(x.exp : ℝ)| ≤ L) X)).Finite := by
  have h := ((hX.prod ((finite_letters (Λ := Λ) L).prod (finite_letters (Λ := Λ) L))).image
    fun p ↦ pathWord S el θ p.1 [p.2.1, p.2.2] * (pathWord S el θ p.1 [p.2.2, p.2.1])⁻¹)
  refine h.subset ?_
  rintro _ ⟨v, x, y, ⟨-, hx, hy, hc⟩, rfl⟩
  refine ⟨(rep S v, x, y), ⟨⟨v, hc (edge_subset_cell v x y (self_mem_edge v x)), rfl⟩, hx, hy⟩, ?_⟩
  have := fun w ↦ pathWord_mul (el := el) (θ := θ) (part S v) (rep S v) w
  simp only [part_mul_rep] at this
  simp only [this]

/-- The path in `D` that a word in generators of `S` spells, if `u i` spells the generator `i`. -/
def spell (u : α → List (Letter Λ)) : List (α × Bool) → List (Letter Λ)
  | [] => []
  | (i, b) :: l => (if b then u i else invPath (u i)) ++ spell u l

/-- The relators that compare a generator with the path that spells it. -/
noncomputable def genRel (S : Subgroup D) (el : Λ → D) (θ : S → FreeGroup α)
    (u : α → List (Letter Λ)) : Set (FreeGroup α) :=
  Set.range fun i ↦ pathWord S el θ 1 (u i) * (FreeGroup.of i)⁻¹

section

variable {φ : FreeGroup α →* S} {u : α → List (Letter Λ)}
  (hu : ∀ i, pathVal el (u i) = φ (FreeGroup.of i))
include hu

lemma pathVal_piece (i : α) (b : Bool) :
    pathVal el (if b then u i else invPath (u i)) = φ (FreeGroup.mk [(i, b)]) := by
  cases b
  · have : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
      simp [FreeGroup.of, FreeGroup.invRev]
    simp [this, hu]
  · simp [hu, FreeGroup.of]

lemma pathVal_spell (l : List (α × Bool)) : pathVal el (spell u l) = φ (FreeGroup.mk l) := by
  induction l with
  | nil => simp [spell, ← FreeGroup.one_eq_mk]
  | cons x l ih =>
    have : FreeGroup.mk (x :: l) = FreeGroup.mk [x] * FreeGroup.mk l := by simp
    rw [this, map_mul, Subgroup.coe_mul, ← ih, ← pathVal_piece hu, ← pathVal_append]
    rfl

/-- The word of the path that spells `l` is `l`, up to one relator for each letter. -/
lemma areaLE_spell (h1 : θ 1 = 1) (l : List (α × Bool)) :
    AreaLE (genRel S el θ u) l.length
      (pathWord S el θ 1 (spell u l) * (FreeGroup.mk l)⁻¹) := by
  induction l with
  | nil => simpa [spell, pathWord, ← FreeGroup.one_eq_mk] using AreaLE.one
  | cons x l ih =>
    obtain ⟨i, b⟩ := x
    have piece : AreaLE (genRel S el θ u) 1
        (pathWord S el θ 1 (if b then u i else invPath (u i)) * (FreeGroup.mk [(i, b)])⁻¹) := by
      have h : AreaLE (genRel S el θ u) 1 (pathWord S el θ 1 (u i) * (FreeGroup.of i)⁻¹) :=
        .of_mem ⟨i, rfl⟩
      cases b
      · have e₁ : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
          simp [FreeGroup.of, FreeGroup.invRev]
        have e₂ : pathWord S el θ 1 (invPath (u i)) = (pathWord S el θ 1 (u i))⁻¹ := by
          have h₁ := pathWord_invPath (el := el) h1 1 (u i)
          rw [one_mul, hu, pathWord_coe] at h₁
          exact h₁
        have := h.inv.conj (FreeGroup.of i)⁻¹
        simp only [Bool.false_eq_true, ite_false, e₁, e₂]
        convert this using 1
        group
      · exact h
    have e : FreeGroup.mk ((i, b) :: l) = FreeGroup.mk [(i, b)] * FreeGroup.mk l := by simp
    have := piece.mul (ih.conj (FreeGroup.mk [(i, b)]))
    rw [List.length_cons, add_comm]
    convert this using 1
    rw [spell, pathWord_append, one_mul, pathVal_piece hu, pathWord_coe, e]
    group

end

/-- The vertices of a spelled path are, up to `S`, vertices of the spelling of one letter. -/
lemma exists_prefix_spell {φ : FreeGroup α →* S} {u : α → List (Letter Λ)}
    (hu : ∀ i, pathVal el (u i) = φ (FreeGroup.of i)) (l : List (α × Bool))
    (p₁ p₂ : List (Letter Λ)) (h : spell u l = p₁ ++ p₂) :
    pathVal el p₁ ∈ S ∨ ∃ s ∈ S, ∃ (i : α) (b : Bool) (q₁ q₂ : List (Letter Λ)),
      (if b then u i else invPath (u i)) = q₁ ++ q₂ ∧ pathVal el p₁ = s * pathVal el q₁ := by
  induction l generalizing p₁ with
  | nil =>
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 h.symm
    exact .inl (by simp)
  | cons x l ih =>
    obtain ⟨i, b⟩ := x
    have hs := pathVal_piece hu i b
    rcases List.append_eq_append_iff.1 h with ⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩
    · rw [hq, pathVal_append, hs]
      rcases ih q hq' with h | ⟨s, hs', j, b', q₁, q₂, e, e'⟩
      · exact .inl (S.mul_mem (φ _).2 h)
      · exact .inr ⟨φ (FreeGroup.mk [(i, b)]) * s, S.mul_mem (φ _).2 hs', j, b', q₁, q₂, e,
          by rw [e', mul_assoc]⟩
    · exact .inr ⟨1, S.one_mem, i, b, p₁, q, hq, by simp⟩

/-- Theorem of the first half: a finitely generated subgroup with a height model is finitely
presented and has polynomially bounded Dehn function. -/
theorem HeightModel.hasPolynomialDehnFunction {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Finite Λ] (M : HeightModel S Λ ι W)
    (hS : Group.FG S) : HasPolynomialDehnFunction S := by
  classical
  -- generators, the paths that spell them, and a word for each element of `S`
  obtain ⟨m, φ, hφ⟩ : ∃ (m : ℕ) (φ : FreeGroup (Fin m) →* S), Function.Surjective φ := by
    obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 hS
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    exact ⟨m, φ.comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom,
      hφ.comp (FreeGroup.freeGroupCongr e.symm).surjective⟩
  choose u hub hu using fun i ↦ M.gen (φ (FreeGroup.of i))
  obtain ⟨θ, hθ, h1⟩ : ∃ θ : S → FreeGroup (Fin m), (∀ s, φ (θ s) = s) ∧ θ 1 = 1 := by
    choose θ hθ using hφ
    refine ⟨fun s ↦ if s = 1 then 1 else θ s, fun s ↦ ?_, by simp⟩
    by_cases h : s = 1 <;> simp [h, hθ]
  -- bounds for the pieces
  have basic : ∀ i (b : Bool), ∀ x ∈ (if b then u i else invPath (u i)), x.IsBasic M.weight := by
    intro i b x hx
    cases b
    · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ u i, y⁻¹ = x := by simpa [invPath] using hx
      refine ⟨(hub i y hy).1, ?_⟩
      rcases (hub i y hy).2 with h | h <;> simp [h]
    · exact hub i x hx
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : ℝ, ∀ i (b : Bool) q₁ q₂,
      (if b then u i else invPath (u i)) = q₁ ++ q₂ → ‖M.height (pathVal M.el q₁)‖ ≤ H₀ := by
    have : (⋃ p : Fin m × Bool, {q | q ∈ (if p.2 then u p.1 else invPath (u p.1)).inits}).Finite :=
      Set.finite_iUnion fun p ↦ List.finite_toSet _
    obtain ⟨H₀, h⟩ := (this.image fun q ↦ ‖M.height (pathVal M.el q)‖).bddAbove
    refine ⟨H₀, fun i b q₁ q₂ e ↦ h ⟨q₁, Set.mem_iUnion.2 ⟨(i, b), ?_⟩, rfl⟩⟩
    exact (List.mem_inits _ _).2 ⟨q₂, e.symm⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ i, (u i).length ≤ c := by
    obtain ⟨c, h⟩ := (Set.finite_range fun i ↦ (u i).length).bddAbove
    exact ⟨c, fun i ↦ h ⟨i, rfl⟩⟩
  obtain ⟨L, K, C, d, hfill⟩ := M.exists_bounded_fill (max H₀ 0)
  obtain ⟨T, hT, hTK⟩ := M.finite_cosets K
  set A := Allowed M.el M.factor (fun x ↦ |(x.exp : ℝ)| ≤ L) {g | ‖M.height g‖ ≤ K} with hA
  have hAc : ∀ v x y, A v x y → Commute (x.val M.el) (y.val M.el) :=
    fun _ _ _ h ↦ Letter.commute M.commute h.1
  set rel := squareRel S M.el θ A ∪ genRel S M.el θ u with hrel
  have hfin : rel.Finite :=
    (finite_squareRel (finite_rep hT hTK)).union (Set.finite_range _)
  -- the main estimate
  have main : ∀ w : FreeGroup (Fin m), φ w = 1 →
      AreaLE rel (C * (c * w.norm + 1) ^ d + w.norm) w := by
    intro w hw
    have hval : pathVal M.el (spell u w.toWord) = 1 := by
      rw [pathVal_spell hu, FreeGroup.mk_toWord, hw]; rfl
    have hbas : ∀ l, ∀ x ∈ spell u l, x.IsBasic M.weight := by
      intro l
      induction l with
      | nil => simp [spell]
      | cons y l ih =>
        intro x hx
        exact (List.mem_append.1 hx).elim (basic y.1 y.2 x) (ih x)
    have hlen : ∀ l, (spell u l).length ≤ c * l.length := by
      intro l
      induction l with
      | nil => simp [spell]
      | cons y l ih =>
        have : (if y.2 then u y.1 else invPath (u y.1)).length ≤ c := by
          split_ifs
          · exact hc _
          · simpa [invPath] using hc y.1
        rw [spell, List.length_append, List.length_cons, mul_add, mul_one]
        omega
    have h := hfill (spell u w.toWord) (hbas _) hval fun p₁ p₂ e ↦ by
      rcases exists_prefix_spell hu _ p₁ p₂ e with h | ⟨s, hs, i, b, q₁, q₂, e, e'⟩
      · have := M.height_mul _ 1 h
        rw [mul_one, M.height_one] at this
        rw [this, norm_zero]
        exact le_max_right _ _
      · rw [e', M.height_mul _ _ hs]
        exact (hH₀ i b q₁ q₂ e).trans (le_max_left _ _)
    have h₁ := (h.areaLE (S := S) h1 hAc).mono (R' := rel) Set.subset_union_left
    have h₂ := (areaLE_spell (θ := θ) hu h1 w.toWord).mono (R' := rel) Set.subset_union_right
    rw [FreeGroup.mk_toWord] at h₂
    have h₃ := h₂.inv.mul h₁
    have e : (pathWord S M.el θ 1 (spell u w.toWord) * w⁻¹)⁻¹ *
        (pathWord S M.el θ 1 (spell u w.toWord) * (pathWord S M.el θ 1 [])⁻¹) = w := by
      simp [pathWord]
    rw [e] at h₃
    refine h₃.weaken ?_
    have : (spell u w.toWord).length + 1 ≤ c * w.norm + 1 := Nat.succ_le_succ (hlen _)
    have := Nat.mul_le_mul_left C (Nat.pow_le_pow_left this d)
    rw [FreeGroup.norm] at *
    omega
  -- the presentation
  have hker : φ.ker = Subgroup.normalClosure rel := by
    refine le_antisymm (fun w hw ↦ (main w hw).mem_normalClosure)
      (Subgroup.normalClosure_le_normal ?_)
    rintro _ (⟨v, x, y, hxy, rfl⟩ | ⟨i, rfl⟩)
    · have := (hAc _ _ _ hxy).eq
      simp [map_pathWord φ hθ, this]
    · have := part_coe (S := S) (φ (FreeGroup.of i))
      have h' := part_coe (S := S) 1
      simp only [Subgroup.coe_one] at h'
      simp [map_pathWord φ hθ, hu, this, h']
  refine ⟨m, .ofFreeGroupHom φ hφ rel hker, hfin, C * (c + 1) ^ d + 1, d + 1, fun w hw ↦ ?_⟩
  have hw' : φ w = 1 := by
    rwa [Group.Presentation.ofFreeGroupHom_toGenerators, Group.Generators.ofFreeGroupHom_lift] at hw
  refine (main w hw').weaken ?_
  generalize w.norm = n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, zero_add, one_pow, mul_one, add_zero]
    have : 1 ≤ (c + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    have := Nat.mul_le_mul_left C this
    omega
  · have h₁ : (c * n + 1) ^ d ≤ (c + 1) ^ d * n ^ d := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) d
    have h₂ : n ^ d ≤ n ^ (d + 1) := Nat.pow_le_pow_right hn (by omega)
    have h₃ : n ≤ n ^ (d + 1) := Nat.le_self_pow (by omega) n
    calc _ ≤ C * ((c + 1) ^ d * n ^ (d + 1)) + n ^ (d + 1) := by gcongr; exact h₁.trans (by gcongr)
      _ = (C * (c + 1) ^ d + 1) * n ^ (d + 1) := by ring
      _ ≤ _ := by omega

end DehnSPF
