module

public import DehnSPF.Pairs.Normal
public import DehnSPF.Factors
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import TauCeti.GroupTheory.FinitelyPresentedGroup

/-!
# Kernels of maps from finitely presented groups to free groups

Let `p` be a homomorphism from a finitely presented group to a free group. If an element outside
the kernel commutes with the kernel, then the kernel is finitely generated. This is a theorem of
C. F. Miller III for subgroups of a product with a free group; the proof here is by permutations.
-/

@[expose] public section

namespace DehnSPF.Pairs

open FreeGroup

universe u

/-! ### Words that end in a given letter -/

section Words

variable {X : Type*}

private lemma rotate {M : Subgroup (FreeGroup X)} [M.Normal] {y : X × Bool} {R : List (X × Bool)}
    (hT : IsCyclicallyReduced (y :: R)) (hM : mk (y :: R) ∈ M) :
    IsReduced (R ++ [y]) ∧ mk (R ++ [y]) ∈ M := by
  constructor
  · refine List.IsChain.append hT.isReduced.tail (List.isChain_singleton _) fun a ha b hb ↦ ?_
    obtain rfl : y = b := by simpa using hb
    refine hT.2 a ?_ y rfl
    rw [List.getLast?_cons]
    rw [Option.mem_def] at ha ⊢
    simp [ha]
  · convert (inferInstance : M.Normal).conj_mem _ hM (mk [y])⁻¹ using 1
    rw [← mul_mk, ← List.singleton_append (l := R), ← mul_mk]
    group

/-- A nontrivial normal subgroup contains reduced words that end in any given letter. -/
lemma exists_word (M : Subgroup (FreeGroup X)) [M.Normal] (h : M ≠ ⊥) (y : X × Bool) :
    ∃ W, IsReduced (W ++ [y]) ∧ mk (W ++ [y]) ∈ M := by
  obtain ⟨T, hT, hT0, hTM⟩ := exists_cyclicallyReduced M h
  let y' : X × Bool := (y.1, !y.2)
  have hinv : IsCyclicallyReduced (invRev T) := by
    refine ⟨hT.isReduced.invRev, fun a ha b hb h ↦ ?_⟩
    have ha' : (a.1, !a.2) ∈ T.head? := by
      cases T with
      | nil => exact absurd rfl hT0
      | cons d T =>
        obtain rfl : (d.1, !d.2) = a := by simpa [invRev] using ha
        simp
    have hb' : (b.1, !b.2) ∈ T.getLast? := by
      obtain ⟨T, d, rfl⟩ := T.eq_nil_or_concat.resolve_left hT0
      obtain rfl : (d.1, !d.2) = b := by simpa [invRev] using hb
      simp
    have := hT.2 _ hb' _ ha' h.symm
    simpa using this.symm
  have hinvM : mk (invRev T) ∈ M := by rw [← inv_mk]; exact inv_mem hTM
  -- the first and last letter
  obtain ⟨d, R, hR⟩ := List.exists_cons_of_ne_nil hT0
  obtain ⟨R', d', hR'⟩ := T.eq_nil_or_concat.resolve_left hT0
  rw [List.concat_eq_append] at hR'
  by_cases h₁ : d = y
  · subst h₁ hR; exact ⟨R, rotate hT hTM⟩
  by_cases h₂ : d' = y
  · subst h₂; exact ⟨R', hR' ▸ hT.isReduced, hR' ▸ hTM⟩
  by_cases h₃ : d = y'
  · refine ⟨invRev R, ?_⟩
    have : invRev T = invRev R ++ [y] := by rw [hR, h₃]; simp [invRev, y']
    exact this ▸ ⟨hinv.isReduced, hinvM⟩
  by_cases h₄ : d' = y'
  · have : invRev T = y :: invRev R' := by rw [hR', h₄]; simp [invRev, y']
    rw [this] at hinv hinvM
    exact ⟨_, rotate hinv hinvM⟩
  have ne : ∀ {a : X × Bool}, a ≠ y' → a.1 = y.1 → a.2 = y.2 := by
    rintro ⟨a, b⟩ ha h
    by_contra h'
    exact ha (Prod.ext h (Bool.eq_not_of_ne h'))
  refine ⟨y' :: T, ?_, ?_⟩
  · have h₅ : IsReduced (T ++ [y]) := by
      refine List.IsChain.append hT.isReduced (List.isChain_singleton _) fun a ha b hb ↦ ?_
      obtain rfl : y = b := by simpa using hb
      obtain rfl : d' = a := by simpa [hR'] using ha
      exact ne h₄
    rw [hR] at h₅ ⊢
    refine List.IsChain.cons_cons (fun h ↦ ?_) h₅
    by_contra h'
    refine h₁ (Prod.ext h.symm ?_)
    simp only [y'] at h'
    cases h₆ : d.2 <;> cases h₇ : y.2 <;> simp_all
  · convert (inferInstance : M.Normal).conj_mem _ hTM (mk [y])⁻¹ using 1
    rw [inv_mk, List.cons_append, ← List.singleton_append (l := T ++ [y]), ← mul_mk, ← mul_mk,
      ← mul_assoc, ← inv_mk, _root_.inv_inv]
    simp [invRev, y']

end Words

/-! ### Tests -/

variable {S : Type u} {X : Type*} [Group S] {P : Type*} [Group P]

/-- An action `ρ` of `S` and elements `x'`, which conjugate `A` in the same way as the generators,
as far as this can be seen in `A`. -/
def IsTest (σ : FreeGroup X →* S) (A : Subgroup S) (ρ : S →* P) (x' : X → P) : Prop :=
  ∀ x, ∀ b ∈ A, σ (of x) * b * (σ (of x))⁻¹ ∈ A →
    x' x * ρ b * (x' x)⁻¹ = ρ (σ (of x) * b * (σ (of x))⁻¹)

variable (σ : FreeGroup X →* S) (p : S →* FreeGroup X) (E₀ : Set S)

/-- The free group on the generators `E₀` and the lifts of the free generators. -/
noncomputable def gens : FreeGroup (E₀ ⊕ X) →* S := lift (Sum.elim Subtype.val fun x ↦ σ (of x))

variable {σ p E₀}

/-- A relation is used in a test only through finitely many elements of the kernel. -/
lemma exists_finite_test (hσ : ∀ f, p (σ f) = f) (hE₀ : E₀ ⊆ p.ker) (w : FreeGroup (E₀ ⊕ X)) :
    ∀ v ∈ p.ker, ∃ E : Set S, E.Finite ∧ E ⊆ p.ker ∧ ∀ A : Subgroup S, E₀ ⊆ A → E ⊆ A →
      ∀ {P : Type u} [Group P] (ρ : S →* P) (x' : X → P), IsTest σ A ρ x' → v ∈ A →
      gens σ E₀ w * v * (σ (p (gens σ E₀ w)))⁻¹ ∈ A ∧
      lift (Sum.elim (fun e : E₀ ↦ ρ e) x') w * ρ v =
        ρ (gens σ E₀ w * v * (σ (p (gens σ E₀ w)))⁻¹) * lift x' (p (gens σ E₀ w)) := by
  have hpe : ∀ e : E₀, p e = 1 := fun e ↦ hE₀ e.2
  induction w using FreeGroup.induction_on with
  | one => exact fun v _ ↦ ⟨∅, Set.finite_empty, by simp,
      fun A _ _ P _ ρ x' _ hv ↦ by simpa using hv⟩
  | of a =>
    intro v hv
    rcases a with e | x
    · exact ⟨∅, Set.finite_empty, by simp, fun A h₀ _ P _ ρ x' _ hvA ↦ by
        simpa [gens, hpe] using mul_mem (h₀ e.2) hvA⟩
    · refine ⟨{σ (of x) * v * (σ (of x))⁻¹}, Set.finite_singleton _, ?_, ?_⟩
      · rintro _ rfl; exact (inferInstance : p.ker.Normal).conj_mem _ hv _
      · intro A _ hA P _ ρ x' ht hvA
        have hm := hA rfl
        refine ⟨by simpa [gens, hσ] using hm, ?_⟩
        have := ht x v hvA hm
        simp only [gens, lift_apply_of, Sum.elim_inr, hσ]
        rw [← this]; group
  | inv_of a _ =>
    intro v hv
    rcases a with e | x
    · exact ⟨∅, Set.finite_empty, by simp, fun A h₀ _ P _ ρ x' _ hvA ↦ by
        simpa [gens, hpe] using mul_mem (inv_mem (h₀ e.2)) hvA⟩
    · refine ⟨{(σ (of x))⁻¹ * v * σ (of x)}, Set.finite_singleton _, ?_, ?_⟩
      · rintro _ rfl
        simpa using (inferInstance : p.ker.Normal).conj_mem _ hv (σ (of x))⁻¹
      · intro A _ hA P _ ρ x' ht hvA
        have hm := hA rfl
        refine ⟨by simpa [gens, hσ] using hm, ?_⟩
        have e : σ (of x) * ((σ (of x))⁻¹ * v * σ (of x)) * (σ (of x))⁻¹ = v := by group
        have := ht x _ hm (by rwa [e])
        rw [e] at this
        simp only [gens, _root_.map_inv, lift_apply_of, Sum.elim_inr, hσ, _root_.inv_inv]
        rw [← this]; group
  | mul w₁ w₂ ih₁ ih₂ =>
    intro v hv
    have hv' : gens σ E₀ w₂ * v * (σ (p (gens σ E₀ w₂)))⁻¹ ∈ p.ker := by
      simp [MonoidHom.mem_ker, hσ, MonoidHom.mem_ker.1 hv]
    obtain ⟨E₂, hf₂, hk₂, h₂⟩ := ih₂ v hv
    obtain ⟨E₁, hf₁, hk₁, h₁⟩ := ih₁ _ hv'
    refine ⟨E₁ ∪ E₂, hf₁.union hf₂, Set.union_subset hk₁ hk₂, ?_⟩
    intro A h₀ hA P _ ρ x' ht hvA
    obtain ⟨m₂, e₂⟩ := h₂ A h₀ (Set.subset_union_right.trans hA) ρ x' ht hvA
    obtain ⟨m₁, e₁⟩ := h₁ A h₀ (Set.subset_union_left.trans hA) ρ x' ht m₂
    have e : gens σ E₀ (w₁ * w₂) * v * (σ (p (gens σ E₀ (w₁ * w₂))))⁻¹ =
        gens σ E₀ w₁ * (gens σ E₀ w₂ * v * (σ (p (gens σ E₀ w₂)))⁻¹) *
          (σ (p (gens σ E₀ w₁)))⁻¹ := by
      simp only [_root_.map_mul]; group
    rw [e]
    refine ⟨m₁, ?_⟩
    rw [_root_.map_mul, mul_assoc, e₂, ← mul_assoc, e₁, mul_assoc, ← _root_.map_mul,
      ← _root_.map_mul, ← _root_.map_mul]

/-! ### The test for a letter -/

section Letter

variable (σ) (A : Subgroup S) (y : X × Bool)

/-- The elements of `A` that stay in `A` under conjugation by the letter `y`. -/
def stab : Subgroup S := A ⊓ A.comap (MulAut.conj (σ (mk [y]))).toMonoidHom

lemma mem_stab {b : S} : b ∈ stab σ A y ↔ b ∈ A ∧ σ (mk [y]) * b * (σ (mk [y]))⁻¹ ∈ A := by
  simp [stab]

/-- The cosets of `stab`, with one more point that is fixed. -/
abbrev Points := Option (S ⧸ stab σ A y)

/-- The action of `S` on the points. -/
def act : S →* Equiv.Perm (Points σ A y) := MulAction.toPermHom S _

@[simp] lemma act_some (s g : S) :
    act σ A y s (some (g : S ⧸ stab σ A y)) = some ((s * g : S) : S ⧸ stab σ A y) := rfl

@[simp] lemma act_none (s : S) : act σ A y s none = none := rfl

open Classical in
/-- The exchange of the coset `1` and the new point. -/
noncomputable def ex : Equiv.Perm (Points σ A y) :=
  Equiv.swap (some ((1 : S) : S ⧸ stab σ A y)) none

open Classical in
/-- The action of the generators, changed at one edge of the letter `y`. -/
noncomputable def newAct (x : X) : Equiv.Perm (Points σ A y) :=
  if x = y.1 then
    if y.2 then act σ A y (σ (of x)) * ex σ A y else ex σ A y * act σ A y (σ (of x))
  else act σ A y (σ (of x))

variable {A y}

lemma commute_ex {b : S} (hb : b ∈ stab σ A y) :
    ex σ A y * act σ A y b = act σ A y b * ex σ A y := by
  classical
  have h : ((b * 1 : S) : S ⧸ stab σ A y) = ((1 : S) : S ⧸ stab σ A y) := by
    rw [mul_one, QuotientGroup.eq]; simpa using hb
  rw [ex, Equiv.mul_swap_eq_swap_mul, act_some, act_none, h]

lemma isTest_newAct : IsTest σ A (act σ A y) (newAct σ A y) := by
  intro x b hb hb'
  obtain ⟨z, e⟩ := y
  by_cases hx : x = z
  · subst hx
    cases e with
    | true =>
      have h := commute_ex σ (y := (x, true)) ((mem_stab σ A _).2 ⟨hb, hb'⟩)
      have e : newAct σ A (x, true) x = act σ A (x, true) (σ (of x)) * ex σ A (x, true) := by
        simp [newAct]
      rw [e, mul_assoc (act σ A _ (σ (of x))) (ex σ A _) (act σ A _ b), h]
      simp only [_root_.map_mul, _root_.map_inv]
      group
    | false =>
      have h := commute_ex σ (y := (x, false)) (b := σ (of x) * b * (σ (of x))⁻¹)
        ((mem_stab σ A _).2 ⟨hb', by
          have : (mk [(x, false)] : FreeGroup X) = (of x)⁻¹ := rfl
          rw [this, _root_.map_inv]
          convert hb using 1
          group⟩)
      have e : newAct σ A (x, false) x = ex σ A (x, false) * act σ A (x, false) (σ (of x)) := by
        simp [newAct]
      rw [e, ← mul_inv_eq_iff_eq_mul.2 h]
      simp only [_root_.map_mul, _root_.map_inv]
      group
  · have e : newAct σ A (z, e) x = act σ A (z, e) (σ (of x)) := by simp [newAct, hx]
    rw [e, _root_.map_mul, _root_.map_mul, _root_.map_inv]

variable {σ}

lemma ex_apply (hA : A ≤ p.ker) {g : S} (hg : p g ≠ 1) :
    ex σ A y (some (g : S ⧸ stab σ A y)) = some (g : S ⧸ stab σ A y) := by
  classical
  refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ hg ?_) (by simp)
  have := QuotientGroup.eq.1 (Option.some_injective _ h)
  simpa using hA ((mem_stab σ A y).1 this).1

/-- Away from the changed edge the new action is the old one. -/
lemma newAct_apply (hA : A ≤ p.ker) (c : X × Bool) {g : S} (hg : p g ≠ 1)
    (hg' : p (σ (mk [c]) * g) ≠ 1) :
    lift (newAct σ A y) (mk [c]) (some (g : S ⧸ stab σ A y)) =
      some ((σ (mk [c]) * g : S) : S ⧸ stab σ A y) := by
  classical
  obtain ⟨x, e⟩ := c
  cases e with
  | true =>
    change lift (newAct σ A y) (of x) _ = _
    change p (σ (of x) * g) ≠ 1 at hg'
    rw [lift_apply_of, newAct]
    split_ifs
    · rw [Equiv.Perm.mul_apply, ex_apply hA hg]; rfl
    · rw [Equiv.Perm.mul_apply, act_some, ex_apply hA hg']; rfl
    · rfl
  | false =>
    have e : (mk [(x, false)] : FreeGroup X) = (of x)⁻¹ := rfl
    rw [e, _root_.map_inv] at hg'
    rw [e, _root_.map_inv, _root_.map_inv, lift_apply_of, Equiv.Perm.inv_eq_iff_eq, newAct]
    split_ifs
    · rw [Equiv.Perm.mul_apply, ex_apply hA hg', act_some, mul_inv_cancel_left]
    · rw [Equiv.Perm.mul_apply, act_some, mul_inv_cancel_left, ex_apply hA hg]
    · rw [act_some, mul_inv_cancel_left]

/-- The path of the new point. -/
lemma newAct_word (hσ : ∀ f, p (σ f) = f) (hA : A ≤ p.ker) (W : List (X × Bool))
    (hW : IsReduced (W ++ [y])) : lift (newAct σ A y) (mk (W ++ [y])) none =
      some ((σ (mk (W ++ [y])) : S) : S ⧸ stab σ A y) := by
  classical
  have ne : ∀ {W : List (X × Bool)}, IsReduced W → W ≠ [] → mk W ≠ 1 := fun {W} h h₀ h₁ ↦ h₀ (by
    rw [← h.reduce_eq, ← toWord_mk, h₁, toWord_one])
  induction W with
  | nil =>
    obtain ⟨x, e⟩ := y
    cases e with
    | true =>
      change lift (newAct σ A _) (of x) none = some ((σ (of x) : S) : S ⧸ _)
      rw [lift_apply_of]
      simp [newAct, ex]
    | false =>
      have e : (mk ([] ++ [(x, false)]) : FreeGroup X) = (of x)⁻¹ := rfl
      rw [e, _root_.map_inv, _root_.map_inv, lift_apply_of, Equiv.Perm.inv_eq_iff_eq]
      simp [newAct, ex]
  | cons c W ih =>
    have hW' : IsReduced (W ++ [y]) := hW.tail
    have e : (mk (c :: W ++ [y]) : FreeGroup X) = mk [c] * mk (W ++ [y]) := by
      rw [mul_mk]; rfl
    rw [e, _root_.map_mul, Equiv.Perm.mul_apply, ih hW', newAct_apply hA, _root_.map_mul]
    · rw [hσ]; exact ne hW' (by simp)
    · rw [← _root_.map_mul, hσ, ← e]; exact ne hW (by simp)

end Letter

/-! ### The theorem -/

variable (σ) in
/-- The case of a map onto a free group of finite rank. -/
lemma fg_ker_of_section [Finite X] (hS : Group.IsFinitelyPresented S)
    (hσ : ∀ f, p (σ f) = f) {t : S} (ht : ∀ n ∈ p.ker, Commute n t) (h1 : p t ≠ 1) : p.ker.FG := by
  classical
  have hp : Function.Surjective p := fun f ↦ ⟨σ f, hσ f⟩
  -- elements that commute with the kernel, ending in each letter
  obtain ⟨T, hT, hTW⟩ : ∃ T : X × Bool → S, (∀ y, ∀ n ∈ p.ker, Commute n (T y)) ∧
      ∀ y, ∃ W, IsReduced (W ++ [y]) ∧ p (T y) = mk (W ++ [y]) := by
    let M := (Subgroup.centralizer (p.ker : Set S)).map p
    have : M.Normal := Subgroup.Normal.map inferInstance p hp
    have hM : M ≠ ⊥ := fun h ↦ h1 (by
      have : p t ∈ M := ⟨t, Subgroup.mem_centralizer_iff.2 fun n hn ↦ ht n hn, rfl⟩
      rwa [h, Subgroup.mem_bot] at this)
    have h (y : X × Bool) : ∃ s, (∀ n ∈ p.ker, Commute n s) ∧
        ∃ W, IsReduced (W ++ [y]) ∧ p s = mk (W ++ [y]) := by
      obtain ⟨W, hW, s, hs, e⟩ := exists_word M hM y
      exact ⟨s, fun n hn ↦ Subgroup.mem_centralizer_iff.1 hs n hn, W, hW, e⟩
    choose T hT hTW using h
    exact ⟨T, hT, hTW⟩
  -- generators
  obtain ⟨m, φ, hφ, hφk⟩ := hS
  let r (s : S) : S := s * (σ (p s))⁻¹
  have hr (s : S) : r s ∈ p.ker := by simp [r, MonoidHom.mem_ker, hσ]
  let E₀ : Set S := Set.range (fun i ↦ r (φ (of i))) ∪ Set.range fun y ↦ r (T y)
  have hE₀f : E₀.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hE₀ : E₀ ⊆ p.ker := by
    rintro _ (⟨i, rfl⟩ | ⟨y, rfl⟩) <;> exact hr _
  have hσg : ∀ f, gens σ E₀ (FreeGroup.map Sum.inr f) = σ f := by
    intro f
    have : (gens σ E₀).comp (FreeGroup.map Sum.inr) = σ := by ext x; simp [gens]
    exact DFunLike.congr_fun this f
  have hψ : Function.Surjective (gens σ E₀) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← MonoidHom.range_eq_top.2 hφ,
      MonoidHom.range_eq_map, ← closure_range_of, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have h : φ (of i) = r (φ (of i)) * σ (p (φ (of i))) := by simp [r]
    rw [h]
    refine mul_mem ⟨of (.inl ⟨_, .inl ⟨i, rfl⟩⟩), by simp [gens]⟩ ⟨_, hσg _⟩
  -- finitely many relations
  have hfin : Finite E₀ := hE₀f
  obtain ⟨R, hR, hRk⟩ : (gens σ E₀).ker.IsFinitelyNormallyGenerated := by
    choose a ha using fun g : E₀ ⊕ X ↦ hφ (gens σ E₀ (of g))
    choose b hb using fun i : Fin m ↦ hψ (φ (of i))
    refine Subgroup.IsFinitelyNormallyGenerated.ker_of_comp_eq hφk (lift a) (lift b) ?_ ?_
      (closure_range_of _) ((Set.finite_range _).subset fun _ h ↦ h.1)
    · intro q
      exact DFunLike.congr_fun (f := φ.comp (lift a)) (by ext g; simpa using ha g) q
    · intro q
      exact DFunLike.congr_fun (f := (gens σ E₀).comp (lift b)) (by ext i; simpa using hb i) q
  choose E hEf hEk hE using fun w ↦ exists_finite_test (E₀ := E₀) hσ hE₀ w 1 (one_mem _)
  let A : Subgroup S := Subgroup.closure (E₀ ∪ ⋃ w ∈ R, E w)
  have hAE₀ : E₀ ⊆ A := Set.subset_union_left.trans Subgroup.subset_closure
  have hAE : ∀ w ∈ R, E w ⊆ A := fun w hw ↦
    (Set.subset_biUnion_of_mem hw).trans (Set.subset_union_right.trans Subgroup.subset_closure)
  have hAk : A ≤ p.ker := (Subgroup.closure_le _).2
    (Set.union_subset hE₀ (Set.iUnion₂_subset fun w _ ↦ hEk w))
  have hAfg : A.FG := (Subgroup.fg_iff _).2 ⟨_, rfl, hE₀f.union (hR.biUnion fun w _ ↦ hEf w)⟩
  -- the new actions of `S`
  have hq (y : X × Bool) : ∃ q : S →* Equiv.Perm (Points σ A y), ∀ w,
      q (gens σ E₀ w) = lift (Sum.elim (fun e : E₀ ↦ act σ A y e) (newAct σ A y)) w := by
    have hker : (gens σ E₀).ker ≤
        (lift (Sum.elim (fun e : E₀ ↦ act σ A y e) (newAct σ A y))).ker := by
      rw [← hRk]
      refine Subgroup.normalClosure_le_normal fun w hw ↦ ?_
      have hw1 : gens σ E₀ w = 1 := by
        rw [← MonoidHom.mem_ker, ← hRk]; exact Subgroup.subset_normalClosure hw
      have := (hE w A hAE₀ (hAE w hw) (act σ A y) _ (isTest_newAct σ) (one_mem _)).2
      simpa [hw1] using this
    refine ⟨(gens σ E₀).liftOfSurjective hψ ⟨_, hker⟩, fun w ↦ ?_⟩
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, hker⟩ w
  choose q hq using hq
  have hqE (y : X × Bool) {e : S} (he : e ∈ E₀) : q y e = act σ A y e := by
    have := hq y (of (.inl ⟨e, he⟩))
    simpa [gens] using this
  have hqσ (y : X × Bool) (f : FreeGroup X) : q y (σ f) = lift (newAct σ A y) f := by
    rw [← hσg, hq]
    exact DFunLike.congr_fun (f := (lift _).comp (FreeGroup.map Sum.inr))
      (by ext x : 1; simp) f
  -- the elements that act as before
  let A' : Subgroup S := A ⊓ ⨅ y, (q y).eqLocus (act σ A y)
  have hA' {b : S} : b ∈ A' ↔ b ∈ A ∧ ∀ y, q y b = act σ A y b := by
    simp only [A', Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  have hstab {b : S} (hb : b ∈ A') (y : X × Bool) : b ∈ stab σ A y := by
    obtain ⟨hbA, hbq⟩ := hA'.1 hb
    have hT' : q y (T y) none = some ((T y : S) : S ⧸ stab σ A y) := by
      obtain ⟨W, hW, e⟩ := hTW y
      have h : T y = r (T y) * σ (p (T y)) := by simp [r]
      rw [h, _root_.map_mul, hqE y (.inr ⟨y, rfl⟩), hqσ, e, Equiv.Perm.mul_apply,
        newAct_word hσ hAk W hW, act_some, ← e]
    have hc := (hT y b (hAk hbA)).eq
    have h₁ : q y (b * T y) none = some ((b * T y : S) : S ⧸ stab σ A y) := by
      rw [_root_.map_mul, Equiv.Perm.mul_apply, hT', hbq, act_some]
    have h₂ : q y (T y * b) none = some ((T y : S) : S ⧸ stab σ A y) := by
      rw [_root_.map_mul, Equiv.Perm.mul_apply, hbq, act_none, hT']
    rw [hc] at h₁
    have := QuotientGroup.eq.1 (Option.some_injective _ (h₂.symm.trans h₁))
    simpa using this
  have hconj {b : S} (hb : b ∈ A') (x : X) : σ (of x) * b * (σ (of x))⁻¹ ∈ A' := by
    obtain ⟨hbA, hbq⟩ := hA'.1 hb
    have hm : σ (of x) * b * (σ (of x))⁻¹ ∈ A := ((mem_stab σ A (x, true)).1 (hstab hb _)).2
    refine hA'.2 ⟨hm, fun y ↦ ?_⟩
    rw [← isTest_newAct σ x b hbA hm, _root_.map_mul, _root_.map_mul, _root_.map_inv, hqσ, hbq,
      lift_apply_of]
  have hconj' {b : S} (hb : b ∈ A') (x : X) : (σ (of x))⁻¹ * b * σ (of x) ∈ A' := by
    obtain ⟨hbA, hbq⟩ := hA'.1 hb
    have hm : (σ (of x))⁻¹ * b * σ (of x) ∈ A := by
      have := ((mem_stab σ A (x, false)).1 (hstab hb _)).2
      have e : (mk [(x, false)] : FreeGroup X) = (of x)⁻¹ := rfl
      simpa [e] using this
    have e : σ (of x) * ((σ (of x))⁻¹ * b * σ (of x)) * (σ (of x))⁻¹ = b := by group
    refine hA'.2 ⟨hm, fun y ↦ ?_⟩
    have := isTest_newAct σ (y := y) x _ hm (by rwa [e])
    rw [e, ← hbq] at this
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, hqσ, lift_apply_of, ← this]
    group
  have hE₀A' : ∀ e ∈ E₀, e ∈ A' := fun e he ↦ hA'.2 ⟨hAE₀ he, fun y ↦ hqE y he⟩
  -- the kernel is contained in `A`
  have hall : ∀ w, ∀ b ∈ A', gens σ E₀ w * b * (σ (p (gens σ E₀ w)))⁻¹ ∈ A' := by
    have hpe : ∀ e : E₀, p e = 1 := fun e ↦ hE₀ e.2
    intro w
    induction w using FreeGroup.induction_on with
    | one => intro b hb; simpa using hb
    | of a =>
      intro b hb
      rcases a with e | x
      · simpa [gens, hpe] using mul_mem (hE₀A' e e.2) hb
      · simpa [gens, hσ] using hconj hb x
    | inv_of a _ =>
      intro b hb
      rcases a with e | x
      · simpa [gens, hpe] using mul_mem (inv_mem (hE₀A' e e.2)) hb
      · simpa [gens, hσ] using hconj' hb x
    | mul w₁ w₂ ih₁ ih₂ =>
      intro b hb
      convert ih₁ _ (ih₂ b hb) using 1
      simp only [_root_.map_mul]; group
  have hkA : p.ker ≤ A := by
    intro s hs
    obtain ⟨w, rfl⟩ := hψ s
    have := hall w 1 (one_mem _)
    rw [MonoidHom.mem_ker.1 hs] at this
    exact (hA'.1 (by simpa using this)).1
  rwa [le_antisymm hkA hAk]

/-- Let `p` be a homomorphism from a finitely presented group to a free group. If an element outside
the kernel commutes with the kernel, then the kernel is finitely generated. -/
theorem fg_ker {S F : Type*} [Group S] [Group F] [IsFreeGroup F] (hS : Group.IsFinitelyPresented S)
    (p : S →* F) {t : S} (ht : ∀ n ∈ p.ker, Commute n t) (h1 : p t ≠ 1) : p.ker.FG := by
  have hSfg := DehnSPF.fg_of_isFinitelyPresented hS
  have : Group.FG p.range := Group.fg_of_surjective p.rangeRestrict_surjective
  let b := IsFreeGroup.basis p.range
  have := b.finite_of_fg
  let e : p.range ≃* FreeGroup (IsFreeGroup.Generators p.range) := IsFreeGroup.toFreeGroup _
  let p' : S →* FreeGroup (IsFreeGroup.Generators p.range) := e.toMonoidHom.comp p.rangeRestrict
  have hk : p'.ker = p.ker := by
    ext s
    simp [p', MonoidHom.mem_ker]
  choose s hs using fun x ↦ e.surjective.comp p.rangeRestrict_surjective (of x)
  have hσ : ∀ f, p' (lift s f) = f := fun f ↦
    DFunLike.congr_fun (f := p'.comp (lift s)) (g := MonoidHom.id _) (by
      ext x
      rw [MonoidHom.comp_apply, lift_apply_of]
      exact hs x) f
  rw [← hk] at ht ⊢
  refine fg_ker_of_section (lift s) hS hσ ht fun h ↦ h1 ?_
  rwa [← MonoidHom.mem_ker, hk] at h

end DehnSPF.Pairs
