module

public import DehnSPF.Labels
public import DehnSPF.Reduce
public import DehnSPF.Factors
public import DehnSPF.Pairs.Kernel

/-!
# Polynomial Dehn functions of subgroups of products of free groups

The main theorems. The definitions are in `DehnSPF.Defs`, `FullSubdirect` is in `DehnSPF.Factors`.
-/

@[expose] public section

namespace DehnSPF

lemma HasPolynomialDehnFunction.isFinitelyPresented {G : Type*} [Group G]
    (h : HasPolynomialDehnFunction G) : Group.IsFinitelyPresented G := by
  obtain ⟨m, P, hP, -⟩ := h
  exact P.isFinitelyPresented hP

/-- A finitely generated subgroup of a finite product of free groups whose image in each pair of
distinct factors has finite index is finitely presented and has polynomially bounded Dehn
function. -/
theorem theoremB {n : ℕ} {F : Fin n → Type*} [∀ i, Group (F i)] [∀ i, IsFreeGroup (F i)]
    (S : Subgroup (∀ i, F i)) (hfg : Group.FG S) (hpairs : PairwiseFiniteIndex S) :
    Group.IsFinitelyPresented S ∧ HasPolynomialDehnFunction S := by
  have h := hasPolynomialDehnFunction_of_nilpotent'
    (fun hn _ _ S c hfg hS hp ↦ FreeProduct.hasPolynomialDehnFunction_of_lcs_le hn S c hfg hS hp)
    S hfg hpairs
  exact ⟨h.isFinitelyPresented, h⟩

/-- A finitely presented full subdirect product of free groups has image of finite index in each
pair of distinct factors. -/
theorem pairwiseFiniteIndex {n : ℕ} {F : Fin n → Type*} [∀ i, Group (F i)] [∀ i, IsFreeGroup (F i)]
    (S : Subgroup (∀ i, F i)) (hS : Group.IsFinitelyPresented S) (hfull : FullSubdirect S) :
    PairwiseFiniteIndex S := by
  obtain ⟨hsur, hmeet⟩ := hfull
  let p (i : Fin n) : S →* F i := (Pi.evalMonoidHom F i).comp S.subtype
  have hp (i : Fin n) : Function.Surjective (p i) := fun x ↦ by
    obtain ⟨s, hs, h⟩ : x ∈ S.map (Pi.evalMonoidHom F i) := by rw [hsur i]; trivial
    exact ⟨⟨s, hs⟩, h⟩
  -- the image of the kernel of one projection in another factor
  have key (i j : Fin n) (hij : i ≠ j) : ((p i).ker.map (p j)).FiniteIndex := by
    have hfg : (p i).ker.FG := by
      obtain ⟨t, ht, h1, h⟩ := hmeet i
      refine Pairs.fg_ker hS (p i) (t := ⟨t, ht⟩) (fun s hs ↦ Subtype.ext (funext fun k ↦ ?_)) h1
      by_cases hk : k = i
      · subst hk
        have : s.1 k = 1 := hs
        simp [this]
      · simp [h k hk]
    have : ((p i).ker.map (p j)).Normal := Subgroup.Normal.map inferInstance _ (hp j)
    refine Pairs.finiteIndex_of_fg_normal _ (by have := hfg; infer_instance) fun hbot ↦ ?_
    obtain ⟨t, ht, h1, h⟩ := hmeet j
    have : p j ⟨t, ht⟩ ∈ (p i).ker.map (p j) := ⟨_, h i hij, rfl⟩
    rw [hbot, Subgroup.mem_bot] at this
    exact h1 this
  intro i j hij
  have := key i j hij
  have := key j i hij.symm
  have : (((p j).ker.map (p i)).prod ((p i).ker.map (p j))).FiniteIndex :=
    ⟨by rw [Subgroup.index_prod]; exact mul_ne_zero this.index_ne_zero (key i j hij).index_ne_zero⟩
  refine Subgroup.finiteIndex_of_le
    (H := ((p j).ker.map (p i)).prod ((p i).ker.map (p j))) ?_
  rintro ⟨_, _⟩ ⟨⟨s, hs, rfl⟩, ⟨s', hs', rfl⟩⟩
  refine ⟨s * s', S.mul_mem s.2 s'.2, Prod.ext ?_ ?_⟩
  · have : s'.1 i = 1 := hs'
    simp [this, p]
  · have : s.1 j = 1 := hs
    simp [this, p]

/-- Every finitely presented subgroup of a finite product of free groups has polynomially bounded
Dehn function. -/
theorem hasPolynomialDehnFunction {n : ℕ} {F : Fin n → Type*} [∀ i, Group (F i)]
    [∀ i, IsFreeGroup (F i)] (S : Subgroup (∀ i, F i)) (hfp : Group.IsFinitelyPresented S) :
    HasPolynomialDehnFunction S :=
  hasPolynomialDehnFunction_of_fullSubdirect
    (fun _ _ _ _ _ _ S hS hfull ↦
      (theoremB S (fg_of_isFinitelyPresented hS) (pairwiseFiniteIndex S hS hfull)).2) n F S hfp

end DehnSPF
