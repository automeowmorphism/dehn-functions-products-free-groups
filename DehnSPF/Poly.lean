module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic

/-!
# Polynomial maps between real vector spaces
-/

@[expose] public section

namespace DehnSPF

variable {E F G A : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

variable (E) in
/-- The real functions on `E` that are polynomials in linear functions. -/
def polyAlg : Subalgebra ℝ (E → ℝ) :=
  Algebra.adjoin ℝ (Set.range fun l : E →ₗ[ℝ] ℝ ↦ (l : E → ℝ))

/-- A polynomial map: every linear coordinate is a polynomial in linear functions. -/
def IsPoly (f : E → F) : Prop := ∀ l : F →ₗ[ℝ] ℝ, (fun x ↦ l (f x)) ∈ polyAlg E

namespace IsPoly

lemma mem {f : E → ℝ} (hf : IsPoly f) : f ∈ polyAlg E := hf LinearMap.id

lemma linear (l : E →ₗ[ℝ] F) : IsPoly l := fun k ↦
  Algebra.subset_adjoin ⟨k.comp l, rfl⟩

lemma id : IsPoly (fun x : E ↦ x) := linear LinearMap.id

lemma const (y : F) : IsPoly fun _ : E ↦ y := fun l ↦ (polyAlg E).algebraMap_mem (l y)

lemma add {f g : E → F} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun x ↦ f x + g x := fun l ↦ by
  simp only [map_add]; exact add_mem (hf l) (hg l)

lemma neg {f : E → F} (hf : IsPoly f) : IsPoly fun x ↦ -f x := fun l ↦ by
  simp only [map_neg]; exact neg_mem (hf l)

lemma sub {f g : E → F} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun x ↦ f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul {f : E → ℝ} {g : E → F} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly fun x ↦ f x • g x := fun l ↦ by
  simp only [map_smul, smul_eq_mul]; exact mul_mem hf.mem (hg l)

lemma sum {ι : Type*} (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, IsPoly (f i)) :
    IsPoly fun x ↦ ∑ i ∈ s, f i x := fun l ↦ by
  have : (fun x ↦ l (∑ i ∈ s, f i x)) = ∑ i ∈ s, fun x ↦ l (f i x) := by ext x; simp
  rw [this]
  exact sum_mem fun i hi ↦ hf i hi l

lemma comp {g : F → G} {f : E → F} (hg : IsPoly g) (hf : IsPoly f) : IsPoly fun x ↦ g (f x) := by
  intro l
  have : ∀ k ∈ polyAlg F, (fun x ↦ k (f x)) ∈ polyAlg E := by
    intro k hk
    induction hk using Algebra.adjoin_induction with
    | mem k hk => obtain ⟨k, rfl⟩ := hk; exact hf k
    | algebraMap r => exact (polyAlg E).algebraMap_mem r
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  exact this _ (hg l)

lemma prodMk {f : E → F} {g : E → G} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly fun x ↦ (f x, g x) := by
  have := ((linear (LinearMap.inl ℝ F G)).comp hf).add ((linear (LinearMap.inr ℝ F G)).comp hg)
  simpa using this

lemma fst : IsPoly fun x : E × F ↦ x.1 := linear (LinearMap.fst ℝ E F)

lemma snd : IsPoly fun x : E × F ↦ x.2 := linear (LinearMap.snd ℝ E F)

section Algebra

variable [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

lemma mul {f g : E → A} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun x ↦ f x * g x := by
  let b := Module.finBasis ℝ A
  have : (fun x ↦ f x * g x) = fun x ↦ ∑ i, b.coord i (f x) • LinearMap.mulLeft ℝ (b i) (g x) := by
    ext x
    conv_lhs => rw [← b.sum_repr (f x), Finset.sum_mul]
    simp
  rw [this]
  exact sum _ fun i _ ↦ ((linear _).comp hf).smul ((linear _).comp hg)

lemma pow {f : E → A} (hf : IsPoly f) (k : ℕ) : IsPoly fun x ↦ f x ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

lemma list_prod {ι : Type*} (l : List ι) {f : ι → E → A} (hf : ∀ i, IsPoly (f i)) :
    IsPoly fun x ↦ (l.map fun i ↦ f i x).prod := by
  induction l with
  | nil => simpa using const 1
  | cons i l ih => simpa using (hf i).mul ih

end Algebra

/-- A polynomial map that vanishes on the integral points is zero. -/
lemma eq_zero [FiniteDimensional ℝ F] {ι : Type*} [Finite ι] {f : (ι → ℝ) → F} (hf : IsPoly f)
    (h : ∀ m : ι → ℤ, f (fun i ↦ m i) = 0) (x : ι → ℝ) : f x = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro l
  have key : ∀ k ∈ polyAlg (ι → ℝ), ∃ p : MvPolynomial ι ℝ, ∀ x, k x = MvPolynomial.eval x p := by
    intro k hk
    induction hk using Algebra.adjoin_induction with
    | mem k hk =>
      obtain ⟨k, rfl⟩ := hk
      classical
      have := Fintype.ofFinite ι
      refine ⟨∑ i, MvPolynomial.C (k (Pi.single i 1)) * MvPolynomial.X i, fun x ↦ ?_⟩
      have := LinearMap.pi_apply_eq_sum_univ k x
      simp only [this, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
      congr 2
      ext j; simp [Pi.single_apply, eq_comm]
    | algebraMap r => exact ⟨.C r, fun x ↦ by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨p, hp⟩ := h₁
      obtain ⟨q, hq⟩ := h₂
      exact ⟨p + q, fun x ↦ by simp [hp, hq]⟩
    | mul _ _ _ _ h₁ h₂ =>
      obtain ⟨p, hp⟩ := h₁
      obtain ⟨q, hq⟩ := h₂
      exact ⟨p * q, fun x ↦ by simp [hp, hq]⟩
  obtain ⟨p, hp⟩ := key _ (hf l)
  have : p = 0 := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.range ((↑) : ℤ → ℝ))
      (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) fun x hx ↦ ?_
    choose m hm using fun i ↦ hx i (Set.mem_univ i)
    obtain rfl : (fun i ↦ (m i : ℝ)) = x := funext hm
    rw [← hp, h m, map_zero, map_zero]
  have := hp x
  simp [this, ‹p = 0›]

/-- The same in one variable. -/
lemma eq_zero_of_int [FiniteDimensional ℝ F] {f : ℝ → F} (hf : IsPoly f)
    (h : ∀ m : ℤ, f m = 0) (x : ℝ) : f x = 0 :=
  (hf.comp (linear (LinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()))).eq_zero
    (fun m ↦ h (m ())) fun _ ↦ x

/-- Polynomial maps are smooth. -/
lemma contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} (hf : IsPoly f)
    {k : WithTop ℕ∞} : ContDiff ℝ k f := by
  have key : ∀ g ∈ polyAlg E, ContDiff ℝ k g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem g hg => obtain ⟨g, rfl⟩ := hg; exact (LinearMap.toContinuousLinearMap g).contDiff
    | algebraMap r => exact contDiff_const
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
  let b := Module.finBasis ℝ F
  have : f = fun x ↦ ∑ i, b.coord i (f x) • b i := by ext x; simp [b.sum_repr]
  rw [this]
  exact ContDiff.sum fun i _ ↦ (key _ (hf _)).smul contDiff_const

end IsPoly

end DehnSPF
