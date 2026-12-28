module

public import DehnSPF.Graded
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.Index

/-!
# Representations by matrices with graded indices

A group `D` acts by matrices that are the identity up to higher degree. For a subgroup `S` the
leading parts of its elements form lattices. Elements of `S` whose leading parts are bases of these
lattices give coordinates on the image of `S`.
-/

@[expose] public section

namespace DehnSPF

open Matrix

/-- An additive group of integral vectors, up to a common denominator, has a basis that is linearly
independent over the real numbers. -/
lemma exists_lattice_basis {κ : Type*} [Finite κ] (T : AddSubgroup (κ → ℝ)) {q : ℝ} (hq : q ≠ 0)
    (hT : ∀ x ∈ T, ∀ i, ∃ m : ℤ, q * x i = m) :
    ∃ (r : ℕ) (b : Fin r → κ → ℝ), LinearIndependent ℝ b ∧ (∀ i, b i ∈ T) ∧
      ∀ x ∈ T, ∃ m : Fin r → ℤ, x = ∑ i, (m i : ℝ) • b i := by
  let f : (κ → ℤ) →+ (κ → ℝ) :=
    { toFun := fun m i ↦ q⁻¹ * m i
      map_zero' := by ext; simp
      map_add' := fun m m' ↦ by ext; simp [mul_add] }
  let N : Submodule ℤ (κ → ℤ) := (T.comap f).toIntSubmodule
  obtain ⟨r, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ κ) N
  have hb : LinearIndependent ℤ fun i ↦ (b i : κ → ℤ) :=
    b.linearIndependent.map' N.subtype N.ker_subtype
  have hb' := (linearIndependent_algebraMap_comp_iff (S := ℝ)).2 hb
  refine ⟨r, fun i ↦ f (b i), ?_, fun i ↦ (b i).2, fun x hx ↦ ?_⟩
  · have := hb'.units_smul fun _ ↦ Units.mk0 q⁻¹ (inv_ne_zero hq)
    convert this using 1
    ext i j
    simp [f, Units.smul_def]
  · choose m hm using hT x hx
    have hfm : f m = x := by
      ext i
      change q⁻¹ * (m i : ℝ) = x i
      rw [← hm, inv_mul_cancel_left₀ hq]
    have hmN : m ∈ N := by change f m ∈ T; rwa [hfm]
    refine ⟨b.repr ⟨m, hmN⟩, ?_⟩
    have h := congrArg (fun y : N ↦ f y) (b.sum_repr ⟨m, hmN⟩)
    simp only [hfm] at h
    rw [← h, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul, map_zsmul]
    ext j; simp

/-- The matrix that multiplies by the degree. -/
def degM {Ω : Type*} [DecidableEq Ω] (deg : Ω → ℕ) : Matrix Ω Ω ℝ := diagonal fun u ↦ (deg u : ℝ)

/-- The projection to the block `k`. -/
def blk {Ω : Type*} [DecidableEq Ω] {n : ℕ} (fac : Ω → Fin n) (k : Fin n) : Matrix Ω Ω ℝ :=
  diagonal fun u ↦ if fac u = k then 1 else 0

/-- An action of `D` by graded matrices, in blocks for the factors. The space `L` is spanned by the
leading parts of the labels. -/
structure Rep {D : Type*} [Group D] (S : Subgroup D) {Λ : Type*} {n : ℕ} (el : Λ → D)
    (factor : Λ → Fin n) (weight : Λ → ℕ) (c : ℕ) (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  /-- The degree of an index. -/
  deg : Ω → ℕ
  /-- The block of an index. -/
  fac : Ω → Fin n
  deg_le (u : Ω) : deg u ≤ c
  c_pos : 1 ≤ c
  /-- The action. -/
  ρ : D →* Matrix Ω Ω ℝ
  unip (g : D) : ρ g - 1 ∈ fil deg 1
  block (g : D) (k : Fin n) : Commute (ρ g) (blk fac k)
  weight_pos (b : Λ) : 1 ≤ weight b
  el_mem (b : Λ) : ρ (el b) - 1 ∈ fil deg (weight b)
  /-- The Lie algebra. -/
  L : Submodule ℝ (Matrix Ω Ω ℝ)
  L_eq : L = Submodule.span ℝ (Set.range fun b ↦ comp deg (weight b) (ρ (el b) - 1))
  blk_mul (b : Λ) (k : Fin n) : blk fac k * comp deg (weight b) (ρ (el b) - 1) =
    if factor b = k then comp deg (weight b) (ρ (el b) - 1) else 0
  conj_mem (g : D) (Y : Matrix Ω Ω ℝ) : Y ∈ L → ρ g * Y * ρ g⁻¹ ∈ L
  deriv_mem (g : D) : ρ g * degM deg * ρ g⁻¹ - degM deg ∈ L
  integral : ∃ q : ℝ, q ≠ 0 ∧ ∀ g u w, ∃ m : ℤ, q * ρ g u w = m
  index : (S ⊓ ρ.ker).relIndex ρ.ker ≠ 0
  pairs (Y : Matrix Ω Ω ℝ) : Y ∈ L → ∀ i j : Fin n, i ≠ j →
    ∃ v ∈ Submodule.span ℝ {x | ∃ k, 1 ≤ k ∧ ∃ s ∈ S, ρ s - 1 ∈ fil deg k ∧
      x = comp deg k (ρ s - 1)}, blk fac i * v = blk fac i * Y ∧ blk fac j * v = blk fac j * Y

variable {D : Type*} [Group D] {S : Subgroup D} {Λ : Type*} {n : ℕ} {el : Λ → D}
    {factor : Λ → Fin n} {weight : Λ → ℕ} {c : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Elements of `S` whose leading parts are bases of the lattices of leading parts, with their
logarithms. -/
structure Lifts (R : Rep S el factor weight c Ω) (α : Type) [Fintype α] [DecidableEq α] where
  /-- The degree of a basis element. -/
  d : α → ℕ
  d_pos (a : α) : 1 ≤ d a
  /-- The lift to `S`. -/
  s : α → D
  s_mem (a : α) : s a ∈ S
  /-- The logarithm. -/
  Y : α → Matrix Ω Ω ℝ
  Y_mem (a : α) : Y a ∈ fil R.deg (d a)
  ex_Y (a : α) : ex c (Y a) = R.ρ (s a)
  /-- Coordinates. -/
  φ : α → Matrix Ω Ω ℝ →ₗ[ℝ] ℝ
  φ_Y (a b : α) : φ a (comp R.deg (d b) (Y b)) = if a = b then 1 else 0
  φ_comp (a : α) (x : Matrix Ω Ω ℝ) : φ a (comp R.deg (d a) x) = φ a x
  lattice (k : ℕ) (g : D) : 1 ≤ k → g ∈ S → R.ρ g - 1 ∈ fil R.deg k → ∃ m : α → ℤ,
    (∀ a, d a ≠ k → m a = 0) ∧
    comp R.deg k (R.ρ g - 1) = ∑ a, (m a : ℝ) • comp R.deg (d a) (Y a)

lemma ex_sub_sub_mem {deg : Ω → ℕ} (hc : 1 ≤ c) {j : ℕ} (hj : 1 ≤ j) {x : Matrix Ω Ω ℝ}
    (hx : x ∈ fil deg j) : ex c x - 1 - x ∈ fil deg (j + 1) := by
  simpa using ex_sub_ex_mem hc (fil_anti hj hx) (zero_mem _) (by simpa using hx)

namespace Rep

variable (R : Rep S el factor weight c Ω)

lemma ρ_mem (g : D) : R.ρ g ∈ fil R.deg 0 := by
  simpa using add_mem (fil_anti (Nat.zero_le 1) (R.unip g)) one_mem_fil

lemma ρ_mul_inv (g : D) : R.ρ g * R.ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

lemma ρ_inv_mul (g : D) : R.ρ g⁻¹ * R.ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

/-- The leading parts of degree `k` of the elements of `S`. -/
def leading (k : ℕ) (hk : 1 ≤ k) : AddSubgroup (Matrix Ω Ω ℝ) where
  carrier := {x | ∃ s ∈ S, R.ρ s - 1 ∈ fil R.deg k ∧ x = comp R.deg k (R.ρ s - 1)}
  zero_mem' := ⟨1, S.one_mem, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, h, rfl⟩ ⟨t, ht, h', rfl⟩
    have h₂ := mul_mem_fil h h'
    refine ⟨s * t, S.mul_mem hs ht, ?_, ?_⟩
    · have := add_mem (fil_anti (by omega) h₂) (add_mem h h')
      convert this using 1
      rw [map_mul]; noncomm_ring
    · rw [← map_add]
      refine (comp_congr ?_).symm
      convert fil_anti (show k + 1 ≤ k + k by omega) h₂ using 1
      rw [map_mul]; noncomm_ring
  neg_mem' := by
    rintro _ ⟨s, hs, h, rfl⟩
    have h₁ : R.ρ s⁻¹ - 1 = -(R.ρ s⁻¹ * (R.ρ s - 1)) := by
      rw [mul_sub, ρ_inv_mul]; noncomm_ring
    refine ⟨s⁻¹, S.inv_mem hs, ?_, ?_⟩
    · rw [h₁]; exact neg_mem (mul_mem_fil_left (R.ρ_mem _) h)
    · rw [← map_neg]
      refine (comp_congr ?_).symm
      have := mul_mem_fil (R.unip s⁻¹) h
      rw [add_comm] at this
      convert neg_mem this using 1
      rw [sub_mul, one_mul, h₁]; abel

lemma exists_lifts : ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α), Nonempty (Lifts R α) := by
  classical
  obtain ⟨q, hq, hint⟩ := R.integral
  -- a basis in each degree `k + 1`
  have h (k : Fin c) : ∃ (r : ℕ) (b : Fin r → Matrix Ω Ω ℝ), LinearIndependent ℝ b ∧
      (∀ i, b i ∈ R.leading (k + 1) (by omega)) ∧
      ∀ x ∈ R.leading (k + 1) (by omega), ∃ m : Fin r → ℤ, x = ∑ i, (m i : ℝ) • b i := by
    let J : Matrix Ω Ω ℝ ≃ₗ[ℝ] (Ω × Ω → ℝ) := (LinearEquiv.curry ℝ ℝ Ω Ω).symm
    obtain ⟨r, b, h₁, h₂, h₃⟩ := exists_lattice_basis
      ((R.leading (k + 1) (by omega)).map J.toLinearMap.toAddMonoidHom) hq (by
        rintro _ ⟨_, ⟨s, hs, h, rfl⟩, rfl⟩ ⟨u, w⟩
        change ∃ m : ℤ, q * comp R.deg (k + 1) (R.ρ s - 1) u w = m
        rw [comp_apply]
        split_ifs with h'
        · have : u ≠ w := by rintro rfl; omega
          rw [Matrix.sub_apply, Matrix.one_apply_ne this, sub_zero]
          exact hint s u w
        · exact ⟨0, by simp⟩)
    refine ⟨r, fun i ↦ J.symm (b i), h₁.map' _ J.symm.ker, fun i ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨y, hy, h⟩ := h₂ i
      have : J.symm (b i) = y := by rw [← h]; exact J.symm_apply_apply y
      change J.symm (b i) ∈ _
      rw [this]; exact hy
    · obtain ⟨m, hm⟩ := h₃ (J x) ⟨x, hx, rfl⟩
      refine ⟨m, ?_⟩
      rw [← J.symm_apply_apply x, hm]
      simp
  choose r b hli hb hlat using h
  choose s hs hfil hsb using hb
  choose Y hY hexY using fun (k : Fin c) i ↦
    exists_ex_eq R.deg_le R.c_pos (show 1 ≤ (k : ℕ) + 1 by omega) (hfil k i)
  have hYb : ∀ (k : Fin c) i, comp R.deg (k + 1) (Y k i) = b k i := fun k i ↦ by
    rw [hsb k i]
    refine (comp_congr ?_).symm
    rw [← hexY]
    exact ex_sub_sub_mem R.c_pos (by omega) (hY k i)
  -- the functionals
  have hφ : ∀ k i, ∃ f : Matrix Ω Ω ℝ →ₗ[ℝ] ℝ, ∀ j, f (b k j) = if i = j then 1 else 0 := by
    intro k i
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      (Finsupp.linearCombination ℝ (b k)) (LinearMap.ker_eq_bot.2 (hli k))
    refine ⟨(Finsupp.linearCombination ℝ (Pi.single i 1)).comp g, fun j ↦ ?_⟩
    have := DFunLike.congr_fun hg (Finsupp.single j 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at this
    simp [this, Pi.single_apply, eq_comm]
  choose f hf using hφ
  refine ⟨Σ k : Fin c, Fin (r k), inferInstance, inferInstance, ⟨{
    d := fun a ↦ a.1 + 1
    d_pos := fun a ↦ by omega
    s := fun a ↦ s a.1 a.2
    s_mem := fun a ↦ hs a.1 a.2
    Y := fun a ↦ Y a.1 a.2
    Y_mem := fun a ↦ hY a.1 a.2
    ex_Y := fun a ↦ hexY a.1 a.2
    φ := fun a ↦ (f a.1 a.2).comp (comp R.deg (a.1 + 1))
    φ_Y := ?_
    φ_comp := fun a x ↦ by simp [comp_comp]
    lattice := ?_ }⟩⟩
  · rintro ⟨k, i⟩ ⟨k', j⟩
    rw [LinearMap.comp_apply, comp_comp]
    by_cases h : k = k'
    · subst h
      simp [hYb, hf]
    · have : (k : ℕ) + 1 ≠ k' + 1 := fun e ↦ h (Fin.ext (by omega))
      rw [ite_eq_right this, map_zero, ite_eq_right fun e ↦ h (congrArg Sigma.fst e)]
  · intro k g hk hg h
    by_cases hkc : c < k
    · refine ⟨0, fun _ _ ↦ rfl, ?_⟩
      rw [eq_zero_of_mem_fil R.deg_le hkc h]; simp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨m, hm⟩ := hlat ⟨k, by omega⟩ _ ⟨g, hg, h, rfl⟩
    refine ⟨fun a ↦ if h : a.1 = ⟨k, by omega⟩ then m (Fin.cast (by rw [h]) a.2) else 0, ?_, ?_⟩
    · rintro ⟨k', i⟩ h'
      exact dite_eq_right fun e ↦ h' (by rw [e])
    · rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨k, by omega⟩]
      · simp only [dite_true]
        rw [hm]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hYb ⟨k, by omega⟩ i]; rfl
      · intro k' _ h'
        exact Finset.sum_eq_zero fun i _ ↦ by simp [h']
      · simp

end Rep

end DehnSPF
