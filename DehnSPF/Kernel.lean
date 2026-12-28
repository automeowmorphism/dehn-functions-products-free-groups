module

public import DehnSPF.Dynkin
public import DehnSPF.FreeRep

/-!
# The kernel of the matrices

An element of a free group that acts trivially on words of length at most `c` has a power in the
lower central series term of level `c`, and these elements lie in that term up to finite index.
-/

@[expose] public section

namespace DehnSPF

open Matrix
open scoped commutatorElement

section General

variable {F Ω : Type*} [Group F] [Fintype Ω] [DecidableEq Ω] {deg : Ω → ℕ}

/-- Elements of the lower central series act trivially in low degrees. -/
lemma lcs_mem_fil (ρ : F →* Matrix Ω Ω ℝ) (hρ : ∀ g, ρ g - 1 ∈ fil deg 1) (k : ℕ) :
    ∀ x ∈ lcs F k, ρ x - 1 ∈ fil deg (k + 1) := by
  induction k with
  | zero => exact fun x _ ↦ hρ x
  | succ k ih =>
    intro x hx
    have hx' : x ∈ Subgroup.closure {w | ∃ y ∈ lcs F k, ∃ z ∈ (⊤ : Subgroup F), ⁅y, z⁆ = w} := by
      rwa [← Subgroup.commutator_def]
    have mul : ∀ {x y}, ρ x - 1 ∈ fil deg (k + 1 + 1) → ρ y - 1 ∈ fil deg (k + 1 + 1) →
        ρ x * ρ y - 1 ∈ fil deg (k + 1 + 1) := by
      intro x y hx hy
      have e : ρ x * ρ y - 1 = (ρ x - 1) + (ρ y - 1) + (ρ x - 1) * (ρ y - 1) := by noncomm_ring
      rw [e]
      exact add_mem (add_mem hx hy) (fil_anti (by omega) (mul_mem_fil hx hy))
    clear hx
    induction hx' using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy, z, -, rfl⟩ := hx
      exact (comp_commutator ρ hρ (ih y hy) (hρ z)).1
    | one => rw [map_one, sub_self]; exact zero_mem _
    | mul x y _ _ h₁ h₂ => rw [map_mul]; exact mul h₁ h₂
    | inv x _ h₁ =>
      have e : ρ x⁻¹ - 1 = -(ρ x - 1) - (ρ x - 1) * (ρ x⁻¹ - 1) := by
        have : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        rw [mul_sub, mul_one, sub_mul, this]; noncomm_ring
      rw [e]
      exact sub_mem (neg_mem h₁) (fil_anti (by omega) (mul_mem_fil h₁ (hρ x⁻¹)))

/-- The leading part of a matrix representation. -/
lemma isLead_comp {B : Type*} (g : B → F) (ρ : F →* Matrix Ω Ω ℝ)
    (hρ : ∀ g, ρ g - 1 ∈ fil deg 1) :
    IsLead g (fun b ↦ comp deg 1 (ρ (g b) - 1)) (fun k x ↦ comp deg (k + 1) (ρ x - 1)) where
  add k x y hx hy := by
    have h := mul_mem_fil (lcs_mem_fil ρ hρ k x hx) (lcs_mem_fil ρ hρ k y hy)
    have e : ρ (x * y) - 1 = (ρ x - 1) + (ρ y - 1) + (ρ x - 1) * (ρ y - 1) := by
      rw [map_mul]; noncomm_ring
    rw [e, map_add, map_add, comp_eq_zero (by omega) h, add_zero]
  zero k x hx := comp_eq_zero (by omega) (lcs_mem_fil ρ hρ (k + 1) x hx)
  gen b := rfl
  bracket k x b hx := (comp_commutator ρ hρ (lcs_mem_fil ρ hρ k x hx) (hρ (g b))).2

end General

namespace FreeProduct

variable {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)] {c : ℕ}

/-- The leading part of a generator. -/
lemma comp_ρ_el (hc : 1 ≤ c) (a : Label β) : comp len 1 (ρ β c (el a) - 1) = gen c a := by
  have h : ex c (gen c a) - 1 = gen c a + (ex c (gen c a) - 1 - gen c a) := by abel
  rw [ρ_el, h, map_add, comp_gen, comp_eq_zero (Nat.lt_succ_self 1), add_zero]
  exact ex_sub_sub_mem hc le_rfl (gen_mem a)

open Classical in
/-- A product of generators has one nonzero entry in the row of the word `u`. -/
lemma prod_gen_apply (i : Fin n) (l : List (β i)) (u v : {l : List (Label β) // l.length ≤ c}) :
    (l.map fun x ↦ gen c ⟨i, x⟩).prod (u, i) (v, i) =
      if v.1 = (l.map (Sigma.mk i)).reverse ++ u.1 then 1 else 0 := by
  induction l generalizing u with
  | nil =>
    by_cases h : u = v
    · subst h; simp
    · have h' : v.1 ≠ u.1 := fun e ↦ h (Subtype.ext e.symm)
      simp [h, h']
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    by_cases hu : u.1.length + 1 ≤ c
    · rw [Finset.sum_eq_single (⟨⟨i, a⟩ :: u.1, by simpa using hu⟩, i)]
      · rw [ih]
        simp [gen]
      · rintro ⟨w, j⟩ - hw
        have : gen c (⟨i, a⟩ : Label β) (u, i) (w, j) = 0 := by
          simp only [gen, of_apply]
          rw [ite_eq_right]
          rintro ⟨-, rfl, h⟩
          exact hw (Prod.ext (Subtype.ext h) rfl)
        rw [this, zero_mul]
      · simp
    · rw [Finset.sum_eq_zero, ite_eq_right]
      · intro h
        have h₁ := congrArg List.length h
        have h₂ := v.2
        simp at h₁
        omega
      · rintro ⟨w, j⟩ -
        have : gen c (⟨i, a⟩ : Label β) (u, i) (w, j) = 0 := by
          simp only [gen, of_apply]
          rw [ite_eq_right]
          rintro ⟨-, -, h⟩
          have h₁ := w.2
          rw [h] at h₁
          simp at h₁
          omega
        rw [this, zero_mul]

/-- Products of `k + 1 ≤ c` generators of one factor are independent. -/
lemma eq_zero_of_evalT (i : Fin n) {k : ℕ} (hk : k < c) (T : List (β i) →₀ ℤ)
    (hT : ∀ l ∈ T.support, l.length = k + 1)
    (h : evalT T (fun l ↦ (l.map fun x ↦ gen c (⟨i, x⟩ : Label β)).prod) = 0) : T = 0 := by
  classical
  ext l
  by_contra hl
  have hl' : l ∈ T.support := Finsupp.mem_support_iff.2 hl
  have h₁ := congrFun (congrFun h (⟨[], by simp⟩, i))
    (⟨(l.map (Sigma.mk i)).reverse, by simp [hT l hl']; omega⟩, i)
  rw [evalT, Finsupp.sum, Matrix.sum_apply, Finset.sum_eq_single l] at h₁
  · rw [Matrix.smul_apply, prod_gen_apply] at h₁
    exact hl (by simpa using h₁)
  · intro m _ hm
    rw [Matrix.smul_apply, prod_gen_apply, ite_eq_right, smul_zero]
    simp only [List.append_nil]
    intro e
    refine hm (List.map_injective_iff.2 ?_ (List.reverse_injective e)).symm
    exact sigma_mk_injective
  · exact fun h ↦ absurd hl' h

/-- The kernel of one factor lies in the lower central series up to finite index. -/
lemma relIndex_ker (hc : 1 ≤ c) (i : Fin n) :
    (lcs (FreeGroup (β i)) c).relIndex (act c i).ker ≠ 0 := by
  let r : FreeGroup (β i) →* Matrix (Idx β c) (Idx β c) ℝ :=
    (ρ β c).comp (MonoidHom.mulSingle (fun j ↦ FreeGroup (β j)) i)
  have h := isLead_comp (deg := len) FreeGroup.of r fun g ↦ ρ_unip (Pi.mulSingle i g)
  have e : (fun x : β i ↦ comp len 1 (r (.of x) - 1)) = fun x ↦ gen c (⟨i, x⟩ : Label β) :=
    funext fun x ↦ comp_ρ_el hc ⟨i, x⟩
  rw [e] at h
  refine h.relIndex_ne_zero (FreeGroup.closure_range_of _) c
    (fun k hk T hT ↦ eq_zero_of_evalT i hk T hT) _ fun k _ x hx ↦ ?_
  have : r x = 1 := by
    change ρ β c (Pi.mulSingle i x) = 1
    rw [ρ_mulSingle, MonoidHom.mem_ker.1 hx, Units.val_one]
  simp [this]

/-- A subgroup that contains the terms of the lower central series contains the kernel up to
finite index. -/
theorem relIndex_ne_zero (hc : 1 ≤ c) (S : Subgroup (∀ i, FreeGroup (β i)))
    (hS : ∀ i, ∀ x ∈ lcs (FreeGroup (β i)) c, Pi.mulSingle i x ∈ S) :
    (S ⊓ (ρ β c).ker).relIndex (ρ β c).ker ≠ 0 := by
  rw [Subgroup.inf_relIndex_right]
  let Γ : Subgroup (∀ i, FreeGroup (β i)) :=
    ⨅ i, (lcs (FreeGroup (β i)) c).comap (Pi.evalMonoidHom _ i)
  have hΓ : Γ ≤ S := by
    intro g hg
    have : Subgroup.pi Set.univ (fun i ↦ lcs (FreeGroup (β i)) c) ≤ S :=
      Subgroup.pi_le_iff.2 fun i ↦ by
        rintro _ ⟨x, hx, rfl⟩
        exact hS i x hx
    exact this fun i _ ↦ (Subgroup.mem_iInf.1 hg i)
  have h : Γ.relIndex (ρ β c).ker ≠ 0 := by
    refine Subgroup.relIndex_iInf_ne_zero fun i ↦ ?_
    rw [Subgroup.relIndex_comap]
    refine fun h₀ ↦ relIndex_ker hc i (Subgroup.relIndex_eq_zero_of_le_right ?_ h₀)
    rintro _ ⟨g, hg, rfl⟩
    exact act_eq_one_of_ρ hg i
  exact fun h₀ ↦ h (Subgroup.relIndex_eq_zero_of_le_left hΓ h₀)

end FreeProduct

end DehnSPF
