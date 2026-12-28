module

public import DehnSPF.HeightModel
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Fillings in a product of free groups

A word that is trivial in a product of free groups contains a letter and its inverse with only
letters of other factors between them. Moving them together and cancelling gives a quadratic
filling.
-/

@[expose] public section

namespace DehnSPF

section Fill

variable {D Λ ι : Type*} [Group D] {el : Λ → D} {factor : Λ → ι} {weight : Λ → ℕ}

/-- A trivial word has a letter and its inverse with only letters of other factors in between.
The maps `ρ i` are the projections to the factors. -/
lemma exists_cancelling_pair (ρ : ι → D →* FreeGroup Λ)
    (hρ : ∀ i a, weight a = 1 → factor a = i → ρ i (el a) = .of a)
    (hρ' : ∀ i a, weight a = 1 → factor a ≠ i → ρ i (el a) = 1)
    (w : List (Letter Λ)) (hw : ∀ x ∈ w, x.IsBasic weight) (h1 : pathVal el w = 1) (h0 : w ≠ []) :
    ∃ w₁ x w₂ w₃, w = w₁ ++ x :: (w₂ ++ x⁻¹ :: w₃) ∧ ∀ y ∈ w₂, factor y.label ≠ factor x.label := by
  classical
  obtain ⟨x₀, w₀, rfl⟩ := List.exists_cons_of_ne_nil h0
  generalize hi : factor x₀.label = i
  let f : Letter Λ → Λ × Bool := fun x ↦ (x.label, decide (x.exp = 1))
  let p : Letter Λ → Bool := fun x ↦ decide (factor x.label = i)
  have key : ∀ w : List (Letter Λ), (∀ x ∈ w, x.IsBasic weight) →
      FreeGroup.mk ((w.filter p).map f) = ρ i (pathVal el w) := by
    intro w hw
    induction w with
    | nil => simp [FreeGroup.one_eq_mk]
    | cons x w ih =>
      have hx := hw x (by simp)
      have ih := ih fun y hy ↦ hw y (by simp [hy])
      by_cases hxi : factor x.label = i
      · have e : ρ i (x.val el) = FreeGroup.mk [f x] := by
          rcases hx.2 with h | h <;> simp [Letter.val, h, hρ i _ hx.1 hxi, f, FreeGroup.of,
            FreeGroup.invRev]
        rw [List.filter_cons_of_pos (by simpa [p] using hxi), pathVal_cons, map_mul, ← ih, e,
          FreeGroup.mul_mk]
        rfl
      · have e : ρ i (x.val el) = 1 := by simp [Letter.val, hρ' i _ hx.1 hxi]
        rw [List.filter_cons_of_neg (by simpa [p] using hxi), pathVal_cons, map_mul, ← ih, e,
          one_mul]
  have hL := key _ hw
  rw [h1, map_one] at hL
  have hne : ((x₀ :: w₀).filter p).map f ≠ [] := by simp [p, hi]
  have hred : ¬ FreeGroup.IsReduced (((x₀ :: w₀).filter p).map f) := fun h ↦ by
    apply hne
    rw [← h.reduce_eq, ← FreeGroup.toWord_mk, hL, FreeGroup.toWord_one]
  rw [FreeGroup.IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons] at hred
  push Not at hred
  obtain ⟨a, b, l₁, l₂, hl, hab, hab'⟩ := hred
  obtain ⟨m₁, m', hm, rfl, hm'⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨x, m'', rfl, rfl, hm''⟩ := List.map_eq_cons_iff.1 hm'
  obtain ⟨y, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hm''
  obtain ⟨w₁, w', hw', rfl, h'⟩ := List.filter_eq_append_iff.1 hm
  obtain ⟨u₁, u₂, rfl, -, hx, h''⟩ := List.filter_eq_cons_iff.1 h'
  obtain ⟨w₂, w₃, rfl, h₂, hy, -⟩ := List.filter_eq_cons_iff.1 h''
  have hxb := hw x (by rw [hw']; simp)
  have hyb := hw y (by rw [hw']; simp)
  have hyx : y = x⁻¹ := by
    ext
    · exact hab.symm
    · simp only [f, ne_eq, decide_eq_decide] at hab'
      rcases hxb.2 with h | h <;> rcases hyb.2 with h' | h' <;> simp_all
  refine ⟨w₁ ++ u₁, x, w₂, w₃, by rw [hw', hyx]; simp, fun z hz ↦ ?_⟩
  have := h₂ z hz
  simp only [p, decide_eq_true_eq] at this hx
  rwa [hx]

/-- Quadratic filling near the path. -/
theorem fill_of_projections (ρ : ι → D →* FreeGroup Λ)
    (hρ : ∀ i a, weight a = 1 → factor a = i → ρ i (el a) = .of a)
    (hρ' : ∀ i a, weight a = 1 → factor a ≠ i → ρ i (el a) = 1)
    (hc : ∀ a b, factor a ≠ factor b → Commute (el a) (el b))
    (w : List (Letter Λ)) (hw : ∀ x ∈ w, x.IsBasic weight) (h1 : pathVal el w = 1) :
    Homot el (fun v x y ↦ factor x.label ≠ factor y.label ∧ x.IsBasic weight ∧ y.IsBasic weight ∧
      ∃ w', w'.length ≤ w.length ∧ (∀ x ∈ w', x.IsBasic weight) ∧ pathVal el w' = v)
      (w.length ^ 2) 1 w [] := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    rcases eq_or_ne w [] with rfl | h0
    · exact .refl _ _ _
    obtain ⟨w₁, x, w₂, w₃, rfl, h₂⟩ := exists_cancelling_pair ρ hρ hρ' w hw h1 h0
    have hcomm : Commute (x.val el) (pathVal el w₂) := by
      clear hw h1 h0 ih
      induction w₂ with
      | nil => exact Commute.one_right _
      | cons y w₂ ih =>
        rw [pathVal_cons]
        exact ((hc _ _ (h₂ y (by simp)).symm).zpow_zpow _ _).mul_right
          (ih fun z hz ↦ h₂ z (by simp [hz]))
    have hb : ∀ y ∈ w₁ ++ (w₂ ++ w₃), y.IsBasic weight := fun y hy ↦ hw y (by
      simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto)
    have h1' : pathVal el (w₁ ++ (w₂ ++ w₃)) = 1 := by
      rw [← h1]
      simp only [pathVal_append, pathVal_cons, Letter.val_inv]
      rw [← mul_assoc (x.val el), hcomm.eq]
      group
    have hlen : (w₁ ++ x :: (w₂ ++ x⁻¹ :: w₃)).length = (w₁ ++ (w₂ ++ w₃)).length + 2 := by
      simp only [List.length_append, List.length_cons]; omega
    have H := ih _ (by omega) _ hb h1' rfl
    rw [hlen]
    have H' := H.mono (A' := fun v x y ↦ factor x.label ≠ factor y.label ∧ x.IsBasic weight ∧
      y.IsBasic weight ∧ ∃ w', w'.length ≤ (w₁ ++ (w₂ ++ w₃)).length + 2 ∧
        (∀ x ∈ w', x.IsBasic weight) ∧ pathVal el w' = v)
      fun g x y ⟨a, b, c, w', d, e⟩ ↦ ⟨a, b, c, w', by omega, e⟩
    refine ((Homot.append_left w₁ ?_).trans H').weaken (m := w₂.length + _) ?_
    · have h₃ := (Homot.swap_path (el := el) (g := 1 * pathVal el w₁)
        (A := fun v x y ↦ factor x.label ≠ factor y.label ∧ x.IsBasic weight ∧
          y.IsBasic weight ∧ ∃ w', w'.length ≤ (w₁ ++ (w₂ ++ w₃)).length + 2 ∧
          (∀ x ∈ w', x.IsBasic weight) ∧ pathVal el w' = v) x w₂ ?_).append_right (x⁻¹ :: w₃)
      · have h₄ := h₃.trans (Homot.append_left (el := el) (v := [x] ++ x⁻¹ :: w₃) (w := w₃) w₂
          (.cancel _ _ _) |> fun h ↦ by simpa using h)
        simpa using h₄
      · rintro u₁ y u₂ rfl
        refine ⟨(h₂ y (by simp)).symm, hw x (by simp), hw y (by simp), w₁ ++ u₁, ?_, ?_, by simp⟩
        · simp only [List.length_append, List.length_cons]; omega
        · intro z hz
          exact hw z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
    · have : w₂.length ≤ (w₁ ++ (w₂ ++ w₃)).length := by simp only [List.length_append]; omega
      nlinarith

/-- Elements of the subgroup generated by the labels of weight one are ends of paths. -/
lemma exists_path {g : D} (hg : g ∈ Subgroup.closure (el '' {a | weight a = 1})) :
    ∃ w : List (Letter Λ), (∀ x ∈ w, x.IsBasic weight) ∧ pathVal el w = g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a, ha, rfl⟩ := hg
    exact ⟨[⟨a, 1⟩], by simpa [Letter.IsBasic] using ha, by simp [Letter.val]⟩
  | one => exact ⟨[], by simp⟩
  | mul _ _ _ _ hv hw =>
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    exact ⟨v ++ w, fun x hx ↦ (List.mem_append.1 hx).elim (hv x) (hw x), by simp⟩
  | inv _ _ hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    refine ⟨invPath v, fun x hx ↦ ?_, by simp⟩
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ v, y⁻¹ = x := by simpa [invPath] using hx
    refine ⟨(hv y hy).1, ?_⟩
    rcases (hv y hy).2 with h | h <;> simp [h]

end Fill

/-! ### Labels for a product of free groups -/

namespace FreeProduct

variable {n : ℕ} (β : Fin n → Type*)

/-- The labels: a factor and a free generator of it. -/
abbrev Label := Σ i, β i

variable {β}

/-- The free generator with a given label. -/
def el (a : Label β) : ∀ i, FreeGroup (β i) := Pi.mulSingle a.1 (.of a.2)

lemma closure_el : Subgroup.closure (Set.range (el (β := β))) = ⊤ := by
  refine top_le_iff.1 fun g _ ↦ ?_
  rw [← Finset.noncommProd_mulSingle g]
  refine Subgroup.noncommProd_mem _ _ fun i _ ↦ ?_
  generalize g i = u
  induction u using FreeGroup.induction_on with
  | one => simp
  | of j => exact Subgroup.subset_closure ⟨⟨i, j⟩, rfl⟩
  | inv_of j hj => simpa [Pi.mulSingle_inv] using inv_mem hj
  | mul u v hu hv => simpa [Pi.mulSingle_mul] using mul_mem hu hv

end FreeProduct

end DehnSPF
