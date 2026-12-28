module

public import DehnSPF.Push
public import Mathlib.Basic.Real.Basic

/-!
# Cutting letters

A letter of exponent `k` is cut into three letters of about half the size. The new rectangles lie
in the old ones.
-/

@[expose] public section

namespace DehnSPF

variable {D Λ ι : Type*} [Group D] {el : Λ → D} {factor : Λ → ι}

/-- Cut a letter into three, of exponents `h`, `k - 2 * h`, `h` with `h` about `k / 2`. -/
def Letter.cut (x : Letter Λ) : List (Letter Λ) :=
  if |x.exp| ≤ 1 then [x]
  else [⟨x.label, x.exp.tdiv 2⟩, ⟨x.label, x.exp - 2 * x.exp.tdiv 2⟩, ⟨x.label, x.exp.tdiv 2⟩]

lemma tdiv_two (k : ℤ) : (0 ≤ k ∧ 0 ≤ k.tdiv 2 ∧ 2 * k.tdiv 2 ≤ k ∧ k ≤ 2 * k.tdiv 2 + 1) ∨
    (k ≤ 0 ∧ k.tdiv 2 ≤ 0 ∧ k ≤ 2 * k.tdiv 2 ∧ 2 * k.tdiv 2 ≤ k + 1) := by
  rcases le_total 0 k with h | h
  · left
    rw [Int.tdiv_eq_ediv_of_nonneg h]
    omega
  · right
    obtain ⟨l, rfl⟩ : ∃ l, k = -l := ⟨-k, by omega⟩
    rw [Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega

lemma Letter.cut_inv (x : Letter Λ) : x⁻¹.cut = invPath x.cut := by
  unfold Letter.cut
  by_cases h : |x.exp| ≤ 1
  · simp [h, invPath]
  · simp only [Letter.exp_inv, abs_neg, h, ite_false, invPath, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Letter.label_inv,
      List.cons.injEq, Letter.ext_iff, and_true, true_and, Int.neg_tdiv]
    omega

lemma Letter.pathVal_cut (x : Letter Λ) : pathVal el x.cut = x.val el := by
  unfold Letter.cut
  split_ifs with h
  · simp
  · simp only [pathVal_cons, pathVal_nil, Letter.val, mul_one, ← zpow_add]
    congr 1
    omega

lemma Letter.length_cut (x : Letter Λ) : x.cut.length ≤ 3 := by
  unfold Letter.cut
  split_ifs <;> simp

/-- The pieces of a letter have half the size, or size at most one. -/
lemma Letter.abs_exp_of_mem_cut {x y : Letter Λ} (h : y ∈ x.cut) :
    y.label = x.label ∧ |(y.exp : ℝ)| ≤ max (|(x.exp : ℝ)| / 2) 1 := by
  unfold Letter.cut at h
  split_ifs at h with hx
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨rfl, le_max_of_le_right (by exact_mod_cast hx)⟩
  · have ht := tdiv_two x.exp
    rw [Int.abs_eq_natAbs] at hx
    have key : ∀ m : ℤ, (2 * |m| ≤ |x.exp| ∨ |m| ≤ 1) →
        |(m : ℝ)| ≤ max (|(x.exp : ℝ)| / 2) 1 := by
      rintro m (h | h)
      · refine le_max_of_le_left ?_
        have : (2 : ℝ) * |(m : ℝ)| ≤ |(x.exp : ℝ)| := by exact_mod_cast h
        linarith
      · exact le_max_of_le_right (by exact_mod_cast h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨rfl, key _ (by dsimp only; simp only [Int.abs_eq_natAbs]; omega)⟩
    · exact ⟨rfl, key _ (by dsimp only; simp only [Int.abs_eq_natAbs]; omega)⟩
    · exact ⟨rfl, key _ (by dsimp only; simp only [Int.abs_eq_natAbs]; omega)⟩

/-- The points on a piece are points on the letter. -/
lemma Letter.piece {x y : Letter Λ} {l₁ l₂ : List (Letter Λ)} (h : x.cut = l₁ ++ y :: l₂) :
    y.label = x.label ∧ ∃ m : ℤ, pathVal el l₁ = el x.label ^ m ∧
      ∀ i ∈ Set.uIcc 0 y.exp, m + i ∈ Set.uIcc 0 x.exp := by
  have ht := tdiv_two x.exp
  unfold Letter.cut at h
  split_ifs at h with hx
  · obtain ⟨rfl, h⟩ : l₁ = [] ∧ [x] = y :: l₂ := by
      rcases l₁ with _ | ⟨a, l₁⟩
      · exact ⟨rfl, h⟩
      · simp at h
    obtain ⟨rfl, -⟩ := List.cons.inj h
    exact ⟨rfl, 0, by simp, by simp⟩
  · rcases l₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, l₁⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨rfl, 0, by simp, fun i hi ↦ ?_⟩
      simp only [Set.mem_uIcc] at hi ⊢; omega
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      refine ⟨rfl, x.exp.tdiv 2, by simp [Letter.val], fun i hi ↦ ?_⟩
      simp only [Set.mem_uIcc] at hi ⊢; omega
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      refine ⟨rfl, x.exp - x.exp.tdiv 2, ?_, fun i hi ↦ ?_⟩
      · simp only [pathVal_cons, pathVal_nil, Letter.val, mul_one, ← zpow_add]
        congr 1; omega
      · simp only [Set.mem_uIcc] at hi ⊢; omega
    · simp at h

/-- Cutting all letters of a filling once. -/
lemma Homot.cut (hc : ∀ a b, factor a ≠ factor b → Commute (el a) (el b))
    {P P' : Letter Λ → Prop} (hP : ∀ x, P x → ∀ y ∈ x.cut, P' y) {X : Set D} {n : ℕ} {g : D}
    {u w : List (Letter Λ)} (h : Homot el (Allowed el factor P X) n g u w) :
    Homot el (Allowed el factor P' X) (n * 9) g (substPath el (fun _ x ↦ x.cut) g u)
      (substPath el (fun _ x ↦ x.cut) g w) := by
  refine h.subst _ id (fun g x ↦ by simp [Letter.pathVal_cut]) (fun _ x ↦ x.cut_inv)
    (fun _ _ _ h ↦ Letter.commute hc h.1) ?_
  rintro g x y ⟨hf, hx, hy, hX⟩
  refine (Homot.swap_paths x.cut y.cut ?_).weaken
    (Nat.mul_le_mul x.length_cut y.length_cut)
  intro v₁ x' v₂ w₁ y' w₂ hv hw
  obtain ⟨ex, m, hm, hm'⟩ := Letter.piece (el := el) hv
  obtain ⟨ey, l, hl, hl'⟩ := Letter.piece (el := el) hw
  refine ⟨by rwa [ex, ey], hP x hx _ (by simp [hv]), hP y hy _ (by simp [hw]), ?_⟩
  rintro _ ⟨i, hi, j, hj, rfl⟩
  refine hX ⟨m + i, hm' i hi, l + j, hl' j hj, ?_⟩
  rw [hm, hl, ex, ey, id, zpow_add, zpow_add]
  have := ((hc _ _ hf).zpow_zpow i l).eq
  simp only [mul_assoc]
  rw [← mul_assoc (el y.label ^ l), ← this]
  simp only [mul_assoc]

lemma substPath_cut_eq {u : List (Letter Λ)} (hu : ∀ x ∈ u, |x.exp| ≤ 1) (g : D) :
    substPath el (fun _ x ↦ x.cut) g u = u := by
  induction u generalizing g with
  | nil => rfl
  | cons x u ih =>
    rw [substPath, ih fun y hy ↦ hu y (by simp [hy])]
    simp [Letter.cut, hu x (by simp)]

/-- Cutting `m` times. Paths of letters of size one do not change. -/
theorem Homot.cut_iterate (hc : ∀ a b, factor a ≠ factor b → Commute (el a) (el b))
    {M : Λ → ℝ} {X : Set D} {n : ℕ} {g : D} {u w : List (Letter Λ)}
    (hu : ∀ x ∈ u, |x.exp| ≤ 1) (hw : ∀ x ∈ w, |x.exp| ≤ 1)
    (h : Homot el (Allowed el factor (fun x ↦ |(x.exp : ℝ)| ≤ M x.label) X) n g u w) (m : ℕ) :
    Homot el (Allowed el factor (fun x ↦ |(x.exp : ℝ)| ≤ max (M x.label / 2 ^ m) 1) X)
      (n * 9 ^ m) g u w := by
  induction m with
  | zero =>
    rw [pow_zero (9 : ℕ), mul_one]
    exact h.mono fun _ _ _ ⟨a, b, c, d⟩ ↦
      ⟨a, le_max_of_le_left (by simpa using b), le_max_of_le_left (by simpa using c), d⟩
  | succ m ih =>
    have := ih.cut hc (P' := fun x ↦ |(x.exp : ℝ)| ≤ max (M x.label / 2 ^ (m + 1)) 1) ?_
    · rwa [substPath_cut_eq hu, substPath_cut_eq hw, mul_assoc, ← pow_succ] at this
    · intro x hx y hy
      obtain ⟨e, h⟩ := Letter.abs_exp_of_mem_cut hy
      rw [e]
      refine h.trans (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hx with hx | hx
      · refine le_max_of_le_left ?_
        rw [pow_succ, ← div_div]
        linarith
      · exact le_max_of_le_right (by linarith)

end DehnSPF
