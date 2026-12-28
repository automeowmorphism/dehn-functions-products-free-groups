module

public import DehnSPF.Round
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# All rounds

A trivial word of length `m` has a quadratic filling at a scale proportional to `m`. About
`log m` rounds bring it to a bounded scale, with polynomially many rectangles.
-/

@[expose] public section

namespace DehnSPF

namespace HeightModel

variable {D Λ ι W : Type*} [Group D] {S : Subgroup D} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] (M : HeightModel S Λ ι W)

/-- At scale `R`, the end of a short word has small height. -/
lemma norm_scaled_pathVal_le {K R₀ : ℝ} (hK : 0 ≤ K) (hR₀ : 1 ≤ R₀)
    (H : ∀ R, R₀ ≤ R → ∀ g (x : Letter Λ), ‖M.scaled R g‖ ≤ 1 →
      (x.exp = 1 ∨ x.exp = -1) → ‖M.scaled R (g * x.val M.el)‖ ≤ ‖M.scaled R g‖ + K / R)
    {R : ℝ} (hR : R₀ ≤ R) (w : List (Letter Λ)) (hw : ∀ x ∈ w, x.IsBasic M.weight)
    (hl : K * w.length ≤ R) : ‖M.scaled R (pathVal M.el w)‖ ≤ K * w.length / R := by
  have hR0 : 0 < R := by linarith
  induction w using List.reverseRecOn with
  | nil => simp [M.scaled_one (hR₀.trans hR)]
  | append_singleton w x ih =>
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hl ⊢
    have ih := ih (fun y hy ↦ hw y (by simp [hy])) (by linarith)
    have h1 : ‖M.scaled R (pathVal M.el w)‖ ≤ 1 :=
      ih.trans ((div_le_one₀ hR0).2 (by linarith))
    have := H R hR _ x h1 (hw x (by simp)).2
    rw [pathVal_append, pathVal_cons, pathVal_nil, mul_one]
    refine this.trans ?_
    rw [mul_add, mul_one, add_div]
    linarith

/-- The quadratic filling at a large scale. -/
lemma exists_first_fill [ProperSpace W] [Finite Λ] :
    ∃ A : ℕ, ∀ p, (∀ x ∈ p, x.IsBasic M.weight) → pathVal M.el p = 1 →
      ∀ R : ℝ, 1 ≤ R → (A * (p.length + 1) : ℝ) ≤ R →
        M.Fills (2 * R) {g | ‖M.scaled R g‖ ≤ 1} (p.length ^ 2) p [] := by
  obtain ⟨K, R₀, hK, hR₀, H⟩ := M.exists_step_bound
  obtain ⟨A, hA⟩ := exists_nat_ge (max R₀ (2 * K))
  refine ⟨A, fun p hp h1 R hR1 hR ↦ (M.fill p hp h1).mono ?_⟩
  rintro _ x y ⟨hf, hx, hy, w, hwl, hw, rfl⟩
  have hR₀' : R₀ ≤ R := by
    have h₁ := (le_max_left _ _).trans hA
    have : (A : ℝ) ≤ A * (p.length + 1) := le_mul_of_one_le_right (by positivity) (by simp)
    linarith
  have size : ∀ x : Letter Λ, x.IsBasic M.weight →
      |(x.exp : ℝ)| ≤ (2 * R) ^ M.weight x.label := fun x hx ↦ by
    have : |(x.exp : ℝ)| = 1 := by rcases hx.2 with h | h <;> simp [h]
    rw [this]
    exact one_le_pow₀ (by linarith)
  refine ⟨hf, size x hx, size y hy, ?_⟩
  -- each point is the end of a word that is at most two letters longer
  have pt : ∀ (w : List (Letter Λ)) (x : Letter Λ) (i : ℤ), (∀ x ∈ w, x.IsBasic M.weight) →
      x.IsBasic M.weight → i ∈ Set.uIcc 0 x.exp → ∃ w' : List (Letter Λ),
        w'.length ≤ w.length + 1 ∧ (∀ x ∈ w', x.IsBasic M.weight) ∧
        pathVal M.el w' = pathVal M.el w * M.el x.label ^ i := by
    intro w x i hw hx hi
    have : i = 0 ∨ i = x.exp := by
      simp only [Set.mem_uIcc] at hi
      rcases hx.2 with h | h <;> omega
    rcases this with rfl | rfl
    · exact ⟨w, by omega, hw, by simp⟩
    · refine ⟨w ++ [x], by simp, fun y hy ↦ ?_, by simp [Letter.val]⟩
      rcases List.mem_append.1 hy with h | h
      · exact hw y h
      · rwa [List.mem_singleton.1 h]
  rintro _ ⟨i, hi, j, hj, rfl⟩
  obtain ⟨w₁, l₁, hw₁, e₁⟩ := pt w x i hw hx hi
  obtain ⟨w₂, l₂, hw₂, e₂⟩ := pt w₁ y j hw₁ hy hj
  rw [← e₁, ← e₂]
  have hl : (w₂.length : ℝ) ≤ p.length + 2 := by exact_mod_cast (by omega)
  have hKR : K * w₂.length ≤ R := by
    have h₁ := (le_max_right _ _).trans hA
    have h₂ : K * w₂.length ≤ K * (p.length + 2) := mul_le_mul_of_nonneg_left hl hK
    have h₃ : 2 * K * (p.length + 1) ≤ A * (p.length + 1) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    have h₄ : 0 ≤ K * p.length := by positivity
    linarith
  have hR0 : 0 < R := by linarith
  exact (M.norm_scaled_pathVal_le hK hR₀ H hR₀' w₂ hw₂ hKR).trans ((div_le_one₀ hR0).2 hKR)

/-- Fillings with bounded letters and bounded heights, of polynomial size, for words whose
vertices have bounded height. -/
theorem exists_bounded_fill [FiniteDimensional ℝ W] [Finite Λ] (H₀ : ℝ) :
    ∃ (L K : ℝ) (C d : ℕ), ∀ p, (∀ x ∈ p, x.IsBasic M.weight) → pathVal M.el p = 1 →
      (∀ p₁ p₂, p = p₁ ++ p₂ → ‖M.height (pathVal M.el p₁)‖ ≤ H₀) →
      Homot M.el (Allowed M.el M.factor (fun x ↦ |(x.exp : ℝ)| ≤ L) {g | ‖M.height g‖ ≤ K})
        (C * (p.length + 1) ^ d) 1 p [] := by
  have : ProperSpace W := FiniteDimensional.proper_real W
  obtain ⟨l, hl, hl1, B, R₀, hR₀, hround⟩ := M.round
  obtain ⟨A, hA⟩ := M.exists_first_fill
  obtain ⟨c, hc⟩ := (Set.finite_range M.weight).bddAbove
  have hl0 : 0 < l := by linarith
  have hli : 1 < l⁻¹ := (one_lt_inv₀ hl0).2 hl1
  set R₃ := max R₀ (2 * H₀) with hR₃
  have hR₃1 : 1 ≤ R₃ := hR₀.trans (le_max_left _ _)
  obtain ⟨A', hA'⟩ := exists_nat_ge (max (A : ℝ) R₃)
  have hA1 : (A : ℝ) ≤ A' := (le_max_left _ _).trans hA'
  have hA2 : R₃ ≤ A' := (le_max_right _ _).trans hA'
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt ((B + 1 : ℕ) : ℝ) hli
  refine ⟨(4 * R₃) ^ c, (2 * R₃) ^ M.c, (B + 1) * A' ^ E, E + 2, fun p hp h1 hh ↦ ?_⟩
  have near : ∀ R ≥ R₃, M.IsNear R p := by
    refine fun R hR ↦ ⟨fun x hx ↦ ?_, fun p₁ p₂ e ↦ ?_⟩
    · rcases (hp x hx).2 with h | h <;> simp [h]
    · have hR1 := hR₃1.trans hR
      have hR0 : 0 < R := by linarith
      refine (M.norm_dil_le _ _ (by positivity) (inv_le_one_of_one_le₀ hR1)).trans ?_
      rw [inv_mul_le_iff₀ hR0]
      have := hh p₁ p₂ e
      have := (le_max_right R₀ (2 * H₀)).trans hR
      linarith
  have near' : ∀ R ≥ R₃, M.IsNear R [] := fun R hR ↦
    ⟨by simp, fun p₁ p₂ e ↦ by
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 e.symm
      simp [M.scaled_one (hR₃1.trans hR)]⟩
  -- the rounds
  have rounds : ∀ (k : ℕ) (R : ℝ), R₃ ≤ R → R ≤ l⁻¹ ^ k * R₃ → ∀ n,
      M.Fills (2 * R) {g | ‖M.scaled R g‖ ≤ 1} n p [] → ∃ R', R₃ ≤ R' ∧ R' ≤ 2 * R₃ ∧
        M.Fills (2 * R') {g | ‖M.scaled R' g‖ ≤ 1} (n * (B + 1) ^ k) p [] := by
    intro k
    induction k with
    | zero => exact fun R h₁ h₂ n h ↦ ⟨R, h₁, by linarith, by simpa using h⟩
    | succ k ih =>
      intro R h₁ h₂ n h
      by_cases h₃ : R ≤ 2 * R₃
      · exact ⟨R, h₁, h₃, Homot.weaken h (Nat.le_mul_of_pos_right _ (by positivity))⟩
      · have h₄ := hround R ((le_max_left _ _).trans h₁) n p [] (near R h₁) (near' R h₁) h
        have h₅ : l * R ≤ l⁻¹ ^ k * R₃ := by
          rw [pow_succ', mul_assoc] at h₂
          rwa [le_inv_mul_iff₀ hl0] at h₂
        obtain ⟨R', a, b, c⟩ := ih (l * R) (by nlinarith) h₅ (n * (B + 1))
          (Homot.weaken h₄ (Nat.mul_le_mul_left _ (by omega)))
        exact ⟨R', a, b, by rwa [pow_succ', ← mul_assoc]⟩
  set m := p.length with hm
  have hm0 : (1 : ℝ) ≤ m + 1 := by simp
  have hs₁ : R₃ ≤ A' * (m + 1) := by nlinarith
  have hfirst := hA p hp h1 (A' * (m + 1)) (hR₃1.trans hs₁)
    (mul_le_mul_of_nonneg_right hA1 (by positivity))
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near (x := (A' * (m + 1) : ℝ) / R₃)
    ((one_le_div₀ (by linarith)).2 hs₁) hli
  rw [div_lt_iff₀ (by linarith)] at hk₂
  obtain ⟨R', h₁, h₂, h₃⟩ := rounds (k + 1) _ hs₁ hk₂.le _ hfirst
  have hR'1 : 1 ≤ R' := hR₃1.trans h₁
  have hR'0 : 0 < R' := by linarith
  -- the number of rectangles
  have count : m ^ 2 * (B + 1) ^ (k + 1) ≤ (B + 1) * A' ^ E * (m + 1) ^ (E + 2) := by
    have h₄ : (B + 1) ^ k ≤ (A' * (m + 1)) ^ E := by
      have : (((B + 1 : ℕ) : ℝ)) ^ k ≤ ((A' * (m + 1) : ℕ) : ℝ) ^ E := by
        calc _ ≤ (l⁻¹ ^ E) ^ k := pow_le_pow_left₀ (by positivity) hE.le _
          _ = (l⁻¹ ^ k) ^ E := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ _ := by
            refine pow_le_pow_left₀ (by positivity) (hk₁.trans ?_) _
            push_cast
            exact div_le_self (by positivity) hR₃1
      exact_mod_cast this
    calc _ = (B + 1) * m ^ 2 * (B + 1) ^ k := by ring
      _ ≤ (B + 1) * (m + 1) ^ 2 * (A' * (m + 1)) ^ E := by gcongr; omega
      _ = _ := by rw [mul_pow]; ring
  refine Homot.weaken (Homot.mono (fun v x y ⟨a, b, c', e⟩ ↦ ?_) h₃) count
  have size : ∀ x : Letter Λ, |(x.exp : ℝ)| ≤ (2 * R') ^ M.weight x.label →
      |(x.exp : ℝ)| ≤ (4 * R₃) ^ c := fun x hx ↦
    hx.trans ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (hc ⟨_, rfl⟩)))
  refine ⟨a, size x b, size y c', e.trans fun g hg ↦ ?_⟩
  have e₁ : M.height g = M.dil R' (M.scaled R' g) := by
    rw [scaled, M.dil_dil _ _ _ hR'0 (by positivity), mul_inv_cancel₀ hR'0.ne', M.dil_one]
  rw [Set.mem_ofPred_eq, e₁]
  calc _ ≤ R' ^ M.c * ‖M.scaled R' g‖ := M.norm_dil_le_pow _ _ hR'1
    _ ≤ R' ^ M.c * 1 := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ hR'0.le h₂ _

end HeightModel

end DehnSPF
