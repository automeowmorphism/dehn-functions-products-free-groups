module

public import DehnSPF.Cut
public import DehnSPF.HeightModel
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Heights at a scale

The height at scale `R` is the height, dilated by `1 / R`. This file has the estimates for the
flows that the push needs, all uniform for large `R`.
-/

@[expose] public section

namespace DehnSPF

namespace HeightModel

variable {D Λ ι W : Type*} [Group D] {S : Subgroup D} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] (M : HeightModel S Λ ι W)

/-- The height at scale `R`. -/
noncomputable def scaled (R : ℝ) (g : D) : W := M.dil R⁻¹ (M.height g)

variable {R : ℝ}

lemma scaled_one (hR : 1 ≤ R) : M.scaled R 1 = 0 := by
  have := M.norm_dil_le R⁻¹ 0 (by positivity) (inv_le_one_of_one_le₀ hR)
  rw [norm_zero, mul_zero, norm_le_zero_iff] at this
  rw [scaled, M.height_one, this]

lemma scaled_mul_zpow (hR : 1 ≤ R) (g : D) (a : Λ) (k : ℤ) :
    M.scaled R (g * M.el a ^ k) = M.flow a R⁻¹ (k / R ^ M.weight a) (M.scaled R g) :=
  M.height_pow R g a k hR

lemma le_pow_weight (hR : 1 ≤ R) (a : Λ) : R ≤ R ^ M.weight a :=
  le_self_pow₀ hR (M.weight_pos a).ne'

/-- Short flows move points of a ball a little. -/
lemma exists_flow_small [ProperSpace W] [Finite Λ] {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ δ > 0, ∀ a z t w, 0 ≤ z → z ≤ 1 → |t| ≤ δ → ‖w‖ ≤ K → ‖M.flow a z t w - w‖ ≤ ε := by
  have key : ∀ a, ∃ δ > 0, ∀ δ' ≤ δ, ∀ z t w, 0 ≤ z → z ≤ 1 → |t| ≤ δ' → ‖w‖ ≤ K →
      ‖M.flow a z t w - w‖ ≤ ε := by
    intro a
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : W) K) :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
    have hu := hK.uniformContinuousOn_of_continuous (M.continuous_flow a).continuousOn
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    refine ⟨min (δ / 2) 1, by positivity, fun δ' hδ' z t w h0 h1 ht hw ↦ ?_⟩
    have ht₁ := abs_le.1 (ht.trans (hδ'.trans (min_le_right _ _)))
    have ht₂ : |t| < δ := (ht.trans (hδ'.trans (min_le_left _ _))).trans_lt (by linarith)
    have := h (z, t, w) ⟨⟨h0, h1⟩, ht₁, by simpa using hw⟩ (z, 0, w)
      ⟨⟨h0, h1⟩, by simp, by simpa using hw⟩ (by simpa [Prod.dist_eq, hδ] using ht₂)
    rw [M.flow_zero, dist_eq_norm] at this
    exact this.le
  choose δ hδ h using key
  rcases isEmpty_or_nonempty Λ with _ | _
  · exact ⟨1, one_pos, fun a ↦ isEmptyElim a⟩
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_min δ
    exact ⟨δ a₀, hδ a₀, fun a ↦ h a _ (ha₀ a)⟩

/-- The points of a rectangle of small letters have almost the same height. -/
lemma exists_cell_small [ProperSpace W] [Finite Λ] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ R, 1 ≤ R → ∀ v (x y : Letter Λ), cell M.el v x y ⊆ {g | ‖M.scaled R g‖ ≤ 1} →
      |(x.exp : ℝ)| ≤ δ * R ^ M.weight x.label → |(y.exp : ℝ)| ≤ δ * R ^ M.weight y.label →
      ∀ g ∈ cell M.el v x y, ∀ g' ∈ cell M.el v x y, ‖M.scaled R g - M.scaled R g'‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := M.exists_flow_small (ε := ε / 4) (by positivity) 1
  refine ⟨δ, hδ, fun R hR v x y hX hx hy ↦ ?_⟩
  have step : ∀ (x : Letter Λ) (i : ℤ) (g : D), |(x.exp : ℝ)| ≤ δ * R ^ M.weight x.label →
      i ∈ Set.uIcc 0 x.exp → ‖M.scaled R g‖ ≤ 1 →
      ‖M.scaled R (g * M.el x.label ^ i) - M.scaled R g‖ ≤ ε / 4 := by
    intro x i g hx hi hg
    rw [M.scaled_mul_zpow hR]
    refine h _ _ _ _ (by positivity) (inv_le_one_of_one_le₀ hR) ?_ hg
    have hp : 0 < R ^ M.weight x.label := by positivity
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine le_trans ?_ hx
    have : |i| ≤ |x.exp| := by
      simp only [Set.mem_uIcc] at hi
      rcases hi with hi | hi
      · rw [abs_of_nonneg hi.1, abs_of_nonneg (hi.1.trans hi.2)]; exact hi.2
      · rw [abs_of_nonpos hi.2, abs_of_nonpos (hi.1.trans hi.2)]; omega
    exact_mod_cast this
  have hv : ‖M.scaled R v‖ ≤ 1 := hX (edge_subset_cell v x y (self_mem_edge v x))
  have near : ∀ g ∈ cell M.el v x y, ‖M.scaled R g - M.scaled R v‖ ≤ ε / 2 := by
    rintro _ ⟨i, hi, j, hj, rfl⟩
    have h₁ := step x i v hx hi hv
    have h₂ := step y j (v * M.el x.label ^ i) hy hj
      (hX (edge_subset_cell v x y ⟨i, hi, rfl⟩))
    calc _ = ‖(M.scaled R (v * M.el x.label ^ i * M.el y.label ^ j) -
          M.scaled R (v * M.el x.label ^ i)) + (M.scaled R (v * M.el x.label ^ i) -
          M.scaled R v)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  intro g hg g' hg'
  calc _ = ‖(M.scaled R g - M.scaled R v) - (M.scaled R g' - M.scaled R v)‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith [near g hg, near g' hg'])

/-- A letter with exponent `1` or `-1` changes the height at scale `R` by `O(1 / R)`. -/
lemma exists_step_bound [ProperSpace W] [Finite Λ] :
    ∃ K R₀ : ℝ, 0 ≤ K ∧ 1 ≤ R₀ ∧ ∀ R, R₀ ≤ R → ∀ g (x : Letter Λ), ‖M.scaled R g‖ ≤ 1 →
      (x.exp = 1 ∨ x.exp = -1) → ‖M.scaled R (g * x.val M.el)‖ ≤ ‖M.scaled R g‖ + K / R := by
  obtain ⟨δ, hδ, h⟩ := M.exists_flow_small one_pos 1
  have key : ∀ a, ∃ K : ℝ, ∀ z w, 0 ≤ z → z ≤ 1 → ‖w‖ ≤ 2 → ‖M.vel a z w‖ ≤ K := by
    intro a
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : W) 2) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨K, hK⟩ := hK.exists_bound_of_continuousOn (M.continuous_vel a).continuousOn
    exact ⟨K, fun z w h0 h1 hw ↦ hK (z, w) ⟨⟨h0, h1⟩, by simpa using hw⟩⟩
  choose K hK using key
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range K).bddAbove
  refine ⟨max K₀ 0, max 1 δ⁻¹, le_max_right _ _, le_max_left _ _, fun R hR g x hg hx ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hp := M.le_pow_weight hR1 x.label
  have hp0 : 0 < R ^ M.weight x.label := hR0.trans_le hp
  set t : ℝ := x.exp / R ^ M.weight x.label with ht
  have ht' : |t| ≤ 1 / R := by
    have : |(x.exp : ℝ)| = 1 := by rcases hx with h | h <;> simp [h]
    rw [ht, abs_div, this, abs_of_pos hp0]
    exact one_div_le_one_div_of_le hR0 hp
  have hδ' : 1 / R ≤ δ := by
    rw [one_div]; exact inv_le_of_inv_le₀ hδ ((le_max_right _ _).trans hR)
  have hz0 : 0 < R⁻¹ := by positivity
  have hz1 := inv_le_one_of_one_le₀ hR1
  have hmv := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ M.flow x.label R⁻¹ s (M.scaled R g)) (C := max K₀ 0) (x := 0) (y := t)
    (fun s _ ↦ (M.hasDerivAt_flow x.label R⁻¹ s _ hz0 hz1).hasDerivWithinAt) ?_ (by simp) (by simp)
  · rw [M.flow_zero, sub_zero, Real.norm_eq_abs] at hmv
    have e : M.scaled R (g * x.val M.el) = M.flow x.label R⁻¹ t (M.scaled R g) :=
      M.scaled_mul_zpow hR1 _ _ _
    have h₁ : max K₀ 0 * |t| ≤ max K₀ 0 / R := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left ht' (le_max_right _ _)
    rw [e]
    calc _ = ‖M.scaled R g + (M.flow x.label R⁻¹ t (M.scaled R g) - M.scaled R g)‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  · intro s hs
    have hs' : |s| ≤ |t| := by simpa using Set.abs_sub_left_of_mem_uIcc hs
    have := h x.label R⁻¹ s _ hz0.le hz1 (hs'.trans (ht'.trans hδ')) hg
    refine (hK _ _ _ hz0.le hz1 ?_).trans ((hK₀ ⟨x.label, rfl⟩).trans (le_max_left _ _))
    calc _ = ‖(M.flow x.label R⁻¹ s (M.scaled R g) - M.scaled R g) + M.scaled R g‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- A flow whose limit at `z = 0` lowers the norm at `u` lowers it near `u`, for small `z`. -/
lemma exists_descent (a : Λ) (e : ℝ) (he : |e| = 1) (u : W)
    (h : e * inner ℝ u (M.vel a 0 u) < 0) :
    ∃ ρ > 0, ∃ μ > 0, ∃ K ≥ 0, ∃ z₀ > 0, ∃ τ > 0, ∀ z t w, 0 < z → z ≤ 1 → z ≤ z₀ → 0 ≤ t →
      t ≤ τ → ‖w - u‖ ≤ ρ → ‖M.flow a z (e * t) w - w‖ ≤ K * t ∧
        ‖M.flow a z (e * t) w‖ ^ 2 ≤ ‖w‖ ^ 2 - μ * t := by
  set m := -(e * inner ℝ u (M.vel a 0 u)) with hm
  have hm0 : 0 < m := by linarith
  have c₁ : Continuous fun p : ℝ × W ↦ e * inner ℝ p.2 (M.vel a p.1 p.2) :=
    continuous_const.mul (continuous_snd.inner (M.continuous_vel a))
  have c₂ : Continuous fun p : ℝ × W ↦ ‖M.vel a p.1 p.2‖ := (M.continuous_vel a).norm
  have o₁ : ∀ᶠ p in nhds ((0 : ℝ), u), e * inner ℝ p.2 (M.vel a p.1 p.2) < -(m / 2) :=
    c₁.continuousAt.eventually_lt continuousAt_const (by dsimp only; linarith)
  have o₂ : ∀ᶠ p in nhds ((0 : ℝ), u), ‖M.vel a p.1 p.2‖ < ‖M.vel a 0 u‖ + 1 :=
    c₂.continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨σ, hσ, hσ'⟩ := Metric.eventually_nhds_iff.1 (o₁.and o₂)
  have o₃ : ∀ᶠ p in nhds ((0 : ℝ), (0 : ℝ), u), ‖M.flow a p.1 p.2.1 p.2.2 - u‖ < σ := by
    refine ((M.continuous_flow a).sub continuous_const).norm.continuousAt.eventually_lt
      continuousAt_const ?_
    simpa [M.flow_zero] using hσ
  obtain ⟨σ', hs, hs'⟩ := Metric.eventually_nhds_iff.1 o₃
  refine ⟨σ' / 2, by positivity, m, hm0, ‖M.vel a 0 u‖ + 1, by positivity, min σ σ' / 2,
    by positivity, σ' / 2, by positivity, fun z t w hz hz1 hz₀ ht htτ hw ↦ ?_⟩
  have hzσ : z < σ := by have := min_le_left σ σ'; linarith
  have hzσ' : z < σ' := by have := min_le_right σ σ'; linarith
  have near : ∀ s ∈ Set.Icc 0 t, ‖M.flow a z (e * s) w - u‖ < σ := by
    intro s hs₁
    refine hs' (y := (z, e * s, w)) ?_
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_zero_right, dist_zero_right,
      dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, he, one_mul, abs_of_pos hz,
      abs_of_nonneg hs₁.1]
    exact ⟨hzσ', by linarith [hs₁.2], by linarith⟩
  have good : ∀ s ∈ Set.Icc 0 t,
      e * inner ℝ (M.flow a z (e * s) w) (M.vel a z (M.flow a z (e * s) w)) < -(m / 2) ∧
      ‖M.vel a z (M.flow a z (e * s) w)‖ < ‖M.vel a 0 u‖ + 1 := by
    intro s hs₁
    refine hσ' (y := (z, M.flow a z (e * s) w)) ?_
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm, Real.norm_eq_abs, abs_of_pos hz]
    exact ⟨hzσ, near s hs₁⟩
  have der : ∀ s, HasDerivAt (fun s ↦ M.flow a z (e * s) w)
      (e • M.vel a z (M.flow a z (e * s) w)) s := by
    intro s
    have := (M.hasDerivAt_flow a z (e * s) w hz hz1).scomp s ((hasDerivAt_id s).const_mul e)
    simpa [Function.comp_def] using this
  constructor
  · have := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := ‖M.vel a 0 u‖ + 1) (fun s _ ↦ (der s).hasDerivWithinAt)
      (fun s hs ↦ by rw [norm_smul, Real.norm_eq_abs, he, one_mul]; exact (good s hs).2.le)
      (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht)
    simpa [M.flow_zero, abs_of_nonneg ht] using this
  · have der₂ : ∀ s, HasDerivAt (fun s ↦ ‖M.flow a z (e * s) w‖ ^ 2)
        (2 * inner ℝ (M.flow a z (e * s) w) (e • M.vel a z (M.flow a z (e * s) w))) s :=
      fun s ↦ (der s).norm_sq
    have := (convex_Icc (0 : ℝ) t).image_sub_le_mul_sub_of_deriv_le (C := -m)
      (f := fun s ↦ ‖M.flow a z (e * s) w‖ ^ 2)
      (fun s _ ↦ (der₂ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (der₂ s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(der₂ s).deriv, inner_smul_right]
        linarith [(good s (interior_subset hs)).1])
      0 (Set.left_mem_Icc.2 ht) t (Set.right_mem_Icc.2 ht) ht
    simp only [mul_zero, M.flow_zero, sub_zero] at this
    linarith

end HeightModel

end DehnSPF
