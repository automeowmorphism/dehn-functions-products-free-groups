module

public import DehnSPF.Path
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Height models

A height model for a subgroup `S` of `D` is what the geometric half of the proof uses: a height
on `D` with values in a Euclidean space `W`, bounded only on finitely many cosets of `S`, on which
some elements of `D` act by flows. No Lie group appears here.
-/

@[expose] public section

namespace DehnSPF

/-- A letter `a` or `a⁻¹` with `a` a label of weight one. -/
def Letter.IsBasic {Λ : Type*} (weight : Λ → ℕ) (x : Letter Λ) : Prop :=
  weight x.label = 1 ∧ (x.exp = 1 ∨ x.exp = -1)

/-- A height on `D` with values in `W`, invariant under `S`. In the flows, `z = 1 / R` for a scale
`R ≥ 1`, and `z = 0` is the limit of large scales. -/
structure HeightModel {D : Type*} [Group D] (S : Subgroup D) (Λ ι W : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  /-- The element of `D` with a given label. -/
  el : Λ → D
  /-- The factor in which a label lies. -/
  factor : Λ → ι
  /-- The weight of a label. -/
  weight : Λ → ℕ
  weight_pos (a : Λ) : 0 < weight a
  commute (a b : Λ) : factor a ≠ factor b → Commute (el a) (el b)
  /-- The labels of weight one generate `D`. -/
  gen (g : D) : ∃ w : List (Letter Λ), (∀ x ∈ w, x.IsBasic weight) ∧ pathVal el w = g
  /-- `D` has a quadratic Dehn function, and fillings stay near the path. -/
  fill (w : List (Letter Λ)) : (∀ x ∈ w, x.IsBasic weight) → pathVal el w = 1 →
    Homot el (fun v x y ↦ factor x.label ≠ factor y.label ∧ x.IsBasic weight ∧ y.IsBasic weight ∧
      ∃ w', w'.length ≤ w.length ∧ (∀ x ∈ w', x.IsBasic weight) ∧ pathVal el w' = v)
      (w.length ^ 2) 1 w []
  /-- The dilation of `W` by a positive factor. -/
  dil : ℝ → W → W
  dil_one (w : W) : dil 1 w = w
  dil_dil (s t : ℝ) (w : W) : 0 < s → 0 < t → dil s (dil t w) = dil (s * t) w
  norm_dil_le (s : ℝ) (w : W) : 0 < s → s ≤ 1 → ‖dil s w‖ ≤ s * ‖w‖
  /-- The largest weight in `W`. -/
  c : ℕ
  norm_dil_le_pow (s : ℝ) (w : W) : 1 ≤ s → ‖dil s w‖ ≤ s ^ c * ‖w‖
  /-- The height. -/
  height : D → W
  height_one : height 1 = 0
  height_mul (s g : D) : s ∈ S → height (s * g) = height g
  /-- Bounded heights occur only in finitely many cosets of `S`. -/
  finite_cosets (K : ℝ) : ∃ T : Set D, T.Finite ∧ ∀ g, ‖height g‖ ≤ K → ∃ t ∈ T, ∃ s ∈ S, g = s * t
  /-- The flow of a label: `flow a z t` moves a point for time `t`. -/
  flow : Λ → ℝ → ℝ → W → W
  /-- The velocity of the flow of a label. -/
  vel : Λ → ℝ → W → W
  flow_zero (a : Λ) (z : ℝ) (w : W) : flow a z 0 w = w
  continuous_flow (a : Λ) : Continuous fun p : ℝ × ℝ × W ↦ flow a p.1 p.2.1 p.2.2
  continuous_vel (a : Λ) : Continuous fun p : ℝ × W ↦ vel a p.1 p.2
  hasDerivAt_flow (a : Λ) (z t : ℝ) (w : W) : 0 < z → z ≤ 1 →
    HasDerivAt (fun t ↦ flow a z t w) (vel a z (flow a z t w)) t
  /-- At scale `R`, right multiplication by a power of a label moves the height along its flow. -/
  height_pow (R : ℝ) (g : D) (a : Λ) (k : ℤ) : 1 ≤ R →
    dil R⁻¹ (height (g * el a ^ k)) = flow a R⁻¹ (k / R ^ weight a) (dil R⁻¹ (height g))
  /-- A closed set that contains all heights at all scales. -/
  range : Set W
  isClosed_range : IsClosed range
  mem_range (R : ℝ) (g : D) : 1 ≤ R → dil R⁻¹ (height g) ∈ range
  /-- At each nonzero point of the range, labels in three different factors, or their inverses,
  bring the point closer to `0`. -/
  descent (w : W) : w ∈ range → w ≠ 0 → ∃ (a : Fin 3 → Λ) (e : Fin 3 → ℤ),
    Function.Injective (factor ∘ a) ∧
    ∀ i, (e i = 1 ∨ e i = -1) ∧ (e i : ℝ) * inner ℝ w (vel (a i) 0 w) < 0

end DehnSPF
