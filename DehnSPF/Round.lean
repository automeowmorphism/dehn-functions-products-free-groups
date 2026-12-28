module

public import DehnSPF.Scale
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One round of pushes

Pushing near finitely many points of the unit sphere brings all heights of a filling inside a
smaller ball. Then the scale can be lowered by a constant factor.
-/

@[expose] public section

namespace DehnSPF

namespace HeightModel

variable {D Λ ι W : Type*} [Group D] {S : Subgroup D} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] (M : HeightModel S Λ ι W)

/-- The new point `w'` comes from the point `w`: it is not farther from `0`, it is close to `w` if
the norm drops little, and the norm drops by a fixed amount if `w` is near `u`. -/
def Moves (u : W) (r κ K : ℝ) (w w' : W) : Prop :=
  ‖w'‖ ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w' - w‖ ≤ K * (‖w‖ ^ 2 - ‖w'‖ ^ 2) ∧
    (‖w - u‖ ≤ r → ‖w'‖ ^ 2 ≤ ‖w‖ ^ 2 - κ)

/-- Three shifts for the push near `u`. -/
lemma exists_shifts {u : W} (hu' : u ∈ M.range) (hu : u ≠ 0) :
    ∃ r > 0, r ≤ 1 / 10 ∧ ∃ κ > 0, ∃ K ≥ 0, ∃ R₀ ≥ 1, ∀ R ≥ R₀, ∃ s : Fin 3 → Letter Λ,
      (Function.Injective fun i ↦ M.factor (s i).label) ∧
      (∀ i, |((s i).exp : ℝ)| ≤ R ^ M.weight (s i).label) ∧
      ∀ g, ‖M.scaled R g - u‖ ≤ 2 * r → ∀ b : Fin 3 → ℤ, (∀ i, b i ∈ Set.uIcc 0 (s i).exp) →
        ‖M.scaled R (g * shift M.el s b)‖ ^ 2 ≤ ‖M.scaled R g‖ ^ 2 ∧
        ‖M.scaled R (g * shift M.el s b) - M.scaled R g‖ ≤
          K * (‖M.scaled R g‖ ^ 2 - ‖M.scaled R (g * shift M.el s b)‖ ^ 2) ∧
        ((∃ i, b i = (s i).exp) →
          ‖M.scaled R (g * shift M.el s b)‖ ^ 2 ≤ ‖M.scaled R g‖ ^ 2 - κ) := by
  obtain ⟨a, e, hinj, hae⟩ := M.descent u hu' hu
  have he : ∀ i, |(e i : ℝ)| = 1 := fun i ↦ by rcases (hae i).1 with h | h <;> simp [h]
  choose ρ hρ μ hμ K hK z₀ hz₀ τ hτ H using
    fun i ↦ M.exists_descent (a i) (e i) (he i) u (hae i).2
  -- common constants
  have mn : ∀ f : Fin 3 → ℝ, (∀ i, 0 < f i) → ∃ c > 0, ∀ i, c ≤ f i := fun f hf ↦ by
    obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩
  obtain ⟨ρ', hρ', hρ⟩ := mn ρ hρ
  obtain ⟨μ', hμ', hμ⟩ := mn μ hμ
  obtain ⟨z', hz', hz₀⟩ := mn z₀ hz₀
  obtain ⟨τ', hτ', hτ⟩ := mn τ hτ
  obtain ⟨K', hK', hK⟩ : ∃ K' > 0, ∀ i, K i ≤ K' := by
    obtain ⟨i, hi⟩ := Finite.exists_max K
    exact ⟨K i + 1, by linarith [hK i], fun j ↦ by linarith [hi j]⟩
  set r := min (ρ' / 5) (1 / 10) with hr
  have hr0 : 0 < r := by positivity
  have hrρ : 5 * r ≤ ρ' := by linarith [min_le_left (ρ' / 5) (1 / 10)]
  set t₀ := min τ' (min 1 (r / K')) with ht₀
  have ht0 : 0 < t₀ := by positivity
  have ht1 : t₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have htτ : t₀ ≤ τ' := min_le_left _ _
  have htK : K' * t₀ ≤ r := by
    have : t₀ ≤ r / K' := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hK', mul_comm] at this
  refine ⟨r, hr0, min_le_right _ _, μ' * (t₀ / 2), by positivity, K' / μ', by positivity,
    max 1 (max z'⁻¹ (2 / t₀)), le_max_left _ _, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hRz : R⁻¹ ≤ z' :=
    inv_le_of_inv_le₀ hz' ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
  have hRt : 2 / t₀ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hz0 : 0 < R⁻¹ := by positivity
  have hz1 := inv_le_one_of_one_le₀ hR1
  let T : Fin 3 → ℤ := fun i ↦ ⌊t₀ * R ^ M.weight (a i)⌋
  have hp : ∀ i, 0 < R ^ M.weight (a i) := fun i ↦ by positivity
  have hT0 : ∀ i, 0 ≤ T i := fun i ↦ Int.floor_nonneg.2 (by positivity)
  have hT : ∀ i, (T i : ℝ) ≤ t₀ * R ^ M.weight (a i) := fun i ↦ Int.floor_le _
  have hT' : ∀ i, t₀ / 2 ≤ T i / R ^ M.weight (a i) := fun i ↦ by
    rw [le_div_iff₀ (hp i)]
    have h₁ := Int.lt_floor_add_one (t₀ * R ^ M.weight (a i))
    have h₂ : 2 ≤ t₀ * R ^ M.weight (a i) := by
      have := hRt.trans (M.le_pow_weight hR1 (a i))
      rwa [div_le_iff₀ ht0, mul_comm] at this
    linarith
  refine ⟨fun i ↦ ⟨a i, e i * T i⟩, hinj, fun i ↦ ?_, fun g hg b hb ↦ ?_⟩
  · push_cast
    rw [abs_mul, he, one_mul, abs_of_nonneg (by exact_mod_cast hT0 i)]
    exact (hT i).trans (mul_le_of_le_one_left (hp i).le ht1)
  -- the time of each shift
  have hb' : ∀ i, ∃ n : ℤ, 0 ≤ n ∧ n ≤ T i ∧ b i = e i * n := by
    intro i
    have h := hb i
    have hT0 := hT0 i
    simp only [Set.mem_uIcc] at h
    rcases (hae i).1 with h' | h' <;> rw [h'] at h ⊢
    · exact ⟨b i, by omega, by omega, by omega⟩
    · exact ⟨-b i, by omega, by omega, by omega⟩
  choose n hn0 hnT hbn using hb'
  let t : Fin 3 → ℝ := fun i ↦ n i / R ^ M.weight (a i)
  have t0 : ∀ i, 0 ≤ t i := fun i ↦ div_nonneg (by exact_mod_cast hn0 i) (hp i).le
  have t1 : ∀ i, t i ≤ t₀ := fun i ↦ by
    rw [div_le_iff₀ (hp i)]
    exact le_trans (by exact_mod_cast hnT i) (hT i)
  have step : ∀ i g, ‖M.scaled R g - u‖ ≤ ρ' →
      ‖M.scaled R (g * M.el (a i) ^ b i) - M.scaled R g‖ ≤ K' * t i ∧
      ‖M.scaled R (g * M.el (a i) ^ b i)‖ ^ 2 ≤ ‖M.scaled R g‖ ^ 2 - μ' * t i := by
    intro i g hg
    have e₁ : ((b i : ℤ) : ℝ) / R ^ M.weight (a i) = e i * t i := by
      rw [hbn i]; push_cast; rw [mul_div_assoc]
    rw [M.scaled_mul_zpow hR1, e₁]
    obtain ⟨h₁, h₂⟩ := H i R⁻¹ (t i) (M.scaled R g) hz0 hz1 (hRz.trans (hz₀ i)) (t0 i)
      ((t1 i).trans (htτ.trans (hτ i))) (hg.trans (hρ i))
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (hK i) (t0 i)),
      h₂.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (hμ i) (t0 i)) _)⟩
  have hKt : ∀ i, K' * t i ≤ r := fun i ↦ (mul_le_mul_of_nonneg_left (t1 i) hK'.le).trans htK
  have tri : ∀ x y z : W, ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub
  set g₁ := g * M.el (a 0) ^ b 0
  set g₂ := g₁ * M.el (a 1) ^ b 1
  set g₃ := g₂ * M.el (a 2) ^ b 2 with hg₃
  have e₃ : g * shift M.el (fun i ↦ ⟨a i, e i * T i⟩) b = g₃ := by
    simp [shift, hg₃, g₂, g₁, mul_assoc]
  rw [e₃]
  obtain ⟨a₁, b₁⟩ := step 0 g (by linarith)
  have n₁ : ‖M.scaled R g₁ - u‖ ≤ 3 * r := by linarith [tri (M.scaled R g₁) (M.scaled R g) u, hKt 0]
  obtain ⟨a₂, b₂⟩ := step 1 g₁ (by linarith)
  have n₂ : ‖M.scaled R g₂ - u‖ ≤ 4 * r := by
    linarith [tri (M.scaled R g₂) (M.scaled R g₁) u, hKt 1]
  obtain ⟨a₃, b₃⟩ := step 2 g₂ (by linarith)
  have p : ∀ i, 0 ≤ μ' * t i := fun i ↦ mul_nonneg hμ'.le (t0 i)
  refine ⟨by linarith [p 0, p 1, p 2], ?_, ?_⟩
  · have h₁ : ‖M.scaled R g₃ - M.scaled R g‖ ≤ K' * (t 0 + t 1 + t 2) := by
      linarith [tri (M.scaled R g₃) (M.scaled R g₂) (M.scaled R g),
        tri (M.scaled R g₂) (M.scaled R g₁) (M.scaled R g)]
    refine h₁.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hK'.le
  · rintro ⟨i, hi⟩
    have : t₀ / 2 ≤ t i := by
      refine (hT' i).trans (le_of_eq ?_)
      have : e i * n i = e i * T i := by rw [← hbn i]; exact hi
      have : n i = T i := by
        rcases (hae i).1 with h | h <;> rw [h] at this <;> omega
      simp [t, this]
    have hi' : μ' * (t₀ / 2) ≤ μ' * t i := mul_le_mul_of_nonneg_left this hμ'.le
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi' <;>
      linarith [p 0, p 1, p 2]

/-- A path from `1` with letters of size one and small heights at scale `R`. -/
def IsNear (R : ℝ) (p : List (Letter Λ)) : Prop :=
  (∀ x ∈ p, |x.exp| ≤ 1) ∧ ∀ p₁ p₂, p = p₁ ++ p₂ → ‖M.scaled R (pathVal M.el p₁)‖ ≤ 1 / 2

/-- The path `p` becomes `q` with at most `n` rectangles in the region `X`, with sides of scale at
most `L`. -/
def Fills (L : ℝ) (X : Set D) (n : ℕ) (p q : List (Letter Λ)) : Prop :=
  Homot M.el (Allowed M.el M.factor (fun x ↦ |(x.exp : ℝ)| ≤ L ^ M.weight x.label) X) n 1 p q

variable {M} in
lemma Fills.mono {L L' : ℝ} (hL : 0 ≤ L) (hLL' : L ≤ L') {X X' : Set D} (hX : X ⊆ X') {n : ℕ}
    {p q : List (Letter Λ)} (h : M.Fills L X n p q) : M.Fills L' X' n p q :=
  Homot.mono (fun _ _ _ ⟨a, b, c, d⟩ ↦ ⟨a, b.trans (pow_le_pow_left₀ hL hLL' _),
    c.trans (pow_le_pow_left₀ hL hLL' _), d.trans hX⟩) h

variable {M} in
/-- Halve the scale of the letters, without changing the region. -/
lemma Fills.halve [Finite Λ] : ∃ B : ℕ, ∀ R ≥ 1, ∀ X n p q, M.IsNear R p → M.IsNear R q →
    M.Fills (2 * R) X n p q → M.Fills R X (n * B) p q := by
  obtain ⟨c, hc⟩ := (Set.finite_range M.weight).bddAbove
  refine ⟨9 ^ c, fun R hR X n p q hp hq h ↦ ?_⟩
  have := Homot.cut_iterate (M := fun a ↦ (2 * R) ^ M.weight a) M.commute hp.1 hq.1 h c
  refine this.mono fun v x y ⟨a, b, c', d⟩ ↦ ?_
  have key : ∀ x : Letter Λ, |(x.exp : ℝ)| ≤ max ((2 * R) ^ M.weight x.label / 2 ^ c) 1 →
      |(x.exp : ℝ)| ≤ R ^ M.weight x.label := fun x hx ↦ by
    refine hx.trans (max_le ?_ (one_le_pow₀ hR))
    have e₁ : (2 : ℝ) ^ M.weight x.label ≤ 2 ^ c := pow_le_pow_right₀ one_le_two (hc ⟨_, rfl⟩)
    have e₂ : (0 : ℝ) < R ^ M.weight x.label := by positivity
    rw [div_le_iff₀ (by positivity), mul_pow]
    nlinarith
  exact ⟨a, key x b, key y c', d⟩

/-- The push near one point `u` of the unit sphere. -/
theorem push_near [ProperSpace W] [Finite Λ] {u : W} (hu : ‖u‖ = 1) :
    ∃ r > 0, ∃ κ > 0, ∃ K ≥ 0, ∃ B : ℕ, ∃ R₀ ≥ 1, ∀ R ≥ R₀, ∀ X ⊆ {g | ‖M.scaled R g‖ ≤ 1},
      ∀ n p q, M.IsNear R p → M.IsNear R q → M.Fills (2 * R) X n p q →
        M.Fills R {g' | ∃ g ∈ X, Moves u r κ K (M.scaled R g) (M.scaled R g')} (n * B) p q := by
  by_cases hur : u ∉ M.range
  · -- there are no heights near `u`
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 M.isClosed_range.isOpen_compl u hur
    obtain ⟨B, hB⟩ := Fills.halve (M := M)
    refine ⟨r / 2, half_pos hr, 1, one_pos, 0, le_rfl, B, 1, le_rfl, fun R hR X _ n p q hp hq h ↦
      (hB R hR X n p q hp hq h).mono (by linarith) le_rfl ?_⟩
    refine fun g hg ↦ ⟨g, hg, le_rfl, by simp, fun h ↦ ?_⟩
    refine absurd (M.mem_range R g hR) (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    exact h.trans_lt (by linarith)
  obtain ⟨r, hr, hr', κ, hκ, K, hK, R₁, hR₁, H⟩ :=
    M.exists_shifts (u := u) (not_not.1 hur) (by rintro rfl; simp at hu)
  obtain ⟨δ, hδ, hcell⟩ := M.exists_cell_small hr
  -- the number of cuts
  obtain ⟨c, hc⟩ := (Set.finite_range M.weight).bddAbove
  have hc : ∀ a, M.weight a ≤ c := fun a ↦ hc ⟨a, rfl⟩
  set δ' := min δ 1 with hδ'
  have hδ0 : 0 < δ' := by positivity
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 ^ c / δ') (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hδ0] at hm
  refine ⟨r, hr, κ, hκ, K, hK, 9 ^ m * 33, max R₁ δ'⁻¹, hR₁.trans (le_max_left _ _),
    fun R hR X hX n p q hp hq h ↦ ?_⟩
  have hR₁' : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := hR₁.trans hR₁'
  have hR0 : 0 < R := by linarith
  obtain ⟨s, hinj, hs, hshift⟩ := H R hR₁'
  have h₁ := Homot.cut_iterate (M := fun a ↦ (2 * R) ^ M.weight a) M.commute hp.1 hq.1 h m
  -- the pieces are small
  have small : ∀ x : Letter Λ, |(x.exp : ℝ)| ≤ max ((2 * R) ^ M.weight x.label / 2 ^ m) 1 →
      |(x.exp : ℝ)| ≤ δ' * R ^ M.weight x.label := by
    intro x hx
    refine hx.trans (max_le ?_ ?_)
    · rw [div_le_iff₀ (by positivity), mul_pow]
      have e₁ : (2 : ℝ) ^ M.weight x.label ≤ 2 ^ c := pow_le_pow_right₀ one_le_two (hc _)
      have e₂ : (0 : ℝ) < R ^ M.weight x.label := by positivity
      nlinarith
    · have e₁ : δ'⁻¹ ≤ R ^ M.weight x.label :=
        ((le_max_right _ _).trans hR).trans (M.le_pow_weight hR1 _)
      rwa [inv_le_iff_one_le_mul₀' hδ0] at e₁
  let C : Set D := {g | ‖M.scaled R g - u‖ ≤ 2 * r}
  let I : Set D := {g | ‖M.scaled R g - u‖ ≤ r}
  have h₂ : Homot M.el (fun v x y ↦
      Allowed M.el M.factor (fun x ↦ |(x.exp : ℝ)| ≤ R ^ M.weight x.label) X v x y ∧
        (cell M.el v x y ⊆ C ∨ Disjoint (cell M.el v x y) I)) (n * 9 ^ m) 1 p q := by
    refine h₁.mono fun v x y ⟨hf, hx, hy, hX'⟩ ↦ ?_
    have hx := small x hx
    have hy := small y hy
    have le₁ : ∀ x : Letter Λ, δ' * R ^ M.weight x.label ≤ R ^ M.weight x.label := fun x ↦
      mul_le_of_le_one_left (by positivity) (min_le_right _ _)
    have le₂ : ∀ x : Letter Λ, δ' * R ^ M.weight x.label ≤ δ * R ^ M.weight x.label := fun x ↦
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    refine ⟨⟨hf, hx.trans (le₁ x), hy.trans (le₁ y), hX'⟩, or_iff_not_imp_left.2 fun hC ↦ ?_⟩
    obtain ⟨g, hg, hgC⟩ := Set.not_subset.1 hC
    refine Set.disjoint_left.2 fun g' hg' hgI ↦ hgC ?_
    have e := hcell R hR1 v x y (hX'.trans hX) (hx.trans (le₂ x)) (hy.trans (le₂ y)) g hg g' hg'
    have := norm_sub_le_norm_sub_add_norm_sub (M.scaled R g) (M.scaled R g') u
    simp only [C, I, Set.mem_ofPred_eq] at hgI ⊢
    linarith
  have PD : PushData M.el M.factor (fun x ↦ |(x.exp : ℝ)| ≤ R ^ M.weight x.label) s X C I
      {g' | ∃ g ∈ X, Moves u r κ K (M.scaled R g) (M.scaled R g')} := by
    refine ⟨M.commute, hinj, hs, fun i ↦ by simpa using hs i, ?_, ?_⟩
    · intro g hg hI
      exact ⟨g, hg, le_rfl, by simp, fun h ↦ absurd h hI⟩
    · intro g b hg hC hb hI
      obtain ⟨e₁, e₂, e₃⟩ := hshift g hC b hb
      refine ⟨g, hg, e₁, e₂, fun h ↦ e₃ (hI.resolve_left (not_not.2 h))⟩
  have far : ∀ p, M.IsNear R p → ∀ p₁ p₂, p = p₁ ++ p₂ → 1 * pathVal M.el p₁ ∉ C := by
    intro p hp p₁ p₂ e hC
    have h₁ := hp.2 p₁ p₂ e
    rw [one_mul] at hC
    have h₂ : ‖u‖ ≤ ‖M.scaled R (pathVal M.el p₁) - u‖ + ‖M.scaled R (pathVal M.el p₁)‖ := by
      rw [norm_sub_rev]; simpa using norm_add_le (u - M.scaled R (pathVal M.el p₁))
        (M.scaled R (pathVal M.el p₁))
    have h₃ : ‖M.scaled R (pathVal M.el p₁) - u‖ ≤ 2 * r := hC
    linarith
  have h₃ := PD.push h₂
  have h1 : (1 : D) ∉ C := by simpa using far p hp [] p rfl
  rw [substPath_pushEdge_eq s C (far p hp), substPath_pushEdge_eq s C (far q hq), pushVertex,
    ite_eq_right h1, mul_assoc] at h₃
  exact h₃

/-- The pushes near the points of a list, one after the other. -/
lemma push_list [ProperSpace W] [Finite Λ] (r κ K : W → ℝ) (B : W → ℕ) (R₀ : W → ℝ) (K' : ℝ)
    (H : ∀ u, ‖u‖ = 1 → ∀ R ≥ R₀ u, ∀ X ⊆ {g | ‖M.scaled R g‖ ≤ 1}, ∀ n p q, M.IsNear R p →
      M.IsNear R q → M.Fills (2 * R) X n p q → M.Fills R
        {g' | ∃ g ∈ X, Moves u (r u) (κ u) (K u) (M.scaled R g) (M.scaled R g')} (n * B u) p q)
    (l : List W) (hl : ∀ u ∈ l, ‖u‖ = 1 ∧ K u ≤ K') :
    ∃ (B' : ℕ) (R' : ℝ), 1 ≤ R' ∧ ∀ R ≥ R', ∀ X ⊆ {g | ‖M.scaled R g‖ ≤ 1},
      ∃ X' : Set D, (∀ g' ∈ X', ∃ g ∈ X, ‖M.scaled R g'‖ ^ 2 ≤ ‖M.scaled R g‖ ^ 2 ∧
        ‖M.scaled R g' - M.scaled R g‖ ≤ K' * (‖M.scaled R g‖ ^ 2 - ‖M.scaled R g'‖ ^ 2) ∧
        ∀ u ∈ l, κ u ≤ ‖M.scaled R g‖ ^ 2 - ‖M.scaled R g'‖ ^ 2 ∨
          r u < ‖M.scaled R g' - u‖ + K' * (‖M.scaled R g‖ ^ 2 - ‖M.scaled R g'‖ ^ 2)) ∧
      ∀ n p q, M.IsNear R p → M.IsNear R q → M.Fills (2 * R) X n p q →
        M.Fills (2 * R) X' (n * B') p q := by
  induction l with
  | nil =>
    refine ⟨1, 1, le_rfl, fun R _ X _ ↦ ⟨X, fun g hg ↦ ⟨g, hg, le_rfl, by simp, by simp⟩, ?_⟩⟩
    intro n p q _ _ h
    simpa using h
  | cons u l ih =>
    obtain ⟨B', R', hR', ih⟩ := ih fun v hv ↦ hl v (by simp [hv])
    obtain ⟨hu, hK⟩ := hl u (by simp)
    refine ⟨B u * B', max (R₀ u) R', hR'.trans (le_max_right _ _), fun R hR X hX ↦ ?_⟩
    have hR1 : 1 ≤ R := hR'.trans ((le_max_right _ _).trans hR)
    set X₁ := {g' | ∃ g ∈ X, Moves u (r u) (κ u) (K u) (M.scaled R g) (M.scaled R g')} with hX₁
    have hX₁' : X₁ ⊆ {g | ‖M.scaled R g‖ ≤ 1} := by
      rintro g' ⟨g, hg, h, -⟩
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h |>.trans (hX hg)
    obtain ⟨X', hX', hfill⟩ := ih R ((le_max_right _ _).trans hR) X₁ hX₁'
    refine ⟨X', fun g' hg' ↦ ?_, fun n p q hp hq h ↦ ?_⟩
    · obtain ⟨g₁, ⟨g, hg, a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := hX' g' hg'
      have a₂' : ‖M.scaled R g₁ - M.scaled R g‖ ≤
          K' * (‖M.scaled R g‖ ^ 2 - ‖M.scaled R g₁‖ ^ 2) :=
        a₂.trans (mul_le_mul_of_nonneg_right hK (by linarith))
      have hK0 : 0 ≤ K' * (‖M.scaled R g‖ ^ 2 - ‖M.scaled R g₁‖ ^ 2) := (norm_nonneg _).trans a₂'
      have c₂ : ‖M.scaled R g' - M.scaled R g‖ ≤
          K' * (‖M.scaled R g‖ ^ 2 - ‖M.scaled R g'‖ ^ 2) := by
        have := norm_sub_le_norm_sub_add_norm_sub (M.scaled R g') (M.scaled R g₁) (M.scaled R g)
        linarith
      refine ⟨g, hg, b₁.trans a₁, c₂, fun v hv ↦ ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · by_cases h : ‖M.scaled R g - v‖ ≤ r v
        · left; linarith [a₃ h]
        · right
          have := norm_sub_le_norm_sub_add_norm_sub (M.scaled R g) (M.scaled R g') v
          rw [norm_sub_rev (M.scaled R g) (M.scaled R g')] at this
          linarith
      · rcases b₃ v hv with h | h
        · left; linarith
        · right; linarith
    · have h₁ := H u hu R ((le_max_left _ _).trans hR) X hX n p q hp hq h
      have h₂ := hfill _ p q hp hq (h₁.mono (by linarith) (by linarith) subset_rfl)
      rwa [mul_assoc] at h₂

/-- One round: the scale drops by a constant factor, and the number of rectangles grows by a
constant factor. -/
theorem round [FiniteDimensional ℝ W] [Finite Λ] :
    ∃ l : ℝ, 1 / 2 < l ∧ l < 1 ∧ ∃ (B : ℕ) (R₀ : ℝ), 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ n p q, M.IsNear R p →
      M.IsNear R q → M.Fills (2 * R) {g | ‖M.scaled R g‖ ≤ 1} n p q →
        M.Fills (2 * (l * R)) {g | ‖M.scaled (l * R) g‖ ≤ 1} (n * B) p q := by
  have : ProperSpace W := FiniteDimensional.proper_real W
  choose! r hr κ hκ K hK B R₀ hR₀ H using fun (u : W) (hu : ‖u‖ = 1) ↦ M.push_near hu
  obtain ⟨t, ht, hcov⟩ := (isCompact_sphere (0 : W) 1).elim_nhds_subcover
    (fun u ↦ Metric.ball u (r u / 2)) fun u hu ↦
      Metric.ball_mem_nhds _ (half_pos (hr u (by simpa using hu)))
  have ht : ∀ u ∈ t, ‖u‖ = 1 := fun u hu ↦ by simpa using ht u hu
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, ∀ u ∈ t, K u ≤ K' := 
    ⟨∑ u ∈ t, |K u|, fun u hu ↦ (le_abs_self _).trans
      (Finset.single_le_sum (f := fun u ↦ |K u|) (fun _ _ ↦ abs_nonneg _) hu)⟩
  obtain ⟨B₁, R₁, hR₁, H₁⟩ := M.push_list r κ K B R₀ (max K' 0) H t.toList fun u hu ↦
    ⟨ht u (by simpa using hu), (hK' u (by simpa using hu)).trans (le_max_left _ _)⟩
  obtain ⟨B₂, H₂⟩ := Fills.halve (M := M)
  set K'' := max K' 0
  have hK0 : 0 ≤ K'' := le_max_right _ _
  -- how far the norm drops
  obtain ⟨ε, hε, hε1, hεt⟩ : ∃ ε > 0, ε < 1 ∧ ∀ u ∈ t, ε ≤ κ u ∧ (K'' + 1) * ε ≤ r u / 2 := by
    have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 ∧
        ∀ u ∈ t, ε ≤ κ u ∧ (K'' + 1) * ε ≤ r u / 2 := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      refine (eventually_lt_nhds one_pos).and ((Filter.eventually_all_finset t).2 fun u hu ↦ ?_)
      refine (eventually_le_nhds (hκ u (ht u hu))).and ?_
      have c : Filter.Tendsto (fun ε : ℝ ↦ (K'' + 1) * ε) (nhds 0) (nhds 0) := by
        simpa using (continuous_const_mul (K'' + 1)).tendsto (0 : ℝ)
      exact c.eventually_le_const (half_pos (hr u (ht u hu)))
    obtain ⟨ε, h, h'⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h', h.1, h.2⟩
  set η := ε / (2 * (M.c + 1)) with hη
  have hc0 : (0 : ℝ) < 2 * (M.c + 1) := by positivity
  have hη0 : 0 < η := by positivity
  have hηc : (M.c + 1) * η = ε / 2 := by rw [hη]; field_simp
  have hη1 : η < 1 / 2 := by nlinarith [(Nat.cast_nonneg M.c : (0 : ℝ) ≤ M.c)]
  refine ⟨1 - η, by linarith, by linarith, B₁ * B₂, R₁, hR₁, fun R hR n p q hp hq h ↦ ?_⟩
  have hR1 : 1 ≤ R := hR₁.trans hR
  obtain ⟨X', hX', hfill⟩ := H₁ R hR _ subset_rfl
  have h₁ := H₂ R hR1 X' _ p q hp hq (hfill n p q hp hq h)
  rw [mul_assoc] at h₁
  refine h₁.mono (by linarith) (by nlinarith) fun g' hg' ↦ ?_
  obtain ⟨g, hg, -, -, hgt⟩ := hX' g' hg'
  have hg1 : ‖M.scaled R g‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hg
  -- the norm is at most `1 - ε / 2`
  have hsq : ‖M.scaled R g'‖ ^ 2 ≤ 1 - ε := by
    by_contra! hlt
    set ξ := M.scaled R g'
    have hξ0 : 0 < ‖ξ‖ := by
      rcases (norm_nonneg ξ).eq_or_lt with h | h
      · rw [← h] at hlt; norm_num at hlt; linarith
      · exact h
    have hξ1 : ‖ξ‖ ≤ 1 := by
      obtain ⟨g, hg, h, -⟩ := hX' g' hg'
      exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h).trans hg
    have hs : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ0.ne']
    have hd : ‖ξ - ‖ξ‖⁻¹ • ξ‖ < ε := by
      have : ξ - ‖ξ‖⁻¹ • ξ = (‖ξ‖ - 1) • (‖ξ‖⁻¹ • ξ) := by
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hξ0.ne', one_smul]
      rw [this, norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      nlinarith
    obtain ⟨u, hu, hsu⟩ := Set.mem_iUnion₂.1 (hcov (a := ‖ξ‖⁻¹ • ξ) (by simpa using hs))
    rw [Metric.mem_ball, dist_eq_norm] at hsu
    have tri := norm_sub_le_norm_sub_add_norm_sub ξ (‖ξ‖⁻¹ • ξ) u
    obtain ⟨e₁, e₂⟩ := hεt u hu
    rcases hgt u (by simpa using hu) with h | h
    · linarith
    · have : K'' * (‖M.scaled R g‖ ^ 2 - ‖ξ‖ ^ 2) ≤ K'' * ε :=
        mul_le_mul_of_nonneg_left (by linarith) hK0
      linarith
  have hle : ‖M.scaled R g'‖ ≤ 1 - ε / 2 :=
    abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
  have hpow : 1 - ε / 2 ≤ (1 - η) ^ M.c := by
    have := one_add_mul_le_pow (a := -η) (by linarith) M.c
    rw [← sub_eq_add_neg] at this
    refine le_trans ?_ this
    nlinarith
  have hl0 : 0 < 1 - η := by linarith
  have e : M.scaled ((1 - η) * R) g' = M.dil (1 - η)⁻¹ (M.scaled R g') := by
    rw [scaled, scaled, M.dil_dil _ _ _ (by positivity) (by positivity), mul_inv]
  rw [Set.mem_ofPred_eq, e]
  refine (M.norm_dil_le_pow _ _ ((one_le_inv₀ hl0).2 (by linarith))).trans ?_
  rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hle.trans hpow

end HeightModel

end DehnSPF
