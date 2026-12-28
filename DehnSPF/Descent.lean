module

public import DehnSPF.Good
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Three factors

At a nonzero point of the closed set, labels in three different factors move the point closer to
zero, or their inverses do.
-/

@[expose] public section

namespace DehnSPF

open Matrix

variable {D : Type*} [Group D] {S : Subgroup D} {Λ : Type*} {n : ℕ} {el : Λ → D}
    {factor : Λ → Fin n} {weight : Λ → ℕ} {c : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The product of two matrices as vectors. -/
def dot (x : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ →ₗ[ℝ] ℝ where
  toFun y := ∑ u, ∑ w, x u w * y u w
  map_add' y y' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring

lemma list_prod_ite {M ι : Type*} [Monoid M] [DecidableEq ι] (l : List ι) (hl : l.Nodup) (a : ι)
    (y : M) : (l.map fun b ↦ if b = a then y else 1).prod = if a ∈ l then y else 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2]
    by_cases h : b = a
    · subst h; simp [hl.1]
    · simp [h, Ne.symm h]

namespace Lifts

variable {R : Rep S el factor weight c Ω} {α : Type} [Fintype α] [DecidableEq α] (B : Lifts R α)

lemma sig_single (z t : ℝ) (a : α) :
    B.sig z (t • Pi.single a 1) = ex c (t • dilUp R.deg (B.d a) z (B.Y a)) := by
  have : ∀ b, ex c ((t • Pi.single a (1 : ℝ) : α → ℝ) b • dilUp R.deg (B.d b) z (B.Y b)) =
      if b = a then ex c (t • dilUp R.deg (B.d a) z (B.Y a)) else 1 := by
    intro b
    by_cases h : b = a
    · subst h; simp
    · simp [h]
  simp only [sig, this]
  rw [list_prod_ite _ (Finset.nodup_toList _)]
  simp

/-- Invariance in the limit of large scales. -/
lemma P_zero_ex_mul (t : ℝ) (a : α) {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) :
    B.P 0 (ex c (t • B.v a) * x) = B.P 0 x := by
  let t₀ : α → ℝ := t • Pi.single a 1
  let z : ℝ → ℝ := fun y ↦ 2 * y + 1
  have hz : IsPoly z := ((IsPoly.const (2 : ℝ)).mul .id).add (.const 1)
  let f : ℝ → Matrix Ω Ω ℝ := fun y ↦ B.P (z y) (B.sig (z y) t₀ * x) - B.P (z y) x
  have h₁ : IsPoly fun y ↦ B.sig (z y) t₀ :=
    B.isPoly_sig (t := fun _ ↦ t₀) hz fun b ↦ IsPoly.const (t₀ b)
  have hp : IsPoly f :=
    (B.isPoly_P hz (h₁.mul (IsPoly.const x))).sub (B.isPoly_P hz (IsPoly.const x))
  have h₂ : ∀ m : ℤ, f m = 0 := fun m ↦ by
    have : z m ≠ 0 := by
      intro h
      have h : 2 * (m : ℝ) + 1 = 0 := h
      have : 2 * m + 1 = 0 := by exact_mod_cast h
      omega
    simp only [f]
    rw [B.P_sig_mul_left this t₀ hx, sub_self]
  have h := hp.eq_zero_of_int h₂ (-1 / 2)
  have e : z (-1 / 2) = 0 := by simp only [z]; norm_num
  simp only [f, e, t₀] at h
  rw [sig_single, dilUp_zero, sub_eq_zero] at h
  exact h

end Lifts

section Derivative

open scoped Matrix.Norms.Elementwise
attribute [-instance] instTopologicalSpaceMatrix

/-- The exponential of a line through `0` starts in the direction of the line. -/
lemma hasDerivAt_ex (hc : 1 ≤ c) (x : Matrix Ω Ω ℝ) :
    HasDerivAt (fun t : ℝ ↦ ex c (t • x)) x 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  have h : ∀ k ∈ Finset.range (c + 1 + 1), HasDerivAt
      (fun t : ℝ ↦ (k.factorial : ℝ)⁻¹ • (t • x) ^ k) (if k = 1 then x else 0) 0 := by
    intro k _
    have h₁ : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * 0 ^ (k - 1)) 0 := by
      simpa using hasDerivAt_pow k (0 : ℝ)
    have h₂ := (h₁.smul_const (x ^ k)).const_smul (k.factorial : ℝ)⁻¹
    simp only [smul_pow]
    convert h₂ using 1
    split_ifs with hk
    · subst hk; simp
    · rcases k with _ | _ | k
      · simp
      · exact absurd rfl hk
      · simp
  have := HasDerivAt.fun_sum h
  simpa [ex] using this

namespace Lifts

variable {R : Rep S el factor weight c Ω} {α : Type} [Fintype α] [DecidableEq α] (B : Lifts R α)

/-- The three factors. Here `r b` is the derivative of `|w|^2 / 2` along the flow of the label `b`,
in the limit of large scales. -/
lemma exists_three (hn : 2 ≤ n) {w : Matrix Ω Ω ℝ} (hw : w ∈ B.W) (h0 : w ≠ 0)
    (hg : R.Good (1 + w)) (r : Λ → ℝ)
    (hr : ∀ b, HasDerivAt (fun t : ℝ ↦ dot w (B.P 0 ((1 + w) * ex c (t • R.lead b)))) (r b) 0) :
    ∃ a : Fin 3 → Λ, Function.Injective (factor ∘ a) ∧ ∀ i, r (a i) ≠ 0 := by
  classical
  let x := 1 + w
  have hx : x - 1 ∈ fil R.deg 1 := hg.unip
  let G : Matrix Ω Ω ℝ → ℝ := fun y ↦ dot w (B.P 0 y)
  have hG : DifferentiableAt ℝ G x :=
    ((((IsPoly.linear (dot w)).comp (B.isPoly_P (.const 0) .id)).contDiff (k := 1)).differentiable
      one_ne_zero).differentiableAt
  let l : Matrix Ω Ω ℝ →L[ℝ] ℝ := fderiv ℝ G x
  have hl : ∀ {γ : ℝ → Matrix Ω Ω ℝ} {Z : Matrix Ω Ω ℝ}, HasDerivAt γ Z 0 → γ 0 = x →
      HasDerivAt (fun t ↦ G (γ t)) (l Z) 0 := fun {γ Z} hγ h ↦ by
    have : HasFDerivAt G l (γ 0) := by rw [h]; exact hG.hasFDerivAt
    exact this.comp_hasDerivAt 0 hγ
  -- multiplication by `x`
  have hmul : ∀ {γ : ℝ → Matrix Ω Ω ℝ} {Z : Matrix Ω Ω ℝ}, HasDerivAt γ Z 0 →
      HasDerivAt (fun t ↦ x * γ t) (x * Z) 0 ∧ HasDerivAt (fun t ↦ γ t * x) (Z * x) 0 :=
    fun hγ ↦ ⟨(LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ x)).hasFDerivAt.comp_hasDerivAt
      0 hγ, (LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ x)).hasFDerivAt.comp_hasDerivAt
      0 hγ⟩
  -- on `W`
  have h₁ : ∀ Z ∈ B.W, l Z = dot w Z := by
    intro Z hZ
    have h₂ : HasDerivAt (fun t : ℝ ↦ x + t • Z) Z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Z).const_add x
    have h₃ := hl h₂ (by simp)
    have h₄ : (fun t : ℝ ↦ G (x + t • Z)) = fun t ↦ dot w w + t * dot w Z := by
      ext t
      simp only [G, x]
      rw [add_assoc, B.P_one_add 0 (add_mem hw (Submodule.smul_mem _ t hZ)), map_add, map_smul,
        smul_eq_mul]
    rw [h₄] at h₃
    have h₅ : HasDerivAt (fun t : ℝ ↦ dot w w + t * dot w Z) (dot w Z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dot w Z)).const_add (dot w w)
    exact h₃.unique h₅
  -- in the directions of `S`
  have h₂ : ∀ a, l (B.v a * x) = 0 := by
    intro a
    have h₃ := hl (hmul (hasDerivAt_ex R.c_pos (B.v a))).2 (by simp)
    have h₄ : (fun t : ℝ ↦ G (ex c (t • B.v a) * x)) = fun _ ↦ G x := by
      ext t; simp only [G]; rw [B.P_zero_ex_mul t a hx]
    rw [h₄] at h₃
    exact h₃.unique (hasDerivAt_const _ _)
  -- the velocities
  have h₃ : ∀ b, l (x * R.lead b) = r b := by
    intro b
    have h₄ := hl (hmul (hasDerivAt_ex R.c_pos (R.lead b))).1 (by simp)
    exact h₄.unique (hr b)
  let I : Finset (Fin n) := Finset.univ.filter fun k ↦ ∃ b, factor b = k ∧ r b ≠ 0
  have hI : 2 < I.card := by
    by_contra! hI
    obtain ⟨J, hIJ, hJ⟩ := Finset.exists_superset_card_eq hI (by simpa using hn)
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hJ
    have h₄ : ∀ b, factor b ≠ i → factor b ≠ j → l (x * R.lead b) = 0 := by
      intro b hi hj
      by_contra h
      rw [h₃] at h
      have : factor b ∈ I := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, rfl, h⟩
      have := hIJ this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim hi hj
    -- the elements of `L` in the other factors
    let e : Matrix Ω Ω ℝ := 1 - blk R.fac i - blk R.fac j
    have h₅ : ∀ Y ∈ R.L, l (x * (e * Y)) = 0 := by
      intro Y hY
      refine R.L_induction (p := fun Y ↦ l (x * (e * Y)) = 0) (fun b ↦ ?_) (by simp)
        (fun Y Y' h h' ↦ by rw [mul_add, mul_add, map_add, h, h', add_zero])
        (fun r Y h ↦ by rw [mul_smul_comm, mul_smul_comm, map_smul, h, smul_zero]) hY
      have h₆ : e * R.lead b = R.lead b - (if factor b = i then R.lead b else 0) -
          (if factor b = j then R.lead b else 0) := by
        simp only [e, sub_mul, one_mul]
        rw [Rep.lead, R.blk_mul, R.blk_mul]
      rw [h₆]
      by_cases hi : factor b = i
      · have : factor b ≠ j := hi ▸ hij
        simp [hi, hij]
      · by_cases hj : factor b = j
        · simp [hj, hij.symm]
        · simpa [hi, hj] using h₄ b hi hj
    let X : Matrix Ω Ω ℝ := x * degM R.deg * uinv c x - degM R.deg
    have hX : X ∈ R.L := hg.deriv
    obtain ⟨v, hv, hvi, hvj⟩ := R.pairs X hX i j hij
    -- `v` is a combination of the leading parts of the basis
    have hvs : v ∈ Submodule.span ℝ (Set.range B.v) := by
      refine Submodule.span_le.2 ?_ hv
      rintro _ ⟨k, hk, s, hs, hsk, rfl⟩
      obtain ⟨m, -, hm⟩ := B.lattice k s hk hs hsk
      rw [SetLike.mem_coe, hm]
      exact sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hvL : v ∈ R.L := by
      refine Submodule.span_le.2 ?_ hvs
      rintro _ ⟨a, rfl⟩
      exact B.v_mem_L a
    have hvx : ∀ v ∈ Submodule.span ℝ (Set.range B.v), l (v * x) = 0 := by
      intro v hvs
      induction hvs using Submodule.span_induction with
      | mem v hv => obtain ⟨a, rfl⟩ := hv; exact h₂ a
      | zero => simp
      | add v v' _ _ h h' => rw [add_mul, map_add, h, h', add_zero]
      | smul r v _ h => rw [smul_mul_assoc, map_smul, h, smul_zero]
    -- the rest of `X` lies in the other factors
    have hrest : l ((X - v) * x) = 0 := by
      have hY := hg.conj_inv (sub_mem hX hvL)
      have he : e * (uinv c x * (X - v) * x) = uinv c x * (X - v) * x := by
        have hb : ∀ k, blk R.fac k * X = blk R.fac k * v →
            blk R.fac k * (uinv c x * (X - v) * x) = 0 := fun k hk ↦ by
          rw [← mul_assoc, ← mul_assoc, ← (hg.inv.block k).eq, mul_assoc (uinv c x), mul_sub, hk,
            sub_self, mul_zero, zero_mul]
        simp only [e, sub_mul, one_mul]
        rw [hb i hvi.symm, hb j hvj.symm, sub_zero, sub_zero]
      have := h₅ _ hY
      rwa [he, ← mul_assoc, ← mul_assoc, R.mul_uinv hx, one_mul] at this
    have hXx : X * x = w * degM R.deg - degM R.deg * w := by
      simp only [X]
      rw [sub_mul, mul_assoc (x * _), R.uinv_mul hx, mul_one]
      simp only [x]; noncomm_ring
    have hXxe : ∀ u u', (X * x) u u' = ((R.deg u' : ℝ) - R.deg u) * w u u' := fun u u' ↦ by
      rw [hXx, Matrix.sub_apply, degM, mul_diagonal, diagonal_mul]; ring
    have hw1 := (B.mem_W.1 hw).1
    -- `X * x` lies in `W`
    have hXW : X * x ∈ B.W := by
      rw [B.mem_W]
      refine ⟨fun u u' h ↦ by rw [hXxe, hw1 u u' h, mul_zero], fun a ↦ ?_⟩
      have : comp R.deg (B.d a) (X * x) = (B.d a : ℝ) • comp R.deg (B.d a) w := by
        ext u u'
        rw [Matrix.smul_apply, comp_apply, comp_apply, hXxe]
        split_ifs with h
        · rw [h]; push_cast; rw [add_sub_cancel_left, smul_eq_mul]
        · simp
      rw [← B.φ_comp, this, map_smul, B.φ_comp, (B.mem_W.1 hw).2, smul_zero]
    have hzero : dot w (X * x) = 0 := by
      rw [← h₁ _ hXW, show X * x = v * x + (X - v) * x by noncomm_ring, map_add, hvx v hvs, hrest,
        add_zero]
    have hnonneg : ∀ u u', 0 ≤ w u u' * (X * x) u u' := fun u u' ↦ by
      rw [hXxe]
      by_cases h : R.deg u' < R.deg u + 1
      · rw [hw1 u u' h]; simp
      · have : (R.deg u : ℝ) ≤ R.deg u' := by exact_mod_cast (by omega : R.deg u ≤ R.deg u')
        nlinarith [mul_nonneg (sub_nonneg.2 this) (mul_self_nonneg (w u u'))]
    refine h0 ?_
    ext u u'
    have h₆ := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun u' _ ↦ hnonneg u u').1 hzero u (Finset.mem_univ u)
    have h₇ := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦ hnonneg u u').1 h₆ u'
      (Finset.mem_univ u')
    by_cases h : R.deg u' < R.deg u + 1
    · exact hw1 u u' h
    · rw [hXxe] at h₇
      have : ((R.deg u' : ℝ) - R.deg u) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast (by omega : R.deg u' ≠ R.deg u)
      simpa [this] using h₇
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.1 hI
  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  obtain ⟨a, rfl, ha⟩ := hi
  obtain ⟨b, rfl, hb⟩ := hj
  obtain ⟨d, rfl, hd⟩ := hk
  refine ⟨![a, b, d], ?_, ?_⟩
  · intro p q h
    fin_cases p <;> fin_cases q <;> simp_all
  · intro p
    fin_cases p <;> simpa

end Lifts

end Derivative

end DehnSPF
