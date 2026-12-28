module

public import DehnSPF.Good

/-!
# Bounded heights

Elements of `D` whose coordinate in `W` is bounded lie in finitely many cosets of `S`.
-/

@[expose] public section

namespace DehnSPF

open Matrix

variable {D : Type*} [Group D] {S : Subgroup D} {Λ : Type*} {n : ℕ} {el : Λ → D}
    {factor : Λ → Fin n} {weight : Λ → ℕ} {c : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

namespace Lifts

variable {R : Rep S el factor weight c Ω} {α : Type} [Fintype α] [DecidableEq α] (B : Lifts R α)

lemma φ_sig_sub {j : ℕ} {t t' : α → ℝ} (h : ∀ a, B.d a < j → t a = t' a) {a : α}
    (ha : B.d a = j) : B.φ a (B.sig 1 t - B.sig 1 t') = t a - t' a := by
  obtain ⟨-, -, h₁⟩ := B.sig_sub 1 h
  have := B.φ_eq_zero (a := a) (by omega) h₁
  rwa [map_sub, B.φ_sum a fun a ↦ t a - t' a, sub_eq_zero] at this

lemma eq_of_sig_sub_mem {j : ℕ} {t t' : α → ℝ} (h : B.sig 1 t - B.sig 1 t' ∈ fil R.deg j) (a : α)
    (ha : B.d a < j) : t a = t' a := by
  have key : ∀ t : α → ℝ, (∑ a, t a • B.v a) ∈ fil R.deg 1 ∧
      B.Phi 1 (∑ a, t a • B.v a) = B.sig 1 t := fun t ↦ by
    refine ⟨sum_mem fun a _ ↦ Submodule.smul_mem _ _ (B.v_mem_one a), ?_⟩
    simp only [Phi, φ_sum, pW_apply]
    simp
  have h₁ := (B.tri_Phi 1).injective (key t).1 (key t').1 (by rwa [(key t).2, (key t').2])
  have := B.φ_eq_zero ha h₁
  rwa [map_sub, φ_sum, φ_sum, sub_eq_zero] at this

/-- Up to `S`, all coordinates except those in `W` lie between `0` and `1`. -/
lemma exists_reduced (g : D) : ∃ s ∈ S, ∃ t : α → ℝ, (∀ a, 0 ≤ t a ∧ t a ≤ 1) ∧
    R.ρ (s⁻¹ * g) = B.sig 1 t * (1 + B.P 1 (R.ρ g)) := by
  have key : ∀ j, ∃ s ∈ S, ∃ t : α → ℝ, (∀ a, B.d a < j → 0 ≤ t a ∧ t a ≤ 1) ∧
      R.ρ (s⁻¹ * g) = B.sig 1 t * (1 + B.P 1 (R.ρ g)) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨t, h⟩ := B.exists_eq 1 (R.unip g)
      exact ⟨1, S.one_mem, t, fun a h ↦ absurd h (Nat.not_lt_zero _), by simpa using h⟩
    | succ j ih =>
      obtain ⟨s, hs, t, ht, h⟩ := ih
      let m : α → ℤ := fun a ↦ if B.d a = j then ⌊t a⌋ else 0
      obtain ⟨q, hq, hqm⟩ := B.sig_int m
      obtain ⟨m', hm'⟩ := B.exists_int (S.inv_mem hq)
      obtain ⟨t', ht'⟩ := B.sig_mul_sig (fun a ↦ (m' a : ℝ)) t
      rw [← hm'] at ht'
      have e : B.sig 1 t = R.ρ q * B.sig 1 t' := by
        rw [← ht', ← mul_assoc, R.ρ_mul_inv, one_mul]
      have hm0 : ∀ a, B.d a < j → (m a : ℝ) = (0 : α → ℝ) a := fun a ha ↦ by
        simp [m, show B.d a ≠ j by omega]
      have h₁ : R.ρ q - 1 ∈ fil R.deg j := by
        have := (B.sig_sub 1 hm0).2.1
        rwa [sig_zero, hqm] at this
      have e' : B.sig 1 t - B.sig 1 t' = (R.ρ q - 1) + (R.ρ q - 1) * (B.sig 1 t' - 1) := by
        rw [e]; noncomm_ring
      have h₂ := mul_mem_fil h₁ (B.sig_unip 1 t')
      have h₃ : B.sig 1 t - B.sig 1 t' ∈ fil R.deg j := by
        rw [e']; exact add_mem h₁ (fil_anti (Nat.le_succ j) h₂)
      have h₄ := B.eq_of_sig_sub_mem h₃
      refine ⟨s * q, S.mul_mem hs hq, t', fun a ha ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
        · rw [← h₄ a ha]; exact ht a ha
        · have h₅ := B.φ_sig_sub h₄ ha
          have h₆ := B.φ_sig_sub hm0 ha
          rw [sig_zero, hqm] at h₆
          rw [e', map_add, h₆, B.φ_eq_zero (by omega) h₂] at h₅
          have h₇ : (m a : ℝ) = ⌊t a⌋ := by simp [m, ha]
          have h₈ : t' a = Int.fract (t a) := by
            rw [h₇] at h₅
            simp only [Pi.zero_apply] at h₅
            rw [Int.fract]; linarith
          rw [h₈]
          exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · rw [_root_.mul_inv_rev, mul_assoc, map_mul, h, ← mul_assoc, ht']
  obtain ⟨s, hs, t, ht, h⟩ := key (c + 1)
  refine ⟨s, hs, t, fun a ↦ ?_, h⟩
  by_cases ha : B.d a < c + 1
  · exact ht a ha
  · -- there are no coordinates in degrees above `c`
    exfalso
    have h₁ := B.φ_v a a
    rw [eq_zero_of_mem_fil R.deg_le (by omega) (B.v_mem a)] at h₁
    simp at h₁

lemma finite_cosets (K : ℝ) : ∃ T : Set D, T.Finite ∧
    ∀ g, (∀ u w, |B.P 1 (R.ρ g) u w| ≤ K) → ∃ t ∈ T, ∃ s ∈ S, g = s * t := by
  classical
  -- a bounded set of matrices
  let f : (α → ℝ) × (Ω × Ω → ℝ) → (Ω × Ω → ℝ) := fun p x ↦
    (B.sig 1 p.1 * (1 + of fun u w ↦ p.2 (u, w))) x.1 x.2
  let J : Matrix Ω Ω ℝ ≃ₗ[ℝ] (Ω × Ω → ℝ) := (LinearEquiv.curry ℝ ℝ Ω Ω).symm
  have hf : IsPoly f := by
    have h₁ : IsPoly fun p : (α → ℝ) × (Ω × Ω → ℝ) ↦ B.sig 1 p.1 * (1 + J.symm p.2) :=
      (B.isPoly_sig (.const 1) fun a ↦
        (IsPoly.linear (LinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a)).comp .fst).mul
        ((IsPoly.const 1).add ((IsPoly.linear J.symm.toLinearMap).comp .snd))
    exact (IsPoly.linear J.toLinearMap).comp h₁
  have hcomp : IsCompact ((Set.univ.pi fun _ : α ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Ω × Ω ↦ Set.Icc (-K) K)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨M, hM⟩ := (hcomp.image (hf.contDiff (k := 0)).continuous).isBounded.exists_norm_le
  obtain ⟨q, hq, hint⟩ := R.integral
  -- finitely many images
  let F : Set D := {g | ∀ u w, |R.ρ g u w| ≤ M}
  have hF : (R.ρ '' F).Finite := by
    choose z hz using hint
    have h₁ : ((fun g ↦ (fun x : Ω × Ω ↦ z g x.1 x.2)) '' F).Finite := by
      refine (Set.Finite.pi' fun _ : Ω × Ω ↦ Set.finite_Icc (-⌈|q| * M⌉) ⌈|q| * M⌉).subset ?_
      rintro _ ⟨g, hg, rfl⟩ x
      have h₂ : |(z g x.1 x.2 : ℝ)| ≤ ⌈|q| * M⌉ := by
        rw [← hz, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hg _ _) (abs_nonneg q)).trans (Int.le_ceil _)
      exact ⟨by exact_mod_cast (abs_le.1 h₂).1, by exact_mod_cast (abs_le.1 h₂).2⟩
    refine (h₁.image fun m ↦ of fun u w ↦ q⁻¹ * (m (u, w) : ℝ)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
    ext u w
    simp only [of_apply]
    rw [← hz, inv_mul_cancel_left₀ hq]
  -- representatives of the cosets in the kernel
  have hidx : ((S ⊓ R.ρ.ker).subgroupOf R.ρ.ker).FiniteIndex := ⟨R.index⟩
  let ker := R.ρ.ker
  let T₁ : Set D := Set.range fun x : ker ⧸ (S ⊓ ker).subgroupOf ker ↦ ((x.out : ker) : D)⁻¹
  have hT₁ : T₁.Finite := Set.finite_range _
  let rep : Matrix Ω Ω ℝ → D := Function.invFun R.ρ
  refine ⟨Set.image2 (· * ·) T₁ (rep '' (R.ρ '' F)), hT₁.image2 _ (hF.image _), fun g hg ↦ ?_⟩
  obtain ⟨s, hs, t, ht, h⟩ := B.exists_reduced g
  have hgF : s⁻¹ * g ∈ F := by
    intro u w
    have h₁ := hM _ ⟨(t, fun x ↦ B.P 1 (R.ρ g) x.1 x.2), ⟨fun a _ ↦ ht a,
      fun x _ ↦ abs_le.1 (hg _ _)⟩, rfl⟩
    have h₂ := (norm_le_pi_norm _ (u, w)).trans h₁
    rw [h]
    exact h₂
  let r := rep (R.ρ (s⁻¹ * g))
  have hr : R.ρ r = R.ρ (s⁻¹ * g) := Function.invFun_eq ⟨_, rfl⟩
  have hk : (s⁻¹ * g * r⁻¹)⁻¹ ∈ ker := by
    refine ker.inv_mem ?_
    rw [MonoidHom.mem_ker, map_mul, ← hr, ← map_mul, mul_inv_cancel, map_one]
  let k : ker := ⟨_, hk⟩
  let x : ker ⧸ (S ⊓ ker).subgroupOf ker := k
  have hx : k⁻¹ * x.out ∈ (S ⊓ ker).subgroupOf ker :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' x).symm
  have hx' : s⁻¹ * g * r⁻¹ * (x.out : ker) ∈ S := by
    have := (Subgroup.mem_subgroupOf.1 hx).1
    simpa [k] using this
  refine ⟨_, ⟨_, ⟨x, rfl⟩, r, ⟨_, ⟨_, hgF, rfl⟩, rfl⟩, rfl⟩, _, S.mul_mem hs hx', ?_⟩
  group

end Lifts

end DehnSPF
