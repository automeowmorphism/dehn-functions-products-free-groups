module

public import DehnSPF.Bounded
public import DehnSPF.Descent
public import DehnSPF.HeightModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The height model of a graded representation

The height of `g` is the coordinate of its image in `W`. The labels act by flows, which are
polynomial at all scales.
-/

@[expose] public section

namespace DehnSPF

open Matrix

set_option linter.unusedSectionVars false

variable {D : Type*} [Group D] {S : Subgroup D} {Λ : Type*} {n : ℕ} {el : Λ → D}
    {factor : Λ → Fin n} {weight : Λ → ℕ} {c : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

variable (Ω) in
/-- Matrices as vectors in Euclidean space. -/
noncomputable def toE : Matrix Ω Ω ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Ω × Ω) :=
  (LinearEquiv.curry ℝ ℝ Ω Ω).symm.trans (WithLp.linearEquiv 2 ℝ (Ω × Ω → ℝ)).symm

@[simp] lemma toE_apply (x : Matrix Ω Ω ℝ) (p : Ω × Ω) : toE Ω x p = x p.1 p.2 := rfl

lemma inner_toE (x y : Matrix Ω Ω ℝ) : inner ℝ (toE Ω x) (toE Ω y) = dot x y := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp [mul_comm]

lemma norm_toE_le (x : Matrix Ω Ω ℝ) {K : ℝ} (hK : 0 ≤ K) (y : Matrix Ω Ω ℝ)
    (h : ∀ u w, |x u w| ≤ K * |y u w|) : ‖toE Ω x‖ ≤ K * ‖toE Ω y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2

namespace Lifts

variable {R : Rep S el factor weight c Ω} {α : Type} [Fintype α] [DecidableEq α] (B : Lifts R α)

/-- The space of heights. -/
noncomputable def H : Submodule ℝ (EuclideanSpace ℝ (Ω × Ω)) := B.W.map (toE Ω).toLinearMap

/-- The matrix of a point. -/
noncomputable def mat : B.H →ₗ[ℝ] Matrix Ω Ω ℝ := (toE Ω).symm.toLinearMap.comp B.H.subtype

lemma mat_mem (w : B.H) : B.mat w ∈ B.W := by
  obtain ⟨_, x, hx, rfl⟩ := w
  change (toE Ω).symm (toE Ω x) ∈ B.W
  rwa [LinearEquiv.symm_apply_apply]

/-- The projection of all matrices to the space of heights. -/
noncomputable def pt : Matrix Ω Ω ℝ →ₗ[ℝ] B.H :=
  ((toE Ω).toLinearMap.comp (B.pW.comp (dilUp R.deg 1 1))).codRestrict B.H
    fun x ↦ ⟨_, B.pW_mem (dilUp_mem 1 1 x), rfl⟩

lemma mat_pt {x : Matrix Ω Ω ℝ} (hx : x ∈ B.W) : B.mat (B.pt x) = x := by
  have h : dilUp R.deg 1 1 x = x := by
    have := pow_smul_dilUp 1 (B.mem_W.1 hx).1
    rwa [one_pow, one_smul, dilM_one_left] at this
  change (toE Ω).symm (toE Ω (B.pW (dilUp R.deg 1 1 x))) = x
  rw [LinearEquiv.symm_apply_apply, h, B.pW_of_mem hx]

lemma mat_injective : Function.Injective B.mat := fun _ _ h ↦
  Subtype.ext ((toE Ω).symm.injective h)

lemma coe_eq (w : B.H) : (w : EuclideanSpace ℝ (Ω × Ω)) = toE Ω (B.mat w) :=
  ((toE Ω).apply_symm_apply _).symm

lemma unip_mat (w : B.H) : (1 + B.mat w) - 1 ∈ fil R.deg 1 := B.one_add_mem (B.mat_mem w)

lemma pt_P (z : ℝ) {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) :
    B.mat (B.pt (B.P z x)) = B.P z x := B.mat_pt (B.P_mem z hx)

/-- The logarithm of a label. -/
noncomputable def logEl (R : Rep S el factor weight c Ω) (b : Λ) : Matrix Ω Ω ℝ :=
  (exists_ex_eq R.deg_le R.c_pos (R.weight_pos b) (R.el_mem b)).choose

lemma logEl_mem (b : Λ) : logEl R b ∈ fil R.deg (weight b) :=
  (exists_ex_eq R.deg_le R.c_pos (R.weight_pos b) (R.el_mem b)).choose_spec.1

lemma ex_logEl (b : Λ) : ex c (logEl R b) = R.ρ (el b) :=
  (exists_ex_eq R.deg_le R.c_pos (R.weight_pos b) (R.el_mem b)).choose_spec.2

lemma comp_logEl (b : Λ) : comp R.deg (weight b) (logEl R b) = R.lead b := by
  refine (comp_congr ?_).symm
  rw [← ex_logEl]
  exact ex_sub_sub_mem R.c_pos (R.weight_pos b) (logEl_mem b)

/-- The real power of a label at scale `z`. -/
noncomputable def pw (R : Rep S el factor weight c Ω) (b : Λ) (z t : ℝ) : Matrix Ω Ω ℝ :=
  ex c (t • dilUp R.deg (weight b) z (logEl R b))

lemma smul_log_mem (b : Λ) (z t : ℝ) :
    t • dilUp R.deg (weight b) z (logEl R b) ∈ fil R.deg 1 :=
  Submodule.smul_mem _ _ (fil_anti (R.weight_pos b) (dilUp_mem _ _ _))

lemma pw_unip (b : Λ) (z t : ℝ) : pw R b z t - 1 ∈ fil R.deg 1 := ex_sub_mem (smul_log_mem b z t)

lemma pw_add (b : Λ) (z s t : ℝ) : pw R b z (s + t) = pw R b z s * pw R b z t :=
  ex_add_smul R.deg_le (fil_anti (R.weight_pos b) (dilUp_mem _ _ _)) s t

lemma pw_int (b : Λ) (z : ℝ) (k : ℤ) :
    pw R b z (k * z ^ weight b) = dilM R.deg z (R.ρ (el b ^ k)) := by
  have hY := fil_anti (R.weight_pos b) (logEl_mem (R := R) b)
  have h : ex c ((k : ℝ) • logEl R b) = R.ρ (el b ^ k) := by
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [Int.cast_natCast, ex_nat_smul R.deg_le hY, ex_logEl, zpow_natCast, map_pow]
    · have h₁ := ex_mul_neg R.deg_le (Submodule.smul_mem _ (m : ℝ) hY)
      have h₂ := R.ρ_inv_mul (el b ^ m)
      rw [ex_nat_smul R.deg_le hY, ex_logEl, ← map_pow] at h₁
      rw [Int.cast_neg, Int.cast_natCast, neg_smul, _root_.zpow_neg, zpow_natCast]
      exact (left_inv_eq_right_inv h₂ h₁).symm
  rw [← h, ex_dilM z (Submodule.smul_mem _ _ hY), pw, map_smul,
    ← pow_smul_dilUp z (logEl_mem b), smul_smul]

lemma isPoly_pw {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Λ) {z t : E → ℝ} (hz : IsPoly z)
    (ht : IsPoly t) : IsPoly fun p ↦ pw R b (z p) (t p) :=
  isPoly_ex (ht.smul ((isPoly_dilUp _ _).comp hz))

/-- The flow of a label at scale `z`. -/
noncomputable def flow (b : Λ) (z t : ℝ) (w : B.H) : B.H :=
  B.pt (B.P z ((1 + B.mat w) * pw R b z t))

lemma isPoly_flow (b : Λ) : IsPoly fun p : ℝ × ℝ × B.H ↦ B.flow b p.1 p.2.1 p.2.2 :=
  (IsPoly.linear B.pt).comp (B.isPoly_P .fst (((IsPoly.const 1).add
    ((IsPoly.linear B.mat).comp (IsPoly.snd.comp .snd))).mul
      (isPoly_pw b .fst (IsPoly.fst.comp .snd))))

/-- The velocity of the flow. -/
noncomputable def vel (b : Λ) (z : ℝ) (w : B.H) : B.H := deriv (fun t ↦ B.flow b z t w) 0

lemma mat_flow (b : Λ) (z t : ℝ) (w : B.H) :
    B.mat (B.flow b z t w) = B.P z ((1 + B.mat w) * pw R b z t) :=
  B.pt_P z (mul_unip (B.unip_mat w) (pw_unip b z t))

lemma flow_zero (b : Λ) (z : ℝ) (w : B.H) : B.flow b z 0 w = w := by
  apply B.mat_injective
  rw [mat_flow, pw, zero_smul, ex_zero, mul_one, B.P_one_add z (B.mat_mem w)]

lemma P_mul_right {z : ℝ} (hz : z ≠ 0) {x y : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1)
    (hy : y - 1 ∈ fil R.deg 1) : B.P z ((1 + B.P z x) * y) = B.P z (x * y) := by
  obtain ⟨t, h⟩ := B.exists_eq z hx
  conv_rhs => rw [h, mul_assoc]
  rw [B.P_sig_mul_left hz t (mul_unip (B.one_add_mem (B.P_mem z hx)) hy)]

lemma flow_add (b : Λ) {z : ℝ} (hz : z ≠ 0) (s t : ℝ) (w : B.H) :
    B.flow b z (s + t) w = B.flow b z t (B.flow b z s w) := by
  apply B.mat_injective
  rw [mat_flow, mat_flow, mat_flow, B.P_mul_right hz (mul_unip (B.unip_mat w) (pw_unip b z s))
    (pw_unip b z t), pw_add, mul_assoc]

lemma differentiable_flow (b : Λ) (z : ℝ) (w : B.H) : Differentiable ℝ fun t ↦ B.flow b z t w := by
  have h : ContDiff ℝ 1 fun p : ℝ × ℝ × B.H ↦ B.flow b p.1 p.2.1 p.2.2 :=
    (B.isPoly_flow b).contDiff
  have h' : ContDiff ℝ 1 fun t : ℝ ↦ ((z, t, w) : ℝ × ℝ × B.H) := by fun_prop
  exact (h.comp h').differentiable one_ne_zero

lemma hasDerivAt_flow (b : Λ) {z : ℝ} (hz : z ≠ 0) (t : ℝ) (w : B.H) :
    HasDerivAt (fun t ↦ B.flow b z t w) (B.vel b z (B.flow b z t w)) t := by
  have h₁ : HasDerivAt (fun s ↦ B.flow b z s (B.flow b z t w)) (B.vel b z (B.flow b z t w)) 0 :=
    (B.differentiable_flow b z _ 0).hasDerivAt
  have h₂ : (fun s ↦ B.flow b z s w) = fun s ↦ B.flow b z (s - t) (B.flow b z t w) := by
    ext1 s
    rw [← B.flow_add b hz, add_sub_cancel]
  rw [h₂]
  rw [← sub_self t] at h₁
  exact h₁.comp_sub_const t t

lemma continuous_vel (b : Λ) : Continuous fun p : ℝ × B.H ↦ B.vel b p.1 p.2 := by
  let f : ℝ × ℝ × B.H → B.H := fun p ↦ B.flow b p.1 p.2.1 p.2.2
  have hf : ContDiff ℝ 1 f := (B.isPoly_flow b).contDiff
  have h : (fun p : ℝ × B.H ↦ B.vel b p.1 p.2) =
      fun p ↦ fderiv ℝ f (p.1, 0, p.2) (0, 1, 0) := by
    ext1 p
    have h₁ : HasDerivAt (fun t : ℝ ↦ (p.1, t, p.2)) (0, 1, 0) (0 : ℝ) :=
      HasDerivAt.prodMk (hasDerivAt_const _ _)
        (HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _))
    exact (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₁).deriv
  rw [h]
  exact ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const

/-- The dilation of the space of heights. -/
noncomputable def dil (z : ℝ) (w : B.H) : B.H := B.pt (dilM R.deg z (B.mat w))

lemma mat_dil (z : ℝ) (w : B.H) : B.mat (B.dil z w) = dilM R.deg z (B.mat w) :=
  B.mat_pt (B.dilM_mem_W z (B.mat_mem w))

lemma norm_dil_le {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) (h : ∀ j, 1 ≤ j → j ≤ c → s ^ j ≤ K)
    (w : B.H) : ‖B.dil s w‖ ≤ K * ‖w‖ := by
  change ‖(B.dil s w : EuclideanSpace ℝ (Ω × Ω))‖ ≤ K * ‖(w : EuclideanSpace ℝ (Ω × Ω))‖
  rw [coe_eq, coe_eq, mat_dil]
  refine norm_toE_le _ hK _ fun u u' ↦ ?_
  rw [dilM_apply, abs_mul, abs_of_pos (pow_pos hs _)]
  by_cases hu : R.deg u' < R.deg u + 1
  · rw [(B.mem_W.1 (B.mat_mem w)).1 u u' hu]; simp
  · have := R.deg_le u'
    exact mul_le_mul_of_nonneg_right (h _ (by omega) (by omega)) (abs_nonneg _)

/-- The height. -/
noncomputable def height (g : D) : B.H := B.pt (B.P 1 (R.ρ g))

lemma mat_height (g : D) : B.mat (B.height g) = B.P 1 (R.ρ g) := B.pt_P 1 (R.unip g)

lemma mat_dil_height (z : ℝ) (g : D) :
    B.mat (B.dil z (B.height g)) = B.P z (dilM R.deg z (R.ρ g)) := by
  rw [mat_dil, mat_height, B.P_dilM z (R.unip g)]

lemma isClosed_good : IsClosed {w : B.H | R.Good (1 + B.mat w)} := by
  have hx : IsPoly fun w : B.H ↦ 1 + B.mat w := (IsPoly.const 1).add (.linear B.mat)
  -- membership in `L` is a closed condition
  have key : ∀ f : B.H → Matrix Ω Ω ℝ, IsPoly f → IsClosed {w | f w ∈ R.L} := by
    intro f hf
    let l := R.L.map (toE Ω).toLinearMap
    have h : {w | f w ∈ R.L} = (fun w ↦ toE Ω (f w)) ⁻¹' l := by
      ext w
      constructor
      · exact fun h ↦ ⟨_, h, rfl⟩
      · rintro ⟨y, hy, h⟩
        rwa [Set.mem_ofPred_eq, ← (toE Ω).injective h]
    rw [h]
    exact (Submodule.isClosed_of_finiteDimensional l).preimage
      (((IsPoly.linear (toE Ω).toLinearMap).comp hf).contDiff (k := 0)).continuous
  have h0 : ∀ f : B.H → Matrix Ω Ω ℝ, IsPoly f → IsClosed {w | f w = 0} := by
    intro f hf
    have h : {w | f w = 0} = (fun w ↦ toE Ω (f w)) ⁻¹' {0} := by
      ext w; simp
    rw [h]
    exact isClosed_singleton.preimage
      (((IsPoly.linear (toE Ω).toLinearMap).comp hf).contDiff (k := 0)).continuous
  have h : {w : B.H | R.Good (1 + B.mat w)} =
      (⋂ k, {w : B.H | (1 + B.mat w) * blk R.fac k - blk R.fac k * (1 + B.mat w) = 0}) ∩
      ((⋂ Y : R.L, {w : B.H | (1 + B.mat w) * (Y : Matrix Ω Ω ℝ) * uinv c (1 + B.mat w) ∈ R.L}) ∩
        {w | (1 + B.mat w) * degM R.deg * uinv c (1 + B.mat w) - degM R.deg ∈ R.L}) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, sub_eq_zero]
    exact ⟨fun h ↦ ⟨h.block, fun Y ↦ h.conj Y Y.2, h.deriv⟩,
      fun h ↦ ⟨B.unip_mat w, h.1, fun Y hY ↦ h.2.1 ⟨Y, hY⟩, h.2.2⟩⟩
  rw [h]
  exact (isClosed_iInter fun k ↦ h0 _ ((hx.mul (.const _)).sub ((IsPoly.const _).mul hx))).inter
    ((isClosed_iInter fun Y ↦ key _ ((hx.mul (.const _)).mul (isPoly_uinv hx))).inter
      (key _ (((hx.mul (.const _)).mul (isPoly_uinv hx)).sub (.const _))))

/-- The height model. -/
noncomputable def model (hn : 2 ≤ n)
    (hcomm : ∀ a b : Λ, factor a ≠ factor b → Commute (el a) (el b))
    (hgen : ∀ g : D, ∃ w : List (Letter Λ), (∀ x ∈ w, x.IsBasic weight) ∧ pathVal el w = g)
    (hfill : ∀ w : List (Letter Λ), (∀ x ∈ w, x.IsBasic weight) → pathVal el w = 1 →
      Homot el (fun v x y ↦ factor x.label ≠ factor y.label ∧ x.IsBasic weight ∧ y.IsBasic weight ∧
        ∃ w', w'.length ≤ w.length ∧ (∀ x ∈ w', x.IsBasic weight) ∧ pathVal el w' = v)
        (w.length ^ 2) 1 w []) :
    HeightModel S Λ (Fin n) B.H where
  el := el
  factor := factor
  weight := weight
  weight_pos := R.weight_pos
  commute := hcomm
  gen := hgen
  fill := hfill
  dil := B.dil
  dil_one w := B.mat_injective (by rw [mat_dil, dilM_one_left])
  dil_dil s t w _ _ := B.mat_injective (by rw [mat_dil, mat_dil, mat_dil, dilM_dilM])
  norm_dil_le s w hs hs1 := B.norm_dil_le hs hs.le
    (fun j hj _ ↦ by simpa using pow_le_pow_of_le_one hs.le hs1 hj) w
  c := c
  norm_dil_le_pow s w hs := B.norm_dil_le (by linarith) (by positivity)
    (fun j _ hj ↦ pow_le_pow_right₀ hs hj) w
  height := B.height
  height_one := B.mat_injective (by
    rw [mat_height, map_one, map_zero]
    simpa using B.P_one_add 1 (zero_mem _))
  height_mul s g hs := B.mat_injective (by
    rw [mat_height, mat_height, map_mul, B.P_ρ_mul hs (R.unip g)])
  finite_cosets K := by
    obtain ⟨T, hT, h⟩ := B.finite_cosets K
    refine ⟨T, hT, fun g hg ↦ h g fun u w ↦ ?_⟩
    rw [← mat_height]
    refine le_trans ?_ hg
    change _ ≤ ‖(B.height g : EuclideanSpace ℝ (Ω × Ω))‖
    rw [coe_eq]
    exact PiLp.norm_apply_le (toE Ω (B.mat (B.height g))) (u, w)
  flow := B.flow
  vel := B.vel
  flow_zero := B.flow_zero
  continuous_flow b := ((B.isPoly_flow b).contDiff (k := 0)).continuous
  continuous_vel := B.continuous_vel
  hasDerivAt_flow b z t w hz _ := B.hasDerivAt_flow b hz.ne' t w
  height_pow r g b k hr := B.mat_injective (by
    have hr0 : r⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    have hd : ∀ g, dilM R.deg r⁻¹ (R.ρ g) - 1 ∈ fil R.deg 1 := fun g ↦ by
      have := dilM_mem r⁻¹ (R.unip g)
      rwa [map_sub, dilM_one] at this
    have e : (k : ℝ) / r ^ weight b = k * r⁻¹ ^ weight b := by rw [inv_pow, div_eq_mul_inv]
    rw [mat_dil_height, mat_flow, mat_dil_height, e, B.P_mul_right hr0 (hd g) (pw_unip _ _ _),
      pw_int, map_mul, dilM_mul _ (R.ρ_mem _) (R.ρ_mem _)])
  range := {w | R.Good (1 + B.mat w)}
  isClosed_range := B.isClosed_good
  mem_range r g hr := by
    have hr0 : r⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    change R.Good (1 + B.mat _)
    rw [mat_dil_height]
    exact B.good_P hr0 ((R.good_ρ g).dilM hr0)
  descent w hw h0 := by
    have h0' : B.mat w ≠ 0 := fun h ↦ h0 (B.mat_injective (by rw [h, map_zero]))
    have hr : ∀ b, HasDerivAt (fun t : ℝ ↦ dot (B.mat w)
        (B.P 0 ((1 + B.mat w) * ex c (t • R.lead b)))) (inner ℝ w (B.vel b 0 w)) 0 := by
      intro b
      have h₁ : HasDerivAt (fun t ↦ B.flow b 0 t w) (B.vel b 0 w) 0 :=
        (B.differentiable_flow b 0 w 0).hasDerivAt
      have h₂ := ((innerSL ℝ w).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h₁
      refine HasDerivAt.congr_deriv ?_ (show innerSL ℝ w (B.vel b 0 w) = _ from rfl)
      convert h₂ using 1
      ext1 t
      change _ = inner ℝ w (B.flow b 0 t w)
      rw [Submodule.coe_inner, coe_eq, coe_eq, inner_toE, mat_flow, pw, dilUp_zero, comp_logEl]
    obtain ⟨a, ha, h⟩ := B.exists_three hn (B.mat_mem w) h0' hw _ hr
    have he : ∀ i, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (e : ℝ) * inner ℝ w (B.vel (a i) 0 w) < 0 := by
      intro i
      rcases lt_or_gt_of_ne (h i) with h | h
      · exact ⟨1, .inl rfl, by simpa using h⟩
      · exact ⟨-1, .inr rfl, by simpa using h⟩
    choose e he using he
    exact ⟨a, e, ha, he⟩

end Lifts

end DehnSPF
