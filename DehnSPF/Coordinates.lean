module

public import DehnSPF.Lifts

/-!
# Coordinates

Every matrix that is the identity up to higher degree is, in a unique way, a product of real powers
of the chosen elements of `S` and a matrix `1 + w`. The map to `w` is invariant under `S`. The same
holds at every scale `z`, polynomially in `z`.
-/

@[expose] public section

namespace DehnSPF

open Matrix

variable {D : Type*} [Group D] {S : Subgroup D} {Λ : Type*} {n : ℕ} {el : Λ → D}
    {factor : Λ → Fin n} {weight : Λ → ℕ} {c : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {R : Rep S el factor weight c Ω} {α : Type} [Fintype α] [DecidableEq α]

namespace Lifts

variable (B : Lifts R α)

/-- The leading part of a basis element. -/
def v (a : α) : Matrix Ω Ω ℝ := comp R.deg (B.d a) (B.Y a)

/-- The product of real powers of the basis elements, at scale `z`. -/
noncomputable def sig (z : ℝ) (t : α → ℝ) : Matrix Ω Ω ℝ :=
  ((Finset.univ : Finset α).toList.map fun a ↦ ex c (t a • dilUp R.deg (B.d a) z (B.Y a))).prod

/-- The projection to the complement of the leading parts. -/
def pW : Matrix Ω Ω ℝ →ₗ[ℝ] Matrix Ω Ω ℝ :=
  LinearMap.id - ∑ a, (B.φ a).smulRight (B.v a)

/-- The complement of the leading parts. -/
def W : Submodule ℝ (Matrix Ω Ω ℝ) := fil R.deg 1 ⊓ ⨅ a, LinearMap.ker (B.φ a)

/-- The coordinates at scale `z`. -/
noncomputable def Phi (z : ℝ) (u : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ :=
  B.sig z (fun a ↦ B.φ a u) * (1 + B.pW u)

/-- The part in `W` of the coordinates at scale `z`. -/
noncomputable def P (z : ℝ) (x : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ := B.pW (solve c (B.Phi z) x)

lemma pW_apply (u : Matrix Ω Ω ℝ) : B.pW u = u - ∑ a, B.φ a u • B.v a := by
  simp [pW]

lemma mem_W {w : Matrix Ω Ω ℝ} : w ∈ B.W ↔ w ∈ fil R.deg 1 ∧ ∀ a, B.φ a w = 0 := by
  simp [W, Submodule.mem_iInf]

lemma v_mem (a : α) : B.v a ∈ fil R.deg (B.d a) := comp_mem _ _

lemma v_mem_one (a : α) : B.v a ∈ fil R.deg 1 := fil_anti (B.d_pos a) (B.v_mem a)

lemma φ_v (a b : α) : B.φ a (B.v b) = if a = b then 1 else 0 := B.φ_Y a b

lemma φ_sum (a : α) (t : α → ℝ) : B.φ a (∑ b, t b • B.v b) = t a := by
  simp [φ_v]

lemma φ_eq_zero {a : α} {j : ℕ} (h : B.d a < j) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil R.deg j) :
    B.φ a x = 0 := by
  rw [← B.φ_comp, comp_eq_zero h hx, map_zero]

lemma pW_mem {u : Matrix Ω Ω ℝ} (hu : u ∈ fil R.deg 1) : B.pW u ∈ B.W := by
  rw [mem_W, pW_apply]
  refine ⟨sub_mem hu (sum_mem fun a _ ↦ Submodule.smul_mem _ _ (B.v_mem_one a)), fun a ↦ ?_⟩
  rw [map_sub, φ_sum, sub_self]

lemma pW_of_mem {w : Matrix Ω Ω ℝ} (hw : w ∈ B.W) : B.pW w = w := by
  simp [pW_apply, (B.mem_W.1 hw).2]

lemma pW_mem_fil {j : ℕ} {u : Matrix Ω Ω ℝ} (hu : u ∈ fil R.deg j) : B.pW u ∈ fil R.deg j := by
  rw [pW_apply]
  refine sub_mem hu (sum_mem fun a _ ↦ ?_)
  by_cases h : B.d a < j
  · rw [B.φ_eq_zero h hu, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (fil_anti (by omega) (B.v_mem a))

lemma smul_dilUp_mem (z t : ℝ) (a : α) :
    t • dilUp R.deg (B.d a) z (B.Y a) ∈ fil R.deg (B.d a) :=
  Submodule.smul_mem _ _ (dilUp_mem _ _ _)

lemma sig_sub (z : ℝ) {j : ℕ} {t t' : α → ℝ} (h : ∀ a, B.d a < j → t a = t' a) :
    B.sig z t - 1 ∈ fil R.deg 1 ∧ B.sig z t - B.sig z t' ∈ fil R.deg j ∧
      B.sig z t - B.sig z t' - ∑ a, (t a - t' a) • B.v a ∈ fil R.deg (j + 1) := by
  have h₀ : ∀ (t : α → ℝ) a, t a • dilUp R.deg (B.d a) z (B.Y a) ∈ fil R.deg 1 := fun t a ↦
    fil_anti (B.d_pos a) (B.smul_dilUp_mem z (t a) a)
  have h₁ : ∀ a, t a • dilUp R.deg (B.d a) z (B.Y a) - t' a • dilUp R.deg (B.d a) z (B.Y a) ∈
      fil R.deg j := fun a ↦ by
    by_cases ha : B.d a < j
    · rw [h a ha, sub_self]; exact zero_mem _
    · rw [← sub_smul]; exact fil_anti (by omega) (B.smul_dilUp_mem z _ a)
  have h₂ : ∀ a, ex c (t a • dilUp R.deg (B.d a) z (B.Y a)) -
      ex c (t' a • dilUp R.deg (B.d a) z (B.Y a)) - (t a - t' a) • B.v a ∈ fil R.deg (j + 1) := by
    intro a
    have h₃ := ex_sub_ex_mem R.c_pos (h₀ t a) (h₀ t' a) (h₁ a)
    have h₄ : (t a - t' a) • (dilUp R.deg (B.d a) z (B.Y a) - B.v a) ∈ fil R.deg (j + 1) := by
      by_cases ha : B.d a < j
      · rw [h a ha, sub_self, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (fil_anti (show j + 1 ≤ B.d a + 1 by omega) ?_)
        have := sub_comp_mem (dilUp_mem (deg := R.deg) (B.d a) z (B.Y a))
        rwa [comp_dilUp] at this
    convert add_mem h₃ h₄ using 1
    rw [smul_sub, sub_smul (t a), sub_smul (t a)]; abel
  have key := list_prod_sub_mem (Finset.univ : Finset α).toList (j := j)
    (f := fun a ↦ ex c (t a • dilUp R.deg (B.d a) z (B.Y a)))
    (f' := fun a ↦ ex c (t' a • dilUp R.deg (B.d a) z (B.Y a)))
    (fun a ↦ ex_sub_mem (h₀ t a)) (fun a ↦ ex_sub_mem (h₀ t' a)) fun a ↦ by
      have := add_mem (fil_anti (Nat.le_succ j) (ex_sub_ex_mem R.c_pos (h₀ t a) (h₀ t' a) (h₁ a)))
        (h₁ a)
      simpa using this
  refine ⟨key.1, key.2.1, ?_⟩
  have := add_mem key.2.2 (sum_mem (t := Finset.univ) fun a _ ↦ h₂ a)
  convert this using 1
  rw [Finset.sum_map_toList]
  simp only [sig, Finset.sum_sub_distrib]
  abel

lemma sig_unip (z : ℝ) (t : α → ℝ) : B.sig z t - 1 ∈ fil R.deg 1 :=
  (B.sig_sub z (j := 1) (t' := t) fun _ _ ↦ rfl).1

lemma one_add_mem {w : Matrix Ω Ω ℝ} (hw : w ∈ B.W) : (1 + w) - 1 ∈ fil R.deg 1 := by
  simpa using (B.mem_W.1 hw).1

lemma mul_unip {deg : Ω → ℕ} {x y : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil deg 1)
    (hy : y - 1 ∈ fil deg 1) : x * y - 1 ∈ fil deg 1 := by
  have := add_mem (add_mem (fil_anti (by omega) (mul_mem_fil hx hy)) hx) hy
  convert this using 1
  noncomm_ring

lemma tri_Phi (z : ℝ) : Tri R.deg (B.Phi z) := by
  refine ⟨fun u hu ↦ mul_unip (B.sig_unip z _) (B.one_add_mem (B.pW_mem hu)), ?_⟩
  intro j hj u hu u' hu' h
  have ht : ∀ a, B.d a < j → B.φ a u = B.φ a u' := fun a ha ↦ by
    rw [← sub_eq_zero, ← map_sub]; exact B.φ_eq_zero ha h
  obtain ⟨-, h₁, h₂⟩ := B.sig_sub z ht
  have h₃ : (1 + B.pW u) - (1 + B.pW u') ∈ fil R.deg j := by
    rw [add_sub_add_left_eq_sub, ← map_sub]; exact B.pW_mem_fil h
  have h₄ := mul_sub_mul_mem (B.sig_unip z fun a ↦ B.φ a u') (B.one_add_mem (B.pW_mem hu)) h₁ h₃
  convert add_mem h₄ h₂ using 1
  have : B.pW u - B.pW u' = u - u' - ∑ a, (B.φ a u - B.φ a u') • B.v a := by
    rw [← map_sub, pW_apply]; simp
  rw [add_sub_add_left_eq_sub, this]
  simp only [Phi]
  abel

/-- The coordinates of a product. -/
lemma P_sig_mul (z : ℝ) (t : α → ℝ) {w : Matrix Ω Ω ℝ} (hw : w ∈ B.W) :
    B.P z (B.sig z t * (1 + w)) = w := by
  let u := ∑ a, t a • B.v a + w
  have hu : u ∈ fil R.deg 1 := add_mem
    (sum_mem fun a _ ↦ Submodule.smul_mem _ _ (B.v_mem_one a)) (B.mem_W.1 hw).1
  have h₁ : ∀ a, B.φ a u = t a := fun a ↦ by
    rw [map_add, φ_sum, (B.mem_W.1 hw).2, add_zero]
  have h₂ : B.pW u = w := by simp [pW_apply, h₁, u]
  have h₃ : B.Phi z u = B.sig z t * (1 + w) := by simp only [Phi, h₁, h₂]
  rw [P, ← h₃, solve_apply R.deg_le (B.tri_Phi z) hu, h₂]

lemma P_mem (z : ℝ) {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) : B.P z x ∈ B.W :=
  B.pW_mem (solve_mem (B.tri_Phi z) hx)

lemma exists_eq (z : ℝ) {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) :
    ∃ t, x = B.sig z t * (1 + B.P z x) :=
  ⟨_, (apply_solve R.deg_le (B.tri_Phi z) hx).symm⟩

@[simp] lemma sig_zero (z : ℝ) : B.sig z 0 = 1 := by
  simp [sig]

lemma P_one_add (z : ℝ) {w : Matrix Ω Ω ℝ} (hw : w ∈ B.W) : B.P z (1 + w) = w := by
  simpa using B.P_sig_mul z 0 hw

/-! ### Integer points -/

lemma dilUp_one (a : α) : dilUp R.deg (B.d a) 1 (B.Y a) = B.Y a := by
  have := pow_smul_dilUp 1 (B.Y_mem a)
  rwa [one_pow, one_smul, dilM_one_left] at this

lemma Y_mem_one (a : α) : B.Y a ∈ fil R.deg 1 := fil_anti (B.d_pos a) (B.Y_mem a)

lemma ex_int (a : α) (m : ℤ) : ex c ((m : ℝ) • B.Y a) = R.ρ (B.s a ^ m) := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [Int.cast_natCast, ex_nat_smul R.deg_le (B.Y_mem_one a), B.ex_Y, zpow_natCast, map_pow]
  · have h₁ := ex_mul_neg R.deg_le (Submodule.smul_mem _ (k : ℝ) (B.Y_mem_one a))
    have h₂ := R.ρ_inv_mul (B.s a ^ k)
    rw [ex_nat_smul R.deg_le (B.Y_mem_one a), B.ex_Y, ← map_pow] at h₁
    rw [Int.cast_neg, Int.cast_natCast, neg_smul, _root_.zpow_neg, zpow_natCast]
    exact (left_inv_eq_right_inv h₂ h₁).symm

lemma sig_int (m : α → ℤ) : ∃ s ∈ S, B.sig 1 (fun a ↦ m a) = R.ρ s := by
  have : ∀ l : List α, ∃ s ∈ S,
      (l.map fun a ↦ ex c ((m a : ℝ) • dilUp R.deg (B.d a) 1 (B.Y a))).prod = R.ρ s := by
    intro l
    induction l with
    | nil => exact ⟨1, S.one_mem, by simp⟩
    | cons a l ih =>
      obtain ⟨s, hs, h⟩ := ih
      refine ⟨B.s a ^ m a * s, S.mul_mem (S.zpow_mem (B.s_mem a) _) hs, ?_⟩
      rw [List.map_cons, List.prod_cons, h, dilUp_one, ex_int, map_mul]
  exact this _

lemma exists_int {g : D} (hg : g ∈ S) : ∃ m : α → ℤ, R.ρ g = B.sig 1 fun a ↦ m a := by
  have key : ∀ j, ∃ m : α → ℤ, R.ρ g - B.sig 1 (fun a ↦ m a) ∈ fil R.deg (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, ?_⟩
      have := R.unip g
      convert this using 2
      exact (congrArg _ (funext fun _ ↦ Int.cast_zero)).trans (B.sig_zero 1)
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨h, hh, e⟩ := B.sig_int m
      rw [e] at hm
      have h₁ : R.ρ (h⁻¹ * g) - 1 = R.ρ h⁻¹ * (R.ρ g - R.ρ h) := by
        rw [mul_sub, R.ρ_inv_mul, map_mul]
      have h₂ : R.ρ (h⁻¹ * g) - 1 ∈ fil R.deg (j + 1) := by
        rw [h₁]; exact mul_mem_fil_left (R.ρ_mem _) hm
      obtain ⟨m', hm', h₃⟩ := B.lattice (j + 1) (h⁻¹ * g) (by omega)
        (S.mul_mem (S.inv_mem hh) hg) h₂
      refine ⟨fun a ↦ m a + m' a, ?_⟩
      obtain ⟨-, -, h₄⟩ := B.sig_sub 1 (j := j + 1) (t := fun a ↦ ((m a + m' a : ℤ) : ℝ))
        (t' := fun a ↦ (m a : ℝ)) fun a ha ↦ by simp [hm' a (by omega)]
      have h₅ := sub_comp_mem h₂
      have h₆ := mul_mem_fil (R.unip h) h₂
      rw [add_comm 1] at h₆
      convert add_mem (sub_mem h₅ h₄) h₆ using 1
      rw [h₃, e]
      have : R.ρ g = R.ρ h * R.ρ (h⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
      rw [this]
      simp only [Int.cast_add, add_sub_cancel_left, v]
      noncomm_ring
  obtain ⟨m, hm⟩ := key c
  exact ⟨m, sub_eq_zero.1 (eq_zero_of_mem_fil R.deg_le (Nat.lt_succ_self c) hm)⟩

/-! ### Polynomials -/

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma isPoly_sig {z : E → ℝ} {t : E → α → ℝ} (hz : IsPoly z) (ht : ∀ a, IsPoly fun x ↦ t x a) :
    IsPoly fun x ↦ B.sig (z x) (t x) :=
  .list_prod _ fun a ↦ isPoly_ex ((ht a).smul ((isPoly_dilUp _ _).comp hz))

lemma isPoly_P {z : E → ℝ} {x : E → Matrix Ω Ω ℝ} (hz : IsPoly z) (hx : IsPoly x) :
    IsPoly fun p ↦ B.P (z p) (x p) := by
  refine (IsPoly.linear B.pW).comp (isPoly_solve (f := fun p u ↦ B.Phi (z p) u) ?_ hx)
  exact (B.isPoly_sig (hz.comp .fst) fun a ↦ (IsPoly.linear (B.φ a)).comp .snd).mul
    ((IsPoly.const 1).add ((IsPoly.linear B.pW).comp .snd))

end

/-! ### Invariance -/

/-- The products of real powers form a group. -/
lemma sig_mul_sig (t t' : α → ℝ) : ∃ t'', B.sig 1 t * B.sig 1 t' = B.sig 1 t'' := by
  have hpoly : IsPoly fun x : α ⊕ α → ℝ ↦
      B.P 1 (B.sig 1 (fun a ↦ x (.inl a)) * B.sig 1 (fun a ↦ x (.inr a))) :=
    B.isPoly_P (.const 1) ((B.isPoly_sig (.const 1) fun a ↦
      .linear (LinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α ↦ ℝ) (.inl a))).mul
        (B.isPoly_sig (.const 1) fun a ↦
      .linear (LinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α ↦ ℝ) (.inr a))))
  have h0 := hpoly.eq_zero (fun m ↦ by
    obtain ⟨g, hg, h⟩ := B.sig_int fun a ↦ m (.inl a)
    obtain ⟨g', hg', h'⟩ := B.sig_int fun a ↦ m (.inr a)
    obtain ⟨m', h''⟩ := B.exists_int (S.mul_mem hg hg')
    simp only at h h' ⊢
    rw [h, h', ← map_mul, h'']
    simpa using B.P_sig_mul 1 (fun a ↦ m' a) (zero_mem _)) (Sum.elim t t')
  simp only [Sum.elim_inl, Sum.elim_inr] at h0
  obtain ⟨t'', h⟩ := B.exists_eq 1 (mul_unip (B.sig_unip 1 t) (B.sig_unip 1 t'))
  refine ⟨t'', ?_⟩
  rw [h0] at h
  simpa using h

lemma dilM_sig (z : ℝ) (t : α → ℝ) :
    dilM R.deg z (B.sig 1 t) = B.sig z fun a ↦ z ^ B.d a * t a := by
  have h : ∀ a, t a • dilUp R.deg (B.d a) 1 (B.Y a) ∈ fil R.deg 1 := fun a ↦
    fil_anti (B.d_pos a) (B.smul_dilUp_mem 1 (t a) a)
  rw [sig, (dilM_list_prod z _ fun a ↦ by
    simpa using add_mem (fil_anti (Nat.zero_le 1) (ex_sub_mem (c := c) (h a))) one_mem_fil).2, sig]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  rw [ex_dilM z (h a), map_smul, dilUp_one, ← pow_smul_dilUp z (B.Y_mem a), smul_smul, mul_comm]

lemma dilM_mem_W (z : ℝ) {w : Matrix Ω Ω ℝ} (hw : w ∈ B.W) : dilM R.deg z w ∈ B.W := by
  rw [mem_W] at hw ⊢
  refine ⟨dilM_mem z hw.1, fun a ↦ ?_⟩
  have : comp R.deg (B.d a) (dilM R.deg z w) = z ^ B.d a • comp R.deg (B.d a) w := by
    ext u u'
    rw [comp_apply, Matrix.smul_apply, comp_apply, dilM_apply]
    split_ifs with h
    · rw [h, Nat.add_sub_cancel_left, smul_eq_mul]
    · simp
  rw [← B.φ_comp, this, map_smul, B.φ_comp, hw.2, smul_zero]

/-- The coordinates at scale `z` are those at scale `1`, dilated. -/
lemma P_dilM (z : ℝ) {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) :
    B.P z (dilM R.deg z x) = dilM R.deg z (B.P 1 x) := by
  obtain ⟨t, h⟩ := B.exists_eq 1 hx
  have hw := B.P_mem 1 hx
  have h₀ : ∀ {y : Matrix Ω Ω ℝ}, y - 1 ∈ fil R.deg 1 → y ∈ fil R.deg 0 := fun hy ↦ by
    simpa using add_mem (fil_anti (Nat.zero_le 1) hy) one_mem_fil
  conv_lhs => rw [h]
  rw [dilM_mul z (h₀ (B.sig_unip 1 t)) (h₀ (B.one_add_mem hw)), dilM_sig, map_add, dilM_one,
    P_sig_mul _ _ _ (B.dilM_mem_W z hw)]

lemma sig_eq_dilM {z : ℝ} (hz : z ≠ 0) (t : α → ℝ) :
    B.sig z t = dilM R.deg z (B.sig 1 fun a ↦ (z ^ B.d a)⁻¹ * t a) := by
  rw [dilM_sig]
  congr 1
  ext a
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ hz)]

/-- Invariance at scale `z`. -/
lemma P_sig_mul_left {z : ℝ} (hz : z ≠ 0) (t : α → ℝ) {x : Matrix Ω Ω ℝ}
    (hx : x - 1 ∈ fil R.deg 1) : B.P z (B.sig z t * x) = B.P z x := by
  obtain ⟨t', h⟩ := B.exists_eq z hx
  have h₀ : ∀ {y : Matrix Ω Ω ℝ}, y - 1 ∈ fil R.deg 1 → y ∈ fil R.deg 0 := fun hy ↦ by
    simpa using add_mem (fil_anti (Nat.zero_le 1) hy) one_mem_fil
  obtain ⟨t'', h'⟩ := B.sig_mul_sig (fun a ↦ (z ^ B.d a)⁻¹ * t a) fun a ↦ (z ^ B.d a)⁻¹ * t' a
  conv_lhs => rw [h]
  rw [← mul_assoc, sig_eq_dilM B hz t, sig_eq_dilM B hz t', ← dilM_mul z (h₀ (B.sig_unip 1 _))
    (h₀ (B.sig_unip 1 _)), h', dilM_sig, P_sig_mul _ _ _ (B.P_mem z hx)]

lemma P_ρ_mul {s : D} (hs : s ∈ S) {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) :
    B.P 1 (R.ρ s * x) = B.P 1 x := by
  obtain ⟨m, h⟩ := B.exists_int hs
  rw [h, B.P_sig_mul_left one_ne_zero _ hx]

end Lifts

end DehnSPF
