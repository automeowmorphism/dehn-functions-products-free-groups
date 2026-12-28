module

public import DehnSPF.Coordinates
public import Mathlib.Algebra.Ring.GeomSum

/-!
# A closed group that contains the image

The matrices that respect the blocks, the Lie algebra `L` and the grading up to `L` form a group.
It is given by polynomial equations and contains the image of `D` and all real powers.
-/

@[expose] public section

namespace DehnSPF

open Matrix

variable {D : Type*} [Group D] {S : Subgroup D} {Λ : Type*} {n : ℕ} {el : Λ → D}
    {factor : Λ → Fin n} {weight : Λ → ℕ} {c : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The inverse of a matrix that is the identity up to higher degree. -/
def uinv (c : ℕ) (x : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ := ∑ k ∈ Finset.range (c + 1), (1 - x) ^ k

lemma isPoly_uinv {E : Type*} [AddCommGroup E] [Module ℝ E] {x : E → Matrix Ω Ω ℝ}
    (hx : IsPoly x) : IsPoly fun p ↦ uinv c (x p) :=
  .sum _ fun _ _ ↦ ((IsPoly.const 1).sub hx).pow _

lemma mem_fil_zero {deg : Ω → ℕ} {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil deg 1) : x ∈ fil deg 0 := by
  simpa using add_mem (fil_anti (Nat.zero_le 1) hx) one_mem_fil

namespace Rep

variable (R : Rep S el factor weight c Ω)

lemma mul_uinv {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) : x * uinv c x = 1 := by
  have h := mul_neg_geom_sum (1 - x) (c + 1)
  rwa [sub_sub_cancel, pow_eq_zero R.deg_le (by simpa using neg_mem hx), sub_zero] at h

lemma uinv_mul {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) : uinv c x * x = 1 :=
  mul_eq_one_comm.1 (R.mul_uinv hx)

lemma uinv_eq {x y : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) (h : x * y = 1) : uinv c x = y :=
  left_inv_eq_right_inv (R.uinv_mul hx) h

lemma uinv_ρ (g : D) : uinv c (R.ρ g) = R.ρ g⁻¹ := R.uinv_eq (R.unip g) (R.ρ_mul_inv g)

lemma uinv_sub_mem {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil R.deg 1) :
    uinv c x - 1 ∈ fil R.deg 1 := by
  have h : ∀ k, (1 - x) ^ k ∈ fil R.deg 0 := fun k ↦
    fil_anti (Nat.zero_le _) (pow_mem_fil (x := 1 - x) (by simpa using neg_mem hx) k)
  have h' : uinv c x ∈ fil R.deg 0 := sum_mem fun k _ ↦ h k
  have : uinv c x - 1 = -((x - 1) * uinv c x) := by
    rw [sub_mul, R.mul_uinv hx]; noncomm_ring
  rw [this]
  exact neg_mem (mul_mem_fil_right hx h')

/-- The leading part of a label. -/
def lead (b : Λ) : Matrix Ω Ω ℝ := comp R.deg (weight b) (R.ρ (el b) - 1)

lemma lead_mem (b : Λ) : R.lead b ∈ R.L := by
  rw [R.L_eq]; exact Submodule.subset_span ⟨b, rfl⟩

lemma L_induction {p : Matrix Ω Ω ℝ → Prop} (h : ∀ b, p (R.lead b)) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (r : ℝ) x, p x → p (r • x))
    {x : Matrix Ω Ω ℝ} (hx : x ∈ R.L) : p x := by
  rw [R.L_eq] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨b, rfl⟩ := hx; exact h b
  | zero => exact h0
  | add x y _ _ h₁ h₂ => exact hadd x y h₁ h₂
  | smul r x _ h => exact hsmul r x h

lemma L_le : R.L ≤ fil R.deg 1 := fun _ hx ↦
  R.L_induction (fun b ↦ fil_anti (R.weight_pos b) (comp_mem _ _)) (zero_mem _)
    (fun _ _ ↦ add_mem) (fun r _ ↦ Submodule.smul_mem _ r) hx

lemma dilM_mem_L (z : ℝ) {x : Matrix Ω Ω ℝ} (hx : x ∈ R.L) : dilM R.deg z x ∈ R.L :=
  R.L_induction (p := fun x ↦ dilM R.deg z x ∈ R.L)
    (fun b ↦ by rw [lead, dilM_comp]; exact Submodule.smul_mem _ _ (R.lead_mem b)) (by simp)
    (fun _ _ h h' ↦ by rw [map_add]; exact add_mem h h')
    (fun r _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hx

lemma comp_mem_L (k : ℕ) {x : Matrix Ω Ω ℝ} (hx : x ∈ R.L) : comp R.deg k x ∈ R.L :=
  R.L_induction (p := fun x ↦ comp R.deg k x ∈ R.L)
    (fun b ↦ by
      rw [lead, comp_comp]
      split_ifs
      · exact R.lead_mem b
      · exact zero_mem _) (by simp)
    (fun _ _ h h' ↦ by rw [map_add]; exact add_mem h h')
    (fun r _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hx

/-- The closed group. -/
structure Good (x : Matrix Ω Ω ℝ) : Prop where
  unip : x - 1 ∈ fil R.deg 1
  block (k : Fin n) : Commute x (blk R.fac k)
  conj (Y : Matrix Ω Ω ℝ) : Y ∈ R.L → x * Y * uinv c x ∈ R.L
  deriv : x * degM R.deg * uinv c x - degM R.deg ∈ R.L

lemma good_ρ (g : D) : R.Good (R.ρ g) where
  unip := R.unip g
  block := R.block g
  conj Y hY := by rw [uinv_ρ]; exact R.conj_mem g Y hY
  deriv := by rw [uinv_ρ]; exact R.deriv_mem g

namespace Good

variable {R} {x y : Matrix Ω Ω ℝ}

lemma mul (hx : R.Good x) (hy : R.Good y) : R.Good (x * y) := by
  have hu := Lifts.mul_unip hx.unip hy.unip
  have hi : uinv c (x * y) = uinv c y * uinv c x := R.uinv_eq hu (by
    rw [mul_assoc, ← mul_assoc y, R.mul_uinv hy.unip, one_mul, R.mul_uinv hx.unip])
  refine ⟨hu, fun k ↦ (hx.block k).mul_left (hy.block k), fun Y hY ↦ ?_, ?_⟩
  · have := hx.conj _ (hy.conj Y hY)
    convert this using 1
    rw [hi]; simp only [mul_assoc]
  · have := add_mem (hx.conj _ hy.deriv) hx.deriv
    convert this using 1
    rw [hi]; noncomm_ring

/-- Conjugation by the inverse. -/
lemma conj_inv (hx : R.Good x) {Y : Matrix Ω Ω ℝ} (hY : Y ∈ R.L) : uinv c x * Y * x ∈ R.L := by
  let f : R.L →ₗ[ℝ] R.L := ((LinearMap.mulRight ℝ (uinv c x)).comp (LinearMap.mulLeft ℝ x)).restrict
    fun Y hY ↦ hx.conj Y hY
  have hf : Function.Injective f := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun Y hY ↦ Subtype.ext ?_)
    have h : x * Y.1 * uinv c x = 0 := congrArg Subtype.val hY
    have h' : uinv c x * (x * Y.1 * uinv c x) * x = Y.1 := by
      rw [← mul_assoc, ← mul_assoc, R.uinv_mul hx.unip, one_mul, mul_assoc, R.uinv_mul hx.unip,
        mul_one]
    rw [← h', h]; simp
  obtain ⟨Z, hZ⟩ := LinearMap.surjective_of_injective hf ⟨Y, hY⟩
  have h : x * Z.1 * uinv c x = Y := congrArg Subtype.val hZ
  rw [← h, ← mul_assoc, ← mul_assoc, R.uinv_mul hx.unip, one_mul, mul_assoc, R.uinv_mul hx.unip,
    mul_one]
  exact Z.2

lemma inv (hx : R.Good x) : R.Good (uinv c x) := by
  have hu := R.uinv_sub_mem hx.unip
  have hi : uinv c (uinv c x) = x := R.uinv_eq hu (R.uinv_mul hx.unip)
  refine ⟨hu, fun k ↦ ?_, fun Y hY ↦ ?_, ?_⟩
  · have h := congrArg (fun y ↦ uinv c x * y * uinv c x) (hx.block k).eq
    simp only [← mul_assoc, R.uinv_mul hx.unip, one_mul] at h
    rw [mul_assoc (uinv c x * _), R.mul_uinv hx.unip, mul_one] at h
    exact h.symm
  · rw [hi]; exact hx.conj_inv hY
  · have := neg_mem (hx.conj_inv hx.deriv)
    rw [hi]
    convert this using 1
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, R.uinv_mul hx.unip, one_mul,
      mul_assoc (degM R.deg), R.uinv_mul hx.unip, mul_one, neg_sub, mul_assoc]

/-- Real powers. -/
lemma ex_smul {Y : Matrix Ω Ω ℝ} (hY : Y ∈ fil R.deg 1)
    (h : ∀ m : ℤ, R.Good (ex c ((m : ℝ) • Y))) (t : ℝ) : R.Good (ex c (t • Y)) := by
  have hp : IsPoly fun t : ℝ ↦ ex c (t • Y) := isPoly_ex (IsPoly.id.smul (.const Y))
  have key : ∀ f : ℝ → Matrix Ω Ω ℝ, IsPoly f → (∀ m : ℤ, f m ∈ R.L) → f t ∈ R.L := by
    intro f hf h
    have := ((IsPoly.linear R.L.mkQ).comp hf).eq_zero_of_int
      (fun m ↦ (Submodule.Quotient.mk_eq_zero _).2 (h m)) t
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  refine ⟨ex_sub_mem (Submodule.smul_mem _ _ hY), fun k ↦ ?_, fun Z hZ ↦ ?_, ?_⟩
  · exact sub_eq_zero.1
      (((hp.mul (.const (blk R.fac k))).sub ((IsPoly.const _).mul hp)).eq_zero_of_int
        (fun m ↦ sub_eq_zero.2 ((h m).block k)) t)
  · exact key _ ((hp.mul (.const Z)).mul (isPoly_uinv hp)) fun m ↦ (h m).conj Z hZ
  · exact key _ (((hp.mul (.const _)).mul (isPoly_uinv hp)).sub (.const _)) fun m ↦ (h m).deriv

lemma dilM (hx : R.Good x) {z : ℝ} (hz : z ≠ 0) : R.Good (dilM R.deg z x) := by
  have h0 := mem_fil_zero hx.unip
  have hu : DehnSPF.dilM R.deg z x - 1 ∈ fil R.deg 1 := by
    have := dilM_mem z hx.unip
    rwa [map_sub, dilM_one] at this
  have hi0 := mem_fil_zero (R.uinv_sub_mem hx.unip)
  have hi : uinv c (DehnSPF.dilM R.deg z x) = DehnSPF.dilM R.deg z (uinv c x) := R.uinv_eq hu (by
    rw [← dilM_mul z h0 hi0, R.mul_uinv hx.unip, dilM_one])
  have hd : ∀ f : Ω → ℝ, diagonal f ∈ fil R.deg 0 ∧
      DehnSPF.dilM R.deg z (diagonal f) = diagonal f :=
    fun f ↦ by
      refine ⟨fun u w h ↦ diagonal_apply_ne _ fun e ↦ by subst e; omega, ?_⟩
      ext u w
      rw [dilM_apply]
      by_cases h : u = w
      · subst h; simp
      · simp [diagonal_apply_ne _ h]
  refine ⟨hu, fun k ↦ ?_, fun Y hY ↦ ?_, ?_⟩
  · have := congrArg (DehnSPF.dilM R.deg z) (hx.block k).eq
    rw [blk, dilM_mul z h0 (hd _).1, dilM_mul z (hd _).1 h0, (hd _).2] at this
    exact this
  · have h₁ := R.dilM_mem_L z (hx.conj _ (R.dilM_mem_L z⁻¹ hY))
    have hY0 : DehnSPF.dilM R.deg z⁻¹ Y ∈ fil R.deg 0 :=
      fil_anti (Nat.zero_le 1) (R.L_le (R.dilM_mem_L z⁻¹ hY))
    rwa [dilM_mul z (mul_mem_fil_left h0 hY0) hi0, dilM_mul z h0 hY0, dilM_dilM, mul_inv_cancel₀ hz,
      dilM_one_left, ← hi] at h₁
  · have h₁ := R.dilM_mem_L z hx.deriv
    rwa [map_sub, degM, dilM_mul z (mul_mem_fil_left h0 (hd _).1) hi0, dilM_mul z h0 (hd _).1,
      (hd _).2, ← hi] at h₁

/-- Leading parts of elements of the closed group lie in `L`. -/
lemma comp_mem_L (hx : R.Good x) {k : ℕ} (hk : 1 ≤ k) (h : x - 1 ∈ fil R.deg k) :
    comp R.deg k (x - 1) ∈ R.L := by
  have h₁ := R.comp_mem_L k hx.deriv
  let N : Matrix Ω Ω ℝ := of fun u w ↦ ((deg R w : ℝ) - deg R u) * (x - 1) u w
  have hN : x * degM R.deg - degM R.deg * x = N := by
    ext u w
    rw [Matrix.sub_apply, degM, mul_diagonal, diagonal_mul]
    change _ = ((deg R w : ℝ) - deg R u) * (x - 1) u w
    rw [Matrix.sub_apply]
    by_cases h : u = w
    · subst h; ring
    · rw [one_apply_ne h]; ring
  have hNk : N ∈ fil R.deg k := fun u w hw ↦ by
    change ((deg R w : ℝ) - deg R u) * (x - 1) u w = 0
    rw [h u w hw, mul_zero]
  have h₂ : x * degM R.deg * uinv c x - degM R.deg = N + N * (uinv c x - 1) := by
    rw [← hN, mul_sub, mul_one, add_sub_cancel, sub_mul, mul_assoc (degM R.deg), R.mul_uinv hx.unip,
      mul_one]
  have h₃ : comp R.deg k (x * degM R.deg * uinv c x - degM R.deg) =
      (k : ℝ) • comp R.deg k (x - 1) := by
    rw [h₂, map_add, comp_eq_zero (Nat.lt_succ_self k)
      (mul_mem_fil hNk (R.uinv_sub_mem hx.unip)), add_zero]
    ext u w
    rw [comp_apply, Matrix.smul_apply, comp_apply]
    split_ifs with h
    · change ((deg R w : ℝ) - deg R u) * (x - 1) u w = _
      rw [h]; push_cast; rw [add_sub_cancel_left, smul_eq_mul]
    · simp
  rw [h₃] at h₁
  exact (Submodule.smul_mem_iff _ (by positivity)).1 h₁

end Good

end Rep

namespace Lifts

variable {R : Rep S el factor weight c Ω} {α : Type} [Fintype α] [DecidableEq α] (B : Lifts R α)

lemma good_sig_one (t : α → ℝ) : R.Good (B.sig 1 t) := by
  have h : ∀ l : List α,
      R.Good (l.map fun a ↦ ex c (t a • dilUp R.deg (B.d a) 1 (B.Y a))).prod := by
    intro l
    induction l with
    | nil => simpa using R.good_ρ 1
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, dilUp_one]
      exact (Rep.Good.ex_smul (B.Y_mem_one a) (fun m ↦ by
        rw [B.ex_int]; exact R.good_ρ _) (t a)).mul ih
  exact h _

lemma good_sig {z : ℝ} (hz : z ≠ 0) (t : α → ℝ) : R.Good (B.sig z t) := by
  rw [B.sig_eq_dilM hz]; exact (B.good_sig_one _).dilM hz

/-- The heights at all scales lie in a closed set. -/
lemma good_P {z : ℝ} (hz : z ≠ 0) {x : Matrix Ω Ω ℝ} (hx : R.Good x) : R.Good (1 + B.P z x) := by
  obtain ⟨t, h⟩ := B.exists_eq z hx.unip
  have hs := B.good_sig hz t
  have : 1 + B.P z x = uinv c (B.sig z t) * x := by
    conv_rhs => rw [h, ← mul_assoc, R.uinv_mul hs.unip, one_mul]
  rw [this]
  exact hs.inv.mul hx

lemma v_mem_L (a : α) : B.v a ∈ R.L := by
  have h := (R.good_ρ (B.s a)).comp_mem_L (B.d_pos a) (by
    rw [← B.ex_Y]; exact ex_sub_mem (B.Y_mem a))
  convert h using 1
  refine (comp_congr ?_).symm
  rw [← B.ex_Y]
  exact ex_sub_sub_mem R.c_pos (B.d_pos a) (B.Y_mem a)

end Lifts

end DehnSPF
