module

public import DehnSPF.Poly
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Matrices with graded indices

The indices of the matrices have degrees between `0` and `c`. The matrices that raise the degree
form a nilpotent algebra, filtered by the amount. Exponentials, dilations and maps that are the
identity up to higher degree.
-/

@[expose] public section

namespace DehnSPF

open Matrix

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {deg : Ω → ℕ} {c : ℕ}

/-- The matrices that raise the degree by at least `j`. -/
def fil (deg : Ω → ℕ) (j : ℕ) : Submodule ℝ (Matrix Ω Ω ℝ) where
  carrier := {x | ∀ u w, deg w < deg u + j → x u w = 0}
  add_mem' hx hy u w h := by simp [hx u w h, hy u w h]
  zero_mem' _ _ _ := rfl
  smul_mem' r x hx u w h := by simp [hx u w h]

/-- The part of a matrix that raises the degree by exactly `j`. -/
def comp (deg : Ω → ℕ) (j : ℕ) : Matrix Ω Ω ℝ →ₗ[ℝ] Matrix Ω Ω ℝ where
  toFun x := of fun u w ↦ if deg w = deg u + j then x u w else 0
  map_add' x y := by ext u w; by_cases h : deg w = deg u + j <;> simp [h]
  map_smul' r x := by ext u w; by_cases h : deg w = deg u + j <;> simp [h]

lemma comp_apply (j : ℕ) (x : Matrix Ω Ω ℝ) (u w : Ω) :
    comp deg j x u w = if deg w = deg u + j then x u w else 0 := rfl

lemma fil_anti {j k : ℕ} (h : j ≤ k) : fil deg k ≤ fil deg j :=
  fun _ hx u w hw ↦ hx u w (by omega)

lemma one_mem_fil : (1 : Matrix Ω Ω ℝ) ∈ fil deg 0 := fun u w h ↦
  one_apply_ne fun e ↦ by subst e; omega

lemma mul_mem_fil {j k : ℕ} {x y : Matrix Ω Ω ℝ} (hx : x ∈ fil deg j) (hy : y ∈ fil deg k) :
    x * y ∈ fil deg (j + k) := fun u w h ↦ by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hv : deg v < deg u + j
  · rw [hx u v hv, zero_mul]
  · rw [hy v w (by omega), mul_zero]

lemma mul_mem_fil_left {j : ℕ} {x y : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 0) (hy : y ∈ fil deg j) :
    x * y ∈ fil deg j := by simpa using mul_mem_fil hx hy

lemma mul_mem_fil_right {j : ℕ} {x y : Matrix Ω Ω ℝ} (hx : x ∈ fil deg j) (hy : y ∈ fil deg 0) :
    x * y ∈ fil deg j := mul_mem_fil hx hy

lemma eq_zero_of_mem_fil (hc : ∀ u, deg u ≤ c) {j : ℕ} (hj : c < j) {x : Matrix Ω Ω ℝ}
    (hx : x ∈ fil deg j) : x = 0 := by
  ext u w; exact hx u w (by have := hc w; omega)

lemma pow_mem_fil {j : ℕ} {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg j) (k : ℕ) :
    x ^ k ∈ fil deg (j * k) := by
  induction k with
  | zero => simpa using one_mem_fil
  | succ k ih => rw [pow_succ, mul_add, mul_one]; exact mul_mem_fil ih hx

lemma pow_eq_zero (hc : ∀ u, deg u ≤ c) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1) :
    x ^ (c + 1) = 0 := eq_zero_of_mem_fil hc (by omega) (pow_mem_fil hx (c + 1))

/-! ### Parts -/

lemma comp_mem (j : ℕ) (x : Matrix Ω Ω ℝ) : comp deg j x ∈ fil deg j := fun u w h ↦ by
  rw [comp_apply, ite_eq_right (by omega)]

lemma sub_comp_mem {j : ℕ} {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg j) :
    x - comp deg j x ∈ fil deg (j + 1) := fun u w h ↦ by
  rw [Matrix.sub_apply, comp_apply]
  split_ifs with h'
  · simp
  · rw [hx u w (by omega), sub_zero]

lemma comp_eq_zero {j k : ℕ} (hjk : j < k) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg k) :
    comp deg j x = 0 := by
  ext u w
  rw [comp_apply]
  split_ifs with h
  · exact hx u w (by omega)
  · rfl

lemma comp_comp (j k : ℕ) (x : Matrix Ω Ω ℝ) :
    comp deg j (comp deg k x) = if j = k then comp deg k x else 0 := by
  ext u w
  by_cases h : j = k
  · subst h; simp only [comp_apply, ite_true]; split_ifs <;> rfl
  · simp only [comp_apply, h, ite_false]; split_ifs <;> first | rfl | omega

lemma comp_congr {j : ℕ} {x y : Matrix Ω Ω ℝ} (h : x - y ∈ fil deg (j + 1)) :
    comp deg j x = comp deg j y := by
  rw [← sub_eq_zero, ← map_sub]; exact comp_eq_zero (by omega) h

lemma comp_mul {j k : ℕ} {x y : Matrix Ω Ω ℝ} (hx : x ∈ fil deg j) (hy : y ∈ fil deg k) :
    comp deg (j + k) (x * y) = comp deg j x * comp deg k y := by
  ext u w
  rw [comp_apply, Matrix.mul_apply, Matrix.mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [comp_apply, comp_apply]
    rcases lt_trichotomy (deg v) (deg u + j) with h' | h' | h'
    · rw [hx u v h', ite_eq_right (by omega)]; simp
    · rw [ite_eq_left h', ite_eq_left (by omega)]
    · rw [hy v w (by omega), ite_eq_right (by omega)]; simp
  · refine (Finset.sum_eq_zero fun v _ ↦ ?_).symm
    rw [comp_apply, comp_apply]
    split_ifs <;> first | simp; done | omega

/-! ### Dilations -/

/-- The dilation: multiplication by `z ^ j` in degree `j`. -/
def dilM (deg : Ω → ℕ) (z : ℝ) : Matrix Ω Ω ℝ →ₗ[ℝ] Matrix Ω Ω ℝ where
  toFun x := of fun u w ↦ z ^ (deg w - deg u) * x u w
  map_add' x y := by ext u w; simp [mul_add]
  map_smul' r x := by ext u w; simp; ring

lemma dilM_apply (z : ℝ) (x : Matrix Ω Ω ℝ) (u w : Ω) :
    dilM deg z x u w = z ^ (deg w - deg u) * x u w := rfl

lemma dilM_mem (z : ℝ) {j : ℕ} {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg j) :
    dilM deg z x ∈ fil deg j := fun u w h ↦ by rw [dilM_apply, hx u w h, mul_zero]

lemma dilM_mul (z : ℝ) {x y : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 0) (hy : y ∈ fil deg 0) :
    dilM deg z (x * y) = dilM deg z x * dilM deg z y := by
  ext u w
  rw [dilM_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [dilM_apply, dilM_apply]
  by_cases h₁ : deg v < deg u
  · rw [hx u v (by omega)]; simp
  by_cases h₂ : deg w < deg v
  · rw [hy v w (by omega)]; simp
  rw [show deg w - deg u = (deg v - deg u) + (deg w - deg v) by omega, pow_add]; ring

@[simp] lemma dilM_one (z : ℝ) : dilM deg z (1 : Matrix Ω Ω ℝ) = 1 := by
  ext u w
  rw [dilM_apply]
  by_cases h : u = w
  · subst h; simp
  · simp [one_apply_ne h]

lemma dilM_dilM (z z' : ℝ) (x : Matrix Ω Ω ℝ) :
    dilM deg z (dilM deg z' x) = dilM deg (z * z') x := by
  ext u w; simp only [dilM_apply, mul_pow]; ring

lemma dilM_one_left (x : Matrix Ω Ω ℝ) : dilM deg 1 x = x := by ext u w; simp [dilM_apply]

lemma dilM_comp (z : ℝ) (j : ℕ) (x : Matrix Ω Ω ℝ) :
    dilM deg z (comp deg j x) = z ^ j • comp deg j x := by
  ext u w
  rw [dilM_apply, Matrix.smul_apply, comp_apply, smul_eq_mul]
  split_ifs with h
  · rw [h, Nat.add_sub_cancel_left]
  · simp

lemma dilM_list_prod {ι : Type*} (z : ℝ) (l : List ι) {f : ι → Matrix Ω Ω ℝ}
    (hf : ∀ i, f i ∈ fil deg 0) :
    (l.map f).prod ∈ fil deg 0 ∧
      dilM deg z (l.map f).prod = (l.map fun i ↦ dilM deg z (f i)).prod := by
  induction l with
  | nil => exact ⟨one_mem_fil, by simp⟩
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_mem_fil_left (hf i) ih.1, by rw [dilM_mul z (hf i) ih.1, ih.2]⟩

/-- `z ^ (-j)` times the dilation, on matrices that raise the degree by at least `j`. It makes
sense for `z = 0`. -/
def dilUp (deg : Ω → ℕ) (j : ℕ) (z : ℝ) : Matrix Ω Ω ℝ →ₗ[ℝ] Matrix Ω Ω ℝ where
  toFun x := of fun u w ↦ if deg w < deg u + j then 0 else z ^ (deg w - (deg u + j)) * x u w
  map_add' x y := by ext u w; by_cases h : deg w < deg u + j <;> simp [h, mul_add]
  map_smul' r x := by ext u w; by_cases h : deg w < deg u + j <;> simp [h]; ring

lemma dilUp_apply (j : ℕ) (z : ℝ) (x : Matrix Ω Ω ℝ) (u w : Ω) :
    dilUp deg j z x u w = if deg w < deg u + j then 0 else z ^ (deg w - (deg u + j)) * x u w := rfl

lemma dilUp_mem (j : ℕ) (z : ℝ) (x : Matrix Ω Ω ℝ) : dilUp deg j z x ∈ fil deg j :=
  fun u w h ↦ by rw [dilUp_apply, ite_eq_left h]

lemma pow_smul_dilUp {j : ℕ} (z : ℝ) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg j) :
    z ^ j • dilUp deg j z x = dilM deg z x := by
  ext u w
  rw [Matrix.smul_apply, dilUp_apply, dilM_apply, smul_eq_mul]
  split_ifs with h
  · rw [hx u w h]; simp
  · rw [← mul_assoc, ← pow_add]; congr 2; omega

lemma dilUp_zero {j : ℕ} (x : Matrix Ω Ω ℝ) : dilUp deg j 0 x = comp deg j x := by
  ext u w
  rw [dilUp_apply, comp_apply]
  rcases lt_trichotomy (deg w) (deg u + j) with h | h | h
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left h, h]; simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_pow (by omega), zero_mul]

lemma comp_dilUp (j : ℕ) (z : ℝ) (x : Matrix Ω Ω ℝ) :
    comp deg j (dilUp deg j z x) = comp deg j x := by
  ext u w
  rw [comp_apply, comp_apply, dilUp_apply]
  split_ifs <;> first | rfl | omega | (rename_i h _; rw [h]; simp)

lemma isPoly_dilUp (j : ℕ) (x : Matrix Ω Ω ℝ) : IsPoly fun z : ℝ ↦ dilUp deg j z x := by
  have : (fun z : ℝ ↦ dilUp deg j z x) = fun z ↦ ∑ u, ∑ w,
      (if deg w < deg u + j then 0 else z ^ (deg w - (deg u + j))) •
        single u w (x u w) := by
    ext z u w
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dilUp_apply]
    rw [Finset.sum_eq_single u, Finset.sum_eq_single w]
    · split_ifs <;> simp
    · intro w' _ h; simp [h]
    · simp
    · intro u' _ h; simp [h]
    · simp
  rw [this]
  refine .sum _ fun u _ ↦ .sum _ fun w _ ↦ .smul ?_ (.const _)
  split_ifs
  · exact .const _
  · exact IsPoly.id.pow _

/-! ### The exponential -/

/-- The exponential series up to degree `c`. -/
noncomputable def ex (c : ℕ) (x : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ :=
  ∑ k ∈ Finset.range (c + 1), (k.factorial : ℝ)⁻¹ • x ^ k

lemma isPoly_ex {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → Matrix Ω Ω ℝ} (hf : IsPoly f) :
    IsPoly fun x ↦ ex c (f x) :=
  .sum _ fun _ _ ↦ .smul (.const _) (hf.pow _)

lemma ex_eq_exp (hc : ∀ u, deg u ≤ c) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1) :
    ex c x = IsNilpotent.exp x := by
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero hc hx), ex]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext u w
  simp [Rat.smul_def]

lemma isNilpotent_of_mem (hc : ∀ u, deg u ≤ c) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1) :
    IsNilpotent x := ⟨_, pow_eq_zero hc hx⟩

@[simp] lemma ex_zero : ex c (0 : Matrix Ω Ω ℝ) = 1 := by
  rw [ex, Finset.sum_range_succ']; simp

lemma ex_add (hc : ∀ u, deg u ≤ c) {x y : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1) (hy : y ∈ fil deg 1)
    (h : Commute x y) : ex c (x + y) = ex c x * ex c y := by
  rw [ex_eq_exp hc hx, ex_eq_exp hc hy, ex_eq_exp hc (add_mem hx hy),
    IsNilpotent.exp_add_of_commute h (isNilpotent_of_mem hc hx) (isNilpotent_of_mem hc hy)]

lemma ex_add_smul (hc : ∀ u, deg u ≤ c) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1) (s t : ℝ) :
    ex c ((s + t) • x) = ex c (s • x) * ex c (t • x) := by
  rw [add_smul]
  exact ex_add hc (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hx)
    (((Commute.refl x).smul_left s).smul_right t)

lemma ex_nat_smul (hc : ∀ u, deg u ≤ c) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1) (n : ℕ) :
    ex c ((n : ℝ) • x) = ex c x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ex_add_smul hc hx, ih, one_smul, pow_succ]

lemma ex_mul_neg (hc : ∀ u, deg u ≤ c) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1) :
    ex c x * ex c (-x) = 1 := by
  rw [← ex_add hc hx (neg_mem hx) (Commute.refl x).neg_right, add_neg_cancel, ex_zero]

lemma ex_dilM (z : ℝ) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1) :
    dilM deg z (ex c x) = ex c (dilM deg z x) := by
  have h0 := fil_anti (deg := deg) (Nat.zero_le 1) hx
  have : ∀ k, dilM deg z (x ^ k) = dilM deg z x ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, dilM_mul z (by simpa using pow_mem_fil h0 k) h0, ih]
  simp only [ex, map_sum, map_smul, this]

lemma ex_sub_mem {j : ℕ} {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg j) :
    ex c x - 1 ∈ fil deg j := by
  rw [ex, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
  refine sum_mem fun k _ ↦ Submodule.smul_mem _ _ (fil_anti ?_ (pow_mem_fil hx (k + 1)))
  rw [mul_add, mul_one]; omega

/-! ### Maps that are the identity up to higher degree -/

/-- `f` is a map on matrices that raise the degree, `1` plus the identity up to higher degree. -/
def Tri (deg : Ω → ℕ) (f : Matrix Ω Ω ℝ → Matrix Ω Ω ℝ) : Prop :=
  (∀ u ∈ fil deg 1, f u - 1 ∈ fil deg 1) ∧ ∀ j, 1 ≤ j → ∀ u ∈ fil deg 1, ∀ u' ∈ fil deg 1,
    u - u' ∈ fil deg j → f u - f u' - (u - u') ∈ fil deg (j + 1)

/-- The inverse of `f`, by iteration. -/
def solve (c : ℕ) (f : Matrix Ω Ω ℝ → Matrix Ω Ω ℝ) (x : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ :=
  (fun u ↦ u - f u + x)^[c] 0

section Tri

variable {f : Matrix Ω Ω ℝ → Matrix Ω Ω ℝ}

private lemma iterate_mem (hf : Tri deg f) {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil deg 1)
    {u : Matrix Ω Ω ℝ} (hu : u ∈ fil deg 1) (k : ℕ) :
    (fun u ↦ u - f u + x)^[k] u ∈ fil deg 1 := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := add_mem (sub_mem ih (hf.1 _ ih)) hx
    convert this using 1
    abel

private lemma iterate_sub_mem (hf : Tri deg f) {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil deg 1)
    {u u' : Matrix Ω Ω ℝ} (hu : u ∈ fil deg 1) (hu' : u' ∈ fil deg 1) (k : ℕ) :
    (fun u ↦ u - f u + x)^[k] u - (fun u ↦ u - f u + x)^[k] u' ∈ fil deg (k + 1) := by
  induction k with
  | zero => simpa using sub_mem hu hu'
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := neg_mem (hf.2 _ (by omega) _ (iterate_mem hf hx hu k) _ (iterate_mem hf hx hu' k) ih)
    convert this using 1
    abel

lemma solve_mem (hf : Tri deg f) {x : Matrix Ω Ω ℝ} (hx : x - 1 ∈ fil deg 1) :
    solve c f x ∈ fil deg 1 := iterate_mem hf hx (zero_mem _) c

lemma apply_solve (hc : ∀ u, deg u ≤ c) (hf : Tri deg f) {x : Matrix Ω Ω ℝ}
    (hx : x - 1 ∈ fil deg 1) : f (solve c f x) = x := by
  have h₁ := iterate_mem hf hx (zero_mem _) 1
  have h := eq_zero_of_mem_fil hc (by omega) (iterate_sub_mem hf hx h₁ (zero_mem _) c)
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
    Function.iterate_one, sub_eq_zero] at h
  change solve c f x - f (solve c f x) + x = solve c f x at h
  have : f (solve c f x) = solve c f x + x - (solve c f x - f (solve c f x) + x) := by abel
  rw [this, h]; abel

lemma Tri.injective (hf : Tri deg f) {j : ℕ} {u u' : Matrix Ω Ω ℝ}
    (hu : u ∈ fil deg 1) (hu' : u' ∈ fil deg 1) (h : f u - f u' ∈ fil deg j) :
    u - u' ∈ fil deg j := by
  induction j with
  | zero => exact fil_anti (Nat.zero_le 1) (sub_mem hu hu')
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact sub_mem hu hu'
    · have := sub_mem h (hf.2 j hj u hu u' hu' (ih (fil_anti (by omega) h)))
      rwa [sub_sub_cancel] at this

lemma solve_apply (hc : ∀ u, deg u ≤ c) (hf : Tri deg f) {u : Matrix Ω Ω ℝ}
    (hu : u ∈ fil deg 1) : solve c f (f u) = u := by
  have h := hf.1 u hu
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_fil hc (Nat.lt_succ_self c)
    (hf.injective (solve_mem hf h) hu ?_)
  rw [apply_solve hc hf h, sub_self]
  exact zero_mem _

lemma isPoly_solve {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → Matrix Ω Ω ℝ → Matrix Ω Ω ℝ} (hf : IsPoly fun p : E × Matrix Ω Ω ℝ ↦ f p.1 p.2)
    {x : E → Matrix Ω Ω ℝ} (hx : IsPoly x) : IsPoly fun p ↦ solve c (f p) (x p) := by
  have : ∀ k, IsPoly fun p ↦ (fun u ↦ u - f p u + x p)^[k] 0 := by
    intro k
    induction k with
    | zero => exact .const 0
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact (ih.sub (hf.comp (IsPoly.id.prodMk ih))).add hx
  exact this c

end Tri

lemma mul_sub_mul_mem {j : ℕ} {a b a' b' : Matrix Ω Ω ℝ} (ha' : a' - 1 ∈ fil deg 1)
    (hb : b - 1 ∈ fil deg 1) (h₁ : a - a' ∈ fil deg j) (h₂ : b - b' ∈ fil deg j) :
    a * b - a' * b' - ((a - a') + (b - b')) ∈ fil deg (j + 1) := by
  have h₃ := mul_mem_fil h₁ hb
  have h₄ := mul_mem_fil ha' h₂
  rw [add_comm 1 j] at h₄
  convert add_mem h₃ h₄ using 1
  noncomm_ring

/-- Products are sums up to higher degree. -/
lemma list_prod_sub_mem {ι : Type*} (l : List ι) {j : ℕ} {f f' : ι → Matrix Ω Ω ℝ}
    (hf : ∀ i, f i - 1 ∈ fil deg 1) (hf' : ∀ i, f' i - 1 ∈ fil deg 1)
    (h : ∀ i, f i - f' i ∈ fil deg j) :
    (l.map f).prod - 1 ∈ fil deg 1 ∧ (l.map f).prod - (l.map f').prod ∈ fil deg j ∧
      (l.map f).prod - (l.map f').prod - (l.map fun i ↦ f i - f' i).sum ∈ fil deg (j + 1) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h₄ := mul_sub_mul_mem (hf' i) h₁ (h i) h₂
    refine ⟨?_, ?_, ?_⟩
    · have := add_mem (mul_mem_fil_right (hf i) (add_mem (fil_anti (Nat.zero_le 1) h₁)
        one_mem_fil)) h₁
      convert this using 1
      noncomm_ring
    · have := add_mem (fil_anti (by omega) h₄) (add_mem (h i) h₂)
      convert this using 1
      abel
    · convert add_mem h₄ h₃ using 1
      abel

lemma pow_sub_pow_mem {j : ℕ} {x y : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1)
    (hy : y ∈ fil deg 1) (h : x - y ∈ fil deg j) (k : ℕ) :
    x ^ (k + 1) - y ^ (k + 1) ∈ fil deg (j + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h₁ := mul_mem_fil ih hx
    have h₂ := mul_mem_fil (pow_mem_fil hy (k + 1)) h
    rw [show 1 * (k + 1) + j = j + (k + 1) by omega] at h₂
    convert add_mem h₁ h₂ using 1
    rw [pow_succ x (k + 1), pow_succ y (k + 1)]
    noncomm_ring

lemma ex_sub_ex_mem (hc : 1 ≤ c) {j : ℕ} {x y : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1)
    (hy : y ∈ fil deg 1) (h : x - y ∈ fil deg j) :
    ex c x - ex c y - (x - y) ∈ fil deg (j + 1) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  simp only [ex]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ' _ (c + 1),
    Finset.sum_range_succ' _ c]
  have : ∑ k ∈ Finset.range c, ((k + 1 + 1).factorial : ℝ)⁻¹ • (x ^ (k + 1 + 1) - y ^ (k + 1 + 1)) ∈
      fil deg (j + 1) := sum_mem fun k _ ↦ Submodule.smul_mem _ _
    (fil_anti (by omega) (pow_sub_pow_mem hx hy h (k + 1)))
  convert this using 1
  simp only [smul_sub, Finset.sum_sub_distrib]
  simp
  abel

lemma tri_ex (hc : 1 ≤ c) : Tri deg (ex (Ω := Ω) c) :=
  ⟨fun _ hu ↦ ex_sub_mem hu, fun _ _ _ hu _ hu' h ↦ ex_sub_ex_mem hc hu hu' h⟩

/-- Logarithms. -/
lemma exists_ex_eq (hc : ∀ u, deg u ≤ c) (h1 : 1 ≤ c) {j : ℕ} (hj : 1 ≤ j) {x : Matrix Ω Ω ℝ}
    (hx : x - 1 ∈ fil deg j) : ∃ y ∈ fil deg j, ex c y = x := by
  have hx' := fil_anti hj hx
  refine ⟨solve c (ex c) x, ?_, apply_solve hc (tri_ex h1) hx'⟩
  have := (tri_ex h1).injective (j := j) (solve_mem (c := c) (tri_ex h1) hx') (zero_mem _)
    (by rwa [apply_solve hc (tri_ex h1) hx', ex_zero])
  simpa using this

end DehnSPF
