module

public import DehnSPF.Model
public import DehnSPF.FreeProduct
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Data.Set.Finite.List

/-!
# The matrices of a product of free groups

A free generator acts on words of length at most `c` as the exponential of the matrix that puts the
corresponding letter in front of a word. Each factor has its own copy of the words.
-/

@[expose] public section

namespace DehnSPF

open Matrix

set_option linter.unusedSectionVars false

section General

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {deg : Ω → ℕ} {c : ℕ}

lemma commute_ex {x y : Matrix Ω Ω ℝ} (h : Commute x y) : Commute (ex c x) (ex c y) :=
  .sum_left _ _ _ fun k _ ↦ .sum_right _ _ _ fun m _ ↦
    ((h.pow_pow k m).smul_left _).smul_right _

lemma commute_ex_left {x y : Matrix Ω Ω ℝ} (h : Commute x y) : Commute (ex c x) y :=
  .sum_left _ _ _ fun k _ ↦ (h.pow_left k).smul_left _

/-- Conjugation by an exponential moves `y` by an element of `M`, if brackets do. -/
lemma ex_conj_sub_mem (hc : ∀ u, deg u ≤ c) {x : Matrix Ω Ω ℝ} (hx : x ∈ fil deg 1)
    (M : Submodule ℝ (Matrix Ω Ω ℝ)) (hM : ∀ y ∈ M, x * y - y * x ∈ M) {y : Matrix Ω Ω ℝ}
    (hy : x * y - y * x ∈ M) : ex c x * y * ex c (-x) - y ∈ M := by
  let l : Module.End ℝ (Matrix Ω Ω ℝ) := LinearMap.mulLeft ℝ x
  let r : Module.End ℝ (Matrix Ω Ω ℝ) := LinearMap.mulRight ℝ (-x)
  have hl : l ^ (c + 1) = 0 := by
    rw [LinearMap.pow_mulLeft, pow_eq_zero hc hx, LinearMap.mulLeft_zero_eq_zero]
  have hr : r ^ (c + 1) = 0 := by
    rw [LinearMap.pow_mulRight, pow_eq_zero hc (neg_mem hx), LinearMap.mulRight_zero_eq_zero]
  have hlr : Commute l r := LinearMap.ext fun y ↦ by simp [l, r, mul_assoc]
  have hln : IsNilpotent l := ⟨_, hl⟩
  have hrn : IsNilpotent r := ⟨_, hr⟩
  obtain ⟨k, hk⟩ := hlr.isNilpotent_add hln hrn
  have hk' : (l + r) ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
  have h₁ : IsNilpotent.exp l y = ex c x * y := by
    rw [IsNilpotent.exp_eq_sum hl, ex, Finset.sum_mul, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.pow_mulLeft]
    ext u w
    simp [Rat.smul_def]
  have h₂ : ∀ y, IsNilpotent.exp r y = y * ex c (-x) := fun y ↦ by
    rw [IsNilpotent.exp_eq_sum hr, ex, Finset.mul_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.pow_mulRight]
    ext u w
    simp [Rat.smul_def]
  have h₃ : ∀ k, ((l + r) ^ (k + 1)) y ∈ M := by
    intro k
    induction k with
    | zero => simpa [l, r, sub_eq_add_neg] using hy
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      simpa [l, r, sub_eq_add_neg] using hM _ ih
  have h₄ : ex c x * y * ex c (-x) = IsNilpotent.exp (l + r) y := by
    rw [add_comm, IsNilpotent.exp_add_of_commute hlr.symm hrn hln, mul_apply_eq_comp, h₁, h₂]
  rw [h₄, IsNilpotent.exp_eq_sum hk', Finset.sum_range_succ', LinearMap.add_apply,
    LinearMap.sum_apply]
  have h₅ : ((Nat.factorial 0 : ℚ)⁻¹ • (l + r) ^ 0) y = y := by simp
  rw [h₅, add_sub_cancel_right]
  refine sum_mem fun k _ ↦ ?_
  have : (((k + 1).factorial : ℚ)⁻¹ • (l + r) ^ (k + 1)) y =
      ((k + 1).factorial : ℝ)⁻¹ • ((l + r) ^ (k + 1)) y := by
    ext u w
    simp [Rat.smul_def]
  rw [this]
  exact M.smul_mem _ (h₃ k)

/-- Leading parts of commutators are brackets. -/
lemma comp_commutator {D : Type*} [Group D] (ρ : D →* Matrix Ω Ω ℝ)
    (hρ : ∀ g, ρ g - 1 ∈ fil deg 1) {j k : ℕ} {g h : D} (hg : ρ g - 1 ∈ fil deg j)
    (hh : ρ h - 1 ∈ fil deg k) :
    ρ (g * h * g⁻¹ * h⁻¹) - 1 ∈ fil deg (j + k) ∧
      comp deg (j + k) (ρ (g * h * g⁻¹ * h⁻¹) - 1) =
        comp deg j (ρ g - 1) * comp deg k (ρ h - 1) -
          comp deg k (ρ h - 1) * comp deg j (ρ g - 1) := by
  let b := (ρ g - 1) * (ρ h - 1) - (ρ h - 1) * (ρ g - 1)
  have hb : b ∈ fil deg (j + k) :=
    sub_mem (mul_mem_fil hg hh) (by rw [add_comm]; exact mul_mem_fil hh hg)
  have hinv : ρ (h * g) * ρ (g⁻¹ * h⁻¹) = 1 := by rw [← map_mul]; group; exact map_one ρ
  have e : ρ (g * h * g⁻¹ * h⁻¹) - 1 = b + b * (ρ (g⁻¹ * h⁻¹) - 1) := by
    have h₁ : b = ρ (g * h) - ρ (h * g) := by simp only [b, map_mul]; noncomm_ring
    rw [mul_sub, mul_one, add_sub_cancel, h₁, sub_mul, hinv, ← map_mul]
    simp only [mul_assoc]
  have h₂ := mul_mem_fil hb (hρ (g⁻¹ * h⁻¹))
  rw [e]
  refine ⟨add_mem hb (fil_anti (Nat.le_succ _) h₂), ?_⟩
  rw [map_add, comp_eq_zero (Nat.lt_succ_self _) h₂, add_zero, map_sub, comp_mul hg hh,
    add_comm j k, comp_mul hh hg]

/-- Matrices whose entries in degree `j` are integers divided by `j!`. -/
def FactInt (deg : Ω → ℕ) (x : Matrix Ω Ω ℝ) : Prop :=
  x ∈ fil deg 0 ∧ ∀ u w, ∃ m : ℤ, ((deg w - deg u).factorial : ℝ) * x u w = m

lemma FactInt.mul {x y : Matrix Ω Ω ℝ} (hx : FactInt deg x) (hy : FactInt deg y) :
    FactInt deg (x * y) := by
  refine ⟨mul_mem_fil hx.1 hy.1, fun u w ↦ ?_⟩
  have h : ∀ v, ∃ m : ℤ, ((deg w - deg u).factorial : ℝ) * (x u v * y v w) = m := by
    intro v
    by_cases h₁ : deg v < deg u
    · exact ⟨0, by rw [hx.1 u v (by omega)]; simp⟩
    by_cases h₂ : deg w < deg v
    · exact ⟨0, by rw [hy.1 v w (by omega)]; simp⟩
    obtain ⟨m, hm⟩ := hx.2 u v
    obtain ⟨m', hm'⟩ := hy.2 v w
    refine ⟨((deg w - deg u).choose (deg v - deg u) : ℤ) * (m * m'), ?_⟩
    have h₃ := Nat.choose_mul_factorial_mul_factorial (n := deg w - deg u) (k := deg v - deg u)
      (by omega)
    rw [show deg w - deg u - (deg v - deg u) = deg w - deg v by omega] at h₃
    rw [← h₃]
    push_cast
    rw [← hm, ← hm']
    ring
  choose m hm using h
  refine ⟨∑ v, m v, ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  push_cast
  exact Finset.sum_congr rfl fun v _ ↦ hm v

lemma FactInt.one : FactInt deg (1 : Matrix Ω Ω ℝ) :=
  ⟨one_mem_fil, fun u w ↦ by
    by_cases h : u = w
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [one_apply_ne h]⟩⟩

/-- An integral matrix of degree one. -/
lemma FactInt.ex {x : Matrix Ω Ω ℝ} (hx : ∀ u w, deg w ≠ deg u + 1 → x u w = 0)
    (hint : ∀ u w, ∃ m : ℤ, x u w = m) : FactInt deg (ex c x) := by
  have hx1 : x ∈ fil deg 1 := fun u w h ↦ hx u w (by omega)
  have h : ∀ k, (∀ u w, deg w ≠ deg u + k → (x ^ k) u w = 0) ∧ ∀ u w, ∃ m : ℤ, (x ^ k) u w = m := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun u w h ↦ ?_, fun u w ↦ ?_⟩
      · rw [pow_zero, one_apply_ne]; rintro rfl; exact h rfl
      · by_cases h : u = w
        · subst h; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [one_apply_ne h]⟩
    | succ k ih =>
      refine ⟨fun u w h ↦ ?_, fun u w ↦ ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases h₁ : deg v = deg u + k
        · rw [hx v w (by omega), mul_zero]
        · rw [ih.1 u v h₁, zero_mul]
      · choose m hm using ih.2
        choose m' hm' using hint
        refine ⟨∑ v, m u v * m' v w, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        push_cast
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hm, hm']
  refine ⟨mem_fil_zero (ex_sub_mem hx1), fun u w ↦ ?_⟩
  obtain ⟨m, hm⟩ := (h (deg w - deg u)).2 u w
  by_cases hr : deg w - deg u ∈ Finset.range (c + 1)
  · refine ⟨m, ?_⟩
    simp only [DehnSPF.ex, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single _ (fun k _ hk ↦ ?_) (fun h ↦ absurd hr h), hm, mul_inv_cancel_left₀]
    · exact_mod_cast Nat.factorial_ne_zero _
    · rw [(h k).1 u w (by omega), mul_zero]
  · refine ⟨0, ?_⟩
    simp only [DehnSPF.ex, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun k hk ↦ ?_]
    · simp
    · rw [(h k).1 u w (by simp only [Finset.mem_range] at hr hk; omega), mul_zero]

end General

namespace FreeProduct

variable {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)] {c : ℕ}

variable (β c) in
/-- The indices: words of length at most `c`, one copy for each factor. -/
abbrev Idx := {l : List (Label β) // l.length ≤ c} × Fin n

noncomputable instance : Fintype (Idx β c) :=
  have : Finite {l : List (Label β) // l.length ≤ c} := List.finite_length_le _ c
  Fintype.ofFinite _

noncomputable instance : DecidableEq (Idx β c) := Classical.decEq _

/-- The length of a word. -/
def len (p : Idx β c) : ℕ := p.1.1.length

variable (c) in
open Classical in
/-- The matrix of a letter: it puts the letter in front of a word, in the block of its factor. -/
noncomputable def gen (a : Label β) : Matrix (Idx β c) (Idx β c) ℝ :=
  of fun p q ↦ if p.2 = a.1 ∧ q.2 = a.1 ∧ q.1.1 = a :: p.1.1 then 1 else 0

lemma gen_apply_ne (a : Label β) (p q : Idx β c) (h : len q ≠ len p + 1) : gen c a p q = 0 := by
  classical
  simp only [gen, of_apply]
  rw [ite_eq_right]
  rintro ⟨-, -, h'⟩
  exact h (by simp [len, h'])

lemma gen_mem (a : Label β) : gen c a ∈ fil len 1 := fun p q h ↦ gen_apply_ne a p q (by omega)

lemma comp_gen (a : Label β) : comp len 1 (gen c a) = gen c a := by
  ext p q
  rw [comp_apply]
  split_ifs with h
  · rfl
  · exact (gen_apply_ne a p q h).symm

lemma blk_mul_gen (a : Label β) (k : Fin n) :
    blk Prod.snd k * gen c a = if a.1 = k then gen c a else 0 := by
  classical
  ext p q
  rw [blk, diagonal_mul]
  by_cases h : a.1 = k
  · by_cases h' : p.2 = k
    · simp [h, h']
    · simp [h, h', gen]
  · by_cases h' : p.2 = k
    · simp [h, h', gen, Ne.symm h]
    · simp [h, h']

lemma gen_mul_blk (a : Label β) (k : Fin n) :
    gen c a * blk Prod.snd k = if a.1 = k then gen c a else 0 := by
  classical
  ext p q
  rw [blk, mul_diagonal]
  by_cases h : a.1 = k
  · by_cases h' : q.2 = k
    · simp [h, h']
    · simp [h, h', gen]
  · by_cases h' : q.2 = k
    · simp [h, h', gen, Ne.symm h]
    · simp [h, h']

lemma gen_mul_gen {a b : Label β} (h : a.1 ≠ b.1) : gen c a * gen c b = 0 := by
  have h₁ := gen_mul_blk (c := c) a a.1
  rw [ite_eq_left rfl] at h₁
  rw [← h₁, mul_assoc, blk_mul_gen, ite_eq_right (Ne.symm h), mul_zero]

lemma len_le (p : Idx β c) : len p ≤ c := p.1.2

variable (c) in
/-- The action of one factor. -/
noncomputable def act (i : Fin n) : FreeGroup (β i) →* (Matrix (Idx β c) (Idx β c) ℝ)ˣ :=
  FreeGroup.lift fun x ↦
    { val := ex c (gen c ⟨i, x⟩)
      inv := ex c (-gen c ⟨i, x⟩)
      val_inv := ex_mul_neg len_le (gen_mem _)
      inv_val := by simpa using ex_mul_neg len_le (neg_mem (gen_mem (c := c) ⟨i, x⟩)) }

lemma act_of (i : Fin n) (x : β i) :
    (act c i (.of x) : Matrix (Idx β c) (Idx β c) ℝ) = ex c (gen c ⟨i, x⟩) := by
  simp [act]

lemma commute_act {i j : Fin n} (hij : i ≠ j) (x : FreeGroup (β i)) (y : FreeGroup (β j)) :
    Commute (act c i x) (act c j y) := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of a =>
    induction y using FreeGroup.induction_on with
    | one => simp
    | of b =>
      rw [← Commute.units_val_iff, act_of, act_of]
      refine commute_ex ?_
      rw [Commute, SemiconjBy, gen_mul_gen (a := ⟨i, a⟩) (b := ⟨j, b⟩) hij,
        gen_mul_gen (a := ⟨j, b⟩) (b := ⟨i, a⟩) hij.symm]
    | inv_of b h => rw [map_inv]; exact h.inv_right
    | mul y y' h h' => rw [map_mul]; exact h.mul_right h'
  | inv_of a h => rw [map_inv]; exact h.inv_left
  | mul x x' h h' => rw [map_mul]; exact h.mul_left h'

variable (β c) in
/-- The action of the product. -/
noncomputable def ρ : (∀ i, FreeGroup (β i)) →* Matrix (Idx β c) (Idx β c) ℝ :=
  MonoidHom.noncommPiCoprod (fun i ↦ (Units.coeHom _).comp (act c i))
    fun _ _ hij x y ↦ (Commute.units_val_iff.2 (commute_act hij x y))

lemma ρ_mulSingle (i : Fin n) (x : FreeGroup (β i)) : ρ β c (Pi.mulSingle i x) = act c i x := by
  exact MonoidHom.noncommPiCoprod_mulSingle
    (fun i ↦ (Units.coeHom (Matrix (Idx β c) (Idx β c) ℝ)).comp (act c i)) i x

lemma ρ_el (a : Label β) : ρ β c (el a) = ex c (gen c a) := by
  rw [el, ρ_mulSingle, act_of]

lemma ρ_el_inv (a : Label β) : ρ β c (el a)⁻¹ = ex c (-gen c a) := by
  have h₁ : ρ β c (el a)⁻¹ * ρ β c (el a) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rw [ρ_el] at h₁
  exact left_inv_eq_right_inv h₁ (ex_mul_neg len_le (gen_mem a))

/-- Induction over products of generators and their inverses. -/
lemma induction {p : (∀ i, FreeGroup (β i)) → Prop} (one : p 1)
    (mul : ∀ g h, p g → p h → p (g * h)) (of : ∀ a, p (el a)) (inv : ∀ a, p (el a)⁻¹)
    (g : ∀ i, FreeGroup (β i)) : p g := by
  have hg : g ∈ Subgroup.closure (Set.range (el (β := β))) := by rw [closure_el]; trivial
  refine (Subgroup.closure_induction (p := fun g _ ↦ p g ∧ p g⁻¹) ?_ ?_ ?_ ?_ hg).1
  · rintro _ ⟨a, rfl⟩; exact ⟨of a, inv a⟩
  · exact ⟨one, by simpa using one⟩
  · intro g h _ _ hg hh
    exact ⟨mul _ _ hg.1 hh.1, by rw [_root_.mul_inv_rev]; exact mul _ _ hh.2 hg.2⟩
  · intro g _ hg
    exact ⟨hg.2, by simpa using hg.1⟩

lemma ρ_unip (g : ∀ i, FreeGroup (β i)) : ρ β c g - 1 ∈ fil len 1 := by
  induction g using induction with
  | one => simp
  | mul g h hg hh => rw [map_mul]; exact Lifts.mul_unip hg hh
  | of a => rw [ρ_el]; exact ex_sub_mem (gen_mem a)
  | inv a => rw [ρ_el_inv]; exact ex_sub_mem (neg_mem (gen_mem a))

lemma commute_gen_blk (a : Label β) (k : Fin n) : Commute (gen c a) (blk Prod.snd k) := by
  rw [Commute, SemiconjBy, blk_mul_gen, gen_mul_blk]

lemma ρ_block (g : ∀ i, FreeGroup (β i)) (k : Fin n) : Commute (ρ β c g) (blk Prod.snd k) := by
  induction g using induction with
  | one => simp
  | mul g h hg hh => rw [map_mul]; exact hg.mul_left hh
  | of a => rw [ρ_el]; exact commute_ex_left (commute_gen_blk a k)
  | inv a => rw [ρ_el_inv]; exact commute_ex_left (commute_gen_blk a k).neg_left

lemma ρ_factInt (g : ∀ i, FreeGroup (β i)) : FactInt len (ρ β c g) := by
  classical
  have hint : ∀ (a : Label β) (p q : Idx β c), ∃ m : ℤ, gen c a p q = m := by
    intro a p q
    simp only [gen, of_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  induction g using induction with
  | one => rw [map_one]; exact .one
  | mul g h hg hh => rw [map_mul]; exact hg.mul hh
  | of a => rw [ρ_el]; exact .ex (gen_apply_ne a) (hint a)
  | inv a =>
    rw [ρ_el_inv]
    refine .ex (fun p q h ↦ by rw [Matrix.neg_apply, gen_apply_ne a p q h, neg_zero]) fun p q ↦ ?_
    obtain ⟨m, hm⟩ := hint a p q
    exact ⟨-m, by rw [Matrix.neg_apply, hm]; simp⟩

lemma ρ_integral : ∃ q : ℝ, q ≠ 0 ∧ ∀ g p p', ∃ m : ℤ, q * ρ β c g p p' = m := by
  refine ⟨c.factorial, by exact_mod_cast Nat.factorial_ne_zero c, fun g p p' ↦ ?_⟩
  obtain ⟨m, hm⟩ := (ρ_factInt (c := c) g).2 p p'
  obtain ⟨d, hd⟩ :=
    Nat.factorial_dvd_factorial (show len p' - len p ≤ c by have := len_le p'; omega)
  exact ⟨d * m, by rw [hd]; push_cast; rw [← hm]; ring⟩

/-- In the block `k` only the factor `k` acts. -/
lemma blk_mul_ρ (g : ∀ i, FreeGroup (β i)) (k : Fin n) :
    blk Prod.snd k * ρ β c g = blk Prod.snd k * (act c k (g k) : Matrix (Idx β c) (Idx β c) ℝ) := by
  have h : ∀ g h : ∀ i, FreeGroup (β i),
      blk Prod.snd k * ρ β c g = blk Prod.snd k * (act c k (g k) : Matrix (Idx β c) (Idx β c) ℝ) →
      blk Prod.snd k * ρ β c h = blk Prod.snd k * (act c k (h k) : Matrix (Idx β c) (Idx β c) ℝ) →
      blk Prod.snd k * ρ β c (g * h) =
        blk Prod.snd k * (act c k ((g * h) k) : Matrix (Idx β c) (Idx β c) ℝ) := by
    intro g h hg hh
    have h₁ : ∀ x : FreeGroup (β k), (act c k x : Matrix (Idx β c) (Idx β c) ℝ) =
      ρ β c (Pi.mulSingle k x) := fun x ↦ (ρ_mulSingle k x).symm
    rw [map_mul, Pi.mul_apply, map_mul, Units.val_mul, ← mul_assoc, hg, ← mul_assoc, h₁, h₁ (h k),
      ← (ρ_block _ k).eq, mul_assoc, mul_assoc, hh, h₁]
  -- a letter of another factor is trivial in the block `k`
  have h₂ : ∀ (y : Matrix (Idx β c) (Idx β c) ℝ), blk Prod.snd k * y = 0 →
      blk Prod.snd k * ex c y = blk Prod.snd k := by
    intro y hy
    rw [ex, Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.sum_eq_zero]
    · simp
    · intro m _
      rw [mul_smul_comm, pow_succ', ← mul_assoc, hy, zero_mul, smul_zero]
  induction g using induction with
  | one => simp
  | mul g h' hg hh => exact h g h' hg hh
  | of a =>
    by_cases hk : a.1 = k
    · subst hk
      rw [← ρ_mulSingle, el, Pi.mulSingle_eq_same]
    · rw [ρ_el, el, Pi.mulSingle_eq_of_ne (Ne.symm hk), map_one, Units.val_one, mul_one]
      exact h₂ _ (by rw [blk_mul_gen, ite_eq_right hk])
  | inv a =>
    by_cases hk : a.1 = k
    · subst hk
      rw [← ρ_mulSingle, el, Pi.inv_apply, Pi.mulSingle_eq_same, Pi.mulSingle_inv]
    · rw [ρ_el_inv, el, Pi.inv_apply, Pi.mulSingle_eq_of_ne (Ne.symm hk), inv_one, map_one,
        Units.val_one, mul_one]
      exact h₂ _ (by rw [mul_neg, blk_mul_gen, ite_eq_right hk, neg_zero])

lemma act_eq_one_of_ρ {g : ∀ i, FreeGroup (β i)} (hg : ρ β c g = 1) (k : Fin n) :
    act c k (g k) = 1 := by
  have h₁ := blk_mul_ρ (c := c) g k
  rw [hg, mul_one] at h₁
  -- the other blocks
  have h₂ : ∀ j, j ≠ k → blk Prod.snd j * (act c k (g k) : Matrix (Idx β c) (Idx β c) ℝ) =
      blk Prod.snd j := by
    intro j hj
    rw [← ρ_mulSingle, blk_mul_ρ, Pi.mulSingle_eq_of_ne hj, map_one, Units.val_one, mul_one]
  have h₃ : ∑ j, blk (Prod.snd : Idx β c → Fin n) j = 1 := by
    ext p q
    rw [Matrix.sum_apply]
    by_cases h : p = q
    · subst h; simp [blk]
    · simp [blk, h]
  refine Units.ext ?_
  rw [← one_mul (act c k (g k) : Matrix (Idx β c) (Idx β c) ℝ), ← h₃, Finset.sum_mul, Units.val_one,
    ← h₃]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = k
  · subst hj; exact h₁.symm
  · exact h₂ j hj

end FreeProduct

end DehnSPF
