module

public import DehnSPF.Path
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Tactic

/-!
# Pushing a filling

Three letters `s 0`, `s 1`, `s 2` of different factors are given, the shifts, and a set `C` of
marked elements. A filling over a region `X` is changed into one over a region `X'`: marked
vertices move along `s 0`, and marked edges and faces along a shift of a factor that they do not
involve. All points of the new filling come from points of the old one by parts of shifts.
-/

@[expose] public section

namespace DehnSPF

variable {D Λ ι : Type*} [Group D] (el : Λ → D) (factor : Λ → ι)

/-- The elements of `D` on the edge from `v` with letter `x`. -/
def edge (v : D) (x : Letter Λ) : Set D :=
  {g | ∃ i ∈ Set.uIcc 0 x.exp, g = v * el x.label ^ i}

/-- The elements of `D` in the rectangle at `v` with sides `x` and `y`. -/
def cell (v : D) (x y : Letter Λ) : Set D :=
  {g | ∃ i ∈ Set.uIcc 0 x.exp, ∃ j ∈ Set.uIcc 0 y.exp, g = v * el x.label ^ i * el y.label ^ j}

/-- Letters of different factors, both with the property `P`, whose rectangle at `v` lies
in `X`. -/
def Allowed (P : Letter Λ → Prop) (X : Set D) (v : D) (x y : Letter Λ) : Prop :=
  factor x.label ≠ factor y.label ∧ P x ∧ P y ∧ cell el v x y ⊆ X

variable {el factor} {P : Letter Λ → Prop} {X X' : Set D} {v : D} {x y : Letter Λ}

lemma edge_inv (v : D) (x : Letter Λ) : edge el (v * x.val el) x⁻¹ = edge el v x := by
  have h : ∀ (v : D) (x : Letter Λ), edge el (v * x.val el) x⁻¹ ⊆ edge el v x := by
    rintro v x _ ⟨i, hi, rfl⟩
    refine ⟨x.exp + i, ?_, by simp [Letter.val, mul_assoc, zpow_add]⟩
    simp only [Set.mem_uIcc, Letter.exp_inv] at hi ⊢
    omega
  refine (h v x).antisymm ?_
  simpa using h (v * x.val el) x⁻¹

lemma self_mem_edge (v : D) (x : Letter Λ) : v ∈ edge el v x := ⟨0, by simp, by simp⟩

lemma end_mem_edge (v : D) (x : Letter Λ) : v * x.val el ∈ edge el v x := ⟨x.exp, by simp, rfl⟩

lemma edge_subset_cell (v : D) (x y : Letter Λ) : edge el v x ⊆ cell el v x y := by
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi, 0, by simp, by simp⟩

lemma edge_subset_cell' (v : D) (x y : Letter Λ) : edge el (v * x.val el) y ⊆ cell el v x y := by
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨x.exp, by simp, i, hi, rfl⟩

section

variable (hc : ∀ a b, factor a ≠ factor b → Commute (el a) (el b))
include hc

lemma Letter.commute (h : factor x.label ≠ factor y.label) : Commute (x.val el) (y.val el) :=
  (hc _ _ h).zpow_zpow _ _

lemma cell_symm (h : factor x.label ≠ factor y.label) : cell el v x y = cell el v y x := by
  ext g
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨j, hj, i, hi, by rw [mul_assoc, ((hc _ _ h).zpow_zpow i j).eq, mul_assoc]⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨j, hj, i, hi, by rw [mul_assoc, ((hc _ _ h.symm).zpow_zpow i j).eq, mul_assoc]⟩

end

/-! ### Shifts -/

variable (el) in
/-- The product of the powers `b i` of the labels of the shifts. -/
def shift (s : Fin 3 → Letter Λ) (b : Fin 3 → ℤ) : D :=
  el (s 0).label ^ b 0 * el (s 1).label ^ b 1 * el (s 2).label ^ b 2

/-- The exponents at a corner of the cube that the shifts span. -/
def corner (s : Fin 3 → Letter Λ) (a : Fin 3 → Bool) (i : Fin 3) : ℤ :=
  if a i then (s i).exp else 0

/-- The letter that leads from the corner `a` in direction `p`. -/
def side (s : Fin 3 → Letter Λ) (a : Fin 3 → Bool) (p : Fin 3) : Letter Λ :=
  if a p then (s p)⁻¹ else s p

/-- What a push needs: the regions `X` and `X'`, the marked set `C`, and the set `I` of points that
must be moved by a full shift. -/
structure PushData (el : Λ → D) (factor : Λ → ι) (P : Letter Λ → Prop) (s : Fin 3 → Letter Λ)
    (X C I X' : Set D) : Prop where
  comm (a b : Λ) : factor a ≠ factor b → Commute (el a) (el b)
  inj : Function.Injective fun i ↦ factor (s i).label
  prop (i : Fin 3) : P (s i)
  prop_inv (i : Fin 3) : P (s i)⁻¹
  mem {g : D} : g ∈ X → g ∉ I → g ∈ X'
  mem_shift {g : D} {b : Fin 3 → ℤ} : g ∈ X → g ∈ C → (∀ i, b i ∈ Set.uIcc 0 (s i).exp) →
    (g ∉ I ∨ ∃ i, b i = (s i).exp) → g * shift el s b ∈ X'

namespace PushData

variable {s : Fin 3 → Letter Λ} {C I : Set D} (H : PushData el factor P s X C I X')
include H

lemma comm_s {i j : Fin 3} (h : i ≠ j) (k l : ℤ) :
    Commute (el (s i).label ^ k) (el (s j).label ^ l) :=
  (H.comm _ _ (H.inj.ne h)).zpow_zpow _ _

lemma shift_add (b b' : Fin 3 → ℤ) : shift el s (b + b') = shift el s b * shift el s b' := by
  have h₁ := (H.comm_s (i := 2) (j := 0) (by decide) (b 2) (b' 0)).eq
  have h₂ := (H.comm_s (i := 2) (j := 1) (by decide) (b 2) (b' 1)).eq
  have h₃ := (H.comm_s (i := 1) (j := 0) (by decide) (b 1) (b' 0)).eq
  simp only [shift, Pi.add_apply, zpow_add]
  simp only [mul_assoc]
  rw [← mul_assoc (el (s 2).label ^ b 2) (el (s 0).label ^ b' 0), h₁]
  simp only [mul_assoc]
  rw [← mul_assoc (el (s 2).label ^ b 2) (el (s 1).label ^ b' 1), h₂]
  simp only [mul_assoc]
  rw [← mul_assoc (el (s 1).label ^ b 1) (el (s 0).label ^ b' 0), h₃]
  simp only [mul_assoc]

omit H in
lemma shift_single (p : Fin 3) (k : ℤ) : shift el s (Pi.single p k) = el (s p).label ^ k := by
  fin_cases p <;> simp [shift]

lemma shift_mul_zpow (b : Fin 3 → ℤ) (p : Fin 3) (k : ℤ) :
    shift el s b * el (s p).label ^ k = shift el s (b + Pi.single p k) := by
  rw [H.shift_add, shift_single]

lemma shift_commute {b : Fin 3 → ℤ} (h : ∀ i, b i = 0 ∨ factor (s i).label ≠ factor x.label)
    (k : ℤ) : Commute (shift el s b) (el x.label ^ k) := by
  have : ∀ i, Commute (el (s i).label ^ b i) (el x.label ^ k) := fun i ↦ by
    rcases h i with h | h
    · simp [h]
    · exact (H.comm _ _ h).zpow_zpow _ _
  exact ((this 0).mul_left (this 1)).mul_left (this 2)

omit H in
lemma corner_add_mem (a : Fin 3 → Bool) (p : Fin 3) {i : ℤ} (hi : i ∈ Set.uIcc 0 (side s a p).exp)
    : corner s a p + i ∈ Set.uIcc 0 (s p).exp := by
  unfold corner side at *
  split_ifs at * <;> simp only [Set.mem_uIcc, Letter.exp_inv] at * <;> omega

omit H in
lemma corner_mem (a : Fin 3 → Bool) (p : Fin 3) : corner s a p ∈ Set.uIcc 0 (s p).exp := by
  unfold corner
  split_ifs <;> simp

omit H in
@[simp] lemma side_label (a : Fin 3 → Bool) (p : Fin 3) : (side s a p).label = (s p).label := by
  unfold side
  split_ifs <;> simp

lemma side_prop (a : Fin 3 → Bool) (p : Fin 3) : P (side s a p) := by
  unfold side
  split_ifs
  exacts [H.prop_inv p, H.prop p]

/-- Swap a shift and the letter of a marked edge. -/
lemma allowed_side_letter (hx : P x) (hX : edge el v x ⊆ X) (hC : edge el v x ⊆ C)
    {a : Fin 3 → Bool} {p : Fin 3} (hp : factor (s p).label ≠ factor x.label)
    (ha : ∀ i, a i → factor (s i).label ≠ factor x.label)
    (hf : Disjoint (edge el v x) I ∨ ∃ i, i ≠ p ∧ a i) :
    Allowed el factor P X' (v * shift el s (corner s a)) (side s a p) x := by
  refine ⟨by simpa, H.side_prop a p, hx, ?_⟩
  rintro _ ⟨i, hi, j, hj, rfl⟩
  have hb : ∀ q, (corner s a + Pi.single p i : Fin 3 → ℤ) q = 0 ∨
      factor (s q).label ≠ factor x.label := by
    intro q
    by_cases hq : q = p
    · subst hq; exact .inr hp
    · by_cases haq : a q
      · exact .inr (ha q haq)
      · left; simp [corner, haq, hq]
  have e : v * shift el s (corner s a) * el (side s a p).label ^ i * el x.label ^ j =
      v * el x.label ^ j * shift el s (corner s a + Pi.single p i) := by
    rw [side_label, mul_assoc v, H.shift_mul_zpow, mul_assoc, (H.shift_commute hb j).eq, mul_assoc]
  have hm : v * el x.label ^ j ∈ edge el v x := ⟨j, hj, rfl⟩
  rw [e]
  refine H.mem_shift (hX hm) (hC hm) (fun q ↦ ?_) ?_
  · by_cases hq : q = p
    · subst hq; simpa using corner_add_mem a q hi
    · simpa [hq] using corner_mem a q
  · refine hf.imp (fun h ↦ Set.disjoint_left.1 h hm) ?_
    rintro ⟨q, hq, haq⟩
    exact ⟨q, by simp [hq, corner, haq]⟩

/-- Swap two shifts. -/
lemma allowed_side_side (hX : v ∈ X) (hC : v ∈ C) {a : Fin 3 → Bool} {p q : Fin 3} (hpq : p ≠ q)
    (hf : v ∉ I ∨ ∃ i, i ≠ p ∧ i ≠ q ∧ a i) :
    Allowed el factor P X' (v * shift el s (corner s a)) (side s a p) (side s a q) := by
  refine ⟨by simpa using H.inj.ne hpq, H.side_prop a p, H.side_prop a q, ?_⟩
  rintro _ ⟨i, hi, j, hj, rfl⟩
  have e : v * shift el s (corner s a) * el (side s a p).label ^ i * el (side s a q).label ^ j =
      v * shift el s (corner s a + Pi.single p i + Pi.single q j) := by
    rw [side_label, side_label, mul_assoc v, H.shift_mul_zpow, mul_assoc, H.shift_mul_zpow]
  rw [e]
  refine H.mem_shift hX hC (fun m ↦ ?_) ?_
  · by_cases hm : m = p
    · subst hm; simpa [hpq] using corner_add_mem a m hi
    · by_cases hm' : m = q
      · subst hm'; simpa [hm] using corner_add_mem a m hj
      · simpa [hm, hm'] using corner_mem a m
  · refine hf.imp id ?_
    rintro ⟨m, hm, hm', ha⟩
    exact ⟨m, by simp [hm, hm', corner, ha]⟩

omit H in
@[simp] lemma shift_corner_nil : shift el s (corner s fun _ ↦ false) = 1 := by
  simp [corner, shift]

omit H in
lemma shift_corner_one (p : Fin 3) :
    shift el s (corner s fun i ↦ decide (i = p)) = (s p).val el := by
  fin_cases p <;> simp [corner, shift, Letter.val]

lemma shift_corner_two {p q : Fin 3} (h : p ≠ q) :
    shift el s (corner s fun i ↦ decide (i = p ∨ i = q)) = (s p).val el * (s q).val el := by
  have e : corner s (fun i ↦ decide (i = p ∨ i = q)) =
      Pi.single p (s p).exp + Pi.single q (s q).exp := by
    ext i
    by_cases hp : i = p
    · subst hp; simp [corner, h]
    · by_cases hq : i = q
      · subst hq; simp [corner, hp]
      · simp [corner, hp, hq]
  rw [e, H.shift_add, shift_single, shift_single, Letter.val, Letter.val]

/-- Homotopy with swaps allowed over `X'`. -/
local notation "Hom'" => Homot el (Allowed el factor P X')

/-- A marked edge moves along a second shift of another factor. -/
lemma strip (hx : P x) (hX : edge el v x ⊆ X) (hC : edge el v x ⊆ C) {p q : Fin 3} (hpq : p ≠ q)
    (hp : factor (s p).label ≠ factor x.label) (hq : factor (s q).label ≠ factor x.label)
    (w : List (Letter Λ)) :
    Hom' 2 (v * (s p).val el) (s q :: (s p)⁻¹ :: x :: w) (x :: s q :: (s p)⁻¹ :: w) := by
  have h₁ : Allowed el factor P X' (v * (s p).val el * (s q).val el) (s p)⁻¹ x := by
    have := H.allowed_side_letter hx hX hC (a := fun i ↦ decide (i = p ∨ i = q)) (p := p) hp
      (by simp only [decide_eq_true_eq]; rintro i (rfl | rfl) <;> assumption)
      (.inr ⟨q, hpq.symm, by simp⟩)
    rw [H.shift_corner_two hpq] at this
    simpa [side, mul_assoc] using this
  have h₂ : Allowed el factor P X' (v * (s p).val el) (s q) x := by
    have := H.allowed_side_letter hx hX hC (a := fun i ↦ decide (i = p)) (p := q) hq
      (by simp only [decide_eq_true_eq]; rintro i rfl; assumption)
      (.inr ⟨p, hpq, by simp⟩)
    rw [shift_corner_one] at this
    simpa [side, hpq.symm] using this
  exact (Homot.cons _ (.swap _ _ _ w h₁)).trans (n := 1) (.swap _ _ _ _ h₂)

/-- The three rectangles at a corner of the cube of shifts. -/
lemma cube (hX : v ∈ X) (hC : v ∈ C) {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (w : List (Letter Λ)) :
    Hom' 3 (v * (s p).val el) (s q :: (s p)⁻¹ :: s r :: (s q)⁻¹ :: w) (s r :: (s p)⁻¹ :: w) := by
  have h₁ : Allowed el factor P X' (v * (s p).val el * (s q).val el) (s p)⁻¹ (s r) := by
    have := H.allowed_side_side hX hC (a := fun i ↦ decide (i = p ∨ i = q)) (p := p) (q := r) hpr
      (.inr ⟨q, hpq.symm, hqr, by simp⟩)
    rw [H.shift_corner_two hpq] at this
    simpa [side, mul_assoc, hpr.symm, hqr.symm] using this
  have h₂ : Allowed el factor P X' (v * (s p).val el) (s q) (s r) := by
    have := H.allowed_side_side hX hC (a := fun i ↦ decide (i = p)) (p := q) (q := r) hqr
      (.inr ⟨p, hpq, hpr, by simp⟩)
    rw [shift_corner_one] at this
    simpa [side, hpq.symm, hpr.symm] using this
  have h₃ : Allowed el factor P X' (v * (s p).val el * (s r).val el * (s q).val el)
      (s p)⁻¹ (s q)⁻¹ := by
    have := H.allowed_side_side hX hC (a := fun _ ↦ true) (p := p) (q := q) hpq
      (.inr ⟨r, hpr.symm, hqr.symm, by simp⟩)
    have e : shift el s (corner s fun _ ↦ true) =
        (s p).val el * (s r).val el * (s q).val el := by
      have : corner s (fun _ ↦ true) =
          Pi.single p (s p).exp + Pi.single r (s r).exp + Pi.single q (s q).exp := by
        ext i
        have : i = p ∨ i = q ∨ i = r := by omega
        rcases this with rfl | rfl | rfl <;> simp [corner, *, Ne.symm]
      rw [this, H.shift_add, H.shift_add, shift_single, shift_single, shift_single]
      rfl
    rw [e] at this
    simpa [side, mul_assoc] using this
  have e₁ := Homot.cons (el := el) (s q) (.swap _ _ _ ((s q)⁻¹ :: w) h₁)
  have e₂ := Homot.swap (el := el) _ _ _ ((s p)⁻¹ :: (s q)⁻¹ :: w) h₂
  have e₃ := Homot.cons (el := el) (s r) (.cons (s q) (.swap _ _ _ w h₃))
  exact ((e₁.trans e₂).trans e₃).trans (n := 0) (.cons _ (.cancel _ _ _))

/-- A marked edge that need not be moved by a full shift: the shift `p` can be undone. -/
lemma strip_partial (hx : P x) (hX : edge el v x ⊆ X) (hC : edge el v x ⊆ C)
    (hI : Disjoint (edge el v x) I) {p q : Fin 3} (hpq : p ≠ q)
    (hq : factor (s q).label ≠ factor x.label) (w : List (Letter Λ)) :
    Hom' 3 (v * (s p).val el) (s q :: (s p)⁻¹ :: x :: s p :: (s q)⁻¹ :: w)
      ((s p)⁻¹ :: x :: s p :: w) := by
  have h₁ : Allowed el factor P X' (v * (s p).val el) (s q) (s p)⁻¹ := by
    have := H.allowed_side_side (hX (self_mem_edge v x)) (hC (self_mem_edge v x))
      (a := fun i ↦ decide (i = p)) (p := q) (q := p) hpq.symm
      (.inl (Set.disjoint_left.1 hI (self_mem_edge v x)))
    rw [shift_corner_one] at this
    simpa [side, hpq.symm] using this
  have h₂ : Allowed el factor P X' (v * (s p).val el * (s p)⁻¹.val el) (s q) x := by
    have := H.allowed_side_letter hx hX hC (a := fun _ ↦ false) (p := q) hq (by simp) (.inl hI)
    simpa [side] using this
  have h₃ : Allowed el factor P X' (v * (s p).val el * (s p)⁻¹.val el * x.val el) (s q) (s p) := by
    have := H.allowed_side_side (hX (end_mem_edge v x)) (hC (end_mem_edge v x))
      (a := fun _ ↦ false) (p := q) (q := p) hpq.symm
      (.inl (Set.disjoint_left.1 hI (end_mem_edge v x)))
    simpa [side] using this
  have e₁ := Homot.swap (el := el) _ _ _ (x :: s p :: (s q)⁻¹ :: w) h₁
  have e₂ := Homot.cons (el := el) (s p)⁻¹ (.swap _ _ _ (s p :: (s q)⁻¹ :: w) h₂)
  have e₃ := Homot.cons (el := el) (s p)⁻¹ (.cons x (.swap _ _ _ ((s q)⁻¹ :: w) h₃))
  exact ((e₁.trans e₂).trans e₃).trans (n := 0) (.cons _ (.cons _ (.cons _ (.cancel _ _ _))))

/-- The same for the shift `p` itself. -/
lemma undo_partial (hx : P x) (hX : edge el v x ⊆ X) (hC : edge el v x ⊆ C)
    (hI : Disjoint (edge el v x) I) {p : Fin 3} (hp : factor (s p).label ≠ factor x.label)
    (w : List (Letter Λ)) :
    Hom' 1 (v * (s p).val el) ((s p)⁻¹ :: x :: s p :: w) (x :: w) := by
  have h : Allowed el factor P X' (v * (s p).val el) (s p)⁻¹ x := by
    have := H.allowed_side_letter hx hX hC (a := fun i ↦ decide (i = p)) (p := p) hp
      (by simp only [decide_eq_true_eq]; rintro i rfl; assumption) (.inl hI)
    rw [shift_corner_one] at this
    simpa [side] using this
  have e := Homot.cancel (el := el) (A := Allowed el factor P X')
    (v * (s p).val el * x.val el) (s p)⁻¹ w
  rw [Letter.inv_inv'] at e
  exact (Homot.swap _ _ _ (s p :: w) h).trans (n := 0) (.cons x e)

end PushData

/-! ### The push -/

/-- The path from the end of the shift `p` to the end of the shift `q`. -/
def conn (s : Fin 3 → Letter Λ) (p q : Fin 3) : List (Letter Λ) :=
  if p = q then [] else [s q, (s p)⁻¹]

open Classical in
variable (factor) in
/-- A shift whose factor is not the one of `x`. -/
noncomputable def dir (s : Fin 3 → Letter Λ) (x : Letter Λ) : Fin 3 :=
  if factor (s 0).label = factor x.label then 1 else 0

open Classical in
variable (el) in
/-- Marked vertices move along the shift `0`. -/
noncomputable def pushVertex (s : Fin 3 → Letter Λ) (C : Set D) (g : D) : D :=
  if g ∈ C then g * (s 0).val el else g

open Classical in
variable (el factor) in
/-- The path that replaces the letter `x` at `g`. -/
noncomputable def pushEdge (s : Fin 3 → Letter Λ) (C : Set D) (g : D) (x : Letter Λ) :
    List (Letter Λ) :=
  if edge el g x ⊆ C then conn s 0 (dir factor s x) ++ x :: conn s (dir factor s x) 0
  else (if g ∈ C then [(s 0)⁻¹] else []) ++ x :: (if g * x.val el ∈ C then [s 0] else [])

lemma invPath_conn (s : Fin 3 → Letter Λ) (p q : Fin 3) : invPath (conn s p q) = conn s q p := by
  unfold conn
  by_cases h : p = q
  · simp [h]
  · simp [h, Ne.symm h]

/-- A path whose vertices are not marked does not change. -/
lemma substPath_pushEdge_eq (s : Fin 3 → Letter Λ) (C : Set D) {u : List (Letter Λ)} {g : D}
    (h : ∀ u₁ u₂, u = u₁ ++ u₂ → g * pathVal el u₁ ∉ C) :
    substPath el (pushEdge el factor s C) g u = u := by
  induction u generalizing g with
  | nil => rfl
  | cons x u ih =>
    have h₀ : g ∉ C := by simpa using h [] (x :: u) rfl
    have h₁ : g * x.val el ∉ C := by simpa using h [x] u rfl
    have h₂ : ¬ edge el g x ⊆ C := fun h ↦ h₀ (h (self_mem_edge g x))
    rw [substPath, ih fun u₁ u₂ hu ↦ by simpa [mul_assoc] using h (x :: u₁) u₂ (by simp [hu])]
    simp [pushEdge, h₀, h₁, h₂]

lemma pushEdge_inv (s : Fin 3 → Letter Λ) (C : Set D) (g : D) (x : Letter Λ) :
    pushEdge el factor s C (g * x.val el) x⁻¹ = invPath (pushEdge el factor s C g x) := by
  have : dir factor s x⁻¹ = dir factor s x := by simp [dir]
  unfold pushEdge
  rw [edge_inv, this]
  split_ifs <;> simp_all [invPath_conn]

namespace PushData

variable {s : Fin 3 → Letter Λ} {C I : Set D} (H : PushData el factor P s X C I X')
include H

lemma dir_ne (x : Letter Λ) : factor (s (dir factor s x)).label ≠ factor x.label := by
  unfold dir
  split_ifs with h
  · rw [← h]; exact H.inj.ne (by decide)
  · exact h

lemma pushEdge_val (g : D) (x : Letter Λ) :
    pushVertex el s C g * pathVal el (pushEdge el factor s C g x) =
      pushVertex el s C (g * x.val el) := by
  unfold pushEdge
  by_cases h : edge el g x ⊆ C
  · have h₁ := h (self_mem_edge g x)
    have h₂ := h (end_mem_edge g x)
    simp only [h, ite_true, pushVertex, h₁, h₂, pathVal_append, pathVal_cons]
    unfold conn
    split_ifs with h₀ h₀' h₀'
    · have := (Letter.commute H.comm (H.dir_ne x)).eq
      rw [← h₀] at this
      simp [mul_assoc, this]
    · exact absurd h₀.symm h₀'
    · exact absurd h₀'.symm h₀
    · have e₁ := (Letter.commute H.comm (H.dir_ne x)).eq
      have e₂ := (Letter.commute H.comm (x := s (dir factor s x)) (y := s 0)
        (H.inj.ne (Ne.symm h₀))).eq
      simp only [pathVal_cons, pathVal_nil, Letter.val_inv, mul_one, mul_assoc]
      rw [← mul_assoc ((s 0).val el) _ (((s 0).val el)⁻¹ * _), ← e₂]
      simp only [mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc _ (x.val el), e₁, mul_assoc, ← mul_assoc _ ((s 0).val el), e₂]
      simp
  · simp only [h, ite_false, pushVertex]
    split_ifs <;> simp [mul_assoc]

local notation "Hom'" => Homot el (Allowed el factor P X')

/-- A marked edge can be moved to any shift `r` of another factor. -/
lemma edge_full (hx : P x) (hX : edge el v x ⊆ X) (hC : edge el v x ⊆ C) {r : Fin 3}
    (hr : factor (s r).label ≠ factor x.label) :
    Hom' 8 (v * (s 0).val el) (pushEdge el factor s C v x) (conn s 0 r ++ x :: conn s r 0) := by
  have hd := H.dir_ne x
  have h0 : dir factor s x = 0 ∨ factor (s 0).label = factor x.label := by
    unfold dir; split_ifs with h
    exacts [.inr h, .inl rfl]
  rw [pushEdge, ite_eq_left hC]
  generalize dir factor s x = d at *
  by_cases hdr : d = r
  · subst hdr; exact .refl _ _ _
  by_cases hd0 : d = 0
  · subst hd0
    have h := H.strip hx hX hC hdr hd hr [s 0, (s r)⁻¹]
    have hdr' := Ne.symm hdr
    simp only [conn, hdr, hdr', ite_true, ite_false, List.nil_append, List.cons_append]
    refine Homot.weaken (m := 2 + 0) (h.trans ?_).symm (by omega)
    refine .cons _ ?_
    have := Homot.inv_cancel (el := el) (A := Allowed el factor P X')
      (v * (s 0).val el * x.val el) [s 0, (s r)⁻¹] []
    simpa using this
  · have h0 := h0.resolve_left hd0
    have hr0 : r ≠ 0 := by rintro rfl; exact hr h0
    have hd0' := Ne.symm hd0
    simp only [conn, hd0, hd0', hr0, hr0.symm, ite_false, List.cons_append, List.nil_append]
    have e₁ : Hom' 0 (v * (s 0).val el) (s d :: (s 0)⁻¹ :: s r :: (s d)⁻¹ :: s d :: (s r)⁻¹ ::
        x :: s 0 :: (s d)⁻¹ :: []) (s d :: (s 0)⁻¹ :: x :: s 0 :: (s d)⁻¹ :: []) := by
      refine .cons _ (.cons _ ?_)
      have := Homot.cancel_inv (el := el) (A := Allowed el factor P X')
        (v * (s 0).val el * (s d).val el * (s 0)⁻¹.val el) [s r, (s d)⁻¹]
        (x :: s 0 :: (s d)⁻¹ :: [])
      simpa using this
    have e₂ := H.cube (hX (self_mem_edge v x)) (hC (self_mem_edge v x)) hd0' hr0.symm hdr
      (s d :: (s r)⁻¹ :: x :: s 0 :: (s d)⁻¹ :: [])
    have c : v * (s 0).val el * (s r).val el * (s 0)⁻¹.val el = v * (s r).val el := by
      have := (Letter.commute H.comm (x := s 0) (y := s r) (H.inj.ne hr0.symm)).eq
      rw [mul_assoc v, this]; simp [mul_assoc]
    have e₃ : Hom' 2 (v * (s 0).val el) (s r :: (s 0)⁻¹ :: s d :: (s r)⁻¹ :: x :: s 0 ::
        (s d)⁻¹ :: []) (s r :: (s 0)⁻¹ :: x :: s d :: (s r)⁻¹ :: s 0 :: (s d)⁻¹ :: []) := by
      refine .cons _ (.cons _ ?_)
      rw [c]
      exact H.strip hx hX hC (Ne.symm hdr) hr hd _
    have e₄ : Hom' 3 (v * (s 0).val el) (s r :: (s 0)⁻¹ :: x :: s d :: (s r)⁻¹ :: s 0 ::
        (s d)⁻¹ :: []) (s r :: (s 0)⁻¹ :: x :: s 0 :: (s r)⁻¹ :: []) := by
      refine .cons _ (.cons _ (.cons _ ?_))
      rw [c, mul_assoc, (Letter.commute H.comm hr).eq, ← mul_assoc]
      exact H.cube (hX (end_mem_edge v x)) (hC (end_mem_edge v x)) (Ne.symm hdr) hr0 hd0 []
    exact ((e₁.symm.trans e₂).trans e₃).trans e₄

open Classical in
/-- An edge without points in `I`: the shift `0` at its marked ends can be undone. -/
lemma edge_partial (hx : P x) (hX : edge el v x ⊆ X) (hI : Disjoint (edge el v x) I) :
    Hom' 3 (pushVertex el s C v) (pushEdge el factor s C v x)
      ((if v ∈ C then [(s 0)⁻¹] else []) ++ x :: (if v * x.val el ∈ C then [s 0] else [])) := by
  by_cases hC : edge el v x ⊆ C
  · have h₁ := hC (self_mem_edge v x)
    have h₂ := hC (end_mem_edge v x)
    have hd := H.dir_ne x
    simp only [pushVertex, pushEdge, hC, h₁, h₂, ite_true]
    generalize dir factor s x = d at *
    by_cases hd0 : d = 0
    · subst hd0
      simpa [conn] using ((H.undo_partial hx hX hC hI hd []).symm.weaken (n := 3) (by omega))
    · simpa [conn, hd0, Ne.symm hd0] using H.strip_partial hx hX hC hI (Ne.symm hd0) hd []
  · rw [pushEdge, ite_eq_right hC]
    exact .refl _ _ _

/-- The push of one face. A rectangle over `X` that is marked or has no points in `I` becomes a
path with a filling by at most 33 rectangles over `X'`. -/
theorem face (hA : Allowed el factor P X v x y)
    (hC : cell el v x y ⊆ C ∨ Disjoint (cell el v x y) I) :
    Hom' 33 (pushVertex el s C v)
      (pushEdge el factor s C v x ++ pushEdge el factor s C (v * x.val el) y)
      (pushEdge el factor s C v y ++ pushEdge el factor s C (v * y.val el) x) := by
  classical
  obtain ⟨hf, hx, hy, hX⟩ := hA
  have hs := cell_symm (v := v) H.comm hf
  have i₁ := edge_subset_cell (el := el) v x y
  have i₂ := edge_subset_cell' (el := el) v x y
  have i₃ : edge el v y ⊆ cell el v x y := hs ▸ edge_subset_cell v y x
  have i₄ : edge el (v * y.val el) x ⊆ cell el v x y := hs ▸ edge_subset_cell' v y x
  have hxy := (Letter.commute H.comm hf).eq
  rcases hC with hC | hI
  · obtain ⟨r, hrx, hry⟩ : ∃ r, factor (s r).label ≠ factor x.label ∧
        factor (s r).label ≠ factor y.label := by
      by_contra! h
      have a : ∀ r, factor (s r).label = factor x.label ∨ factor (s r).label = factor y.label :=
        fun r ↦ or_iff_not_imp_left.2 (h r)
      have i := fun p q (hpq : p ≠ q) ↦ H.inj.ne hpq
      have i₁ := i 0 1 (by decide)
      have i₂ := i 0 2 (by decide)
      have i₃ := i 1 2 (by decide)
      rcases a 0 with h₀ | h₀ <;> rcases a 1 with h₁ | h₁ <;> rcases a 2 with h₂ | h₂ <;>
        simp_all
    have hv : v ∈ C := hC (i₁ (self_mem_edge v x))
    have hvx : v * x.val el ∈ C := hC (i₁ (end_mem_edge v x))
    have hvy : v * y.val el ∈ C := hC (i₃ (end_mem_edge v y))
    -- both sides of the rectangle move to the shift `r`
    have two : ∀ {x y : Letter Λ}, P x → P y → factor (s r).label ≠ factor x.label →
        factor (s r).label ≠ factor y.label → edge el v x ⊆ cell el v x y →
        edge el v x ⊆ X → edge el v x ⊆ C → edge el (v * x.val el) y ⊆ X →
        edge el (v * x.val el) y ⊆ C →
        Hom' 16 (v * (s 0).val el)
          (pushEdge el factor s C v x ++ pushEdge el factor s C (v * x.val el) y)
          (conn s 0 r ++ x :: y :: conn s r 0) := by
      intro x y hx hy hrx hry _ h₁ h₂ h₃ h₄
      have e₁ := (H.edge_full hx h₁ h₂ hrx).append_right (pushEdge el factor s C (v * x.val el) y)
      have e₂ := H.edge_full hy h₃ h₄ hry
      have c : v * (s 0).val el * pathVal el (conn s 0 r ++ x :: conn s r 0) =
          v * x.val el * (s 0).val el := by
        have h := H.pushEdge_val v x
        have : pathVal el (pushEdge el factor s C v x) =
            pathVal el (conn s 0 r ++ x :: conn s r 0) :=
          (H.edge_full hx h₁ h₂ hrx).pathVal_eq fun _ _ _ h ↦ Letter.commute H.comm h.1
        rw [this] at h
        simpa [pushVertex, h₂ (self_mem_edge v x), h₂ (end_mem_edge v x)] using h
      rw [← c] at e₂
      have e₃ := Homot.append_left _ e₂
      have e₄ := Homot.append_left (el := el) (A := Allowed el factor P X')
        (g := v * (s 0).val el) (conn s 0 r ++ [x])
        (Homot.cancel_inv _ (conn s r 0) (y :: conn s r 0))
      rw [invPath_conn] at e₄
      have := (e₁.trans e₃).trans (n := 0) (by simpa using e₄)
      simpa using this
    have a₁ := two hx hy hrx hry i₁ (i₁.trans hX) (i₁.trans hC) (i₂.trans hX) (i₂.trans hC)
    have a₂ := two hy hx hry hrx (edge_subset_cell v y x) (i₃.trans hX) (i₃.trans hC)
      (i₄.trans hX) (i₄.trans hC)
    have mid : Allowed el factor P X' (v * (s r).val el) x y := by
      refine ⟨hf, hx, hy, ?_⟩
      rintro _ ⟨i, hi, j, hj, rfl⟩
      have h₁ : v * el x.label ^ i * el y.label ^ j ∈ cell el v x y := ⟨i, hi, j, hj, rfl⟩
      have := H.mem_shift (b := Pi.single r (s r).exp) (hX h₁) (hC h₁)
        (fun m ↦ by by_cases h : m = r
                    · subst h; simp
                    · simp [h]) (.inr ⟨r, by simp⟩)
      rw [shift_single] at this
      convert this using 1
      have c₁ := ((H.comm _ _ hrx).zpow_zpow (s r).exp i).eq
      have c₂ := ((H.comm _ _ hry).zpow_zpow (s r).exp j).eq
      simp only [Letter.val, mul_assoc]
      rw [← mul_assoc (el (s r).label ^ _), c₁, mul_assoc, c₂]
    have c : v * (s 0).val el * pathVal el (conn s 0 r) = v * (s r).val el := by
      unfold conn
      split_ifs with h
      · simp [h]
      · have := (Letter.commute H.comm (x := s 0) (y := s r) (H.inj.ne h)).eq
        simp only [pathVal_cons, pathVal_nil, mul_one, Letter.val_inv]
        rw [← mul_assoc, mul_assoc v, this]; simp [mul_assoc]
    rw [← c] at mid
    have a₃ := Homot.append_left _ (.swap _ x y (conn s r 0) mid)
    simpa [pushVertex, hv] using (a₁.trans a₃).trans a₂.symm
  · have two : ∀ {x y : Letter Λ}, P x → P y → edge el v x ⊆ X → Disjoint (edge el v x) I →
        edge el (v * x.val el) y ⊆ X → Disjoint (edge el (v * x.val el) y) I →
        Hom' 6 (pushVertex el s C v)
          (pushEdge el factor s C v x ++ pushEdge el factor s C (v * x.val el) y)
          ((if v ∈ C then [(s 0)⁻¹] else []) ++ x :: y ::
            (if v * x.val el * y.val el ∈ C then [s 0] else [])) := by
      intro x y hx hy h₁ h₂ h₃ h₄
      have e₁ := (H.edge_partial hx h₁ h₂).append_right (pushEdge el factor s C (v * x.val el) y)
      have e₂ := H.edge_partial hy h₃ h₄
      have c : pushVertex el s C v * pathVal el ((if v ∈ C then [(s 0)⁻¹] else []) ++ x ::
          (if v * x.val el ∈ C then [s 0] else [])) = pushVertex el s C (v * x.val el) := by
        rw [← H.pushEdge_val v x,
          (H.edge_partial hx h₁ h₂).pathVal_eq fun _ _ _ h ↦ Letter.commute H.comm h.1]
      rw [← c] at e₂
      have e₃ := e₁.trans (Homot.append_left _ e₂)
      by_cases hm : v * x.val el ∈ C
      · have e₄ := Homot.append_left (el := el) (A := Allowed el factor P X')
          (g := pushVertex el s C v) ((if v ∈ C then [(s 0)⁻¹] else []) ++ [x])
          (.cancel _ (s 0) (y :: (if v * x.val el * y.val el ∈ C then [s 0] else [])))
        exact e₃.trans (n := 0) (by simpa [hm] using e₄)
      · simpa [hm] using e₃
    have a₁ := two hx hy (i₁.trans hX) (hI.mono_left i₁) (i₂.trans hX) (hI.mono_left i₂)
    have a₂ := two hy hx (i₃.trans hX) (hI.mono_left i₃) (i₄.trans hX) (hI.mono_left i₄)
    have mid : Allowed el factor P X' v x y :=
      ⟨hf, hx, hy, fun g hg ↦ H.mem (hX hg) (Set.disjoint_left.1 hI hg)⟩
    have c : pushVertex el s C v * pathVal el (if v ∈ C then [(s 0)⁻¹] else []) = v := by
      unfold pushVertex
      split_ifs <;> simp
    rw [← c] at mid
    have a₃ := Homot.append_left _
      (.swap _ x y (if v * x.val el * y.val el ∈ C then [s 0] else []) mid)
    rw [mul_assoc v, ← hxy, ← mul_assoc] at a₂
    exact ((a₁.trans a₃).trans a₂.symm).weaken (by omega)

/-- The push of a filling. -/
theorem push {n : ℕ} {u w : List (Letter Λ)}
    (h : Homot el (fun v x y ↦ Allowed el factor P X v x y ∧
      (cell el v x y ⊆ C ∨ Disjoint (cell el v x y) I)) n v u w) :
    Hom' (n * 33) (pushVertex el s C v) (substPath el (pushEdge el factor s C) v u)
      (substPath el (pushEdge el factor s C) v w) :=
  h.subst _ _ H.pushEdge_val (pushEdge_inv s C) (fun _ _ _ h ↦ Letter.commute H.comm h.1.1)
    fun _ _ _ h ↦ H.face h.1 h.2

end PushData

end DehnSPF
