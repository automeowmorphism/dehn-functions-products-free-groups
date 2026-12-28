module

public import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic

/-!
# Commutators and words

Every element `x` of a term of the lower central series of a group with generators `b` has an
expansion: an integral combination `T` of words, which is what remains of `x` in associative
algebras. The combination of the left-normed commutators of the words of `T` is a multiple of `x`,
up to the next term of the series.
-/

@[expose] public section

open scoped commutatorElement

namespace DehnSPF

universe u

variable {F : Type u} {A : Type*} [Group F] [AddCommGroup A]

variable (F) in
/-- The lower central series, starting with `F` at `0`. -/
abbrev lcs (m : ℕ) : Subgroup F := (⊤ : Subgroup F).lowerCentralSeries m

lemma lcs_succ_le (m : ℕ) : lcs F (m + 1) ≤ lcs F m :=
  (⊤ : Subgroup F).lowerCentralSeries_antitone (Nat.le_succ m)

lemma bracket_mem {p q : ℕ} {x y : F} (hx : x ∈ lcs F p) (hy : y ∈ lcs F q) :
    ⁅x, y⁆ ∈ lcs F (p + q + 1) :=
  Subgroup.commutator_lowerCentralSeries_le _ p q (Subgroup.commutator_mem_commutator hx hy)

/-- A function that is additive on a term of the lower central series and vanishes on the next. -/
structure IsChar (m : ℕ) (χ : F → A) : Prop where
  add (x y : F) : x ∈ lcs F m → y ∈ lcs F m → χ (x * y) = χ x + χ y
  zero (x : F) : x ∈ lcs F (m + 1) → χ x = 0

namespace IsChar

variable {χ : F → A} {m p q r : ℕ} {x y u b : F}

lemma inv (h : IsChar m χ) (hx : x ∈ lcs F m) : χ x⁻¹ = -χ x := by
  have h₁ := h.add x x⁻¹ hx (inv_mem hx)
  rw [mul_inv_cancel, h.zero 1 (one_mem _)] at h₁
  exact (neg_eq_of_add_eq_zero_right h₁.symm).symm

lemma conj (h : IsChar m χ) (g : F) (hx : x ∈ lcs F m) : χ (g * x * g⁻¹) = χ x := by
  have h₁ : ⁅g, x⁆ ∈ lcs F (m + 1) := by
    have := bracket_mem (p := 0) (x := g) (by simp) hx
    rwa [zero_add] at this
  have h₂ : g * x * g⁻¹ = ⁅g, x⁆ * x := by rw [commutatorElement_def]; group
  rw [h₂, h.add _ _ (lcs_succ_le m h₁) hx, h.zero _ h₁, zero_add]

/-- Bracketing with a fixed element on the right. -/
lemma bracket_right (h : IsChar (p + q + 1) χ) (hb : b ∈ lcs F q) :
    IsChar p fun x : F ↦ χ ⁅x, b⁆ where
  add x y hx hy := by
    have h₁ := bracket_mem hy hb
    have h₂ : ⁅x * y, b⁆ = x * ⁅y, b⁆ * x⁻¹ * ⁅x, b⁆ := by simp only [commutatorElement_def]; group
    rw [h₂, h.add _ _ ?_ (bracket_mem hx hb), h.conj x h₁, add_comm]
    have := bracket_mem (p := 0) (x := x) (by simp) h₁
    have h₃ : x * ⁅y, b⁆ * x⁻¹ = ⁅x, ⁅y, b⁆⁆ * ⁅y, b⁆ := by simp only [commutatorElement_def]; group
    rw [h₃]
    exact mul_mem (lcs_succ_le _ (by rwa [zero_add] at this)) h₁
  zero x hx := h.zero _ (by
    have := bracket_mem hx hb; rwa [show p + 1 + q + 1 = p + q + 1 + 1 by omega] at this)

/-- Brackets are antisymmetric. -/
lemma swap (h : IsChar (p + q + 1) χ) (hx : x ∈ lcs F p) (hy : y ∈ lcs F q) :
    χ ⁅y, x⁆ = -χ ⁅x, y⁆ := by
  rw [← commutatorElement_inv, h.inv (bracket_mem hx hy)]

/-- Bracketing with a fixed element on the left. -/
lemma bracket_left (h : IsChar (p + q + 1) χ) (hu : u ∈ lcs F p) :
    IsChar q fun x ↦ χ ⁅u, x⁆ := by
  have h' : IsChar (q + p + 1) χ := by rwa [add_comm q p]
  have h₁ := h'.bracket_right hu
  refine ⟨fun x y hx hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [h'.swap (mul_mem hx hy) hu, h'.swap hx hu, h'.swap hy hu, h₁.add x y hx hy, neg_add]
  · rw [h'.swap (lcs_succ_le q hx) hu, h₁.zero x hx, neg_zero]

lemma cast (h : IsChar m χ) (e : m = r) : IsChar r χ := e ▸ h

/-- The Jacobi identity. -/
lemma jacobi (h : IsChar (p + q + r + 2) χ) (hu : u ∈ lcs F p) (hx : x ∈ lcs F q)
    (hb : b ∈ lcs F r) : χ ⁅u, ⁅x, b⁆⁆ = χ ⁅⁅u, x⁆, b⁆ - χ ⁅⁅u, b⁆, x⁆ := by
  -- the three terms of the Hall-Witt identity
  have key : ∀ {p q r : ℕ} {x y z : F}, IsChar (p + q + r + 2) χ → x ∈ lcs F p → y ∈ lcs F q →
      z ∈ lcs F r → ⁅⁅x, y⁆, y * z * y⁻¹⁆ ∈ lcs F (p + q + r + 2) ∧
        χ ⁅⁅x, y⁆, y * z * y⁻¹⁆ = χ ⁅⁅x, y⁆, z⁆ := by
    intro p q r x y z h hx hy hz
    have h₁ := bracket_mem hx hy
    have h₂ : y * z * y⁻¹ = ⁅y, z⁆ * z := by rw [commutatorElement_def]; group
    have h₃ : ⁅y, z⁆ ∈ lcs F (r + 1) := by
      have := bracket_mem hy hz
      exact (⊤ : Subgroup F).lowerCentralSeries_antitone (by omega) this
    have h₄ : y * z * y⁻¹ ∈ lcs F r := by rw [h₂]; exact mul_mem (lcs_succ_le r h₃) hz
    have h₅ := (h.cast (show p + q + r + 2 = (p + q + 1) + r + 1 by omega)).bracket_left h₁
    refine ⟨?_, ?_⟩
    · have := bracket_mem h₁ h₄
      rwa [show p + q + 1 + r + 1 = p + q + r + 2 by omega] at this
    · rw [h₂, h₅.add _ _ (lcs_succ_le r h₃) hz, h₅.zero _ h₃, zero_add]
  have k₁ := key h hu hx hb
  have k₂ := key (h.cast (show _ = q + r + p + 2 by omega)) hx hb hu
  have k₃ := key (h.cast (show _ = r + p + q + 2 by omega)) hb hu hx
  have hw : ⁅⁅u, x⁆, x * b * x⁻¹⁆ * ⁅⁅x, b⁆, b * u * b⁻¹⁆ * ⁅⁅b, u⁆, u * x * u⁻¹⁆ = 1 := by
    simp only [commutatorElement_def]; group
  have m₂ : ⁅⁅x, b⁆, b * u * b⁻¹⁆ ∈ lcs F (p + q + r + 2) := by
    have := k₂.1; rwa [show q + r + p + 2 = p + q + r + 2 by omega] at this
  have m₃ : ⁅⁅b, u⁆, u * x * u⁻¹⁆ ∈ lcs F (p + q + r + 2) := by
    have := k₃.1; rwa [show r + p + q + 2 = p + q + r + 2 by omega] at this
  have h₁ := congrArg χ hw
  rw [h.add _ _ (mul_mem k₁.1 m₂) m₃, h.add _ _ k₁.1 m₂, k₁.2, k₂.2, k₃.2,
    h.zero 1 (one_mem _)] at h₁
  -- signs
  have s₁ : χ ⁅u, ⁅x, b⁆⁆ = -χ ⁅⁅x, b⁆, u⁆ :=
    (h.cast (show _ = (q + r + 1) + p + 1 by omega)).swap (bracket_mem hx hb) hu
  have s₂ : χ ⁅⁅b, u⁆, x⁆ = -χ ⁅⁅u, b⁆, x⁆ := by
    have := ((h.cast (show _ = (p + r + 1) + q + 1 by omega)).bracket_right hx).inv
      (bracket_mem hu hb)
    simpa [commutatorElement_inv] using this
  rw [s₂] at h₁
  rw [s₁, eq_sub_iff_add_eq, neg_add_eq_iff_eq_add]
  have h₂ : χ ⁅⁅u, x⁆, b⁆ + χ ⁅⁅x, b⁆, u⁆ = χ ⁅⁅u, b⁆, x⁆ := by
    rwa [← sub_eq_add_neg, sub_eq_zero] at h₁
  rw [← h₂, add_comm]

end IsChar

/-! ### Words -/

variable {B : Type*} (g : B → F)

/-- The left-normed commutator of `u` and the letters of a word. -/
def chain (u : F) (l : List B) : F := l.foldl (fun x b ↦ ⁅x, g b⁆) u

/-- The left-normed commutator of the letters of a word. -/
def brk : List B → F
  | [] => 1
  | b :: l => chain g (g b) l

lemma chain_append (u : F) (l : List B) (b : B) : chain g u (l ++ [b]) = ⁅chain g u l, g b⁆ := by
  simp [chain]

lemma chain_mem {u : F} {m : ℕ} (hu : u ∈ lcs F m) (l : List B) :
    chain g u l ∈ lcs F (m + l.length) := by
  induction l using List.reverseRecOn with
  | nil => simpa [chain] using hu
  | append_singleton l b ih =>
    rw [chain_append]
    have := bracket_mem ih (show g b ∈ lcs F 0 by simp)
    simpa [add_assoc] using this

lemma brk_append {l : List B} (hl : l ≠ []) (b : B) : brk g (l ++ [b]) = ⁅brk g l, g b⁆ := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.cons_append, brk, chain_append]

lemma brk_mem {l : List B} (hl : l ≠ []) : brk g l ∈ lcs F (l.length - 1) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  simpa [brk] using chain_mem g (show g a ∈ lcs F 0 by simp) l

/-- The value of a combination of words of length `k + 1`. -/
def evalT (T : List B →₀ ℤ) (f : List B → A) : A := T.sum fun l a ↦ a • f l

lemma evalT_add (T T' : List B →₀ ℤ) (f : List B → A) :
    evalT (T + T') f = evalT T f + evalT T' f :=
  Finsupp.sum_add_index' (by simp) (by simp [add_smul])

lemma evalT_sub (T T' : List B →₀ ℤ) (f : List B → A) :
    evalT (T - T') f = evalT T f - evalT T' f :=
  Finsupp.sum_sub_index (by simp [sub_smul])

lemma evalT_neg (T : List B →₀ ℤ) (f : List B → A) : evalT (-T) f = -evalT T f := by
  have := evalT_sub 0 T f
  simpa [evalT] using this

lemma evalT_map (T : List B →₀ ℤ) (h : List B → List B) (f : List B → A) :
    evalT (T.mapDomain h) f = evalT T fun l ↦ f (h l) :=
  Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])

lemma evalT_congr {T : List B →₀ ℤ} {f f' : List B → A} (h : ∀ l ∈ T.support, f l = f' l) :
    evalT T f = evalT T f' := Finsupp.sum_congr fun l hl ↦ by rw [h l hl]

/-- A function on `F` standing for the leading part of an element in an associative algebra, in
which `e b` is the leading part of the generator `g b`. -/
structure IsLead {R : Type*} [Ring R] (e : B → R) (lead : ℕ → F → R) : Prop where
  add (k : ℕ) (x y : F) : x ∈ lcs F k → y ∈ lcs F k → lead k (x * y) = lead k x + lead k y
  zero (k : ℕ) (x : F) : x ∈ lcs F (k + 1) → lead k x = 0
  gen (b : B) : lead 0 (g b) = e b
  bracket (k : ℕ) (x : F) (b : B) : x ∈ lcs F k →
    lead (k + 1) ⁅x, g b⁆ = lead k x * e b - e b * lead k x

lemma IsLead.isChar {R : Type*} [Ring R] {e : B → R} {lead : ℕ → F → R} (h : IsLead g e lead)
    (k : ℕ) : IsChar k (lead k) := ⟨h.add k, h.zero k⟩

/-- `T` is the expansion of `x` in words of length `k + 1`. -/
structure Expands {R : Type*} [Ring R] (e : B → R) (lead : ℕ → F → R) (k : ℕ) (x : F)
    (T : List B →₀ ℤ) : Prop where
  length (l : List B) : l ∈ T.support → l.length = k + 1
  lead_eq : evalT T (fun l ↦ (l.map e).prod) = lead k x
  op {A : Type u} [AddCommGroup A] (m : ℕ) (u : F) (χ : F → A) : u ∈ lcs F m →
    IsChar (m + k + 1) χ → evalT T (fun l ↦ χ (chain g u l)) = χ ⁅u, x⁆
  dyn {A : Type u} [AddCommGroup A] (χ : F → A) : IsChar k χ →
    evalT T (fun l ↦ χ (brk g l)) = (k + 1) • χ x

namespace Expands

variable {g} {R : Type*} [Ring R] {e : B → R} {lead : ℕ → F → R} {k : ℕ} {x y z : F}
  {T T' : List B →₀ ℤ}

lemma one (h : IsLead g e lead) (k : ℕ) : Expands g e lead k 1 0 where
  length l hl := by simp at hl
  lead_eq := by rw [h.zero k 1 (one_mem _)]; simp [evalT]
  op m u χ hu hχ := by rw [(hχ.bracket_left hu).zero 1 (one_mem _)]; simp [evalT]
  dyn χ hχ := by rw [hχ.zero 1 (one_mem _)]; simp [evalT]

lemma mul (h : IsLead g e lead) (hx : x ∈ lcs F k) (hy : y ∈ lcs F k)
    (h₁ : Expands g e lead k x T) (h₂ : Expands g e lead k y T') :
    Expands g e lead k (x * y) (T + T') where
  length l hl := by
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add hl) with hl | hl
    · exact h₁.length l hl
    · exact h₂.length l hl
  lead_eq := by rw [evalT_add, h.add k x y hx hy, h₁.lead_eq, h₂.lead_eq]
  op m u χ hu hχ := by
    rw [evalT_add, h₁.op m u χ hu hχ, h₂.op m u χ hu hχ, (hχ.bracket_left hu).add x y hx hy]
  dyn χ hχ := by rw [evalT_add, h₁.dyn χ hχ, h₂.dyn χ hχ, hχ.add x y hx hy, smul_add]

lemma inv (h : IsLead g e lead) (hx : x ∈ lcs F k) (h₁ : Expands g e lead k x T) :
    Expands g e lead k x⁻¹ (-T) where
  length l hl := h₁.length l (by simpa using hl)
  lead_eq := by rw [evalT_neg, h₁.lead_eq, (h.isChar g k).inv hx]
  op m u χ hu hχ := by rw [evalT_neg, h₁.op m u χ hu hχ, (hχ.bracket_left hu).inv hx]
  dyn χ hχ := by rw [evalT_neg, h₁.dyn χ hχ, hχ.inv hx, smul_neg]

lemma conj (h : IsLead g e lead) (hx : x ∈ lcs F k) (h₁ : Expands g e lead k x T) (z : F) :
    Expands g e lead k (z * x * z⁻¹) T where
  length := h₁.length
  lead_eq := by rw [h₁.lead_eq, (h.isChar g k).conj z hx]
  op m u χ hu hχ := by rw [h₁.op m u χ hu hχ, (hχ.bracket_left hu).conj z hx]
  dyn χ hχ := by rw [h₁.dyn χ hχ, hχ.conj z hx]

lemma gen (h : IsLead g e lead) (b : B) : Expands g e lead 0 (g b) (Finsupp.single [b] 1) where
  length l hl := by
    have := Finset.mem_singleton.1 (Finsupp.support_single_subset hl)
    simp [this]
  lead_eq := by simp [evalT, h.gen]
  op m u χ hu hχ := by simp [evalT, chain]
  dyn χ hχ := by simp [evalT, brk, chain]

lemma bracket (h : IsLead g e lead) (hx : x ∈ lcs F k) (h₁ : Expands g e lead k x T) (b : B) :
    Expands g e lead (k + 1) ⁅x, g b⁆
      (T.mapDomain (fun l ↦ l ++ [b]) - T.mapDomain (fun l ↦ b :: l)) where
  length l hl := by
    classical
    rcases Finset.mem_union.1 (Finsupp.support_sub hl) with hl | hl <;>
    · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hl)
      simp [h₁.length l' hl']
  lead_eq := by
    rw [evalT_sub, evalT_map, evalT_map, h.bracket k x b hx, ← h₁.lead_eq]
    simp [evalT, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, mul_assoc, Int.cast_comm]
  op m u χ hu hχ := by
    have hb : g b ∈ lcs F 0 := by simp
    have e₁ := h₁.op m u (fun x : F ↦ χ ⁅x, g b⁆) hu
      ((hχ.cast (show _ = (m + k + 1) + 0 + 1 by omega)).bracket_right (q := 0) hb)
    have e₂ := h₁.op (m + 1) ⁅u, g b⁆ χ (by simpa using bracket_mem hu hb)
      (hχ.cast (by omega))
    rw [evalT_sub, evalT_map, evalT_map,
      (hχ.cast (show _ = m + k + 0 + 2 by omega)).jacobi hu hx hb, ← e₁, ← e₂]
    simp only [chain_append]
    rfl
  dyn χ hχ := by
    have hb : g b ∈ lcs F 0 := by simp
    have e₁ := h₁.dyn (fun x : F ↦ χ ⁅x, g b⁆)
      ((hχ.cast (show _ = k + 0 + 1 by omega)).bracket_right (q := 0) hb)
    have e₂ := h₁.op 0 (g b) χ hb (hχ.cast (by omega))
    rw [evalT_sub, evalT_map, evalT_map]
    have e₃ : evalT T (fun l ↦ χ (brk g (l ++ [b]))) = evalT T fun l ↦ χ ⁅brk g l, g b⁆ :=
      evalT_congr fun l hl ↦ by
        rw [brk_append g (by rintro rfl; simpa using h₁.length _ hl)]
    have e₄ : evalT T (fun l ↦ χ (brk g (b :: l))) = χ ⁅g b, x⁆ := e₂
    rw [e₃, e₁, e₄, (hχ.cast (show _ = k + 0 + 1 by omega)).swap (q := 0) hx hb, sub_neg_eq_add]
    simp only [add_smul, one_smul]

/-- Every element of a term of the lower central series has an expansion. -/
theorem exists_expands (h : IsLead g e lead) (hg : Subgroup.closure (Set.range g) = ⊤) (k : ℕ) :
    ∀ x ∈ lcs F k, ∃ T, Expands g e lead k x T := by
  induction k with
  | zero =>
    intro x hx₀
    clear hx₀
    have hx : x ∈ Subgroup.closure (Set.range g) := by rw [hg]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx => obtain ⟨b, rfl⟩ := hx; exact ⟨_, gen h b⟩
    | one => exact ⟨0, one h 0⟩
    | mul x y _ _ h₁ h₂ =>
      obtain ⟨T, h₁⟩ := h₁
      obtain ⟨T', h₂⟩ := h₂
      exact ⟨_, h₁.mul h (by simp) (by simp) h₂⟩
    | inv x _ h₁ => obtain ⟨T, h₁⟩ := h₁; exact ⟨_, h₁.inv h (by simp)⟩
  | succ k ih =>
    -- commutators with an arbitrary element
    have key : ∀ z : F, ∀ y ∈ lcs F k, ∃ T, Expands g e lead (k + 1) ⁅y, z⁆ T := by
      intro z y hy
      have mem : ∀ z : F, ⁅y, z⁆ ∈ lcs F (k + 1) := fun z ↦ by
        simpa using bracket_mem hy (show z ∈ lcs F 0 by simp)
      have hz : z ∈ Subgroup.closure (Set.range g) := by rw [hg]; trivial
      induction hz using Subgroup.closure_induction with
      | mem z hz =>
        obtain ⟨b, rfl⟩ := hz
        obtain ⟨T, hT⟩ := ih y hy
        exact ⟨_, hT.bracket h hy b⟩
      | one => exact ⟨0, by simpa using one h (k + 1)⟩
      | mul z w _ _ h₁ h₂ =>
        obtain ⟨T, h₁⟩ := h₁
        obtain ⟨T', h₂⟩ := h₂
        have e : ⁅y, z * w⁆ = ⁅y, z⁆ * (z * ⁅y, w⁆ * z⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact ⟨_, h₁.mul h (mem z) ((inferInstance : (lcs F (k + 1)).Normal).conj_mem _ (mem w) z)
          (h₂.conj h (mem w) z)⟩
      | inv z _ h₁ =>
        obtain ⟨T, h₁⟩ := h₁
        have e : ⁅y, z⁻¹⁆ = z⁻¹ * ⁅y, z⁆⁻¹ * z⁻¹⁻¹ := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact ⟨_, (h₁.inv h (mem z)).conj h (inv_mem (mem z)) z⁻¹⟩
    intro x hx
    have hx' : x ∈ Subgroup.closure {w | ∃ y ∈ lcs F k, ∃ z ∈ (⊤ : Subgroup F), ⁅y, z⁆ = w} := by
      rwa [← Subgroup.commutator_def]
    have mem : ∀ {w}, w ∈ Subgroup.closure
        {w | ∃ y ∈ lcs F k, ∃ z ∈ (⊤ : Subgroup F), ⁅y, z⁆ = w} → w ∈ lcs F (k + 1) := by
      intro w hw
      rwa [← Subgroup.commutator_def] at hw
    clear hx
    induction hx' using Subgroup.closure_induction with
    | mem x hx => obtain ⟨y, hy, z, -, rfl⟩ := hx; exact key z y hy
    | one => exact ⟨0, one h _⟩
    | mul x y hx hy h₁ h₂ =>
      obtain ⟨T, h₁⟩ := h₁
      obtain ⟨T', h₂⟩ := h₂
      exact ⟨_, h₁.mul h (mem hx) (mem hy) h₂⟩
    | inv x hx h₁ => obtain ⟨T, h₁⟩ := h₁; exact ⟨_, h₁.inv h (mem hx)⟩

end Expands

open scoped IsMulCommutative in
open Classical in
/-- The quotient map of a term of the lower central series by the next. -/
theorem exists_isChar (k : ℕ) : ∃ (A : Type u) (_ : AddCommGroup A) (χ : F → A), IsChar k χ ∧
    ∀ x ∈ lcs F k, χ x = 0 → x ∈ lcs F (k + 1) := by
  have cen : ∀ y ∈ lcs F k, (y : F ⧸ lcs F (k + 1)) ∈ Subgroup.center (F ⧸ lcs F (k + 1)) := by
    intro y hy
    rw [Subgroup.mem_center_iff]
    intro z
    induction z using QuotientGroup.induction_on with | H z => ?_
    have h₁ : ⁅z, y⁆ ∈ lcs F (k + 1) := by
      simpa using bracket_mem (p := 0) (show z ∈ lcs F 0 by simp) hy
    have h₂ := (QuotientGroup.eq_one_iff _).2 h₁
    have h₃ : ⁅(z : F ⧸ lcs F (k + 1)), (y : F ⧸ lcs F (k + 1))⁆ = 1 := h₂
    exact commutatorElement_eq_one_iff_mul_comm.1 h₃
  let χ : F → Additive (Subgroup.center (F ⧸ lcs F (k + 1))) := fun y ↦
    if hy : (y : F ⧸ lcs F (k + 1)) ∈ Subgroup.center (F ⧸ lcs F (k + 1)) then
      Additive.ofMul ⟨y, hy⟩ else 0
  refine ⟨_, inferInstance, χ, ⟨fun y z hy hz ↦ ?_, fun y hy ↦ ?_⟩, fun x hx h ↦ ?_⟩
  · simp only [χ, dite_eq_left (cen y hy), dite_eq_left (cen z hz),
      dite_eq_left (cen _ (mul_mem hy hz))]
    rfl
  · simp only [χ, dite_eq_left (cen y (lcs_succ_le k hy))]
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff _).2 hy
  · simp only [χ, dite_eq_left (cen x hx)] at h
    exact (QuotientGroup.eq_one_iff _).1 (congrArg
      (fun a : Additive (Subgroup.center (F ⧸ lcs F (k + 1))) ↦
        ((Additive.toMul a : _) : F ⧸ lcs F (k + 1))) h)

lemma IsChar.pow {χ : F → A} {m : ℕ} (h : IsChar m χ) {x : F} (hx : x ∈ lcs F m) (n : ℕ) :
    χ (x ^ n) = n • χ x := by
  induction n with
  | zero => rw [pow_zero, h.zero 1 (one_mem _), zero_smul]
  | succ n ih => rw [pow_succ, h.add _ _ (pow_mem hx n) hx, ih, succ_nsmul]

/-- If the leading part of `x` is zero and words of length `k + 1` are independent, then a power
of `x` lies in the next term of the series. -/
theorem IsLead.pow_mem {g} {R : Type*} [Ring R] {e : B → R} {lead : ℕ → F → R}
    (h : IsLead g e lead) (hg : Subgroup.closure (Set.range g) = ⊤) {k : ℕ}
    (hi : ∀ T : List B →₀ ℤ, (∀ l ∈ T.support, l.length = k + 1) →
      evalT T (fun l ↦ (l.map e).prod) = 0 → T = 0) {x : F} (hx : x ∈ lcs F k)
    (h₀ : lead k x = 0) : x ^ (k + 1) ∈ lcs F (k + 1) := by
  obtain ⟨T, hT⟩ := Expands.exists_expands h hg k x hx
  obtain rfl := hi T hT.length (by rw [hT.lead_eq, h₀])
  obtain ⟨A, _, χ, hχ, h₁⟩ := exists_isChar (F := F) k
  refine h₁ _ (_root_.pow_mem hx _) ?_
  rw [hχ.pow hx, ← hT.dyn χ hχ]
  simp [evalT]

/-- The left-normed commutators of the generators generate each term up to the next. -/
theorem IsChar.mem_span (hg : Subgroup.closure (Set.range g) = ⊤) (k : ℕ) :
    ∀ {A : Type u} [AddCommGroup A] (χ : F → A), IsChar k χ → ∀ x ∈ lcs F k,
      χ x ∈ AddSubgroup.closure ((fun l ↦ χ (brk g l)) '' {l | l.length = k + 1}) := by
  induction k with
  | zero =>
    intro A _ χ hχ x hx₀
    clear hx₀
    have hx : x ∈ Subgroup.closure (Set.range g) := by rw [hg]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨[b], rfl, rfl⟩
    | one => rw [hχ.zero 1 (one_mem _)]; exact zero_mem _
    | mul x y _ _ h₁ h₂ => rw [hχ.add x y (by simp) (by simp)]; exact add_mem h₁ h₂
    | inv x _ h₁ => rw [hχ.inv (by simp)]; exact neg_mem h₁
  | succ k ih =>
    intro A _ χ hχ x hx
    have key : ∀ y ∈ lcs F k, ∀ z : F, χ ⁅y, z⁆ ∈
        AddSubgroup.closure ((fun l ↦ χ (brk g l)) '' {l | l.length = k + 1 + 1}) := by
      intro y hy z
      refine (AddSubgroup.closure_le _).2 ?_
        (ih (fun y : F ↦ χ ⁅y, z⁆) (hχ.bracket_right (q := 0) (by simp)) y hy)
      rintro _ ⟨l, hl, rfl⟩
      have hl₀ : l ≠ [] := by rintro rfl; simp at hl
      have hl' : brk g l ∈ lcs F k := by simpa [show l.length = k + 1 from hl] using brk_mem g hl₀
      have hz : z ∈ Subgroup.closure (Set.range g) := by rw [hg]; trivial
      have hχ' := (hχ.cast (show _ = k + 0 + 1 by omega)).bracket_left (q := 0) hl'
      change χ ⁅brk g l, z⁆ ∈ _
      induction hz using Subgroup.closure_induction with
      | mem z hz =>
        obtain ⟨b, rfl⟩ := hz
        refine AddSubgroup.subset_closure ⟨l ++ [b], ?_, ?_⟩
        · simpa using hl
        · change χ (brk g (l ++ [b])) = _
          rw [brk_append g hl₀]
      | one => rw [hχ'.zero 1 (one_mem _)]; exact zero_mem _
      | mul x y _ _ h₁ h₂ => rw [hχ'.add x y (by simp) (by simp)]; exact add_mem h₁ h₂
      | inv x _ h₁ => rw [hχ'.inv (by simp)]; exact neg_mem h₁
    have hx' : x ∈ Subgroup.closure {w | ∃ y ∈ lcs F k, ∃ z ∈ (⊤ : Subgroup F), ⁅y, z⁆ = w} := by
      rwa [← Subgroup.commutator_def]
    have mem : ∀ {w}, w ∈ Subgroup.closure
        {w | ∃ y ∈ lcs F k, ∃ z ∈ (⊤ : Subgroup F), ⁅y, z⁆ = w} → w ∈ lcs F (k + 1) := by
      intro w hw
      rwa [← Subgroup.commutator_def] at hw
    clear hx
    induction hx' using Subgroup.closure_induction with
    | mem x hx => obtain ⟨y, hy, z, -, rfl⟩ := hx; exact key y hy z
    | one => rw [hχ.zero 1 (one_mem _)]; exact zero_mem _
    | mul x y hx hy h₁ h₂ => rw [hχ.add x y (mem hx) (mem hy)]; exact add_mem h₁ h₂
    | inv x hx h₁ => rw [hχ.inv (mem hx)]; exact neg_mem h₁

/-- Elements of bounded order in a finitely generated abelian group are finitely many. -/
lemma finite_torsion {A : Type*} [AddCommGroup A] {s : Set A} (hs : s.Finite) {n : ℕ} (hn : n ≠ 0) :
    {a ∈ AddSubgroup.closure s | n • a = 0}.Finite := by
  let P : Submodule ℤ A := Submodule.span ℤ s ⊓ LinearMap.ker (LinearMap.lsmul ℤ A (n : ℤ))
  have hP : P.FG := (Submodule.fg_span hs).of_le inf_le_left
  have : Module.Finite ℤ P := Module.Finite.iff_fg.2 hP
  have ht : Module.IsTorsion ℤ P := fun {x} ↦
    ⟨⟨n, by simpa using hn⟩, Subtype.ext (by simpa [P] using (Submodule.mem_inf.1 x.2).2)⟩
  have : Finite P := Module.finite_of_fg_torsion P ht
  refine (Set.toFinite (P : Set A)).subset fun a ha ↦ ⟨?_, ?_⟩
  · have := ha.1
    rwa [← Submodule.span_int_eq_addSubgroupClosure] at this
  · simpa using ha.2

/-- If the leading part is faithful in the first `c` degrees, then the elements without a leading
part in these degrees lie in the lower central series up to finite index. -/
theorem IsLead.relIndex_ne_zero {g} [Finite B] {R : Type*} [Ring R] {e : B → R}
    {lead : ℕ → F → R} (h : IsLead g e lead) (hg : Subgroup.closure (Set.range g) = ⊤) (c : ℕ)
    (hi : ∀ k < c, ∀ T : List B →₀ ℤ, (∀ l ∈ T.support, l.length = k + 1) →
      evalT T (fun l ↦ (l.map e).prod) = 0 → T = 0) (K : Subgroup F)
    (hK : ∀ k < c, ∀ x ∈ K, lead k x = 0) : (lcs F c).relIndex K ≠ 0 := by
  have key : ∀ m ≤ c, (lcs F m).relIndex K ≠ 0 := by
    intro m
    induction m with
    | zero => intro _; simp [Subgroup.relIndex_top_left]
    | succ m ih =>
      intro hm
      have h₁ : (lcs F m ⊓ K).relIndex K ≠ 0 := by
        rw [Subgroup.inf_relIndex_right]; exact ih (by omega)
      refine Subgroup.relIndex_ne_zero_trans ?_ h₁
      obtain ⟨A, _, χ, hχ, h₂⟩ := exists_isChar (F := F) m
      let f : ↥(lcs F m ⊓ K) →* Multiplicative A := MonoidHom.mk' (fun x ↦ .ofAdd (χ x))
        fun x y ↦ congrArg Multiplicative.ofAdd (hχ.add x y x.2.1 y.2.1)
      have hs : {l : List B | l.length = m + 1}.Finite := List.finite_length_eq B (m + 1)
      have hf : (Set.range f).Finite := by
        refine (finite_torsion (hs.image fun l ↦ χ (brk g l)) (Nat.succ_ne_zero m)).subset ?_
        rintro _ ⟨x, rfl⟩
        refine ⟨hχ.mem_span g hg m χ x x.2.1, ?_⟩
        change (m + 1) • χ x = 0
        rw [← hχ.pow x.2.1]
        exact hχ.zero _ (h.pow_mem hg (hi m (by omega)) x.2.1 (hK m (by omega) x x.2.2))
      have : Finite f.range := hf
      have h₃ : f.ker ≤ (lcs F (m + 1)).subgroupOf (lcs F m ⊓ K) :=
        fun x hx ↦ h₂ x x.2.1 (congrArg Multiplicative.toAdd (f.mem_ker.1 hx))
      exact (Subgroup.finiteIndex_of_le h₃).index_ne_zero
  exact key c le_rfl

end DehnSPF
