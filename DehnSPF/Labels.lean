module

public import DehnSPF.Kernel
public import DehnSPF.Presentation

/-!
# The height model of a product of free groups

The labels are the left-normed commutators of at most `c` free generators of one factor. Their
leading parts span the Lie algebra of the representation on words of length at most `c`.
-/

@[expose] public section

namespace DehnSPF

open Matrix
open scoped commutatorElement

namespace FreeProduct

variable {n : ℕ} {β : Fin n → Type*} {c : ℕ}

variable (β c) in
/-- The labels: a factor and a nonempty word of length at most `c` in its free generators. -/
abbrev CommLabel := {x : Σ i, List (β i) // x.2 ≠ [] ∧ x.2.length ≤ c}

/-- The left-normed commutator of a word in the free generators of one factor. -/
def comm (i : Fin n) (l : List (β i)) : ∀ i, FreeGroup (β i) :=
  Pi.mulSingle i (brk FreeGroup.of l)

lemma comm_append (i : Fin n) {l : List (β i)} (hl : l ≠ []) (x : β i) :
    comm i (l ++ [x]) = comm i l * el ⟨i, x⟩ * (comm i l)⁻¹ * (el ⟨i, x⟩)⁻¹ := by
  rw [comm, brk_append _ hl, commutatorElement_def]
  simp only [Pi.mulSingle_mul, Pi.mulSingle_inv]
  rfl

variable [∀ i, Fintype (β i)]

instance : Finite (CommLabel β c) := by
  have : ∀ i, Finite {l : List (β i) // l.length ≤ c} := fun i ↦ List.finite_length_le _ c
  refine Finite.of_injective
    (fun x : CommLabel β c ↦ (⟨x.1.1, x.1.2, x.2.2⟩ : Σ i, {l : List (β i) // l.length ≤ c})) ?_
  rintro ⟨⟨i, l⟩, h⟩ ⟨⟨j, m⟩, h'⟩ e
  simp only [Sigma.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  simp only [heq_eq_eq, Subtype.mk.injEq] at e
  subst e
  rfl

variable (c) in
/-- The leading part of a commutator. -/
noncomputable def lead (i : Fin n) (l : List (β i)) : Matrix (Idx β c) (Idx β c) ℝ :=
  comp len l.length (ρ β c (comm i l) - 1)

lemma comm_mem_fil (i : Fin n) {l : List (β i)} (hl : l ≠ []) :
    ρ β c (comm i l) - 1 ∈ fil len l.length := by
  have h := lcs_mem_fil (deg := len)
    ((ρ β c).comp (MonoidHom.mulSingle (fun j ↦ FreeGroup (β j)) i))
    (fun g ↦ ρ_unip (Pi.mulSingle i g)) (l.length - 1) (brk FreeGroup.of l) (brk_mem _ hl)
  rwa [Nat.sub_add_cancel (List.length_pos_iff.2 hl)] at h

lemma lead_singleton (hc : 1 ≤ c) (i : Fin n) (x : β i) : lead c i [x] = gen c ⟨i, x⟩ :=
  comp_ρ_el hc ⟨i, x⟩

lemma lead_append (hc : 1 ≤ c) (i : Fin n) {l : List (β i)} (hl : l ≠ []) (x : β i) :
    lead c i (l ++ [x]) = lead c i l * gen c ⟨i, x⟩ - gen c ⟨i, x⟩ * lead c i l := by
  rw [lead, comm_append i hl, List.length_append, List.length_singleton,
    (comp_commutator (ρ β c) ρ_unip (comm_mem_fil i hl) (ρ_unip _)).2, comp_ρ_el hc]
  rfl

lemma lead_eq_zero (i : Fin n) {l : List (β i)} (hl : c < l.length) : lead c i l = 0 := by
  have hl₀ : l ≠ [] := by rintro rfl; simp at hl
  rw [lead, eq_zero_of_mem_fil len_le hl (comm_mem_fil i hl₀), map_zero]

/-- Projection to a block commutes with taking leading parts. -/
lemma comp_blk_mul (k : Fin n) (j : ℕ) (x : Matrix (Idx β c) (Idx β c) ℝ) :
    comp len j (blk Prod.snd k * x) = blk Prod.snd k * comp len j x := by
  ext p q
  simp only [comp_apply, blk, diagonal_mul, mul_ite, mul_zero]

lemma commute_comp_blk (j : ℕ) (g : ∀ i, FreeGroup (β i)) (k : Fin n) :
    Commute (comp len j (ρ β c g - 1)) (blk Prod.snd k) := by
  have h : ∀ x : Matrix (Idx β c) (Idx β c) ℝ,
      comp len j (x * blk Prod.snd k) = comp len j x * blk Prod.snd k := by
    intro x
    ext p q
    simp only [comp_apply, blk, mul_diagonal, ite_mul, zero_mul]
  rw [Commute, SemiconjBy, ← h, ← comp_blk_mul]
  exact congrArg _ ((ρ_block g k).sub_left (Commute.one_left _)).eq

lemma blk_mul_blk (k : Fin n) :
    (blk Prod.snd k * blk Prod.snd k : Matrix (Idx β c) (Idx β c) ℝ) = blk Prod.snd k := by
  rw [blk, diagonal_mul_diagonal]
  congr 1
  ext p
  split_ifs <;> simp

/-- In the block `k` only the factor `k` matters. -/
lemma blk_mul_comp (j : ℕ) (g : ∀ i, FreeGroup (β i)) (k : Fin n) :
    blk Prod.snd k * comp len j (ρ β c g - 1) =
      blk Prod.snd k * comp len j (ρ β c (Pi.mulSingle k (g k)) - 1) := by
  rw [← comp_blk_mul, ← comp_blk_mul, mul_sub, mul_sub, blk_mul_ρ, blk_mul_ρ, Pi.mulSingle_eq_same]

lemma blk_mul_lead (i k : Fin n) (l : List (β i)) :
    blk Prod.snd k * lead c i l = if i = k then lead c i l else 0 := by
  have h : ∀ k, i ≠ k → blk Prod.snd k * lead c i l = 0 := by
    intro k hk
    rw [lead, blk_mul_comp, comm, Pi.mulSingle_eq_of_ne (Ne.symm hk)]
    simp
  split_ifs with hk
  · subst hk
    have h₃ : ∑ j, blk (Prod.snd : Idx β c → Fin n) j = 1 := by
      ext p q
      rw [Matrix.sum_apply]
      by_cases h : p = q
      · subst h; simp [blk]
      · simp [blk, h]
    have h₄ : ∑ j, blk (Prod.snd : Idx β c → Fin n) j * lead c i l = lead c i l := by
      rw [← Finset.sum_mul, h₃, one_mul]
    rwa [Finset.sum_eq_single i (fun j _ hj ↦ h j (Ne.symm hj)) (by simp)] at h₄
  · exact h k hk

variable (β c) in
/-- The Lie algebra spanned by the leading parts of the labels. -/
noncomputable def lie : Submodule ℝ (Matrix (Idx β c) (Idx β c) ℝ) :=
  Submodule.span ℝ (Set.range fun b : CommLabel β c ↦ lead c b.1.1 b.1.2)

lemma lead_mem (i : Fin n) {l : List (β i)} (hl : l ≠ []) : lead c i l ∈ lie β c := by
  by_cases h : l.length ≤ c
  · exact Submodule.subset_span ⟨⟨⟨i, l⟩, hl, h⟩, rfl⟩
  · rw [lead_eq_zero i (not_le.1 h)]; exact zero_mem _

lemma gen_mem_lie (hc : 1 ≤ c) (a : Label β) : gen c a ∈ lie β c := by
  rw [← lead_singleton hc]; exact lead_mem _ (by simp)

lemma bracket_mem_lie (hc : 1 ≤ c) (a : Label β) :
    ∀ Y ∈ lie β c, gen c a * Y - Y * gen c a ∈ lie β c := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨⟨⟨i, l⟩, hl, -⟩, rfl⟩ := hY
    obtain ⟨j, x⟩ := a
    change _ * lead c i l - lead c i l * _ ∈ _
    by_cases h : j = i
    · subst h
      rw [← neg_sub, ← lead_append hc _ hl]
      exact neg_mem (lead_mem _ (by simp))
    · have h₁ : gen c ⟨j, x⟩ * lead c i l = 0 := by
        have := gen_mul_blk (c := c) ⟨j, x⟩ j
        rw [ite_eq_left rfl] at this
        rw [← this, mul_assoc, blk_mul_lead, ite_eq_right (Ne.symm h), mul_zero]
      have h₂ : lead c i l * gen c ⟨j, x⟩ = 0 := by
        have := blk_mul_gen (c := c) ⟨j, x⟩ j
        rw [ite_eq_left rfl] at this
        rw [← this, ← mul_assoc, lead, (commute_comp_blk _ _ j).eq, ← lead, blk_mul_lead,
          ite_eq_right (Ne.symm h), zero_mul]
      rw [h₁, h₂, sub_zero]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    have : gen c a * (x + y) - (x + y) * gen c a =
        (gen c a * x - x * gen c a) + (gen c a * y - y * gen c a) := by noncomm_ring
    rw [this]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ hx

lemma bracket_mem_lie' (hc : 1 ≤ c) (a : Label β) :
    ∀ Y ∈ lie β c, -gen c a * Y - Y * -gen c a ∈ lie β c := by
  intro Y hY
  have : -gen c a * Y - Y * -gen c a = -(gen c a * Y - Y * gen c a) := by noncomm_ring
  rw [this]; exact neg_mem (bracket_mem_lie hc a Y hY)

lemma conj_mem_lie (hc : 1 ≤ c) (g : ∀ i, FreeGroup (β i)) :
    ∀ Y ∈ lie β c, ρ β c g * Y * ρ β c g⁻¹ ∈ lie β c := by
  induction g using induction with
  | one => intro Y hY; simpa using hY
  | mul g h hg hh =>
    intro Y hY
    have := hg _ (hh Y hY)
    rw [_root_.mul_inv_rev, map_mul, map_mul]
    simpa only [mul_assoc] using this
  | of a =>
    intro Y hY
    rw [ρ_el, ρ_el_inv]
    simpa using add_mem (ex_conj_sub_mem len_le (gen_mem a) _ (bracket_mem_lie hc a)
      (bracket_mem_lie hc a Y hY)) hY
  | inv a =>
    intro Y hY
    have := add_mem (ex_conj_sub_mem len_le (neg_mem (gen_mem a)) _ (bracket_mem_lie' hc a)
      (bracket_mem_lie' hc a Y hY)) hY
    rw [neg_neg, sub_add_cancel] at this
    rwa [ρ_el_inv, _root_.inv_inv, ρ_el]

/-- The bracket with the degree. -/
lemma gen_bracket_degM (a : Label β) : gen c a * degM len - degM len * gen c a = gen c a := by
  ext p q
  rw [degM, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  by_cases h : len q = len p + 1
  · rw [h]; push_cast; ring
  · rw [gen_apply_ne a p q h]; ring

lemma deriv_mem_lie (hc : 1 ≤ c) (g : ∀ i, FreeGroup (β i)) :
    ρ β c g * degM len * ρ β c g⁻¹ - degM len ∈ lie β c := by
  induction g using induction with
  | one => simp
  | mul g h hg hh =>
    have e : ρ β c (g * h) * degM len * ρ β c (g * h)⁻¹ - degM len =
        ρ β c g * (ρ β c h * degM len * ρ β c h⁻¹ - degM len) * ρ β c g⁻¹ +
          (ρ β c g * degM len * ρ β c g⁻¹ - degM len) := by
      rw [_root_.mul_inv_rev, map_mul, map_mul]; noncomm_ring
    rw [e]
    exact add_mem (conj_mem_lie hc g _ hh) hg
  | of a =>
    rw [ρ_el, ρ_el_inv]
    exact ex_conj_sub_mem len_le (gen_mem a) _ (bracket_mem_lie hc a)
      (by rw [gen_bracket_degM]; exact gen_mem_lie hc a)
  | inv a =>
    have := ex_conj_sub_mem len_le (neg_mem (gen_mem a)) _ (bracket_mem_lie' hc a)
      (y := degM len) (by
        have e : -gen c a * degM len - degM len * -gen c a =
          -(gen c a * degM len - degM len * gen c a) := by noncomm_ring
        rw [e, gen_bracket_degM]; exact neg_mem (gen_mem_lie hc a))
    rw [neg_neg] at this
    rwa [ρ_el_inv, _root_.inv_inv, ρ_el]

/-- An element of `S` with a given leading part in the factor `i`, up to a multiple, and none in
the factor `j`. -/
lemma exists_pair (hc : 1 ≤ c) {S : Subgroup (∀ i, FreeGroup (β i))} (hp : PairwiseFiniteIndex S)
    {i j : Fin n} (hij : i ≠ j) (l : List (β i)) (hl : l ≠ []) :
    ∃ s ∈ S, ∃ q : ℝ, q ≠ 0 ∧ ρ β c s - 1 ∈ fil len l.length ∧
      blk Prod.snd i * comp len l.length (ρ β c s - 1) = q • lead c i l ∧
      blk Prod.snd j * comp len l.length (ρ β c s - 1) = 0 := by
  have one : ∀ x : β i, ∃ s ∈ S, ∃ q : ℝ, q ≠ 0 ∧
      blk Prod.snd i * comp len 1 (ρ β c s - 1) = q • gen c ⟨i, x⟩ ∧
      blk Prod.snd j * comp len 1 (ρ β c s - 1) = 0 := by
    intro x
    have := hp i j hij
    obtain ⟨m, hm, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      this.index_ne_zero ((FreeGroup.of x, 1) : FreeGroup (β i) × FreeGroup (β j))
    obtain ⟨s, hs, hsm⟩ := Subgroup.mem_map.1 hmem
    have h₁ : s i = FreeGroup.of x ^ m := by simpa using congrArg Prod.fst hsm
    have h₂ : s j = 1 := by simpa using congrArg Prod.snd hsm
    refine ⟨s, hs, m, by exact_mod_cast hm.ne', ?_, ?_⟩
    · have h₃ := (isLead_comp (el (β := β)) (ρ β c) ρ_unip).isChar _ 0
      have h₄ := h₃.pow (x := el ⟨i, x⟩) (by simp) m
      simp only [zero_add] at h₄
      rw [comp_ρ_el hc] at h₄
      rw [blk_mul_comp, h₁, Pi.mulSingle_pow]
      change blk Prod.snd i * comp len 1 (ρ β c (el ⟨i, x⟩ ^ m) - 1) = _
      rw [h₄, mul_smul_comm, blk_mul_gen, ite_eq_left rfl, Nat.cast_smul_eq_nsmul]
    · rw [blk_mul_comp, h₂]; simp
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l x ih =>
    obtain ⟨t, ht, r, hr, ht₁, ht₂⟩ := one x
    rcases eq_or_ne l [] with rfl | hl'
    · exact ⟨t, ht, r, hr, ρ_unip t, by simpa [lead_singleton hc] using ht₁, by simpa using ht₂⟩
    obtain ⟨s, hs, q, hq, hs₀, hs₁, hs₂⟩ := ih hl'
    have hst := comp_commutator (ρ β c) ρ_unip hs₀ (ρ_unip t)
    refine ⟨s * t * s⁻¹ * t⁻¹, S.mul_mem (S.mul_mem (S.mul_mem hs ht) (S.inv_mem hs))
      (S.inv_mem ht), q * r, mul_ne_zero hq hr, by simpa using hst.1, ?_, ?_⟩
    · -- brackets can be computed in the block
      have key : ∀ {A B A' B' : Matrix (Idx β c) (Idx β c) ℝ}, Commute A (blk Prod.snd i) →
          blk Prod.snd i * A = A' → blk Prod.snd i * B = B' →
          blk Prod.snd i * (A * B) = A' * B' := by
        rintro A B _ _ hA rfl rfl
        have h : blk Prod.snd i * A * blk Prod.snd i = blk Prod.snd i * A := by
          rw [mul_assoc, hA.eq, ← mul_assoc, blk_mul_blk]
        rw [← mul_assoc, ← mul_assoc (blk Prod.snd i * A), h]
      rw [List.length_append, List.length_singleton, hst.2, mul_sub,
        key (commute_comp_blk _ s i) hs₁ ht₁, key (commute_comp_blk _ t i) ht₁ hs₁,
        lead_append hc i hl', smul_sub]
      simp only [smul_mul_smul_comm, mul_comm r q]
    · rw [List.length_append, List.length_singleton, hst.2, mul_sub, ← mul_assoc, ← mul_assoc, hs₂,
        ht₂, zero_mul, zero_mul, sub_zero]

open Classical in
/-- The representation on words satisfies the conditions of the second half. -/
noncomputable def rep (hc : 1 ≤ c) (S : Subgroup (∀ i, FreeGroup (β i)))
    (hS : ∀ i, ∀ x ∈ lcs (FreeGroup (β i)) c, Pi.mulSingle i x ∈ S) (hp : PairwiseFiniteIndex S) :
    Rep S (fun b : CommLabel β c ↦ comm b.1.1 b.1.2) (fun b ↦ b.1.1) (fun b ↦ b.1.2.length) c
      (Idx β c) where
  deg := len
  fac := Prod.snd
  deg_le := len_le
  c_pos := hc
  ρ := ρ β c
  unip := ρ_unip
  block := ρ_block
  weight_pos b := List.length_pos_iff.2 b.2.1
  el_mem b := comm_mem_fil _ b.2.1
  L := lie β c
  L_eq := rfl
  blk_mul b k := blk_mul_lead _ _ _
  conj_mem := conj_mem_lie hc
  deriv_mem := deriv_mem_lie hc
  integral := ρ_integral
  index := relIndex_ne_zero hc S hS
  pairs Y hY i j hij := by
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨⟨⟨k, l⟩, hl, -⟩, rfl⟩ := hY
      change ∃ v ∈ _, blk Prod.snd i * v = blk Prod.snd i * lead c k l ∧
        blk Prod.snd j * v = blk Prod.snd j * lead c k l
      have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
      by_cases hi : k = i
      · subst hi
        obtain ⟨s, hs, q, hq, h₀, h₁, h₂⟩ := exists_pair hc hp hij l hl
        refine ⟨q⁻¹ • comp len l.length (ρ β c s - 1), Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, hlen, s, hs, h₀, rfl⟩), ?_, ?_⟩
        · rw [mul_smul_comm, h₁, inv_smul_smul₀ hq, blk_mul_lead, ite_eq_left rfl]
        · rw [mul_smul_comm, h₂, smul_zero, blk_mul_lead, ite_eq_right hij]
      by_cases hj : k = j
      · subst hj
        obtain ⟨s, hs, q, hq, h₀, h₁, h₂⟩ := exists_pair hc hp hij.symm l hl
        refine ⟨q⁻¹ • comp len l.length (ρ β c s - 1), Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, hlen, s, hs, h₀, rfl⟩), ?_, ?_⟩
        · rw [mul_smul_comm, h₂, smul_zero, blk_mul_lead, ite_eq_right hi]
        · rw [mul_smul_comm, h₁, inv_smul_smul₀ hq, blk_mul_lead, ite_eq_left rfl]
      · exact ⟨0, zero_mem _, by rw [blk_mul_lead, ite_eq_right hi, mul_zero],
          by rw [blk_mul_lead, ite_eq_right hj, mul_zero]⟩
    | zero => exact ⟨0, zero_mem _, rfl, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨v, hv, h₁, h₂⟩ := hx
      obtain ⟨w, hw, h₃, h₄⟩ := hy
      exact ⟨v + w, add_mem hv hw, by rw [mul_add, h₁, h₃, mul_add],
        by rw [mul_add, h₂, h₄, mul_add]⟩
    | smul r x _ hx =>
      obtain ⟨v, hv, h₁, h₂⟩ := hx
      exact ⟨r • v, Submodule.smul_mem _ _ hv, by rw [mul_smul_comm, h₁, mul_smul_comm],
        by rw [mul_smul_comm, h₂, mul_smul_comm]⟩

/-- `theoremB` for a subgroup that contains a term of the lower central series of each factor. -/
theorem hasPolynomialDehnFunction_of_lcs_le (hn : 2 ≤ n) (S : Subgroup (∀ i, FreeGroup (β i)))
    (c : ℕ) (hfg : Group.FG S)
    (hS : ∀ i, ∀ x ∈ lcs (FreeGroup (β i)) c, Pi.mulSingle i x ∈ S)
    (hp : PairwiseFiniteIndex S) : HasPolynomialDehnFunction S := by
  wlog hc : 1 ≤ c generalizing c
  · exact this 1 (fun i x hx ↦ hS i x ((⊤ : Subgroup _).lowerCentralSeries_antitone (by omega) hx))
      le_rfl
  obtain ⟨α, _, _, ⟨B⟩⟩ := (rep hc S hS hp).exists_lifts
  have hcomm : ∀ a b : CommLabel β c, a.1.1 ≠ b.1.1 →
      Commute (comm a.1.1 a.1.2) (comm b.1.1 b.1.2) := fun a b h ↦ Pi.mulSingle_commute h _ _
  refine (B.model hn hcomm (fun g ↦ exists_path ?_) (fill_of_projections
    (fun i ↦ (FreeGroup.lift fun x ↦ .of (⟨⟨i, [x]⟩, by simpa using hc⟩ : CommLabel β c)).comp
      (Pi.evalMonoidHom _ i)) ?_ ?_ hcomm)).hasPolynomialDehnFunction hfg
  · have h : Set.range (el (β := β)) ⊆
        (fun b : CommLabel β c ↦ comm b.1.1 b.1.2) '' {a | a.1.2.length = 1} := by
      rintro _ ⟨⟨i, x⟩, rfl⟩
      exact ⟨⟨⟨i, [x]⟩, by simpa using hc⟩, rfl, rfl⟩
    have h' := Subgroup.closure_mono h
    rw [closure_el] at h'
    exact h' trivial
  · rintro i ⟨⟨j, l⟩, hl⟩ h₁ rfl
    obtain ⟨x, rfl⟩ : ∃ x : β j, l = [x] := List.length_eq_one_iff.1 h₁
    simp [comm, brk, chain]
  · rintro i ⟨⟨j, l⟩, hl⟩ - h
    simp [comm, Pi.mulSingle_eq_of_ne (Ne.symm h)]

end FreeProduct

end DehnSPF
