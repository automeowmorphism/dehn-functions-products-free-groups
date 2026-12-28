module

public import DehnSPF.Change

/-!
# Groups with a subgroup of finite index

If a subgroup of finite index has a polynomial Dehn function, then so does the group.
-/

@[expose] public section

namespace DehnSPF

/-- Words in finitely many words. -/
lemma exists_norm_le {ι α : Type*} [Finite ι] [DecidableEq α] (v : ι → FreeGroup α) :
    ∃ c, ∀ i, (v i).norm ≤ c := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun i ↦ (v i).norm).bddAbove
  exact ⟨c, fun i ↦ hc ⟨i, rfl⟩⟩

variable {G : Type*} [Group G]

/-- If a subgroup of finite index has a polynomially bounded Dehn function, then so does the
group. -/
theorem HasPolynomialDehnFunction.of_finiteIndex (H : Subgroup G) [H.FiniteIndex]
    (hH : HasPolynomialDehnFunction H) : HasPolynomialDehnFunction G := by
  obtain ⟨m, P, hP, C, d, hC⟩ := hH
  choose v hv using P.lift_surjective
  let ι : FreeGroup (Fin m) →* FreeGroup (Fin m ⊕ G ⧸ H) := FreeGroup.map Sum.inl
  let t : G ⧸ H → FreeGroup (Fin m ⊕ G ⧸ H) := fun q ↦ .of (.inr q)
  let φ : FreeGroup (Fin m ⊕ G ⧸ H) →* G :=
    FreeGroup.lift (Sum.elim (fun i ↦ (P.lift (.of i) : G)) Quotient.out)
  have hφι : ∀ w, φ (ι w) = P.lift w := fun w ↦ by
    have : φ.comp ι = H.subtype.comp P.lift := FreeGroup.ext_hom _ _ fun i ↦ by simp [φ, ι]
    exact DFunLike.congr_fun this w
  have hφt : ∀ q, φ (t q) = q.out := fun q ↦ by simp [φ, t]
  have hout : ∀ (g : G) (q : G ⧸ H), (g • q).out⁻¹ * (g * q.out) ∈ H := fun g q ↦ by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_coe,
      QuotientGroup.out_eq']
  have hone : ((1 : G) : G ⧸ H).out⁻¹ ∈ H := by
    simp
  -- the corrections, as words in the generators of `H`
  let u : (Fin m ⊕ G ⧸ H) × (G ⧸ H) → FreeGroup (Fin m) := fun x ↦ v ⟨_, hout (φ (.of x.1)) x.2⟩
  let u₀ : FreeGroup (Fin m) := v ⟨_, hone⟩
  let r : (Fin m ⊕ G ⧸ H) × (G ⧸ H) → FreeGroup (Fin m ⊕ G ⧸ H) := fun x ↦
    .of x.1 * t x.2 * (t (φ (.of x.1) • x.2) * ι (u x))⁻¹
  let r₀ := t ((1 : G) : G ⧸ H) * ι u₀
  let R : Set (FreeGroup (Fin m ⊕ G ⧸ H)) := ι '' P.rel ∪ (Set.range r ∪ {r₀})
  obtain ⟨c, hc⟩ := exists_norm_le u
  have hR : ∀ s ∈ R, φ s = 1 := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨x, rfl⟩ | rfl)
    · rw [hφι, P.lift_rel_eq_one hs, OneMemClass.coe_one]
    · simp only [r, u, map_mul, map_inv, hφt, hφι, hv]; group
    · simp only [r₀, u₀, map_mul, hφt, hφι, hv, mul_inv_cancel]
  -- move the letter for the coset to the front
  have key : ∀ l : List ((Fin m ⊕ G ⧸ H) × Bool), ∃ w : FreeGroup (Fin m),
      w.norm ≤ c * l.length + u₀.norm ∧
      AreaLE R (l.length + 1) (.mk l * (t (φ (.mk l) : G) * ι w)⁻¹) := by
    intro l
    induction l with
    | nil =>
      refine ⟨u₀, by simp, ?_⟩
      have : AreaLE R 1 r₀ := .of_mem (.inr (.inr rfl))
      simpa [← FreeGroup.one_eq_mk, r₀] using this.inv
    | cons x l ih =>
      obtain ⟨w, hw, h⟩ := ih
      obtain ⟨y, b⟩ := x
      have e : FreeGroup.mk ((y, b) :: l) = FreeGroup.mk [(y, b)] * FreeGroup.mk l := by simp
      cases b
      · have e₁ : FreeGroup.mk [(y, false)] = (FreeGroup.of y)⁻¹ := by
          simp [FreeGroup.of, FreeGroup.invRev]
        rw [e, e₁]
        let q : G ⧸ H := (φ ((FreeGroup.of y)⁻¹ * .mk l) : G)
        have hq : φ (.of y) • q = (φ (.mk l) : G) := by
          simp only [q, MulAction.Quotient.smul_coe, smul_eq_mul, map_mul, map_inv,
            mul_inv_cancel_left]
        have hr : AreaLE R 1 (r (y, q)) := .of_mem (.inr (.inl ⟨_, rfl⟩))
        refine ⟨(u (y, q))⁻¹ * w, ?_, ?_⟩
        · refine (FreeGroup.norm_mul_le _ _).trans ?_
          have := hc (y, q)
          rw [FreeGroup.norm_inv_eq, List.length_cons, mul_add]; omega
        · have := (h.conj (FreeGroup.of y)⁻¹).mul (hr.inv.conj (FreeGroup.of y)⁻¹)
          rw [List.length_cons]
          convert this using 1
          simp only [r, hq, map_mul ι, map_inv ι]
          change _ * (t q * _)⁻¹ = _
          group
      · have e₁ : FreeGroup.mk [(y, true)] = FreeGroup.of y := rfl
        rw [e, e₁]
        let q : G ⧸ H := (φ (.mk l) : G)
        have hq : φ (.of y) • q = (φ (FreeGroup.of y * .mk l) : G) := by
          simp only [q, MulAction.Quotient.smul_coe, smul_eq_mul, map_mul]
        have hr : AreaLE R 1 (r (y, q)) := .of_mem (.inr (.inl ⟨_, rfl⟩))
        refine ⟨u (y, q) * w, ?_, ?_⟩
        · refine (FreeGroup.norm_mul_le _ _).trans ?_
          have := hc (y, q)
          rw [List.length_cons, mul_add]; omega
        · have := (h.conj (.of y)).mul hr
          rw [List.length_cons]
          convert this using 1
          simp only [r, hq, map_mul ι]
          change _ = _ * (_ * (t q * _)⁻¹) * _ * (_ * t q * _)
          group
  let K := c + 2 * u₀.norm
  refine .of_areaLE φ ?_ (R := R) ?_ hR (C * K ^ d + C + 2) (d + 1) ?_
  · intro g
    obtain ⟨h, hh⟩ : ∃ h : H, ((g : G ⧸ H).out : G) * h = g :=
      ⟨⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ H))⟩, by simp⟩
    exact ⟨t g * ι (v h), by rw [map_mul, hφt, hφι, hv, hh]⟩
  · exact (hP.image _).union ((Set.finite_range r).union (Set.finite_singleton _))
  · intro l hl
    obtain ⟨w, hw, h⟩ := key l
    rw [hl] at h
    have h0 : P.lift (u₀⁻¹ * w) = 1 := by
      have := AreaLE.mem_normalClosure h
      have := (Subgroup.normalClosure_le_normal (N := φ.ker) hR) this
      rw [MonoidHom.mem_ker, map_mul, map_inv, hl, one_mul, inv_eq_one, map_mul, hφt, hφι] at this
      refine Subtype.ext ?_
      rw [map_mul, map_inv, hv, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
      exact this
    have h₁ : AreaLE P.rel _ (u₀⁻¹ * w) := hC _ h0
    have h₂ := h₁.map (R' := R) (k := 1) ι fun s hs ↦ .of_mem (.inl ⟨s, hs, rfl⟩)
    have hr : AreaLE R 1 r₀ := .of_mem (.inr (.inr rfl))
    have h₃ := (h.mul hr).mul h₂
    have e : FreeGroup.mk l * (t ((1 : G) : G ⧸ H) * ι w)⁻¹ * r₀ * ι (u₀⁻¹ * w) =
        FreeGroup.mk l * ((t ((1 : G) : G ⧸ H) * ι w)⁻¹ * (t ((1 : G) : G ⧸ H) * ι w)) := by
      simp only [r₀, map_mul, map_inv]; group
    replace h₃ := e ▸ h₃
    rw [inv_mul_cancel, Nat.mul_one, mul_one] at h₃
    refine h₃.weaken ?_
    have hn : (u₀⁻¹ * w).norm ≤ K * (l.length + 1) := by
      refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [FreeGroup.norm_inv_eq]
      simp only [K]; nlinarith
    have h₄ : (u₀⁻¹ * w).norm ^ d ≤ K ^ d * (l.length + 1) ^ d := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hn d
    have h₅ : (l.length + 1) ^ d ≤ (l.length + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h₆ : l.length + 1 ≤ (l.length + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
    have h₇ := Nat.mul_le_mul_left C (h₄.trans (Nat.mul_le_mul_left _ h₅))
    have h₈ : C ≤ C * (l.length + 1) ^ (d + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    rw [add_mul, add_mul, mul_assoc C]
    omega

/-- Isomorphic groups. -/
theorem HasPolynomialDehnFunction.congr {G' : Type*} [Group G'] (e : G ≃* G')
    (h : HasPolynomialDehnFunction G) : HasPolynomialDehnFunction G' := by
  obtain ⟨m, P, hP, C, d, hC⟩ := h
  refine .of_areaLE (e.toMonoidHom.comp P.lift) (e.surjective.comp P.lift_surjective) hP
    (fun r hr ↦ by simp [P.lift_rel_eq_one hr]) (C + C) d fun l hl ↦ ?_
  have h : AreaLE P.rel _ (FreeGroup.mk l) := hC (.mk l) (by simpa using hl)
  refine h.weaken ?_
  have h₁ : (FreeGroup.mk l).norm ^ d ≤ (l.length + 1) ^ d :=
    Nat.pow_le_pow_left (FreeGroup.norm_mk_le.trans (by omega)) d
  have h₂ : 1 ≤ (l.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_left C h₁, Nat.mul_le_mul_left C h₂]

/-- A finitely generated free group. -/
theorem HasPolynomialDehnFunction.freeGroup (α : Type*) [Finite α] :
    HasPolynomialDehnFunction (FreeGroup α) :=
  .of_areaLE (MonoidHom.id _) Function.surjective_id Set.finite_empty (by simp) 0 0
    fun l hl ↦ by rw [show FreeGroup.mk l = 1 from hl]; exact .one

/-- The product of two groups. -/
theorem HasPolynomialDehnFunction.prod {G' : Type*} [Group G'] (h : HasPolynomialDehnFunction G)
    (h' : HasPolynomialDehnFunction G') : HasPolynomialDehnFunction (G × G') := by
  obtain ⟨m, P, hP, C, d, hC⟩ := h
  obtain ⟨m', P', hP', C', d', hC'⟩ := h'
  let ι : FreeGroup (Fin m) →* FreeGroup (Fin m ⊕ Fin m') := FreeGroup.map Sum.inl
  let ι' : FreeGroup (Fin m') →* FreeGroup (Fin m ⊕ Fin m') := FreeGroup.map Sum.inr
  let φ : FreeGroup (Fin m ⊕ Fin m') →* G × G' :=
    FreeGroup.lift (Sum.elim (fun i ↦ (P.lift (.of i), 1)) fun i ↦ (1, P'.lift (.of i)))
  have hι : ∀ w, φ (ι w) = (P.lift w, 1) := fun w ↦ by
    have : φ.comp ι = (MonoidHom.inl G G').comp P.lift :=
      FreeGroup.ext_hom _ _ fun i ↦ by simp [φ, ι]
    exact DFunLike.congr_fun this w
  have hι' : ∀ w, φ (ι' w) = (1, P'.lift w) := fun w ↦ by
    have : φ.comp ι' = (MonoidHom.inr G G').comp P'.lift :=
      FreeGroup.ext_hom _ _ fun i ↦ by simp [φ, ι']
    exact DFunLike.congr_fun this w
  let c : Fin m × Fin m' → FreeGroup (Fin m ⊕ Fin m') := fun x ↦
    .of (.inr x.2) * .of (.inl x.1) * (.of (.inr x.2))⁻¹ * (.of (.inl x.1))⁻¹
  let R : Set (FreeGroup (Fin m ⊕ Fin m')) := ι '' P.rel ∪ (ι' '' P'.rel ∪ Set.range c)
  have hR : ∀ s ∈ R, φ s = 1 := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨x, rfl⟩)
    · rw [hι, P.lift_rel_eq_one hs]; rfl
    · rw [hι', P'.lift_rel_eq_one hs]; rfl
    · simp [c, φ]
  -- a letter of `G'` moves past a word of `G`
  have move : ∀ (y : FreeGroup (Fin m ⊕ Fin m')), (∀ i, AreaLE R 1 (y * .of (.inl i) * y⁻¹ *
      (.of (.inl i))⁻¹)) → ∀ w : FreeGroup (Fin m), AreaLE R w.norm (y * ι w * y⁻¹ * (ι w)⁻¹) := by
    intro y hy w
    have := AreaLE.compare (k := 1) ((MulAut.conj y).toMonoidHom.comp ι) ι
      (fun i ↦ by simpa [ι] using hy i) w.toWord
    simpa [FreeGroup.mk_toWord, FreeGroup.norm] using this
  have key : ∀ l : List ((Fin m ⊕ Fin m') × Bool), ∃ w w', w.norm ≤ l.length ∧
      w'.norm ≤ l.length ∧ AreaLE R (l.length * l.length) (.mk l * (ι w * ι' w')⁻¹) := by
    intro l
    induction l with
    | nil => exact ⟨1, 1, by simp, by simp, by simpa [← FreeGroup.one_eq_mk] using AreaLE.one⟩
    | cons x l ih =>
      obtain ⟨w, w', hw, hw', h⟩ := ih
      obtain ⟨y, b⟩ := x
      have e : FreeGroup.mk ((y, b) :: l) = FreeGroup.mk [(y, b)] * FreeGroup.mk l := by simp
      rw [e, List.length_cons]
      rcases y with i | i
      · have e₁ : FreeGroup.mk [((.inl i : Fin m ⊕ Fin m'), b)] = ι (.mk [(i, b)]) := rfl
        have h1 : (FreeGroup.mk [(i, b)]).norm ≤ 1 := FreeGroup.norm_mk_le
        refine ⟨.mk [(i, b)] * w, w', (FreeGroup.norm_mul_le _ _).trans (by omega), by omega, ?_⟩
        refine AreaLE.weaken ?_ (show l.length * l.length ≤ _ by nlinarith)
        convert h.conj (.mk [(.inl i, b)]) using 1
        rw [map_mul, e₁]; group
      · have e₁ : FreeGroup.mk [((.inr i : Fin m ⊕ Fin m'), b)] = ι' (.mk [(i, b)]) := rfl
        have h1 : (FreeGroup.mk [(i, b)]).norm ≤ 1 := FreeGroup.norm_mk_le
        refine ⟨w, .mk [(i, b)] * w', by omega, (FreeGroup.norm_mul_le _ _).trans (by omega), ?_⟩
        have hy : ∀ j, AreaLE R 1 (.mk [(.inr i, b)] * .of (.inl j) * (.mk [(.inr i, b)])⁻¹ *
            (.of (.inl j))⁻¹) := by
          intro j
          have hc : AreaLE R 1 (c (j, i)) := .of_mem (.inr (.inr ⟨_, rfl⟩))
          cases b
          · have e₂ : FreeGroup.mk [((.inr i : Fin m ⊕ Fin m'), false)] =
                (FreeGroup.of (.inr i))⁻¹ := by simp [FreeGroup.of, FreeGroup.invRev]
            rw [e₂]
            convert hc.inv.conj (FreeGroup.of (.inr i))⁻¹ using 1
            simp only [c]; group
          · exact hc
        have := (h.conj (.mk [(.inr i, b)])).mul (move _ hy w)
        refine AreaLE.weaken ?_ (show l.length * l.length + w.norm ≤ _ by nlinarith)
        convert this using 1
        rw [map_mul, e₁]; group
  refine .of_areaLE φ ?_ (R := R) ?_ hR (2 * C + 2 * C' + 1) (d + d' + 2) ?_
  · rintro ⟨g, g'⟩
    obtain ⟨w, rfl⟩ := P.lift_surjective g
    obtain ⟨w', rfl⟩ := P'.lift_surjective g'
    exact ⟨ι w * ι' w', by rw [map_mul, hι, hι']; simp⟩
  · exact (hP.image _).union ((hP'.image _).union (Set.finite_range c))
  · intro l hl
    obtain ⟨w, w', hw, hw', h⟩ := key l
    have h0 := (Subgroup.normalClosure_le_normal (N := φ.ker) hR) h.mem_normalClosure
    rw [MonoidHom.mem_ker, map_mul, map_inv, hl, one_mul, inv_eq_one, map_mul, hι, hι',
      Prod.mk_mul_mk, mul_one, one_mul, Prod.mk_eq_one] at h0
    have h₁ : AreaLE P.rel _ w := hC _ h0.1
    have h₂ : AreaLE P'.rel _ w' := hC' _ h0.2
    have h₁ := h₁.map (R' := R) (k := 1) ι fun s hs ↦ .of_mem (.inl ⟨s, hs, rfl⟩)
    have h₂ := h₂.map (R' := R) (k := 1) ι' fun s hs ↦ .of_mem (.inr (.inl ⟨s, hs, rfl⟩))
    have h₃ := h.mul (h₁.mul h₂)
    rw [inv_mul_cancel_right] at h₃
    refine h₃.weaken ?_
    set n := l.length
    have hp : ∀ {a e : ℕ}, a ≤ n → e ≤ d + d' + 2 → a ^ e ≤ (n + 1) ^ (d + d' + 2) :=
      fun ha he ↦ (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) he)
    have a₁ : n * n ≤ (n + 1) ^ (d + d' + 2) := by
      rw [← sq]; exact hp le_rfl (by omega)
    have a₂ := Nat.mul_le_mul_left C (hp hw (show d ≤ _ by omega))
    have a₃ := Nat.mul_le_mul_left C' (hp hw' (show d' ≤ _ by omega))
    have a₄ : 1 ≤ (n + 1) ^ (d + d' + 2) := Nat.one_le_pow _ _ (by omega)
    have a₅ := Nat.mul_le_mul_left C a₄
    have a₆ := Nat.mul_le_mul_left C' a₄
    nlinarith

end DehnSPF
