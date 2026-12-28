module

public import DehnSPF.Area
public import DehnSPF.Rewrite

/-!
# Changing the presentation

A polynomial bound for one finite presentation gives one for every finite presentation.
-/

@[expose] public section

namespace DehnSPF

variable {G α β : Type*} [Group G]

namespace AreaLE

variable {R : Set (FreeGroup α)} {R' : Set (FreeGroup β)} {n k : ℕ} {a : FreeGroup α}

/-- A homomorphism that sends relators to products of at most `k` relators. -/
lemma map (f : FreeGroup α →* FreeGroup β) (hf : ∀ r ∈ R, AreaLE R' k (f r))
    (h : AreaLE R n a) : AreaLE R' (n * k) (f a) := by
  obtain ⟨l, h₁, h₂, rfl⟩ := h
  refine AreaLE.weaken (m := l.length * k) ?_ (Nat.mul_le_mul_right _ h₁)
  clear h₁
  induction l with
  | nil => simpa using AreaLE.one
  | cons r l ih =>
    have h : AreaLE R' k (f r) := by
      obtain ⟨s, hs, h⟩ := Group.mem_conjugatesOfSet_iff.1 (h₂ r (by simp))
      obtain ⟨c, rfl⟩ := isConj_iff.1 h
      have : AreaLE R' k (f s) := by
        rcases hs with hs | hs
        · exact hf s hs
        · simpa using (hf _ hs).inv
      simpa using this.conj (f c)
    have := h.mul (ih fun r hr ↦ h₂ r (by simp [hr]))
    rw [List.length_cons, add_mul, one_mul, add_comm, List.prod_cons, map_mul]
    exact this

/-- Elements of the normal closure have a finite area. -/
lemma exists_of_mem_normalClosure (h : a ∈ Subgroup.normalClosure R) : ∃ n, AreaLE R n a := by
  rw [Subgroup.normalClosure] at h
  induction h using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨s, hs, h⟩ := Group.mem_conjugatesOfSet_iff.1 ha
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact ⟨1, (AreaLE.of_mem hs).conj c⟩
  | one => exact ⟨0, .one⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨m, h⟩ := h
    obtain ⟨n, h'⟩ := h'
    exact ⟨m + n, h.mul h'⟩
  | inv _ _ h =>
    obtain ⟨n, h⟩ := h
    exact ⟨n, h.inv⟩

/-- One bound for finitely many elements of the normal closure. -/
lemma exists_bound {s : Set (FreeGroup α)} (hs : s.Finite)
    (h : ∀ a ∈ s, a ∈ Subgroup.normalClosure R) : ∃ n, ∀ a ∈ s, AreaLE R n a := by
  choose! f hf using fun a ha ↦ exists_of_mem_normalClosure (h a ha)
  obtain ⟨n, hn⟩ := (hs.image f).bddAbove
  exact ⟨n, fun a ha ↦ (hf a ha).weaken (hn ⟨a, ha, rfl⟩)⟩

/-- Two homomorphisms that agree on generators up to `k` relators. -/
lemma compare (f g : FreeGroup α →* FreeGroup β)
    (h : ∀ a, AreaLE R' k (f (.of a) * (g (.of a))⁻¹)) (l : List (α × Bool)) :
    AreaLE R' (l.length * k) (f (FreeGroup.mk l) * (g (FreeGroup.mk l))⁻¹) := by
  induction l with
  | nil => simpa [← FreeGroup.one_eq_mk] using AreaLE.one
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    have e : FreeGroup.mk ((a, b) :: l) = FreeGroup.mk [(a, b)] * FreeGroup.mk l := by simp
    have h₁ : AreaLE R' k (f (FreeGroup.mk [(a, b)]) * (g (FreeGroup.mk [(a, b)]))⁻¹) := by
      cases b
      · have e₁ : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
          simp [FreeGroup.of, FreeGroup.invRev]
        rw [e₁]
        convert (h a).inv.conj (f (.of a))⁻¹ using 1
        simp only [map_inv]; group
      · exact h a
    have := h₁.mul (ih.conj (g (FreeGroup.mk [(a, b)])))
    rw [List.length_cons, add_mul, one_mul, add_comm, e, map_mul, map_mul]
    convert this using 1
    group

end AreaLE

/-- A finite set of relators with a polynomial area bound gives a polynomial Dehn function. -/
lemma HasPolynomialDehnFunction.of_areaLE [Finite α] (φ : FreeGroup α →* G)
    (hφ : Function.Surjective φ) {R : Set (FreeGroup α)} (hR : R.Finite) (h1 : ∀ r ∈ R, φ r = 1)
    (C d : ℕ) (h : ∀ l : List (α × Bool), φ (.mk l) = 1 →
      AreaLE R (C * (l.length + 1) ^ d) (.mk l)) : HasPolynomialDehnFunction G := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let E := FreeGroup.freeGroupCongr e
  let ψ : FreeGroup (Fin m) →* G := φ.comp E.symm.toMonoidHom
  have hψ : Function.Surjective ψ := hφ.comp E.symm.surjective
  have main : ∀ w, ψ w = 1 → AreaLE (E '' R) (C * (w.norm + 1) ^ d) w := by
    intro w hw
    have hw' : E.symm w = FreeGroup.mk (w.toWord.map fun x ↦ (e.symm x.1, x.2)) := by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
      rfl
    have := h (w.toWord.map fun x ↦ (e.symm x.1, x.2)) (by rw [← hw']; exact hw)
    rw [← hw', List.length_map] at this
    have := this.map (R' := E '' R) (k := 1) E.toMonoidHom fun r hr ↦ .of_mem ⟨r, hr, rfl⟩
    simpa [FreeGroup.norm] using this
  have hker : ψ.ker = Subgroup.normalClosure (E '' R) := by
    refine le_antisymm (fun w hw ↦ (main w hw).mem_normalClosure)
      (Subgroup.normalClosure_le_normal ?_)
    rintro _ ⟨r, hr, rfl⟩
    simp [ψ, h1 r hr]
  refine ⟨m, .ofFreeGroupHom ψ hψ _ hker, hR.image _, C * 2 ^ d, d, fun w hw ↦ ?_⟩
  have hw' : ψ w = 1 := by
    rwa [Group.Presentation.ofFreeGroupHom_toGenerators, Group.Generators.ofFreeGroupHom_lift] at hw
  refine (main w hw').weaken ?_
  rcases Nat.eq_zero_or_pos w.norm with h | h
  · rw [h, zero_add, one_pow, mul_one]
    exact (Nat.le_mul_of_pos_right C (by positivity)).trans (Nat.le_add_left _ _)
  · refine le_trans ?_ (Nat.le_add_right _ _)
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)

/-- If one finite presentation of `G` has a polynomially bounded Dehn function, then so does every
presentation with finitely many generators. -/
theorem HasPolynomialDehnFunction.presentation (h : HasPolynomialDehnFunction G) {m : ℕ}
    (Q : Group.Presentation G (Fin m)) :
    ∃ C d : ℕ, ∀ w : FreeGroup (Fin m), Q.lift w = 1 → FillsWithin Q w (C * w.norm ^ d + C) := by
  obtain ⟨p, P, hP, C, d, h⟩ := h
  choose f hf using fun i ↦ P.lift_surjective (Q.lift (.of i))
  choose g hg using fun i ↦ Q.lift_surjective (P.lift (.of i))
  let F := FreeGroup.lift f
  let H := FreeGroup.lift g
  have hF : ∀ w, P.lift (F w) = Q.lift w := fun w ↦ by
    have : P.lift.comp F = Q.lift := FreeGroup.ext_hom _ _ fun i ↦ by simp [F, hf]
    exact DFunLike.congr_fun this w
  have hH : ∀ w, Q.lift (H w) = P.lift w := fun w ↦ by
    have : Q.lift.comp H = P.lift := FreeGroup.ext_hom _ _ fun i ↦ by simp [H, hg]
    exact DFunLike.congr_fun this w
  -- the images of the relators of `P`, and the comparison of the generators of `Q`
  obtain ⟨k, hk⟩ := AreaLE.exists_bound (R := Q.rel) (hP.image H) (by
    rintro _ ⟨r, hr, rfl⟩
    rw [← Q.ker_lift, MonoidHom.mem_ker, hH, P.lift_rel_eq_one hr])
  obtain ⟨k', hk'⟩ := AreaLE.exists_bound (R := Q.rel)
    (Set.finite_range fun i ↦ FreeGroup.of i * (H (F (.of i)))⁻¹) (by
      rintro _ ⟨i, rfl⟩
      rw [← Q.ker_lift, MonoidHom.mem_ker, map_mul, map_inv, hH, hF, mul_inv_cancel])
  obtain ⟨c, hc⟩ := (Set.finite_range fun i ↦ (F (.of i)).norm).bddAbove
  have hlen : ∀ w, (F w).norm ≤ c * w.norm := fun w ↦ by
    have : ∀ l : List (Fin m × Bool), (F (.mk l)).norm ≤ c * l.length := by
      intro l
      induction l with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons x l ih =>
        have e : FreeGroup.mk (x :: l) = FreeGroup.mk [x] * FreeGroup.mk l := by simp
        have : (F (.mk [x])).norm ≤ c := by
          obtain ⟨i, b⟩ := x
          cases b
          · have e₁ : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
              simp [FreeGroup.of, FreeGroup.invRev]
            rw [e₁, map_inv, FreeGroup.norm_inv_eq]
            exact hc ⟨i, rfl⟩
          · exact hc ⟨i, rfl⟩
        rw [e, map_mul, List.length_cons, mul_add, mul_one]
        exact (FreeGroup.norm_mul_le _ _).trans (by omega)
    have := this w.toWord
    rwa [FreeGroup.mk_toWord] at this
  refine ⟨(C * (c ^ d + 1)) * k + k', d + 1, fun w hw ↦ ?_⟩
  have h₁ : AreaLE P.rel (C * (F w).norm ^ d + C) (F w) := h (F w) (by rw [hF, hw])
  have h₂ := h₁.map (R' := Q.rel) H fun r hr ↦ hk _ ⟨r, hr, rfl⟩
  have h₃ := AreaLE.compare (R' := Q.rel) (MonoidHom.id _) (H.comp F) (fun i ↦ hk' _ ⟨i, rfl⟩)
    w.toWord
  simp only [FreeGroup.mk_toWord, MonoidHom.id_apply, MonoidHom.comp_apply] at h₃
  have h₄ := h₃.mul h₂
  rw [inv_mul_cancel_right] at h₄
  refine h₄.weaken ?_
  change w.norm * k' + (C * (F w).norm ^ d + C) * k ≤ _
  have h₅ : (F w).norm ^ d ≤ c ^ d * w.norm ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (hlen w) d
  rcases Nat.eq_zero_or_pos w.norm with h0 | h0
  · have : (F w).norm = 0 := by have := hlen w; rw [h0] at this; omega
    rw [this, h0]
    have : C * 0 ^ d + C ≤ C * (c ^ d + 1) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp; omega
      · rw [zero_pow hd.ne']; nlinarith [Nat.zero_le (C * c ^ d)]
    have := Nat.mul_le_mul_right k this
    omega
  · have h₆ : w.norm ^ d ≤ w.norm ^ (d + 1) := Nat.pow_le_pow_right h0 (by omega)
    have h₇ : w.norm ≤ w.norm ^ (d + 1) := Nat.le_self_pow (by omega) _
    have h₈ : 1 ≤ w.norm ^ (d + 1) := Nat.one_le_pow _ _ h0
    calc _ ≤ w.norm ^ (d + 1) * k' +
          (C * (c ^ d * w.norm ^ (d + 1)) + C * w.norm ^ (d + 1)) * k := by
            gcongr
            · exact h₅.trans (Nat.mul_le_mul_left _ h₆)
            · exact Nat.le_mul_of_pos_right _ h₈
      _ = (C * (c ^ d + 1) * k + k') * w.norm ^ (d + 1) := by ring
      _ ≤ _ := Nat.le_add_right _ _

end DehnSPF
