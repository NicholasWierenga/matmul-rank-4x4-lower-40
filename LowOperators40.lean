module

public import DualColumns

@[expose] public section

/-! Symmetric operator lifts for a projected system with two compatible columns. -/
namespace Length39.LowComm
open Module MMRank Matrix Projection44 Square39
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

private theorem adapted_basis (p : P3 K) (pn : p ≠ 0) :
    ∃ b : Basis (Fin 3) K (P3 K), b 0 = p := by
  classical
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K pn
  obtain ⟨s,b,i,hi,_⟩ := exists_basis_of_pairing_ne_zero (show f p ≠ 0 by rw [hf]; exact one_ne_zero)
  have : Finite s := b.linearIndependent.finite
  let _ : Fintype s := Fintype.ofFinite s
  have card : Fintype.card s = 3 := by rw [← finrank_eq_card_basis b]; simp [P3]
  let e := Fintype.equivFinOfCardEq card
  let t := e.trans (Equiv.swap (e i) 0)
  have zet : t i = 0 := Equiv.swap_apply_left _ _
  refine ⟨b.reindex t, ?_⟩
  rw [Basis.reindex_apply, ← zet, Equiv.symm_apply_apply, ← hi]

private theorem exhaust (D E : V K) (dn : D ≠ 0) (off : E ∉ Submodule.span K {D})
    (N : Submodule K (V K)) (rank : 2 ≤ finrank K N)
    (h : ∀ y ∈ N, y ⬝ᵥ D = 0 ∧ y ⬝ᵥ E = 0)
    (y : V K) (d : y ⬝ᵥ D = 0) (e : y ⬝ᵥ E = 0) : y ∈ N := by
  let H := Submodule.span K {D,E}
  have lt : Submodule.span K {D} < H := by
    refine lt_of_le_not_ge (Submodule.span_mono (by simp)) ?_
    exact fun hi => off (hi (Submodule.subset_span (by simp)))
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton dn] at dim
  have into (x : V K) (dx : x ⬝ᵥ D = 0) (ex : x ⬝ᵥ E = 0) : x ∈ coordinateOrthogonal H := by
    intro z hz
    obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hz
    change (s • D + t • E) ⬝ᵥ x = 0
    rw [dotProduct_comm, dotProduct_add, dotProduct_smul, dotProduct_smul, dx, ex, smul_zero, smul_zero, add_zero]
  have eq : N = coordinateOrthogonal H := by
    refine Submodule.eq_of_le_of_finrank_le (fun x hx => into x (h x hx).1 (h x hx).2) ?_
    rw [finrank_coordinateOrthogonal, Fintype.card_fin]
    exact le_trans (Nat.sub_le_sub_left dim 4) rank
  exact eq.symm ▸ into y d e

private theorem coefficients (b : Basis (Fin 3) K (P3 K)) (F : ColMap K)
    (zero : F (b 0) = 0) (δ : X →ₗ[K] V K) (inside : ∀ x, δ x ∈ F.range) :
    ∃ f g : X →ₗ[K] K, ∀ x, δ x = f x • F (b 1) + g x • F (b 2) := by
  obtain ⟨R,hR⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let Q := R.comp (δ.codRestrict F.range inside)
  have hQ (x : X) : F (Q x) = δ x :=
    congrArg Subtype.val (DFunLike.congr_fun hR ((δ.codRestrict F.range inside) x))
  refine ⟨(b.coord 1).comp Q, (b.coord 2).comp Q, ?_⟩
  intro x
  have h := congrArg F (b.sum_repr (Q x))
  rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
    zero, smul_zero, zero_add, hQ] at h
  exact h.symm

private theorem extend_lifts (L : P3 K →ₗ[K] X →ₗ[K] V K)
    (b : Basis (Fin 3) K (P3 K)) (A B : End K X)
    (ha : ∀ x, L (b 0) (A x) = L (b 1) x)
    (hb : ∀ x, L (b 0) (B x) = L (b 2) x)
    (hc : ∀ x, L (b 1) (B x) = L (b 2) (A x)) :
    ∃ T : P3 K →ₗ[K] End K X, T (b 0) = LinearMap.id ∧
      ∀ u v x, L u (T v x) = L v (T u x) := by
  let T : P3 K →ₗ[K] End K X := b.constr K ![LinearMap.id, A, B]
  refine ⟨T, ?_, ?_⟩
  · exact b.constr_basis K ![LinearMap.id, A, B] 0
  intro u v x
  have pairs : ∀ i j : Fin 3, L (b i) (T (b j) x) = L (b j) (T (b i) x) := by
    simp only [T, Basis.constr_basis]
    refine Fin.forall_fin_succ.mpr ⟨?_,Fin.forall_fin_two.mpr ⟨?_,?_⟩⟩
    · exact Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨ha x, hb x⟩⟩
    · exact Fin.forall_fin_succ.mpr ⟨(ha x).symm, Fin.forall_fin_two.mpr ⟨rfl, hc x⟩⟩
    · exact Fin.forall_fin_succ.mpr ⟨(hb x).symm, Fin.forall_fin_two.mpr ⟨(hc x).symm, rfl⟩⟩
  have h (i : Fin 3) : L.flip (T (b i) x) = (L (b i)).comp (T.flip x) :=
    b.ext (fun j => pairs j i)
  have g : L.flip (T v x) = (L v).comp (T.flip x) :=
    b.ext (fun i => (DFunLike.congr_fun (h i) v).symm)
  exact DFunLike.congr_fun g u

/-- Two compatible column maps determine a common plane of possible defects.
Correct the two lifts by kernel vectors to remove the whole alternating defect. -/
theorem operators [FiniteDimensional K X] (L : P3 K →ₗ[K] X →ₗ[K] V K)
    (D E : ColMap K)
    (d : ∀ u v x, L u x ⬝ᵥ D v = L v x ⬝ᵥ D u)
    (e : ∀ u v x, L u x ⬝ᵥ E v = L v x ⬝ᵥ E u)
    (p : P3 K) (onto : Function.Surjective (L p)) (k : X)
    (ker : (L p).ker = Submodule.span K {k}) (rank : 2 ≤ finrank K (L.flip k).range)
    (dn : D p ≠ 0) (off : E p ∉ Submodule.span K {D p}) :
    ∃ T : P3 K →ₗ[K] End K X, T p = LinearMap.id ∧
      ∀ u v x, L u (T v x) = L v (T u x) := by
  obtain ⟨b,hb⟩ := adapted_basis p (by intro h; apply dn; rw [h,map_zero])
  subst p
  have zero : L (b 0) k = 0 :=
    LinearMap.mem_ker.mp (ker.symm ▸ Submodule.subset_span (Set.mem_singleton k))
  obtain ⟨S,hS⟩ := (L (b 0)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let A := S.comp (L (b 1))
  let B := S.comp (L (b 2))
  have ha (x : X) : L (b 0) (A x) = L (b 1) x := DFunLike.congr_fun hS (L (b 1) x)
  have hc (x : X) : L (b 0) (B x) = L (b 2) x := DFunLike.congr_fun hS (L (b 2) x)
  let δ := (L (b 1)).comp B - (L (b 2)).comp A
  have inside (x : X) : δ x ∈ (L.flip k).range := by
    apply exhaust _ _ dn off _ rank
    · rintro _ ⟨u,rfl⟩
      rw [LinearMap.flip_apply, d, e, zero, zero_dotProduct, zero_dotProduct]
      exact ⟨rfl,rfl⟩
    · change (L (b 1) (B x) - L (b 2) (A x)) ⬝ᵥ D (b 0) = 0
      rw [sub_dotProduct, d, d (b 2), hc, ha, d, sub_self]
    · change (L (b 1) (B x) - L (b 2) (A x)) ⬝ᵥ E (b 0) = 0
      rw [sub_dotProduct, e, e (b 2), hc, ha, e, sub_self]
  obtain ⟨f,g,eq⟩ := coefficients b (L.flip k) zero δ inside
  apply extend_lifts L b (A + g.smulRight k) (B - f.smulRight k)
  · intro x
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, map_add, ha, map_smul,
      zero, smul_zero, add_zero]
  · intro x
    rw [LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, hc, map_smul,
      zero, smul_zero, sub_zero]
  · intro x
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
      LinearMap.smulRight_apply, map_sub, map_add, map_smul, map_smul,
      sub_eq_iff_eq_add, add_assoc, add_comm (g x • _), ← sub_eq_iff_eq_add']
    exact eq x

end
end Length39.LowComm

#print axioms Length39.LowComm.operators
