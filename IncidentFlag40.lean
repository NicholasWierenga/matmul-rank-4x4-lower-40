module

public import TwoCorrection40

@[expose] public section

/-! On a three-dimensional slice of centers, two distinct defect directions require six dimensions of lifts beyond the span of their values. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


section
variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    {Q : X →ₗ[K] V K →ₗ[K] Y}

omit [Fintype I] in
theorem band_slice [Infinite K] (A : Band Q v S) (wide : coversThree S)
    (big : 2 ≤ finrank K (valueSpan Q v S)) :
    8 + finrank K (valueSpan Q v S) ≤ finrank K (generated Q S) := by
  obtain ⟨f,hf,_⟩ := wide ⊥ (by rw [finrank_bot];decide)
  obtain ⟨g,hg,ne⟩ := Band.strict_value (Q:=Q) (v:=v) (S:=S) (values Q v f)
    (by rw [A.values_dim f hf];omega)
  let P := Submodule.span K {f} ⊔ Submodule.span K {g}
  have fn : f ≠ 0 := fun e => A.good f hf (by rw [e,zero_dotProduct])
  have dp : finrank K P = 2 := by
    unfold P
    rw [Submodule.finrank_sup_span_singleton (Band.outside ne),finrank_span_singleton fn]
  have few : 2 ≤ finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) := by
    have low : values Q v f < valueSpan Q v (S ∩ (P : Set (V K))) := by
      apply lt_of_le_not_ge (in_values (show f ∈ S ∩ (P : Set (V K)) from ⟨hf,Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)⟩))
      intro back
      exact ne ((in_values (show g ∈ S ∩ (P : Set (V K)) from
        ⟨hg,Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩)).trans back)
    have h := Submodule.finrank_lt_finrank_of_lt low
    rw [A.values_dim f hf] at h
    exact h
  obtain ⟨h,hh,out⟩ := wide P dp.le
  have lo := A.start P few
  have hi := A.grow P h hh out
  omega

omit [Fintype I] in
theorem pencil_slice [Infinite K] (A : PencilLine Q v S) (d : finrank K Q.ker = 3)
    (P : Submodule K (V K)) (dp : finrank K P = 3)
    (ne : (S ∩ (P : Set (V K))).Nonempty)
    (big : 2 ≤ finrank K (valueSpan Q v (S ∩ (P : Set (V K))))) :
    6 + finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤
      finrank K (generated Q (S ∩ (P : Set (V K)))) := by
  let _ : AddCommGroup Q.range := Submodule.addCommGroup (R:=K) (M:=V K →ₗ[K] Y) _
  have lo := band_slice (A.model.cut P) (covers_slice S A.op P dp ne) (by rw [span_shift];exact big)
  rw [span_shift] at lo
  have rank := size_shift Q _ ne
  omega

end

abbrev atRow (S : Set (V K)) (r : V K) :=
  S ∩ (coordinateHyperplane r : Set (V K))

theorem incident_image (G : Window a η S 4) {D : Submodule K (Maps K)}
    (fixed : Settled a η S D) (hf : f ∈ S) (w : coordinateHyperplane f)
    (drop : 2 ≤ finrank K (rowQ a η f w).ker) :
    finrank K ((pool a η (atRow S w.val)).map (LinearMap.mulLeft K (words a η w.val))) ≤ 6 := by
  let Y := pool a η (atRow S w.val)
  let L := (rowQ a η f w).ker
  let T := ((block a η).flip w.val).domRestrict Y
  have state (y : Y) : a.toCoefficients.beta (T y) = words a η w.val * y.val ∧
      T y ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
    apply recover_block
    have le : Y ≤ (B0 a η).comap (LinearMap.mulLeft K (words a η w.val)) := by
      apply iSup_le
      intro g z hz
      exact (Submodule.Quotient.mk_eq_zero (B0 a η)).mp
        (hz w.val ((dotProduct_comm g.val _).trans g.property.2))
    exact le y.property
  have zero (y : Y) (b : V K) (hb : b ∈ L) : b ᵥ* T y = 0 := by
    let R := ((vecMulBilin K K b).comp ((block a η).flip w.val))
    have le : Y ≤ R.ker := by
      apply iSup_le
      intro g
      rw [global_fibre]
      intro z hz
      exact fixed.shared hf g.property.1 w.property
        ((dotProduct_comm g.val _).trans g.property.2) hb hz
    exact le y.property
  have bound := image_bound G.prep.hη T.range.subtype T.range.subtype_injective
    (by rintro ⟨_,y,rfl⟩;exact (state y).2) L (by rintro ⟨_,y,rfl⟩;exact zero y)
  have sub : Y.map (LinearMap.mulLeft K (words a η w.val)) ≤ T.range.map a.toCoefficients.beta := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,⟨⟨y,hy⟩,rfl⟩,(state ⟨y,hy⟩).1⟩
  exact (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans
    (bound.trans ((show ∀ k : ℕ, 2 ≤ k → (4-k)*3 ≤ 6 by omega) _ drop)))

end
end Length39.Four
