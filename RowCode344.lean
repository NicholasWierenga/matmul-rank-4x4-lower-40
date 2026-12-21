module

public import Hidden344

@[expose] public section

/-! The code of matrices with one common left and one common right kernel.
The row-lifting lemma is the rectangular version of Rank38.missing_rows. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}

open Rank38
section
variable (a : Rect K I) (η : V K)
abbrev rowCode (L : Submodule K (V K)) :=
  (smallRows η L).map (a.betaOnLinearInto (coordinateHyperplane η))

theorem test_mem (L : Submodule K (V K)) (x y : V K)
    (hx : x ∈ coordinateOrthogonal L) (hy : y ∈ coordinateHyperplane η) :
    a.toCoefficients.beta (vecMulVec x y) ∈ rowCode a η L := by
  let T := (vecMulVec x y).vecMulLinear
  have into (v : V K) : T v ∈ coordinateHyperplane η := by
    change v ᵥ* vecMulVec x y ∈ _
    rw [vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hy
  let R := T.codRestrict _ into
  refine ⟨R,?_,?_⟩
  · change R ∈ smallRows η L
    rw [smallRows,Submodule.mem_iInf]
    intro v
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change v.val ᵥ* vecMulVec x y = 0
    rw [vecMul_vecMulVec,show v.val ⬝ᵥ x = 0 from hx _ v.property,zero_smul]
  · have e : (coordinateHyperplane η).subtype.comp R = rowLinearEquiv (vecMulVec x y) := by
      rw [rowLinearEquiv_apply]; rfl
    change a.toCoefficients.beta (rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp R)) = _
    rw [e,LinearEquiv.symm_apply_apply]

theorem missing_rows (hη : η ≠ 0) (hreg : RectKernel.regularRect a η)
    (L : Submodule K (V K)) (hL : finrank K L ≤ 2)
    (i : I) (missing : ¬active (rowCode a η L) i) :
    a.V i ∈ matricesInto (S := Fin 4) L := by
  let H := coordinateHyperplane η
  let R := coordinateOrthogonal H
  have hR : finrank K R = 1 := by
    have h := hyper_dim η hη
    rw [show R = coordinateOrthogonal (coordinateHyperplane η) from rfl,
      finrank_coordinateOrthogonal,Fintype.card_fin]
    omega
  have he : R = Submodule.span K {η} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem]
      intro v hv
      change v ⬝ᵥ η = 0
      rw [dotProduct_comm]
      exact hv
    · rw [hR,finrank_span_singleton hη]
  have sub : (coordinateOrthogonal L).map (a.V i).mulVecLin ≤ R := by
    rintro _ ⟨x,hx,rfl⟩ y hy
    have hb : a.toCoefficients.beta (vecMulVec x y) i = 0 :=
      by_contra (fun h => missing ⟨_,test_mem a η L x y hx hy,h⟩)
    change a.rotate.toCoefficients.alpha (hyperplaneInput x y).val i = 0 at hb
    rw [Coefficients.alpha_hyperplaneInput_apply] at hb
    exact hb
  have no : η ∉ (a.V i).mulVecLin.range := by
    intro h
    have hi := Submodule.finrank_mono sub
    have inj : Function.Injective ((a.V i).mulVecLin.domRestrict (coordinateOrthogonal L)) :=
      fun _ _ he => Subtype.ext (hreg i h he)
    rw [← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj inj,
      finrank_coordinateOrthogonal,Fintype.card_fin,hR] at hi
    exact (by decide : ¬ 4 - 2 ≤ 1) ((Nat.sub_le_sub_left hL 4).trans hi)
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨v,rfl⟩
  rw [← coordinateOrthogonal_involutive L]
  intro x hx
  have mem : a.V i *ᵥ x ∈ R := sub ⟨x,hx,rfl⟩
  rw [he,Submodule.mem_span_singleton] at mem
  obtain ⟨c,hc⟩ := mem
  have c0 : c = 0 := by
    by_contra h
    apply no
    apply (Submodule.smul_mem_iff _ h).mp
    rw [hc]
    exact ⟨x,rfl⟩
  change x ⬝ᵥ (v ᵥ* a.V i) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,← hc,c0,zero_smul,dotProduct_zero]


end

theorem more_than_eight [IsAlgClosed K] (n : Normal a η) (size : 8 ≤ finrank K (Z a η))
    (H : Submodule K (Three K)) (d : finrank K H = 2) (E : Submodule K (I → K))
    (into : ∀ v ∈ H, ∀ w : Z a η, rectWord a η v * w.val ∈ E) :
    9 ≤ finrank K E := by
  let F : Z a η →ₗ[K] H →ₗ[K] E :=
    { toFun := fun w => (((LinearMap.mulRight K w.val).comp
        (rectWord a η)).domRestrict H).codRestrict E (fun v => into _ v.property w)
      map_add' := by
        intro w z
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact mul_add (rectWord a η v.val) w.val z.val
      map_smul' := by
        intro c w
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact mul_smul_comm c (rectWord a η v.val) w.val }
  have nz (w : Z a η) (v : H) (e : F w v = 0) : w = 0 ∨ v = 0 := by
    by_cases p : v.val = 0
    · exact Or.inr (Subtype.ext p)
    left
    exact multiply_inj n _ p (show multiply a η v.val w = multiply a η v.val 0 by
      rw [map_zero];exact congrArg Subtype.val e)
  obtain ⟨v,hv,vn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have inj : Function.Injective (F.flip ⟨v,hv⟩) := by
    intro x y h
    exact sub_eq_zero.mp ((nz (x-y) ⟨v,hv⟩ (by rw [map_sub,LinearMap.sub_apply];exact sub_eq_zero.mpr h)).resolve_right
      (fun ht => vn (congrArg Subtype.val ht)))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  by_contra! bad
  have eq : finrank K (Z a η) = finrank K E := by omega
  let _ : Nontrivial (Z a η) := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K (Z a η))
  have lim := finrank_right_le_one_of_nonsingular_bilinear eq F nz
  omega

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.missing_rows
#print axioms Rect33.Eighteen.more_than_eight

