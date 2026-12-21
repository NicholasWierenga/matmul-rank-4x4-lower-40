module

public import MovingColumns40
public import SingularSpace40

@[expose] public section

/-! A rank-drop row forces constant defect on its hyperplane of centers. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)}

namespace MovingRow
variable [Infinite K] (A : MovingRow a η S v D r)
include A

theorem full_image : 6 ≤ finrank K (formula a η S r).range := by
  let F := a.toCoefficients.beta.comp (LinearMap.applyₗ (M₂:=M4 K) r)
  have sub : (Y a η S r).map (LinearMap.mulLeft K (words a η r)) ≤
      (formula a η S r).range.map F := by
    rintro _ ⟨z,hz,rfl⟩
    let x : Y a η S r := ⟨z,hz⟩
    have mem : words a η r * z ∈ B0 a η :=
      incident_in (T:=atRow S r) _ (fun u hu => (dotProduct_comm _ _).trans hu.2) hz
    obtain ⟨M,hM,e⟩ := mem
    refine ⟨_,⟨x,rfl⟩,?_⟩
    change a.toCoefficients.beta (formula a η S r x r) = words a η r * z
    rw [A.compare x z r rfl ⟨M,hM,e⟩]
    change a.toCoefficients.beta (a.toCoefficients.beta.leftInverse (words a η r * z)) = _
    rw [← e,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]
  exact A.largest.trans ((Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _))

theorem rigid (z : Y a η S r) (u : V K) (un : u ≠ 0)
    (zero : formula a η S r z u = 0) : formula a η S r z = 0 := by
  have mem : words a η r * z.val ∈ B0 a η :=
    incident_in (T:=atRow S r) _ (fun u hu => (dotProduct_comm _ _).trans hu.2) z.property
  have wn (p : V K) (pn : p ≠ 0) : words a η p ≠ 0 := fun h =>
    pn (words_injective _ _ A.setup.jump.window.prep.hη (h.trans (map_zero _).symm))
  have e := (A.law z u).1
  rw [zero,map_zero,mul_zero] at e
  have dead := (A.setup.jump.window.prep.hnz _ (words_mem _ _ _) _ mem e.symm).resolve_left (wn _ un)
  apply LinearMap.ext
  intro p
  have h := A.law z p
  rw [dead,mul_zero] at h
  exact a.beta_injective (((A.setup.jump.window.prep.hnz _
      (words_mem _ _ r) _ (show a.toCoefficients.beta (formula a η S r z p) ∈ B0 a η from
        ⟨_,h.2,rfl⟩) h.1).resolve_left (wn _ A.rn)).trans (map_zero _).symm)

omit [Infinite K] in
theorem impossible [IsAlgClosed K] : False := by
  obtain ⟨_,⟨z,rfl⟩,nz,u,un,eq⟩ :=
    singular_space _ A.inside A.setup.jump.window.prep.hη A.setup.fields.dim A.full_image
  exact nz (A.rigid z u un eq)

end MovingRow

end
end Length39.Four
