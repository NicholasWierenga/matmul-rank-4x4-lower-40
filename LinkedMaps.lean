module

public import LiftColumns
public import InjectiveRow

@[expose] public section

/-! Passing between restrictions to a hyperplane and the
quotient by all simple maps with that hyperplane as kernel. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}
open DefectRatio

omit [Fintype I] in
theorem restrict_tensor (f s : V K) : restrict f (tensor f s) = 0 := by
  apply LinearMap.ext
  intro u
  change (f ⬝ᵥ u.val) • s = 0
  rw [show f ⬝ᵥ u.val = 0 from u.property,zero_smul]

omit [Fintype I] in
theorem simple_iff (D : Submodule K (Maps K)) (fn : f ≠ 0) (F : Maps K) :
    D.mkQ F ∈ (simpleClass D f).range ↔ restrict f F ∈ D.map (restrict f) := by
  constructor
  · rintro ⟨s,hs⟩
    have mem : F - tensor f s ∈ D := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change D.mkQ (F - tensor f s) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hs.symm
    exact ⟨_,mem,by rw [map_sub,restrict_tensor,sub_zero]⟩
  rintro ⟨G,hg,e⟩
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  have fu : f ⬝ᵥ u ≠ 0 := by rw [dotProduct_comm,hu];exact one_ne_zero
  have sub : F - G ∈ fibre (LinearMap.id : End K (Maps K)) f := by
    intro w hw
    change F w - G w = 0
    exact sub_eq_zero.mpr (DFunLike.congr_fun e ⟨w,hw⟩).symm
  have id : tensor f ((F-G) u) = F-G := by
    apply LinearMap.ext
    intro w
    have eq := fibre_value (LinearMap.id : End K (Maps K)) f (F-G) sub u fu w
    change (F-G) w = (f ⬝ᵥ w / (f ⬝ᵥ u)) • (F-G) u at eq
    rw [show f ⬝ᵥ u = 1 from (dotProduct_comm _ _).trans hu,div_one] at eq
    exact eq.symm
  refine ⟨(F-G) u,?_⟩
  change D.mkQ (tensor f ((F-G) u)) = _
  rw [id,map_sub,show D.mkQ G = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hg,sub_zero]

namespace Common
variable (C : Common a η)

def move (y : V K) : V K →ₗ[K] (Maps K ⧸ fullMaps a η) :=
  (fullMaps a η).mkQ.comp (C.read y)

theorem linked [IsAlgClosed K] (A : Setting a η S v) (hr : Fintype.card I = 38)
    (one : finrank K (defects a η S v) = 1)
    (hf : f ∈ S) (dim : finrank K (standard a η f) = 3) (y z : V K) :
    Linked (simpleClass (fullMaps a η) f) (C.move y f) (C.move z f) := by
  have fn := (A.window.center _ hf).1
  by_cases inside : restrict f (C.read y f) ∈ standard a η f
  · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
    rw [one_smul,zero_smul,add_zero]
    exact (simple_iff _ fn _).mpr inside
  have small : finrank K (projectedMaps a η f) ≤ finrank K (standard a η f) + 1 := by
    rw [dim]
    exact A.projected_physical hr one hf
  have eq : standard a η f ⊔ Submodule.span K {restrict f (C.read y f)} =
      projectedMaps a η f := Submodule.eq_of_le_of_finrank_le
    (sup_le (mapped_full a η f) ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.read_in f y)))
    (by rw [Submodule.finrank_sup_span_singleton inside];exact small)
  obtain ⟨p,hp,w,hw,e⟩ := Submodule.mem_sup.mp (eq.ge (C.read_in f z))
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hc : restrict f (C.read z f) - c • restrict f (C.read y f) ∈ standard a η f := by
    rw [← e,add_sub_cancel_right]
    exact hp
  refine ⟨-c,1,Or.inr one_ne_zero,?_⟩
  rw [one_smul,neg_smul,add_comm,← sub_eq_add_neg]
  have e : restrict f (C.read z f - c • C.read y f) ∈ standard a η f := by
    rw [map_sub,map_smul]
    exact hc
  have h := (simple_iff (fullMaps a η) fn _).mpr e
  rw [map_sub,map_smul] at h
  exact h

end Common
end
end High39.Last
