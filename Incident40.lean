module

public import RigidPair40
public import PlaneLarge40
public import PlaneOpen40

@[expose] public section

/-! Choose a nonempty open family of normals supporting good
two-row restrictions. The chart at any such incident hyperplane
restricts inside the original five-dimensional image on the plane. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable {p : Rows K}

theorem unscale_plane (a : Square K I) (η x y : V K) (c : I → Kˣ) :
    planeColumns (a.rescale c) η x y ≤ planeColumns a η x y := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hx,hy,t,rfl⟩
  obtain ⟨w,rfl⟩ := (coordinateScale c).surjective z
  change words (a.rescale c) η x * coordinateScale c w ∈ B0 a η at hx
  change words (a.rescale c) η y * coordinateScale c w ∈ B0 a η at hy
  rw [rescale_product] at hx hy
  have eq (u : V K) : block (a.rescale c) η (coordinateScale c w) u = block a η w u := by
    change a.toCoefficients.beta.leftInverse (words (a.rescale c) η u * coordinateScale c w) = _
    rw [rescale_product]
    rfl
  exact Submodule.subset_span ⟨w,hx,hy,t,by rw [eq,eq]⟩

def Incident (a : Square K I) (η f : V K) (J : Chart K) (μ : P3 K) : Prop :=
  μ ≠ 0 ∧ ∃ p : Rows K, p.1 ⬝ᵥ μ = 0 ∧ p.2 ⬝ᵥ μ = 0 ∧
    Rigid ((sheet a η f).map (left J)) p ∧
    3 ≤ finrank K (planeColumns a η (p.1 ᵥ* J) (p.2 ᵥ* J))

def tilt (w x : P3 K) : P3 K →ₗ[K] P3 K :=
  ((dotProductBilin K K w).smulRight x) - ((dotProductBilin K K x).smulRight w)

theorem incident_open [CharZero K] [IsAlgClosed K]
    (G : Low (a.rescale c) η J R f) (rect : RectBound K 3 33) :
    ∃ T : Set (P3 K), OpenLine K T ∧ T.Nonempty ∧ ∀ μ ∈ T, Incident a η f J μ := by
  obtain ⟨U,o,n,hi⟩ := plane_open (G.plane_large rect)
  have op := o.inter (rigid_open (projected (a.rescale c) η J))
  obtain ⟨p,hp⟩ := meet o (rigid_open _) n (rigid_exists G rect)
  let L := (dotProductBilin K K p.1).prod (dotProductBilin K K p.2)
  obtain ⟨α,ha,an⟩ := L.ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_prod]))
  change (p.1 ⬝ᵥ α,p.2 ⬝ᵥ α) = (0,0) at ha
  rw [Prod.mk.injEq] at ha
  obtain ⟨w,hw⟩ := exists_dotProduct_eq_one _ an
  let F := (tilt w p.1).prod (tilt w p.2)
  have e : F α = p := by
    change ((w ⬝ᵥ α) • p.1 - (p.1 ⬝ᵥ α) • w,(w ⬝ᵥ α) • p.2 - (p.2 ⬝ᵥ α) • w) = p
    simp [hw,ha]
  refine ⟨_,(op.preimage F).inter (outside_open (⊥ : Submodule K (P3 K))),⟨α,?_,an⟩,?_⟩
  · exact Set.mem_preimage.mpr (e.symm ▸ hp)
  rintro μ ⟨⟨hm,rg⟩,mn⟩
  have zero (x : P3 K) : tilt w x μ ⬝ᵥ μ = 0 := by
    change ((w ⬝ᵥ μ) • x - (x ⬝ᵥ μ) • w) ⬝ᵥ μ = 0
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  refine ⟨mn,F μ,zero _,zero _,?_,(hi _ hm).trans (Submodule.finrank_mono (unscale_plane _ _ _ _ _))⟩
  rw [project_sheet G]
  exact rg

variable {d : I → Kˣ} {g : V K} {L : Chart K} {T : Test K}

theorem project_pair
    (pg : p.1 ⬝ᵥ (J *ᵥ g) = 0) (qg : p.2 ⬝ᵥ (J *ᵥ g) = 0)
    (H : Low (a.rescale d) η L T g) :
    (((sheet a η g).map (left J)).map (pairEval p)).map alt ≤
      (planeColumns a η (p.1 ᵥ* J) (p.2 ᵥ* J)).dualAnnihilator := by
  rintro _ ⟨_,⟨_,⟨X,m,rfl⟩,rfl⟩,rfl⟩
  change alt (p.1 ᵥ* (J*X),p.2 ᵥ* (J*X)) ∈ _
  rw [← vecMul_vecMul,← vecMul_vecMul]
  apply eval_pair H _ _ m
  · rw [dotProduct_comm,← dotProduct_mulVec,pg]
  rw [dotProduct_comm,← dotProduct_mulVec,qg]

theorem inclusion (G : Low (a.rescale c) η J R f)
    (H : Low (a.rescale d) η L T g) (inc : Incident a η f J (J *ᵥ g)) :
    (sheet a η g).map (left J) ≤ projected (a.rescale c) η J ⊔ fibres (J *ᵥ g) := by
  obtain ⟨n,p,pg,qg,rig,hi⟩ := inc
  rw [project_sheet G] at rig
  let B := projected (a.rescale c) η J
  let E := planeColumns a η (p.1 ᵥ* J) (p.2 ᵥ* J)
  have full : (B.map (pairEval p)).map alt = E.dualAnnihilator := by
    have sub := project_pair (J:=J) (p:=p) (g:=f)
      (by rw [G.rd.hf,dotProduct_zero]) (by rw [G.rd.hf,dotProduct_zero]) G
    rw [project_sheet G] at sub
    refine Submodule.eq_of_le_of_finrank_le sub ?_
    rw [← (Submodule.equivMapOfInjective _ alt_inj _).finrank_eq,rig.size,G.five]
    have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq E
    rw [show finrank K (Pair K) = 8 by simp [Pair,Module.finrank_prod,V]] at dim
    change 3 ≤ finrank K E at hi
    exact (show finrank K E.dualAnnihilator ≤ 5 by omega)
  have sub := project_pair pg qg H
  rw [← full] at sub
  rw [← rig.ker G.five n pg qg,← Submodule.comap_map_eq]
  apply Submodule.map_le_iff_le_comap.mp
  intro q hq
  obtain ⟨z,m,e⟩ := sub (Submodule.mem_map_of_mem hq)
  exact alt_inj e ▸ m

end Glue
end
end Length39.Small

#print axioms Length39.Small.Glue.inclusion

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable {g : V K} {μ : P3 K} {s : V K}

theorem no_fibre (G : Low (a.rescale c) η J R f) (inc : Incident a η f J μ)
    (all : ∀ d : P3 K, vecMulVec d s ∈ projected (a.rescale c) η J ⊔ fibres μ) :
    s = 0 := by
  obtain ⟨n,p,pa,pb,h,_⟩ := inc
  rw [project_sheet G] at h
  have hit (d : P3 K) : ((p.1 ⬝ᵥ d) • s,(p.2 ⬝ᵥ d) • s) ∈
      (projected (a.rescale c) η J).map (pairEval p) := by
    have m := all d
    rw [← h.ker G.five n pa pb,← Submodule.comap_map_eq,Submodule.mem_comap] at m
    change (p.1 ᵥ* vecMulVec d s,p.2 ᵥ* vecMulVec d s) ∈ _ at m
    rwa [vecMul_vecMulVec,vecMul_vecMulVec] at m
  obtain ⟨⟨x,px,qx⟩,⟨y,py,qy⟩⟩ := h.duals G.five
  exact h.no_rows (by simpa [px,qx] using hit x) (by simpa [py,qy] using hit y)

theorem no_pure (G : Low (a.rescale c) η J R f) (inc : Incident a η f J μ)
    (m : vecMulVec μ s ∈ projected (a.rescale c) η J) : vecMulVec μ s = 0 := by
  obtain ⟨n,p,pa,pb,h,_⟩ := inc
  rw [project_sheet G] at h
  have z : vecMulVec μ s ∈ (pairEval p).ker := (h.ker G.five n pa pb).ge ⟨s,rfl⟩
  have k : (pairEval p).domRestrict _ ⟨_,m⟩ = 0 := z
  exact congrArg Subtype.val (h.inj (k.trans (map_zero _).symm))

theorem transverse (G : Low (a.rescale c) η J R f) (inc : Incident a η f J (J *ᵥ g)) :
    sheet a η f ⊓ fibres g = ⊥ := by
  apply bot_unique
  rintro X ⟨m,t⟩
  obtain ⟨s,rfl⟩ := mem_fibres.mp t
  rw [sheet_eq G] at m
  change J * vecMulVec g s ∈ projected (a.rescale c) η J at m
  rw [mul_vecMulVec] at m
  have eq := no_pure G inc m
  obtain ⟨w,hw⟩ := exists_dotProduct_eq_one _ inc.1
  have e := congrArg (fun X => w ᵥ* X) eq
  rw [vecMul_vecMulVec,hw,one_smul,vecMul_zero] at e
  rw [e]
  exact show vecMulVec g (0 : V K) = 0 by ext;simp [vecMulVec]

end Glue
end
end Length39.Small

#print axioms Length39.Small.Glue.transverse
