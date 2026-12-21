module

public import FourRead344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! The two independent equations give a four-dimensional bound
on multiplication. The equation of the conic times every restricted
middle coefficient is in this product. -/
namespace Chart
variable (c : Chart a η)

abbrev X := rectWord a η c.t.p
abbrev Y := rectWord a η c.t.q
abbrev Z' := rectWord a η c.t.r
abbrev quad := c.X*c.Z' - c.Y*c.Y

def multiply (F : Submodule K (I → K)) : Poly F →ₗ[K] (I → K) where
  toFun w := c.X*w.1.val + c.Y*w.2.1.val + c.Z'*w.2.2.val
  map_add' := by
    intro v w
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add]
    abel
  map_smul' := by
    intro x w
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,mul_smul_comm,smul_add,RingHom.id_apply]

theorem mem (u : Three K) : rectWord a η u ∈ M a η :=
  ⟨_,(hyperplaneInput η u).property,rfl⟩

theorem mult_range (F : Submodule K (I → K)) : (c.multiply F).range = M a η * F := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mul_mem_mul (mem _) w.1.property)
      (Submodule.mul_mem_mul (mem _) w.2.1.property)) (Submodule.mul_mem_mul (mem _) w.2.2.property)
  apply Submodule.mul_le.mpr
  intro x hx w hw
  rw [← rectWord_range _ _ c.h.n.nonzero] at hx
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨x,y,z,rfl⟩ := c.t.span u
  let v : F := ⟨w,hw⟩
  refine ⟨(x • v,y • v,z • v),?_⟩
  change c.X*(x • w) + c.Y*(y • w) + c.Z'*(z • w) = _
  simp only [map_add,map_smul,add_mul,smul_mul_assoc,mul_smul_comm]

theorem syz_sub : c.syz.range ≤ (c.multiply (delta a η)).ker := by
  rintro _ ⟨w,rfl⟩
  change c.X * (c.Y * c.slot c.t.r w - c.Z' * c.slot c.t.q w) +
    c.Y * (c.Z' * c.slot c.t.p w - c.X * c.slot c.t.r w) +
    c.Z' * (c.X * c.slot c.t.q w - c.Y * c.slot c.t.p w) = 0
  ring


def projTest (a : Rect K I) (η : V K) :
    L a η →ₗ[K] coordinateHyperplane η →ₗ[K] delta a η where
  toFun T := (LinearMap.pi fun i =>
    ((dotProductBilin K K).flip (a.toCoefficients.physicalContraction η i T.val)).domRestrict
      (coordinateHyperplane η)).codRestrict _ fun g => in_words g.property T.property
  map_add' := by
    intro T U
    apply LinearMap.ext
    intro g
    exact Subtype.ext (map_add (coeff a η g.val) T.val U.val)
  map_smul' := by
    intro r T
    apply LinearMap.ext
    intro g
    exact Subtype.ext (map_smul (coeff a η g.val) r T.val)

theorem two (h : Frame a η) : finrank K (delta a η) = 2 := by
  let p := projTest a η
  let Y := Submodule.span K (Set.range fun i => a.toCoefficients.physicalContraction η i)
  have mem (i) : RectKernel.contraction a η (1 : Square3 K) i ∈ Y := by
    have e : RectKernel.contraction a η (1 : Square3 K) i =
        a.toCoefficients.physicalContraction η i := by
      apply LinearMap.ext
      intro T
      change a.toCoefficients.physicalContraction η i (T*(1 : Square3 K)) = _
      rw [Matrix.mul_one]
    rw [e]
    exact Submodule.subset_span ⟨i,rfl⟩
  have sm := RectKernel.line_kernel_small a η 1 h.n.nonzero h.n.regular 1
    (Matrix.one_mul _) h.n.nz Y mem
  rw [Fintype.card_fin] at sm
  have sub : p.ker.map (L a η).subtype ≤ lineKernel η Y := by
    rintro _ ⟨T,hT,rfl⟩
    have le : Y ≤ (Submodule.span K {η}).comap (LinearMap.applyₗ T.val) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply pair_span
      intro g
      exact congrFun (congrArg Subtype.val (DFunLike.congr_fun (LinearMap.mem_ker.mp hT) g)) i
    exact (lineKernel_iff _ _ _).mpr (fun _ hm => le hm)
  have le := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at le
  have small : finrank K p.ker < 3 := lt_of_le_of_lt le sm
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=L a η)
    (V₂:=coordinateHyperplane η →ₗ[K] delta a η) p
  have b := p.range.finrank_le
  have hf : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim η h.n.nonzero)
  rw [Module.finrank_linearMap,hf] at b
  have lo := six h
  have hi := delta_small h
  omega

include c in
theorem sizes : finrank K (delta a η) = 2 ∧ finrank K (M a η * delta a η) ≤ 4 := by
  have sy := c.syz_two.trans (Submodule.finrank_mono c.syz_sub)
  have d := (c.multiply (delta a η)).finrank_range_add_finrank_ker
  rw [c.mult_range,Module.finrank_prod,Module.finrank_prod] at d
  have sm := two c.h
  omega

theorem quad_read [IsAlgClosed K] (x : V K) (g : coordinateHyperplane η) :
    c.quad * read a x g.val ∈ M a η * delta a η := by
  let D := M a η * delta a η
  let aa := read a (c.A c.t.p) g.val
  let bb := read a (c.A c.t.q) g.val
  let cc := read a (c.A c.t.r) g.val
  let dd := read a (c.B' c.t.r) g.val
  have d₁ : c.X*bb - c.Y*aa ∈ delta a η := read_delta _ _ _ _ c.h
  have d₂ : c.X*cc - c.Y*bb ∈ delta a η := by
    have d := read_delta g c.g c.t.p c.t.q c.h
    rw [← c.fst,← c.snd] at d
    exact d
  have d₃ : c.Y*dd - c.Z'*cc ∈ delta a η := by
    have d := read_delta g c.g c.t.q c.t.r c.h
    rw [← c.snd] at d
    exact d
  have e₁ : c.X*cc - c.Z'*aa ∈ delta a η := read_delta _ _ _ _ c.h
  have f₁ : c.Y*cc - c.Z'*bb ∈ delta a η := read_delta _ _ _ _ c.h
  have X : c.X ∈ M a η := mem _
  have Y : c.Y ∈ M a η := mem _
  have Z0 : c.Z' ∈ M a η := mem _
  have qa : c.quad * aa ∈ D := by
    rw [show c.quad * aa = c.X*(c.X*cc - c.Y*bb) - c.X*(c.X*cc - c.Z'*aa) +
      c.Y*(c.X*bb - c.Y*aa) by unfold quad;ring]
    exact D.add_mem (D.sub_mem (Submodule.mul_mem_mul X d₂) (Submodule.mul_mem_mul X e₁))
      (Submodule.mul_mem_mul Y d₁)
  have qb : c.quad * bb ∈ D := by
    rw [show c.quad * bb = c.Y*(c.X*cc-c.Y*bb) - c.X*(c.Y*cc-c.Z'*bb) by unfold quad;ring]
    exact D.sub_mem (Submodule.mul_mem_mul Y d₂) (Submodule.mul_mem_mul X f₁)
  have qc : c.quad * cc ∈ D := by
    rw [show c.quad * cc = c.Z'*(c.X*cc-c.Y*bb) - c.Y*(c.Y*cc-c.Z'*bb) by unfold quad;ring]
    exact D.sub_mem (Submodule.mul_mem_mul Z0 d₂) (Submodule.mul_mem_mul Y f₁)
  have e₂ : c.X*dd - c.Z'*bb ∈ delta a η := by
    have d := read_delta g c.g c.t.p c.t.r c.h
    rw [← c.fst] at d
    exact d
  have qd : c.quad * dd ∈ D := by
    rw [show c.quad * dd = c.Z'*(c.X*dd-c.Z'*bb) -
      c.Z'*(c.Y*cc-c.Z'*bb) - c.Y*(c.Y*dd-c.Z'*cc) by unfold quad;ring]
    exact D.sub_mem (D.sub_mem (Submodule.mul_mem_mul Z0 e₂)
      (Submodule.mul_mem_mul Z0 f₁)) (Submodule.mul_mem_mul Y d₃)
  let T := a.toCoefficients.beta.comp ((vecMulVecBilin K K).flip g.val)
  change c.quad * T x ∈ D
  obtain ⟨b,d,e,k,rfl⟩ := c.columns x
  simp only [map_add,map_smul,mul_add,mul_smul_comm]
  exact D.add_mem (D.add_mem (D.add_mem (D.smul_mem b qa) (D.smul_mem d qb))
    (D.smul_mem e qc)) (D.smul_mem k qd)
end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.quad_read

