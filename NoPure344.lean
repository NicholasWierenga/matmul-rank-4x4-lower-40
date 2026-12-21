module

public import PencilData344

@[expose] public section

/-! A full simple slice in the encoded conductor would force a
reciprocity identity on every test matrix. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _


theorem pair_span {w : V K} (h : ∀ g : coordinateHyperplane η, g.val ⬝ᵥ w = 0) :
    w ∈ Submodule.span K {η} := by
  rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
  intro v hv
  exact h ⟨v,hv _ (Submodule.mem_span_singleton_self _)⟩

theorem label_dim (n : Normal a η) (i : I) : finrank K (labelForm a η i).ker = 2 := by
  obtain ⟨r,h⟩ := a.exists_normalizing_row η n.nonzero n.one
  have non : labelForm a η i ≠ 0 := fun e =>
    zero_ne_one (by rw [← h i];exact DFunLike.congr_fun e.symm r)
  have d := Five.hyperplane_dim _ non
  rw [show finrank K (Three K) = 3 by simp [Three]] at d
  omega

theorem pure_kill (n : Normal a η) (i : I) (D : Three K →ₗ[K] V K)
    (inj : Function.Injective D)
    (sub : ∀ u, labelForm a η i u = 0 → a.V i *ᵥ D u ∈ Submodule.span K {η})
    (u : Three K) (zero : labelForm a η i u = 0) :
    a.V i *ᵥ D u = 0 := by
  have out : η ∉ (a.V i).mulVecLin.range := by
    intro h
    let C := (a.V i).mulVecLin.comp D
    have hi : Function.Injective C := (n.regular i h).comp inj
    have le : (labelForm a η i).ker.map C ≤ Submodule.span K {η} := by
      rintro _ ⟨v,hv,rfl⟩
      exact sub v hv
    have d := Submodule.finrank_mono le
    rw [← (Submodule.equivMapOfInjective _ hi _).finrank_eq,label_dim n,
      finrank_span_singleton n.nonzero] at d
    omega
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (sub _ zero)
  by_cases cn : c = 0
  · rw [← hc,cn,zero_smul]
  exact (out (((a.V i).mulVecLin.range.smul_mem_iff cn).mp ⟨D u,hc.symm⟩)).elim

theorem identity (a : Rect K I) (η : V K) (C : Left (K:=K)) (u : Three K) (x : V K) :
    ((u ᵥ* C) ⬝ᵥ x) • η =
      ∑ i, (a.toCoefficients.gamma C i * labelForm a η i u) • (a.V i *ᵥ x) := by
  have e := congrArg (fun A : M4 K => A *ᵥ x)
    (a.rotate.rotate.exact_formula C (vecMulVec η u))
  change (vecMulVec η u * C) *ᵥ x =
    (∑ i, (a.toCoefficients.gamma C i * rectWord a η u i) • a.V i) *ᵥ x at e
  rw [vecMulVec_mul,vecMulVec_mulVec,op_smul_eq_smul,Matrix.sum_mulVec] at e
  simpa only [label_eval,smul_mulVec] using e

theorem all_tests (n : Normal a η) (D : Three K →ₗ[K] V K)
    (zero : ∀ i u, labelForm a η i u = 0 → a.V i *ᵥ D u = 0)
    (C : Left (K:=K)) (u v : Three K) :
    (u ᵥ* C) ⬝ᵥ D v = (v ᵥ* C) ⬝ᵥ D u := by
  apply smul_left_injective K n.nonzero
  dsimp only
  rw [identity a,identity a]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul,mul_smul]
  congr 1
  have e := zero i ((labelForm a η i u) • v - (labelForm a η i v) • u)
    (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul,mulVec_sub,mulVec_smul,mulVec_smul,sub_eq_zero] at e
  exact e

theorem no_pure (p : Pencil a η) (f : Column a η) (fn : f ≠ 0)
    (full : ∀ g : coordinateHyperplane η, f.smulRight g ∈ (encode a η).range) : False := by
  have inj := arrow_inj p f fn
  have sub (i : I) (u : Three K) (h : labelForm a η i u = 0) :
      a.V i *ᵥ arrow f u ∈ Submodule.span K {η} := by
    apply pair_span
    intro g
    rw [← read_pure]
    exact read_kills i u ((label_eval _ _ _ _).symm.trans h) (full g)
  let u : Three K := Pi.single 0 1
  let v : Three K := Pi.single 1 1
  have vn : v ≠ 0 := by simp [v]
  have nD : arrow f v ≠ 0 := fun e => vn (inj (e.trans (map_zero _).symm))
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ nD
  have h := all_tests p.n (arrow f) (fun i => pure_kill p.n i _ inj (sub i))
    (vecMulVec u x) u v
  simp [u,v,vecMul_vecMulVec] at h
  exact zero_ne_one (h.symm.trans hx)

end
end Rect33.Low

#print axioms Rect33.Low.no_pure

