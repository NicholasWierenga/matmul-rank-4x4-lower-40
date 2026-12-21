module

public import ChooseSlice

@[expose] public section

/-! Transport a bilinear lift of the common defects back to the
original coefficient coordinates. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)}

theorem Window.incidence [IsAlgClosed K] (G : Window a η S 4)
    (hr : Fintype.card I = 38) (oneZ : finrank K (fullZ a η) = 1) (F : Factor a η) :
    Nonempty (Incidence a η S F) := by
  obtain ⟨f,hf,hc⟩ := G.line.avoid G.live _ (F.proper G.prep.hη (G.positive hr))
  have fn := (G.center f hf).1
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
  let L := coordinateHyperplane v
  let S₀ := (S ∩ clean a η F.D) ∩ {x | x ∉ L}
  have op : OpenLine K S₀ := (G.line.inter (clean_open _ _ _)).inter (outside_open L)
  have good : f ∈ S₀ := ⟨⟨hf,hc⟩,fun e => zero_ne_one ((show v ⬝ᵥ f = 0 from e).symm.trans hv)⟩
  have vg (x : V K) (h : x ∈ S₀) : x ⬝ᵥ v ≠ 0 :=
    fun e => h.2 ((dotProduct_comm v x).trans e)
  obtain ⟨c,J,R,rd,narrow,_⟩ := G.narrow hr rfl f hf
  let b := a.rescale c
  obtain ⟨u,hu⟩ := rd.core.h1
  let r := u ᵥ* J
  have one : words b η r = 1 := hu
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have rn : r ≠ 0 := fun e => zero_ne_one (by rw [e,map_zero] at one;exact one)
  have rf : r ⬝ᵥ f = 0 := by unfold r;rw [← dotProduct_mulVec,rd.hf,dotProduct_zero]
  have unit (i : I) : words a η r i ≠ 0 := by
    intro h
    have he : (a.toCoefficients.rescale c).alpha (vecMulVec η r) i = 1 := congrFun one i
    rw [Coefficients.alpha_rescale,LinearMap.comp_apply] at he
    change ((c i)⁻¹ : Kˣ).val * words a η r i = 1 at he
    rw [h,mul_zero] at he
    exact zero_ne_one he
  have fib (x : V K) (hx : x ∈ S₀) : finrank K (atZ b η x) = 4 :=
    (dim_rescaled a η c x).trans (G.dim x hx.1.1)
  have core : finrank K (fullZ b η) = 1 := (full_dim_rescale a η G.prep.hη c).trans oneZ
  have cert := incidence_slice b η S₀ op v vg r rn one f good rf
    G.prep.hη fib core J narrow.extra
  let P := coordinateHyperplane r
  let T := S₀ ∩ (P : Set (V K))
  have dp : finrank K P = 3 := by
    have h : finrank K P + 1 = 4 := hyper_dim r rn
    omega
  have ne : T.Nonempty := ⟨f,good,rf⟩
  obtain ⟨W,dw,M,hM⟩ := cert.tensor_lift P dp (fun _ h => h.2) ne
  let Z : B0 b η →ₗ[K] (I → K) :=
    (coordinateScale c).symm.toLinearMap.comp (B0 b η).subtype
  let lift : V K →ₗ[K] W →ₗ[K] (I → K) :=
    { toFun := fun x => Z.comp (M x)
      map_add' := by intros;rw [map_add,LinearMap.comp_add]
      map_smul' := by intros;rw [map_smul,LinearMap.comp_smul,RingHom.id_apply] }
  refine ⟨⟨r,rn,unit,T,fun _ h => h.1.1.1,fun _ h => h.1.1.2,ne,
    fun _ h => h.2,?_,W,dw,lift,?_⟩⟩
  · intro x hx y hy
    exact (op x hx.1 y).subset (fun t ht h => ht ⟨h,P.add_mem hx.2 (P.smul_mem _ hy)⟩)
  · intro x hx k w
    have eq := rescale_product a η c w (lift x k)
    change words b η w * coordinateScale c ((coordinateScale c).symm (M x k).val) =
      words a η w * lift x k at eq
    rw [LinearEquiv.apply_symm_apply] at eq
    exact (congrArg (B0 a η).mkQ eq.symm).trans (hM x hx k w)

end
end Moving39

#print axioms Moving39.Window.incidence
