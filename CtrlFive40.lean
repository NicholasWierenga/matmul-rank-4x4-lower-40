module

public import FixedFive40
public import FourDual40
public import FreeLow40
public import FiveSymmetric40

@[expose] public section

namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


/-! A fixed two-dimensional space of full defects gives a uniform
rank bound on the dual span. -/

structure Base (a : Square K I) (η : V K) (S : Set (V K)) where
  data : Data a η S 5
  rect : RectBound K 3 33
  size : finrank K (fullZ a η) = 3
  W : Submodule K (QuotB a η)
  dim : finrank K W = 2
  lifts : ∀ x y, y ∈ W → tensor x y ∈ (globalDefect a η).range
  quiet : extensionBy a η W ≤ High39.Last.quiet a η

namespace Base
variable (A : Base a η S)
include A

theorem small : finrank K (dualTest a η).range ≤ 25 := by
  let L := extensionBy a η A.W
  let p := (B0 a η).mkQ
  have eq : L.map p = A.W := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩;exact hx
    intro y hy
    obtain ⟨x,rfl⟩ := (B0 a η).mkQ_surjective y
    exact ⟨x,hy,rfl⟩
  have sub : p.ker ≤ L := by
    intro x hx
    change p x ∈ A.W
    rw [LinearMap.mem_ker.mp hx]
    exact A.W.zero_mem
  have cap := count_kernel p L
  rw [eq,A.dim,inf_eq_right.mpr sub,show p.ker = B0 a η from Submodule.ker_mkQ _,
    b_dim _ _ A.data.win.prep.hη] at cap
  have le : L ≤ (dualTest a η).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    change rowLinearEquiv (answer a η u x) = 0
    rw [quiet_iff.mp (A.quiet hx) u,map_zero]
  have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Double K)
    (dualTest a η)
  rw [Module.finrank_fintype_fun_eq_card,A.data.size] at h
  have d := Submodule.finrank_mono le
  omega

theorem value (hf : f ∈ S) (z : I → K) (hz : z ∈ atZ a η f) :
    ∃ q ∈ A.W, globalDefect a η z = tensor f q := by
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (A.data.win.center _ hf).1
  have fv : f ⬝ᵥ v = 1 := (dotProduct_comm _ _).trans hv
  have ne : f ⬝ᵥ v ≠ 0 := fv.symm ▸ one_ne_zero
  have sub : A.W ≤ values (globalDefect a η) v f := by
    intro q hq
    obtain ⟨w,hw⟩ := A.lifts f q hq
    refine ⟨w,?_,?_⟩
    · intro u hu
      rw [hw]
      change (f ⬝ᵥ u) • q = 0
      rw [hu,zero_smul]
    change globalDefect a η w v = q
    rw [hw]
    change (f ⬝ᵥ v) • q = q
    rw [fv,one_smul]
  have eq : A.W = values (globalDefect a η) v f := by
    apply Submodule.eq_of_le_of_finrank_le sub
    have d := fibre_size (globalDefect a η) f v ne
    rw [global_ker A.data.win.prep.hη,A.size,global_fibre,A.data.win.dim f hf] at d
    unfold values
    rw [A.dim,global_fibre]
    omega
  have h : z ∈ fibre (globalDefect a η) f := by rw [global_fibre];exact hz
  refine ⟨_,eq.ge ⟨z,h,rfl⟩,?_⟩
  apply LinearMap.ext
  intro u
  change globalDefect a η z u = (f ⬝ᵥ u) • globalDefect a η z v
  rw [fibre_value _ f _ h v ne,fv,div_one]

theorem across (hf : f ∈ S) {z : I → K} (hz : z ∈ atZ a η f) (g : V K) :
    ∃ w ∈ atZ a η g, z + w ∈ atZ a η (f+g) := by
  obtain ⟨q,hq,e⟩ := A.value hf _ hz
  obtain ⟨w,hw⟩ := A.lifts g q hq
  refine ⟨w,?_,?_⟩
  · rw [← global_fibre]
    intro v hv
    rw [hw]
    change (g ⬝ᵥ v) • q = 0
    rw [hv,zero_smul]
  rw [← global_fibre]
  intro v hv
  rw [map_add,e,hw,LinearMap.add_apply]
  change (f ⬝ᵥ v) • q + (g ⬝ᵥ v) • q = 0
  rw [← add_smul,← add_dotProduct,hv,zero_smul]

end Base

end
end Length39.FiveVar
#print axioms Length39.FiveVar.Base.across

