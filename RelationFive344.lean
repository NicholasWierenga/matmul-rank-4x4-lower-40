module

public import NoPure344

@[expose] public section

/-! A five-dimensional conductor is a hyperplane in the space
of column readings. Its defining functional induces an injective
map from the two columns to the dual of the three-dimensional
hyperplane of rows. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

abbrev Equation (a : Rect K I) (η : V K) := Module.Dual K (Target a η)

def contraction (l : Equation a η) : Column a η →ₗ[K] Module.Dual K (coordinateHyperplane η) where
  toFun f :=
    { toFun := fun g => l (f.smulRight g)
      map_add' := by
        intro g h
        rw [← map_add]
        apply congrArg l
        apply LinearMap.ext
        intro v
        exact smul_add _ g h
      map_smul' := by
        intro c g
        change l (f.smulRight (c • g)) = c • l (f.smulRight g)
        rw [← map_smul]
        apply congrArg l
        apply LinearMap.ext
        intro v
        exact smul_comm _ c g }
  map_add' := by
    intro f h
    apply LinearMap.ext
    intro g
    change l ((f+h).smulRight g) = l (f.smulRight g) + l (h.smulRight g)
    rw [← map_add]
    apply congrArg l
    apply LinearMap.ext
    intro v
    exact add_smul _ _ g
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro g
    change l ((c • f).smulRight g) = c • l (f.smulRight g)
    rw [← map_smul]
    apply congrArg l
    apply LinearMap.ext
    intro v
    exact mul_smul c _ g

theorem column_dim (p : Pencil a η) : finrank K (Column a η) = 2 := by
  change finrank K (planeValues a η →ₗ[K] K) = 2
  rw [Module.finrank_linearMap,finrank_self,p.dim,mul_one]

theorem eqn (p : Pencil a η) (five : finrank K (Z a η) = 5) :
    ∃ l : Equation a η, (encode a η).range = l.ker := by
  have eq : finrank K (encode a η).range + 1 = finrank K (Target a η) := by
    rw [LinearMap.finrank_range_of_inj (encode_inj p.n),target_size p.n.nonzero,five,p.dim]
  have bad : ¬ (⊤ : Submodule K (Target a η)) ≤ (encode a η).range := by
    intro h
    have hi := Submodule.finrank_mono h
    rw [finrank_top] at hi
    omega
  obtain ⟨t,_,out⟩ := Set.not_subset.mp bad
  obtain ⟨l,ne,sub⟩ := Submodule.exists_le_ker_of_notMem (K:=K) (V:=Target a η)
    (p:=(encode a η).range) (v:=t) out
  have ln : l ≠ 0 := fun e => ne (DFunLike.congr_fun e t)
  have sz := Module.Dual.finrank_ker_add_one_of_ne_zero (K:=K) (V₁:=Target a η) (f:=l) ln
  have le : finrank K l.ker ≤ finrank K (encode a η).range :=
    Nat.le_of_add_le_add_right (sz.trans eq.symm).le
  exact ⟨l,Submodule.eq_of_le_of_finrank_le (K:=K) (V:=Target a η)
    (S₁:=(encode a η).range) (S₂:=l.ker) sub le⟩

variable (p : Pencil a η) (l : Equation a η) (eq : (encode a η).range = l.ker)
include p eq

theorem relation_inj : Function.Injective (contraction l) := by
  intro f g h
  by_contra ne
  apply no_pure p (f-g) (sub_ne_zero.mpr ne)
  intro y
  rw [eq]
  have he : contraction l (f-g) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr h)
  exact DFunLike.congr_fun he y

theorem common_slot :
    ∃ g : coordinateHyperplane η, g.val ≠ 0 ∧
      ∀ h : coordinateHyperplane η, (∀ f : Column a η, l (f.smulRight h) = 0) →
      h ∈ Submodule.span K {g} := by
  let W := (contraction l).range
  have dp : finrank K W = 2 := by
    unfold W
    rw [LinearMap.finrank_range_of_inj (relation_inj p l eq),column_dim p]
  have d := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have hf : finrank K (coordinateHyperplane η) = 3 := by have := hyper_dim η p.n.nonzero;omega
  rw [hf,dp] at d
  obtain ⟨g,hg,gn⟩ := W.dualCoannihilator.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K W.dualCoannihilator by omega))
  have he : Submodule.span K {g} = W.dualCoannihilator :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hg)
      (by rw [finrank_span_singleton gn];omega)
  refine ⟨g,fun z => gn (Subtype.ext z),?_⟩
  intro h all
  rw [he,Submodule.mem_dualCoannihilator]
  rintro _ ⟨f,rfl⟩
  exact all f

theorem one_value : ∃ f : Column a η, ∃ g : coordinateHyperplane η, l (f.smulRight g) ≠ 0 := by
  by_contra! zero
  have bot : contraction l = 0 := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro g
    exact zero f g
  have low := LinearMap.finrank_range_of_inj (relation_inj p l eq)
  rw [bot,LinearMap.range_zero,finrank_bot,column_dim p] at low
  omega

end
end Rect33.Low

#print axioms Rect33.Low.common_slot
#print axioms Rect33.Low.one_value

