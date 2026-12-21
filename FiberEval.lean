module

public import EvaluationBound
public import CommonEigen

@[expose] public section

/-! When evaluation on the projected space has kernel of dimension
at most one, the conductor has strictly smaller dimension. -/
namespace Rank38
open MMRank Module Projection44 Matrix
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

omit [Fintype I] in
theorem independent_in (S : Submodule K (P3 K)) (hs : 2 ≤ finrank K S) :
    ∃ x ∈ S, ∃ y ∈ S, Independent x y := by
  have hn : S ≠ ⊥ := fun he => by rw [he,finrank_bot] at hs; omega
  obtain ⟨x,hx,h0⟩ := S.ne_bot_iff.mp hn
  have hle : ¬ S ≤ Submodule.span K {x} := fun h => by
    have h' := hs.trans (Submodule.finrank_mono h)
    rw [finrank_span_singleton h0] at h'
    omega
  obtain ⟨y,hy,hout⟩ := Set.not_subset.mp hle
  exact ⟨x,hx,y,hy,h0,hout⟩

variable (a : Square K I) (η : V K) (J : Chart K)

def intoH (d : D3 a η J) : P3 K →ₗ[K] projected a η J :=
  (raw a η J d).codRestrict _ fun u => by
    refine ⟨first a η J d u,?_,rfl⟩
    rw [span_first]
    exact Submodule.subset_span ⟨(d,u),rfl⟩

def Y : D3 a η J →ₗ[K] P3 K →ₗ[K] projected a η J where
  toFun := intoH a η J
  map_add' d e := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    apply rowLinearEquiv.injective
    change pencil a η J (d + e) u = rowLinearEquiv (raw a η J d u + raw a η J e u)
    rw [map_add,map_add]
    rfl
  map_smul' c d := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    apply rowLinearEquiv.injective
    change pencil a η J (c • d) u = rowLinearEquiv (c • raw a η J d u)
    rw [map_smul,map_smul]
    rfl

theorem symY (hη : η ≠ 0) (d : D3 a η J) (u v : P3 K) :
    evalH a η J v (Y a η J d u) = evalH a η J u (Y a η J d v) := by
  have he := pencil_sym a η J hη _ ⟨d,rfl⟩ u v
  change rowLinearEquiv (raw a η J d u) v = rowLinearEquiv (raw a η J d v) u at he
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply] at he
  exact he

variable (R : Test K) (f : V K) (rd : Ready a η J R f) (hr : Fintype.card I = 37)
include rd hr
variable [IsAlgClosed K]

theorem Y_large (d : D3 a η J) (hd : d ≠ 0) :
    2 ≤ finrank K (Y a η J d).range := by
  by_contra! h
  have hdim := (Y a η J d).finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at hdim
  obtain ⟨u,hu,v,hv,ind⟩ := independent_in _ (by omega : 2 ≤ finrank K (Y a η J d).ker)
  exact nonvanishing a η J d R f rd hr hd u v ind (congrArg Subtype.val (LinearMap.mem_ker.mp hu))
    (congrArg Subtype.val (LinearMap.mem_ker.mp hv))

theorem Y_injective (u : P3 K) (hs : finrank K (evalH a η J u).ker ≤ 1) :
    Function.Injective ((Y a η J).flip u) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro d hd
  by_contra h
  have sub : (Y a η J d).range ≤ (evalH a η J u).ker := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change Y a η J d u = 0 at hd
    rw [symY a η J rd.core.hη,hd,map_zero]
  have low := Y_large a η J R f rd hr d h
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (low.trans ((Submodule.finrank_mono sub).trans hs))

end
end Rank38
