module

public import FourSpace344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! Evaluation of the physical tests is surjective in every direction.
In particular the response is an injective pencil. -/
theorem simple (h : Frame a η) (x : V K) (u : Three K) (xn : x ≠ 0) (un : u ≠ 0)
    (mem : vecMulVec x u ∈ L a η) : False := by
  let T := vecMulVec x u
  let Y := coordinateHyperplane η
  let f : Y →ₗ[K] (I → K) := LinearMap.pi fun i =>
    ((dotProductBilin K K).flip (a.toCoefficients.physicalContraction η i T)).domRestrict Y
  have sub : f.range ≤ delta a η := by
    rintro _ ⟨g,rfl⟩
    exact in_words g.property mem
  have d := (Submodule.finrank_mono sub).trans (delta_small h)
  have eq := f.finrank_range_add_finrank_ker
  have dy : finrank K Y = 3 := Nat.add_right_cancel (hyper_dim η h.n.nonzero)
  obtain ⟨g,hg,gn⟩ := f.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have hm : rectWord a η u ∈ M a η := by
    rw [← rectWord_range a η h.n.nonzero]
    exact ⟨u,rfl⟩
  have hb : a.toCoefficients.beta (vecMulVec x g.val) ∈ rectB a η := by
    refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨v,rfl⟩
    rw [vecMulLinear_apply,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ g.property
  have z : rectWord a η u * a.toCoefficients.beta (vecMulVec x g.val) = 0 := by
    funext i
    change a.toCoefficients.alpha (vecMulVec η u) i *
      a.toCoefficients.beta (vecMulVec x g.val) i = 0
    rw [← Coefficients.physicalContraction_rankOne]
    exact congrFun (LinearMap.mem_ker.mp hg) i
  rcases h.n.nz _ hm _ hb z with bad|bad
  · exact un (rectWord_inj _ _ h.n.nonzero (bad.trans (map_zero _).symm))
  have zero := a.beta_injective (bad.trans (map_zero _).symm)
  exact gn (Subtype.ext (((outerProduct_eq_zero_iff _ _).mp zero).resolve_left xn))

local instance : AddCommGroup (Rank344.H a η) :=
  Submodule.addCommGroup (R:=K) (M:=Three K →ₗ[K] V K) _

theorem eval_surj (h : Frame a η) (u : Three K) (un : u ≠ 0) :
    Function.Surjective (evalH a η u) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro v _
  by_contra out
  obtain ⟨f,hf,sub⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨x,rfl⟩ := (dotProductEquiv K (Fin 4)).surjective f
  have xn : x ≠ 0 := fun z => hf (by rw [z,map_zero];rfl)
  apply simple h x u xn un
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro C
  change matrixTracePairing C.val (vecMulVec x u) = 0
  rw [matrixTracePairing_apply,vecMulVec_mul,trace_vecMulVec]
  refine sub ⟨⟨_,⟨C.val,C.property,rfl⟩⟩,?_⟩
  change rowLinearEquiv C.val u = _
  rw [rowLinearEquiv_apply,vecMulLinear_apply]

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem onto (h : Frame a η) (u : Three K) (un : u ≠ 0) :
    Function.Surjective (normalizedRead a η u) := by
  have sub : planeValues a η ≤ (normalizedRead a η u).range.map (planeValues a η).subtype := by
    apply iSup_le
    intro v
    rintro _ ⟨x,rfl⟩
    obtain ⟨C,rfl⟩ := eval_surj h u un x
    refine ⟨_,⟨C.val v,rfl⟩,?_⟩
    apply LinearMap.ext
    intro z
    change response a η u (C.val v) z = response a η v (C.val u) z
    rw [response_val,response_val]
    exact congrArg Subtype.val (H_sym _ _ h.n.nonzero C.property z u v)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  have le := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at le
  exact le

theorem frame_pencil [IsAlgClosed K] (h : Frame a η) : Pencil a η :=
  ⟨h.n,le_antisymm (all_onto _ (onto h) (by simp [V])).1 (two_low h.n h.low),onto h⟩

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.frame_pencil

